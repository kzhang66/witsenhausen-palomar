/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PCore

@[expose] public section

/-! Layer 0 and 1: the reduction `red` of a packed polynomial is sound. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace Pan
open Polynomial Finset

/-! ### Digits -/
def pf (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + 2^w * pf w n (fun k => f (k+1))

variable {w : ℕ}

theorem pf_congr {n : ℕ} : ∀ {f g : ℕ → ℕ}, (∀ k < n, f k = g k) → pf w n f = pf w n g := by
  induction n with
  | zero => intros; rfl
  | succ n ih => intro f g h; simp only [pf]; rw [h 0 (by omega), ih fun k hk => h (k+1) (by omega)]

theorem land_step {i a b c d : ℕ} (ha : a < 2^i) (hc : c < 2^i) :
    (a + 2^i*b) &&& (c + 2^i*d) = (a &&& c) + 2^i*(b &&& d) := by
  have hac : a &&& c < 2^i := lt_of_le_of_lt Nat.and_le_left ha
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, add_comm a, add_comm c, add_comm (a &&& c), Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ hac]
  split_ifs <;> simp [Nat.testBit_and]

theorem pf_land {n : ℕ} : ∀ {f g : ℕ → ℕ}, (∀ k < n, f k < 2^w) → (∀ k < n, g k < 2^w) →
    pf w n f &&& pf w n g = pf w n (fun k => f k &&& g k) := by
  induction n with
  | zero => intro f g _ _; simp [pf]
  | succ n ih =>
    intro f g hf hg; simp only [pf]
    rw [land_step (hf 0 (by omega)) (hg 0 (by omega)), ih (fun k hk => hf (k+1) (by omega)) (fun k hk => hg (k+1) (by omega))]

theorem pf_inj {n : ℕ} : ∀ {f g : ℕ → ℕ}, (∀ k < n, f k < 2^w) → (∀ k < n, g k < 2^w) → pf w n f = pf w n g → ∀ k < n, f k = g k := by
  induction n with
  | zero => intro f g _ _ _ k hk; omega
  | succ n ih =>
    intro f g hf hg h k hk
    simp only [pf] at h
    have h0 : f 0 = g 0 := by
      have := congrArg (· % 2^w) h
      simp only [Nat.add_mul_mod_self_left] at this
      rwa [Nat.mod_eq_of_lt (hf 0 (by omega)), Nat.mod_eq_of_lt (hg 0 (by omega))] at this
    have h1 : pf w n (fun k => f (k+1)) = pf w n (fun k => g (k+1)) := by
      rw [h0] at h; exact Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel h)
    cases k with
    | zero => exact h0
    | succ k => exact ih (fun k hk => hf (k+1) (by omega)) (fun k hk => hg (k+1) (by omega)) h1 k (by omega)

theorem pf_mul {n : ℕ} (c : ℕ) : ∀ {f : ℕ → ℕ}, pf w n (fun k => c * f k) = c * pf w n f := by
  induction n with
  | zero => intros; rfl
  | succ n ih => intro f; simp only [pf]; rw [ih (f := fun k => f (k+1))]; ring

theorem pf_split {m : ℕ} (n : ℕ) : ∀ {f : ℕ → ℕ}, pf w (n+m) f = pf w n f + 2^(w*n) * pf w m (fun k => f (n+k)) := by
  induction n with
  | zero => intro f; simp [pf]
  | succ n ih =>
    intro f; rw [show n+1+m = (n+m)+1 by omega]; simp only [pf]; rw [ih (f := fun k => f (k+1))]
    rw [show w*(n+1) = w+w*n by ring, pow_add, show (fun k => f (n+1+k)) = fun k => f (n+k+1) by funext k; congr 1; omega]; ring

theorem pf_zero {n : ℕ} : ∀ {f : ℕ → ℕ}, (∀ k < n, f k = 0) → pf w n f = 0 := by
  induction n with
  | zero => intros; rfl
  | succ n ih => intro f h; simp only [pf]; rw [h 0 (by omega), ih fun k hk => h (k+1) (by omega), mul_zero, add_zero]

theorem mask_high {d i j : ℕ} (hij : j ≤ i) (hd : d < 2^i) : d &&& (2^i - 2^j) = 2^j * (d / 2^j) := by
  have e : 2^i - 2^j = 2^j * (2^(i-j) - 1) := by
    rw [Nat.mul_sub, ← pow_add, Nat.add_sub_cancel' hij, mul_one]
  have h1 : d = d % 2^j + 2^j * (d / 2^j) := (Nat.mod_add_div d _).symm
  have h2 : d / 2^j < 2^(i-j) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hij]; exact hd
  rw [e]; conv_lhs => rw [h1, show 2^j * (2^(i-j) - 1) = 0 + 2^j * (2^(i-j) - 1) from (zero_add _).symm]
  rw [land_step (Nat.mod_lt _ (by positivity)) (by positivity), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h2, Nat.and_zero, zero_add]

theorem mask_mid {d s w : ℕ} : d &&& (2^s * (2^w - 1)) = 2^s * (d / 2^s % 2^w) := by
  have h1 : d = d % 2^s + 2^s * (d / 2^s) := (Nat.mod_add_div d _).symm
  conv_lhs => rw [h1, show 2^s * (2^w - 1) = 0 + 2^s * (2^w - 1) from (zero_add _).symm]
  rw [land_step (Nat.mod_lt _ (by positivity)) (by positivity), Nat.and_two_pow_sub_one_eq_mod, Nat.and_zero, zero_add]

/-- one digit of the test: `j ≤ 253` -/
theorem digit_test {d j : ℕ} (hj : j ≤ 254) (hd : d < 2^256) (h : d &&& (2^256 - 2^j) = 2^254) : 2^254 ≤ d ∧ d < 2^254 + 2^j := by
  rw [mask_high (by omega) hd] at h
  have h1 := Nat.mod_add_div d (2^j)
  have h2 := Nat.mod_lt d (show 0 < 2^j by positivity)
  omega

/-! ### Packed polynomials -/
theorem pf_int : ∀ (m : ℕ) (f : ℕ → ℤ), (∀ k < m, 0 ≤ f k) → ((pf w m (fun k => (f k).toNat) : ℕ) : ℤ) = ∑ k ∈ range m, f k * (2^w)^k := by
  intro m; induction m with
  | zero => intros; simp [pf]
  | succ m ih =>
    intro f hf; simp only [pf]; push_cast
    rw [ih (fun k => f (k+1)) (fun k hk => hf _ (by omega)), sum_range_succ', Int.toNat_of_nonneg (hf 0 (by omega)), mul_sum, add_comm]
    congr 1
    · exact sum_congr rfl fun k _ => by ring
    · simp

theorem eval_eq {n : ℕ} (hn : 0 < n) {p : ℤ[X]} (hp : ∀ k, n ≤ k → p.coeff k = 0) (x : ℤ) : p.eval x = ∑ k ∈ range n, p.coeff k * x^k := by
  refine eval_eq_sum_range' ?_ x
  by_cases h0 : p = 0
  · subst h0; simpa using hn
  · by_contra hh; exact h0 (leadingCoeff_eq_zero.mp (hp _ (not_lt.mp hh)))

/-- the value of a polynomial at the base -/
noncomputable def pkz (p : ℤ[X]) : ℤ := p.eval (2^256)

theorem pk_eq {n : ℕ} (hn : 0 < n) {p : ℤ[X]} (hp : ∀ k, n ≤ k → p.coeff k = 0) {b : ℕ → ℕ} (hb : ∀ k < n, 0 ≤ p.coeff k + b k) :
    ((pf 256 n (fun k => (p.coeff k + b k).toNat) : ℕ) : ℤ) = pkz p + (pf 256 n b : ℕ) := by
  have h1 := pf_int (w := 256) n (fun k => (b k : ℤ)) (fun k _ => Int.natCast_nonneg _)
  simp only [Int.toNat_natCast] at h1
  rw [pf_int n (fun k => p.coeff k + b k) hb, h1, pkz, eval_eq hn hp, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => add_mul _ _ _

/-- `U` holds the polynomial `p` with the bias `2^124` -/
structure Pol (U : ℕ) (p : ℤ[X]) : Prop where
  deg : ∀ k, 24 ≤ k → p.coeff k = 0
  lo : ∀ k, -2^124 ≤ p.coeff k
  hi : ∀ k, p.coeff k < 2^124
  eq : (U : ℤ) = pkz p + N0

theorem N0_eq : N0 = pf 256 24 (fun _ => 2^124) := by decide +kernel
theorem PP_eq : PP = pf 256 48 (fun _ => 2^254) := by decide +kernel
def bd (s t k : ℕ) : ℕ := if k < 24 then 2^(s+124)+2^254 else 2^t+2^254
def td (s t k : ℕ) : ℕ := if k < 24 then 2^256-2^(s+125) else 2^256-2^(t+1)
def md (s k : ℕ) : ℕ := if k < 24 then 2^s*(2^125-1) else 0

theorem fc_eq {β : Sort*} (n : ℕ) (k : ℕ → β) : fc n k = k n := by cases n <;> rfl
theorem gd_eq {β : Sort*} (b : Bool) (z x : β) : gd b z x = if b then x else z := by cases b <;> rfl

theorem bit_digit {q e s : ℕ} (hs : s ≤ 129) (h1 : e < 2^254+2^(s+125)) (hq : e = q + 2^254) : e / 2^s % 2^125 = q / 2^s := by
  have e1 : (2:ℕ)^254 = 2^s * (2^125 * 2^(129-s)) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hq' : q < 2^(s+125) := by omega
  rw [hq, e1, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; rwa [add_comm s] at hq')

theorem Nat.cast_div_eq_ediv_aux (d s : ℕ) : ((d / 2^s : ℕ) : ℤ) = (d:ℤ) / 2^s := by push_cast; rfl

theorem dig_res {q : ℤ} {e s : ℕ} (hs : s ≤ 129) (h0 : 2^254 ≤ e) (h1 : e < 2^254+2^(s+125)) (h : (e : ℤ) = q + ((2^(s+124)+2^254 : ℕ) : ℤ)) :
    ((e / 2^s % 2^125 : ℕ) : ℤ) = q / 2^s + 2^124 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h0
  rw [bit_digit hs h1 (q := d) (add_comm _ _)]
  have h2 : (d : ℤ) = q + 2^s * 2^124 := by rw [← pow_add]; push_cast at h; linarith
  rw [Nat.cast_div_eq_ediv_aux d s, h2, Int.add_mul_ediv_left _ _ (by positivity)]

theorem toNat_res {a : ℤ} {n m : ℕ} (h : (n : ℤ) = a + m) : n = (a + m).toNat := by rw [← h]; simp

/-- soundness of `red`: when the test succeeds, the result holds the polynomial of the rounded quotients and the dropped coefficients are small -/
theorem red_ok {β : Sort*} {T M s t B : ℕ} (hT : T = pf 256 48 (td s t)) (hM : M = pf 256 48 (md s)) (hB : B = pf 256 48 (bd s t))
    (hs : s ≤ 129) (ht : t ≤ 253) {z : β} {E : ℕ} {k : ℕ → β} {q : ℤ[X]} (hq0 : ∀ k, 48 ≤ k → q.coeff k = 0)
    (hq : ∀ k, |q.coeff k| ≤ 2^254) (hE : (E : ℤ) = pkz q + B) :
    red T M s z E k = z ∨ ∃ U p, red T M s z E k = k U ∧ Pol U p ∧ (∀ k < 24, p.coeff k = q.coeff k / 2^s) ∧ ∀ k, 24 ≤ k → |q.coeff k| ≤ 2^t := by
  have hs1 : (2:ℕ)^(s+124) ≤ 2^253 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ht1 : (2:ℕ)^t ≤ 2^253 := Nat.pow_le_pow_right (by norm_num) ht
  have hs0 : (0:ℕ) < 2^(s+124) := by positivity
  have ht0 : (0:ℕ) < 2^t := by positivity
  have hb : ∀ k, 2^254 ≤ bd s t k ∧ bd s t k ≤ 2^254+2^253 := by intro k; unfold bd; split_ifs <;> omega
  set e : ℕ → ℕ := fun k => (q.coeff k + bd s t k).toNat with he
  have hee : ∀ k, (e k : ℤ) = q.coeff k + bd s t k := fun k => by
    refine Int.toNat_of_nonneg ?_
    have := (abs_le.mp (hq k)).1; have h2 := (hb k).1; have h3 : (2^254 : ℤ) ≤ (bd s t k : ℤ) := by exact_mod_cast h2
    linarith
  have hlt : ∀ k, e k < 2^256 := fun k => by
    have h1 := hee k; have h2 := (abs_le.mp (hq k)).2; have h3 : (bd s t k : ℤ) ≤ 2^254+2^253 := by exact_mod_cast (hb k).2
    have : (e k : ℤ) < 2^256 := by rw [h1]; norm_num at *; linarith
    exact_mod_cast this
  have hEe : E = pf 256 48 e := by
    have := pk_eq (n := 48) (by norm_num) hq0 (b := bd s t) (fun k _ => by rw [← hee]; exact Int.natCast_nonneg _)
    rw [← hB, ← hE] at this; exact_mod_cast this.symm
  clear_value e
  rw [red, fc_eq, gd_eq]
  by_cases hc : Nat.beq (Nat.land E T) PP = true
  swap
  · left; rw [if_neg hc]
  right; rw [if_pos hc, fc_eq]
  have htd : ∀ k < 48, td s t k < 2^256 := by
    intro k _; unfold td; split_ifs
    · exact Nat.sub_lt (by positivity) (by positivity)
    · exact Nat.sub_lt (by positivity) (by positivity)
  have hdig : ∀ k < 48, e k &&& td s t k = 2^254 := by
    have h1 : E &&& T = PP := Nat.eq_of_beq_eq_true hc
    rw [hEe, hT, PP_eq, pf_land (fun k _ => hlt k) htd] at h1
    exact pf_inj (fun k _ => lt_of_le_of_lt Nat.and_le_left (hlt k)) (fun k _ => by norm_num) h1
  have hlow : ∀ k < 24, 2^254 ≤ e k ∧ e k < 2^254+2^(s+125) := by
    intro k hk; have := hdig k (by omega); rw [td, if_pos hk] at this; exact digit_test (by omega) (hlt k) this
  have hhigh : ∀ k, 24 ≤ k → k < 48 → 2^254 ≤ e k ∧ e k < 2^254+2^(t+1) := by
    intro k hk hk'; have := hdig k hk'; rw [td, if_neg (by omega)] at this; exact digit_test (by omega) (hlt k) this
  have hU : Nat.shiftRight (Nat.land E M) s = pf 256 24 (fun k => e k / 2^s % 2^125) := by
    have hmd : ∀ k < 48, md s k < 2^256 := by
      intro k _; unfold md; split_ifs
      · calc 2^s*(2^125-1) < 2^s*2^125 := Nat.mul_lt_mul_of_pos_left (by norm_num) (by positivity)
          _ = 2^(s+125) := (pow_add _ _ _).symm
          _ ≤ 2^256 := Nat.pow_le_pow_right (by norm_num) (by omega)
      · positivity
    have h1 : E &&& M = 2^s * pf 256 24 (fun k => e k / 2^s % 2^125) := by
      rw [hEe, hM, pf_land (fun k _ => hlt k) hmd, show 48 = 24+24 by rfl, pf_split,
        pf_zero (n := 24) (f := fun k => e (24+k) &&& md s (24+k)) (fun k _ => by simp [md]), mul_zero, add_zero, ← pf_mul]
      exact pf_congr fun k hk => by rw [md, if_pos hk, mask_mid]
    show (E &&& M) >>> s = _
    rw [h1, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by positivity)]
  set p : ℤ[X] := ∑ k ∈ range 24, C (q.coeff k / 2^s) * X^k with hp
  have hpc : ∀ k, p.coeff k = if k < 24 then q.coeff k / 2^s else 0 := by
    intro k; simp [hp, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  clear_value p
  have hspos : (0:ℤ) < 2^s := by positivity
  have hqb : ∀ k < 24, -2^(s+124) ≤ q.coeff k ∧ q.coeff k < 2^(s+124) := by
    intro k hk; have h1 := hlow k hk; have h2 := hee k; rw [bd, if_pos hk] at h2; push_cast at h2
    have h3 : (2^254:ℤ) ≤ e k := by exact_mod_cast h1.1
    have h4 : (e k:ℤ) < 2^254+2^(s+125) := by exact_mod_cast h1.2
    have h5 : (2:ℤ)^(s+125) = 2*2^(s+124) := by ring
    constructor <;> linarith
  have hpb : ∀ k, -2^124 ≤ p.coeff k ∧ p.coeff k < 2^124 := by
    intro k; rw [hpc]; split_ifs with hk
    · have h := hqb k hk; rw [pow_add] at h
      exact ⟨(Int.le_ediv_iff_mul_le hspos).mpr (by linarith [h.1]), Int.ediv_lt_of_lt_mul hspos (by linarith [h.2])⟩
    · norm_num
  refine ⟨_, p, rfl, ⟨fun k hk => by rw [hpc, if_neg (by omega)], fun k => (hpb k).1, fun k => (hpb k).2, ?_⟩, fun k hk => by rw [hpc, if_pos hk], ?_⟩
  · rw [hU, N0_eq, ← pk_eq (n := 24) (by norm_num) (fun k hk => by rw [hpc, if_neg (by omega)]) (fun k _ => by push_cast; linarith [(hpb k).1])]
    refine congrArg (Nat.cast : ℕ → ℤ) (pf_congr fun k hk => ?_)
    have h1 := hlow k hk; have h2 := hee k; rw [bd, if_pos hk] at h2
    have h3 := dig_res hs h1.1 h1.2 h2
    have h4 : ((e k / 2^s % 2^125 : ℕ) : ℤ) = p.coeff k + ((2^124 : ℕ) : ℤ) := by rw [h3, hpc, if_pos hk, Nat.cast_pow, Nat.cast_ofNat]
    beta_reduce
    exact toNat_res h4
  · intro k hk
    by_cases hk' : k < 48
    · have h1 := hhigh k hk hk'; have h2 := hee k; rw [bd, if_neg (by omega)] at h2; push_cast at h2
      have h3 : (2^254:ℤ) ≤ e k := by exact_mod_cast h1.1
      have h4 : (e k:ℤ) < 2^254+2^(t+1) := by exact_mod_cast h1.2
      have h5 : (2:ℤ)^(t+1) = 2*2^t := by ring
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [hq0 k (by omega)]; simp
end Pan
