/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PL1

@[expose] public section

/-! Layer 2: Chebyshev values and the exponential over a panel. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace Pan
open Polynomial Finset

theorem abs_coeff_sub {a b A B : ℤ} (h : |a| ≤ A) (h' : |b| ≤ B) : |a - b| ≤ A + B := (abs_sub _ _).trans (add_le_add h h')

/-- a continuation passing step succeeds with some value of a property, or the whole computation gives `z` -/
def Step {β : Sort*} (z : β) (c : (ℕ → β) → β) (P : ℕ → Prop) : Prop := ∀ k : ℕ → β, c k = z ∨ ∃ U, c k = k U ∧ P U

theorem CD_eq : CD = 2*(N0*N0)+N0*2^104+B4 := by decide +kernel
/-- `2 f g - h` -/
theorem mrd_ok {β : Sort*} (z : β) {U V W : ℕ} {f g h : ℝ → ℝ} {r r' r'' F G : ℝ} (hU : Has U f r) (hV : Has V g r') (hW : Has W h r'')
    (hF : ∀ v : ℝ, |v| ≤ 1 → |f v| ≤ F) (hG : ∀ v : ℝ, |v| ≤ 1 → |g v| ≤ G) :
    Step z (mrd z U V W) fun Y => Has Y (fun v => 2*(f v * g v) - h v) (2*(F*r' + G*r + r*r') + r'' + ep 104 120) := by
  intro k
  obtain ⟨p, hp, hp'⟩ := hU
  obtain ⟨q, hq, hq'⟩ := hV
  obtain ⟨w, hw, hw'⟩ := hW
  refine red_has rc4 (q := C 2*(p*q) - C (2^104)*w) (fun k hk => ?_) (fun k => ?_) ?_ fun v hv => ?_
  · rw [coeff_sub, coeff_C_mul, coeff_C_mul, mul_coeff_zero hp.deg hq.deg k hk, hw.deg k (by omega)]; simp
  · rw [coeff_sub, coeff_C_mul, coeff_C_mul]
    refine (abs_coeff_sub (A := 2*(24*(2^124*2^124))) (B := 2^104*2^124) ?_ ?_).trans (by norm_num)
    · rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (mul_coeff_abs hp.deg hp.coeff_abs hq.coeff_abs k) (by norm_num)
    · rw [abs_mul, abs_of_pos (show (0:ℤ) < 2^104 by positivity)]; exact mul_le_mul_of_nonneg_left (hw.coeff_abs k) (by positivity)
  · have h1 := hp.eq; have h2 := hq.eq; have h3 := hw.eq
    show ((((U*V) <<< 1)+CD : ℕ) : ℤ) - ((N0*((U+V) <<< 1) + W <<< 104 : ℕ) : ℤ) = _
    have h4 : pkz (C 2*(p*q) - C (2^104)*w) = 2*(pkz p*pkz q) - 2^104*pkz w := by simp only [pkz, eval_sub, eval_mul, eval_C]
    rw [CD_eq, h4, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]; push_cast; rw [h1, h2, h3]; ring
  · have h1 := prod_err (hp' v hv) (hq' v hv) (hF v hv) (hG v hv)
    have h2 := hw' v hv
    have e : aeval v (C 2*(p*q) - C (2^104)*w) / (2:ℝ)^(104+104) = 2*(aeval v p/2^104*(aeval v q/2^104)) - aeval v w/2^104 := by
      rw [map_sub, map_mul, map_mul, map_mul, aeval_C, aeval_C, pow_add]; simp only [algebraMap_int_eq, eq_intCast]; push_cast; field_simp; (try ring)
    show |2*(f v*g v) - h v - _| ≤ _
    rw [e, show 2*(f v*g v) - h v - (2*(aeval v p/2^104*(aeval v q/2^104)) - aeval v w/2^104)
      = 2*(f v*g v - aeval v p/2^104*(aeval v q/2^104)) - (h v - aeval v w/2^104) by ring]
    refine (abs_sub _ _).trans (add_le_add ?_ h2)
    rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)

theorem one_ok : Has one (fun _ => 1) 0 := by
  refine ⟨C (2^104), ⟨fun k hk => ?_, fun k => ?_, fun k => ?_, ?_⟩, fun v _ => ?_⟩
  · rw [coeff_C, if_neg (by omega)]
  · rw [coeff_C]; split_ifs <;> norm_num
  · rw [coeff_C]; split_ifs <;> norm_num
  · rw [pkz, eval_C]; exact_mod_cast (show one = 2^104 + N0 by decide +kernel)
  · show |1 - aeval v (C (2^104:ℤ))/2^104| ≤ 0
    rw [aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_pow, Int.cast_ofNat, div_self (by positivity), sub_self, abs_zero]

/-- Chebyshev step in terms of the cosine -/
theorem cheb_step {β : Sort*} (z : β) {U V W m n d : ℕ} {t : ℝ → ℝ} {a b c e : ℝ} (hd : m + d = n) (hU : Has U (fun v => Real.cos (m*t v)) a)
    (hV : Has V (fun v => Real.cos (n*t v)) b) (hW : Has W (fun v => Real.cos (d*t v)) c) (he : 2*(1*b + 1*a + a*b) + c + ep 104 120 ≤ e) :
    Step z (mrd z U V W) fun Y => Has Y (fun v => Real.cos ((m+n : ℕ)*t v)) e := by
  intro k
  rcases mrd_ok z hU hV hW (fun v _ => Real.abs_cos_le_one _) (fun v _ => Real.abs_cos_le_one _) k with h | ⟨Y, h1, h2⟩
  · exact Or.inl h
  refine Or.inr ⟨Y, h1, (h2.congr fun v _ => ?_).mono he⟩
  subst hd; push_cast
  have h1 := Real.cos_add (m*t v) ((m+d)*t v)
  have h2 := Real.cos_sub ((m+d)*t v) (m*t v)
  rw [show (m+d)*t v - m*t v = d*t v by ring] at h2
  rw [show ((m:ℝ)+(m+d))*t v = m*t v + (m+d)*t v by ring, h1, h2]; ring


/-- chaining of steps -/
theorem Step.bind {β : Sort*} {z : β} {c : (ℕ → β) → β} {P : ℕ → Prop} (h : Step z c P) {k : ℕ → β} {Q : β → Prop} (hz : Q z) (hk : ∀ U, P U → Q (k U)) : Q (c k) := by
  rcases h k with h | ⟨U, h1, h2⟩
  · rw [h]; exact hz
  · rw [h1]; exact hk U h2

theorem ep4 : ep 104 120 ≤ 1/2^50 := by unfold ep; norm_num

/-- **the Chebyshev values** -/
theorem chebs_ok {β : Sort*} (z : β) {x : ℕ} {t : ℝ → ℝ} (hx : Has x (fun v => Real.cos (t v)) 0) {k : List ℕ → β} {Q : β → Prop} (hz : Q z)
    (hk : ∀ l : List ℕ, l.length = 21 → (∀ n < 21, Has (l.getD n 0) (fun v => Real.cos (n*t v)) (1/2^40)) → Q (k l)) : Q (chebs z x k) := by
  have h1 : Has x (fun v => Real.cos ((1:ℕ)*t v)) 0 := hx.congr fun v _ => by simp
  have h0 : Has one (fun v => Real.cos ((0:ℕ)*t v)) 0 := one_ok.congr fun v _ => by simp
  have u := ep4
  have ST : ∀ {U V W m n d : ℕ} {a b c : ℝ} (e : ℝ), m + d = n → Has U (fun v => Real.cos (m*t v)) a → Has V (fun v => Real.cos (n*t v)) b → 
      Has W (fun v => Real.cos (d*t v)) c → 0 ≤ b → b ≤ 1/2^40 → 0 ≤ a → 3*a + 2*b + c + 1/2^50 ≤ e → Step z (mrd z U V W) fun Y => Has Y (fun v => Real.cos ((m+n : ℕ)*t v)) e := by
    intro U V W m n d a b c e hd hU hV hW hb0 hb ha0 he
    refine cheb_step z hd hU hV hW ?_
    have : a*b ≤ a*(1/2^40) := mul_le_mul_of_nonneg_left hb ha0
    have h5 : a*(1/2^40) ≤ a/2 := by linarith [show a*(1/2^40) ≤ a*(1/2) from mul_le_mul_of_nonneg_left (by norm_num) ha0]
    linarith
  unfold chebs
  refine (ST (m := 1) (n := 1) (d := 0) (1/2^50) rfl h1 h1 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).bind hz fun t2 h2 => ?_
  refine (ST (m := 1) (n := 2) (d := 1) (3/2^50) rfl h1 h2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).bind hz fun t3 h3 => ?_
  refine (ST (m := 2) (n := 2) (d := 0) (6/2^50) rfl h2 h2 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).bind hz fun t4 h4 => ?_
  refine (ST (m := 2) (n := 3) (d := 1) (10/2^50) rfl h2 h3 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).bind hz fun t5 h5 => ?_
  refine (ST (m := 3) (n := 3) (d := 0) (16/2^50) rfl h3 h3 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).bind hz fun t6 h6 => ?_
  refine (ST (m := 3) (n := 4) (d := 1) (22/2^50) rfl h3 h4 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).bind hz fun t7 h7 => ?_
  refine (ST (m := 4) (n := 4) (d := 0) (31/2^50) rfl h4 h4 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).bind hz fun t8 h8 => ?_
  refine (ST (m := 4) (n := 5) (d := 1) (39/2^50) rfl h4 h5 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).bind hz fun t9 h9 => ?_
  refine (ST (m := 5) (n := 5) (d := 0) (51/2^50) rfl h5 h5 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).bind hz fun t10 h10 => ?_
  refine (ST (m := 5) (n := 6) (d := 1) (63/2^50) rfl h5 h6 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).bind hz fun t11 h11 => ?_
  refine (ST (m := 6) (n := 6) (d := 0) (81/2^50) rfl h6 h6 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).bind hz fun t12 h12 => ?_
  refine (ST (m := 6) (n := 7) (d := 1) (93/2^50) rfl h6 h7 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).bind hz fun t13 h13 => ?_
  refine (ST (m := 7) (n := 7) (d := 0) (111/2^50) rfl h7 h7 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).bind hz fun t14 h14 => ?_
  refine (ST (m := 7) (n := 8) (d := 1) (129/2^50) rfl h7 h8 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).bind hz fun t15 h15 => ?_
  refine (ST (m := 8) (n := 8) (d := 0) (156/2^50) rfl h8 h8 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).bind hz fun t16 h16 => ?_
  refine (ST (m := 8) (n := 9) (d := 1) (172/2^50) rfl h8 h9 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).bind hz fun t17 h17 => ?_
  refine (ST (m := 9) (n := 9) (d := 0) (196/2^50) rfl h9 h9 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).bind hz fun t18 h18 => ?_
  refine (ST (m := 9) (n := 10) (d := 1) (220/2^50) rfl h9 h10 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).bind hz fun t19 h19 => ?_
  refine (ST (m := 10) (n := 10) (d := 0) (256/2^50) rfl h10 h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).bind hz fun t20 h20 => ?_
  refine hk _ rfl fun n hn => ?_
  interval_cases n
  · exact h0.mono (by norm_num)
  · exact h1.mono (by norm_num)
  · exact h2.mono (by norm_num)
  · exact h3.mono (by norm_num)
  · exact h4.mono (by norm_num)
  · exact h5.mono (by norm_num)
  · exact h6.mono (by norm_num)
  · exact h7.mono (by norm_num)
  · exact h8.mono (by norm_num)
  · exact h9.mono (by norm_num)
  · exact h10.mono (by norm_num)
  · exact h11.mono (by norm_num)
  · exact h12.mono (by norm_num)
  · exact h13.mono (by norm_num)
  · exact h14.mono (by norm_num)
  · exact h15.mono (by norm_num)
  · exact h16.mono (by norm_num)
  · exact h17.mono (by norm_num)
  · exact h18.mono (by norm_num)
  · exact h19.mono (by norm_num)
  · exact h20.mono (by norm_num)

theorem aux_mul {m x : ℤ} (h : m ≤ x) (hx : 0 ≤ x) : m*x ≤ x*x := Int.mul_le_mul_of_nonneg_right h hx

/-- one step of Horner's rule for `exp (-a)` -/
theorem hexp_step {β : Sort*} (z : β) {a h c m : ℕ} {f g : ℝ → ℝ} {r r' F G w δ : ℝ} (hc : c + N0*N0 = B4 + m*2^104) (hm : m ≤ 2^104) (hw : |w - m/2^104| ≤ δ)
    (hU : Has a f r) (hV : Has h g r') (hF : ∀ v : ℝ, |v| ≤ 1 → |f v| ≤ F) (hG : ∀ v : ℝ, |v| ≤ 1 → |g v| ≤ G) :
    Step z (red T4 M4 104 z (Nat.sub (Nat.add c (Nat.mul N0 (Nat.add a h))) (Nat.mul a h))) fun Y =>
      Has Y (fun v => w - f v * g v) (δ + (F*r' + G*r + r*r') + ep 104 120) := by
  intro k
  obtain ⟨p, hp, hp'⟩ := hU
  obtain ⟨q, hq, hq'⟩ := hV
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = m*2^104 := ⟨_, rfl⟩
  have cC : ∀ k, (C M).coeff k = if k = 0 then M else 0 := fun k => coeff_C
  have hM0 : 0 ≤ M := by rw [hM]; exact Int.mul_nonneg (Int.natCast_nonneg m) (pow_nonneg (by norm_num) _)
  have hM1 : M ≤ 2^208 := by
    have hm' := Int.ofNat_le.mpr hm
    rw [Nat.cast_pow, Nat.cast_ofNat] at hm'
    rw [hM, show 208 = 104+104 from rfl, pow_add]; exact aux_mul hm' (by positivity)
  refine red_has rc4 (q := C M - p*q) (fun k hk => ?_) (fun k => ?_) ?_ fun v hv => ?_
  · rw [coeff_sub, mul_coeff_zero hp.deg hq.deg k hk, cC, if_neg (by omega), sub_zero]
  · rw [coeff_sub]
    refine (abs_coeff_sub (A := 2^208) (B := 24*(2^124*2^124)) ?_ (mul_coeff_abs hp.deg hp.coeff_abs hq.coeff_abs k)).trans (by norm_num)
    rw [cC]; split_ifs
    · rw [abs_of_nonneg hM0]; exact hM1
    · rw [abs_zero]; positivity
  · have h1 := hp.eq; have h2 := hq.eq
    show ((c + N0*(a+h) : ℕ) : ℤ) - ((a*h : ℕ) : ℤ) = _
    have h4 : pkz (C M - p*q) = M - pkz p*pkz q := by simp only [pkz, eval_sub, eval_mul, eval_C]
    have h5 : (c:ℤ) = B4 + M - N0*N0 := by
      have : ((c+N0*N0 : ℕ) : ℤ) = ((B4 + m*2^104 : ℕ) : ℤ) := by rw [hc]
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← hM] at this; linarith
    rw [h4, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, h1, h2, h5]; ring
  · have h1 := prod_err (hp' v hv) (hq' v hv) (hF v hv) (hG v hv)
    have hMr : (M:ℝ) = m*2^104 := by rw [hM]; push_cast; ring
    have e : aeval v (C M - p*q) / (2:ℝ)^(104+104) = m/2^104 - aeval v p/2^104*(aeval v q/2^104) := by
      rw [map_sub, map_mul, aeval_C, pow_add]; simp only [algebraMap_int_eq, eq_intCast]; rw [hMr]; field_simp; (try ring)
    show |w - f v*g v - _| ≤ _
    rw [e, show w - f v*g v - (m/2^104 - aeval v p/2^104*(aeval v q/2^104)) = (w - m/2^104) - (f v*g v - aeval v p/2^104*(aeval v q/2^104)) by ring]
    exact (abs_sub _ _).trans (add_le_add hw h1)

/-- squaring of a function with values at most 1 -/
theorem sq_step {β : Sort*} (z : β) {U : ℕ} {f : ℝ → ℝ} {r : ℝ} (hU : Has U f r) (hF : ∀ v : ℝ, |v| ≤ 1 → |f v| ≤ 1) :
    Step z (mr z U U) fun Y => Has Y (fun v => f v * f v) (1*r + 1*r + r*r + ep 104 120) := fun k => mr_ok hU hU hF hF
/-- **repeated squaring** -/
theorem sqs_ok {β : Sort*} (z : β) {Q : β → Prop} (hz : Q z) {k : ℕ → β} {δ : ℝ} (hδ : ep 104 120 ≤ δ) (n : ℕ) : ∀ {U : ℕ} {f : ℝ → ℝ} {r : ℝ}, Has U f r → 0 ≤ r → 3^n*(r+δ) ≤ 1 →
    (∀ v : ℝ, |v| ≤ 1 → |f v| ≤ 1) → (∀ Y, Has Y (fun v => f v^(2^n)) (3^n*(r+δ)) → Q (k Y)) → Q (sqs z n U k) := by
  have hd0 : 0 ≤ δ := le_trans (by unfold ep; positivity) hδ
  induction n with
  | zero => intro U f r hU _ _ _ hk; exact hk U ((hU.congr fun v _ => by simp).mono (by simpa using hd0))
  | succ n ih =>
    intro U f r hU hr h1 hF hk
    have h3 : (1:ℝ) ≤ 3^n := one_le_pow₀ (by norm_num)
    have hr1 : r + δ ≤ 1/3 := by
      have : (3:ℝ)^(n+1)*(r+δ) = 3*(3^n*(r+δ)) := by ring
      nlinarith [mul_le_mul_of_nonneg_right h3 (add_nonneg hr hd0)]
    have hrr : r*r ≤ r*(1/3) := mul_le_mul_of_nonneg_left (by linarith) hr
    refine (sq_step z hU hF).bind (k := fun h => sqs z n h k) hz fun Y hY => ?_
    have e : 3^n*((3*r+δ)+δ) ≤ 3^(n+1)*(r+δ) := by
      rw [pow_succ, mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine ih (r := 3*r+δ) (hY.mono (by linarith)) (by linarith) (e.trans h1) (fun v hv => ?_) fun Y hY => hk Y ((hY.congr fun v _ => ?_).mono e)
    · rw [abs_mul]; exact mul_le_one₀ (hF v hv) (abs_nonneg _) (hF v hv)
    · rw [pow_succ', pow_mul]; ring

/-! ### The exponential -/
noncomputable def hr (a : ℝ) : List ℝ → ℝ → ℝ
  | [], h => h
  | w::ws, h => hr a ws (w - a*h)

/-- a constant of the exponential series -/
def EC (δ : ℝ) (c : ℕ) (w : ℝ) : Prop := ∃ m : ℕ, c + N0*N0 = B4 + m*2^104 ∧ m ≤ 2^104 ∧ |w - m/2^104| ≤ δ ∧ |w| ≤ 1

theorem hexp_ok {β : Sort*} (z : β) {Q : β → Prop} (hz : Q z) {k : ℕ → β} {a : ℕ} {f : ℝ → ℝ} {r δ ρ : ℝ} (ha : Has a f r) (hr0 : 0 ≤ r) (hr1 : r ≤ 1/8)
    (hF : ∀ v : ℝ, |v| ≤ 1 → |f v| ≤ 1/8) (hρ : 4*(δ + 2*r + ep 104 120) ≤ 3*ρ) (hρ0 : 0 ≤ ρ) :
    ∀ {cs : List ℕ} {ws : List ℝ}, List.Forall₂ (EC δ) cs ws → ∀ {h : ℕ} {g : ℝ → ℝ}, Has h g ρ → (∀ v : ℝ, |v| ≤ 1 → |g v| ≤ 2) →
    (∀ Y, Has Y (fun v => hr (f v) ws (g v)) ρ → (∀ v : ℝ, |v| ≤ 1 → |hr (f v) ws (g v)| ≤ 2) → Q (k Y)) → Q (hexp z a cs h k) := by
  intro cs ws hcs
  induction hcs with
  | nil => intro h g hh hg hk; exact hk h hh hg
  | @cons c w cs ws hc _ ih =>
    intro h g hh hg hk
    obtain ⟨m, h1, h2, h3, h4⟩ := hc
    refine (hexp_step z h1 h2 h3 ha hh hF hg).bind (k := fun h => hexp z a cs h k) hz fun Y hY => ?_
    refine ih (hY.mono ?_) (fun v hv => ?_) hk
    · have : r*ρ ≤ 1/8*ρ := mul_le_mul_of_nonneg_right hr1 hρ0
      linarith
    · have : |f v * g v| ≤ 1/8*2 := by rw [abs_mul]; exact mul_le_mul (hF v hv) (hg v hv) (abs_nonneg _) (by norm_num)
      refine (abs_sub _ _).trans ?_; linarith

noncomputable def expW : List ℝ := [1/39916800,1/3628800,1/362880,1/40320,1/5040,1/720,1/120,1/24,1/6,1/2,1,1]
theorem expL_ok : List.Forall₂ (EC (1/2^104)) expL expW := by
  have H : ∀ (c n : ℕ) , 0 < n → c + N0*N0 = B4 + (2^104/n)*2^104 → EC (1/2^104) c (1/(n:ℝ)) := by
    intro c n hn h
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨2^104/n, h, Nat.div_le_self _ _, ?_, ?_⟩
    · have h1 := Nat.div_add_mod (2^104) n
      have h2 := Nat.mod_lt (2^104) hn
      have h3 : ((n:ℝ) * ((2^104/n : ℕ):ℝ)) + ((2^104 % n : ℕ):ℝ) = 2^104 := by exact_mod_cast h1
      have h4 : ((2^104 % n : ℕ):ℝ) ≤ n := by exact_mod_cast h2.le
      have h5 : (0:ℝ) ≤ ((2^104 % n : ℕ):ℝ) := Nat.cast_nonneg _
      generalize ((2^104/n : ℕ):ℝ) = d at *
      generalize ((2^104 % n : ℕ):ℝ) = e at *
      have h6 : 1/(n:ℝ) - d/2^104 = (e/n)/2^104 := by field_simp; (try linarith)
      rw [h6, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right ((div_le_one (by linarith)).mpr h4) (by positivity)
    · rw [abs_of_nonneg (by positivity)]; exact (div_le_one (by linarith)).mpr hn'
  unfold expL expW
  refine .cons (by simpa using H _ 39916800 (by norm_num) (by decide +kernel)) (.cons (by simpa using H _ 3628800 (by norm_num) (by decide +kernel))
    (.cons (by simpa using H _ 362880 (by norm_num) (by decide +kernel)) (.cons (by simpa using H _ 40320 (by norm_num) (by decide +kernel))
    (.cons (by simpa using H _ 5040 (by norm_num) (by decide +kernel)) (.cons (by simpa using H _ 720 (by norm_num) (by decide +kernel))
    (.cons (by simpa using H _ 120 (by norm_num) (by decide +kernel)) (.cons (by simpa using H _ 24 (by norm_num) (by decide +kernel))
    (.cons (by simpa using H _ 6 (by norm_num) (by decide +kernel)) (.cons (by simpa using H _ 2 (by norm_num) (by decide +kernel))
    (.cons (by simpa using H _ 1 (by norm_num) (by decide +kernel)) (.cons (by simpa using H _ 1 (by norm_num) (by decide +kernel)) .nil)))))))))))

theorem hr_exp {a : ℝ} (ha : |a| ≤ 1/8) : |Real.exp (-a) - hr a expW (1/479001600)| ≤ 1/2^70 := by
  have h := Real.exp_bound (x := -a) (n := 13) (by rw [abs_neg]; linarith) (by norm_num)
  have e : hr a expW (1/479001600) = ∑ m ∈ range 13, (-a)^m / (Nat.factorial m) := by
    simp [hr, expW, sum_range_succ, Nat.factorial]; ring
  rw [e]; refine h.trans ?_
  have h2 : |(-a)|^13 ≤ (1/8)^13 := pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_neg]; exact ha) 13
  calc _ ≤ (1/8:ℝ)^13 * ((Nat.succ 13:ℕ) / ((Nat.factorial 13 : ℕ) * (13:ℕ))) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ _ := by norm_num [Nat.factorial]

theorem exp12_ok : Has exp12 (fun _ => 1/479001600) (1/2^104) := by
  refine ⟨C (2^104/479001600), ⟨fun k hk => ?_, fun k => ?_, fun k => ?_, ?_⟩, fun v _ => ?_⟩
  · rw [coeff_C, if_neg (by omega)]
  · rw [coeff_C]; split_ifs <;> norm_num
  · rw [coeff_C]; split_ifs <;> norm_num
  · rw [pkz, eval_C]; exact_mod_cast (show exp12 = 2^104/479001600 + N0 by decide +kernel)
  · rw [aeval_C, algebraMap_int_eq, eq_intCast]
    norm_num [abs_le]
/-- **`exp (-a)` for a small argument** -/
theorem hexp12_ok {β : Sort*} (z : β) {Q : β → Prop} (hz : Q z) {k : ℕ → β} {a : ℕ} {f : ℝ → ℝ} {r : ℝ} (ha : Has a f r) (hr0 : 0 ≤ r) (hr1 : r ≤ 1/2^10)
    (hF : ∀ v : ℝ, |v| ≤ 1 → |f v| ≤ 1/8) (hk : ∀ Y, Has Y (fun v => Real.exp (-f v)) (3*r + 1/2^49) → Q (k Y)) : Q (hexp z a expL exp12 k) := by
  have u := ep4
  have u0 : 0 ≤ ep 104 120 := by unfold ep; positivity
  refine hexp_ok z hz (ρ := 4/3*(1/2^104 + 2*r + ep 104 120)) ha hr0 (hr1.trans (by norm_num)) hF (le_of_eq (by ring)) (by positivity) expL_ok
    (exp12_ok.mono (by linarith [show (0:ℝ) < 1/2^104 by positivity])) (fun v _ => by rw [abs_of_nonneg] <;> norm_num) fun Y hY _ => hk Y ?_
  obtain ⟨p, h1, h2⟩ := hY
  refine ⟨p, h1, fun v hv => ?_⟩
  have h3 := hr_exp (hF v hv)
  have h4 := h2 v hv
  have h5 := abs_add_le (Real.exp (-f v) - hr (f v) expW (1/479001600)) (hr (f v) expW (1/479001600) - aeval v p / 2^104)
  rw [show Real.exp (-f v) - hr (f v) expW (1/479001600) + (hr (f v) expW (1/479001600) - aeval v p / 2^104) = Real.exp (-f v) - aeval v p / 2^104 by ring] at h5
  refine h5.trans ((add_le_add h3 h4).trans ?_)
  have : (1:ℝ)/2^70 + 4/3*(1/2^104+1/2^50) ≤ 1/2^49 := by norm_num
  linarith
end Pan
