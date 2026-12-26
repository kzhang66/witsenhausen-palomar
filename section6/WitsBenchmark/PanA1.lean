/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PL3
public import WitsBenchmark.PG_M

@[expose] public section

/-! Lane A, file 1: every step of the packed arithmetic with the exactly computed function.
`Is U d a`: the number `U` holds the polynomial function `a` of degree at most `d`. A step either fails for every type of result, or goes on with
one number, for every type of result and every continuation (`Runs`). -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace Pan
open Polynomial Finset

def Is (U d : ℕ) (a : ℝ → ℝ) : Prop := ∃ p, Pol U p ∧ (∀ k, d < k → p.coeff k = 0) ∧ ∀ v : ℝ, a v = aeval v p/2^104
/-- rounding error of a reduction without dropped digits -/
noncomputable def e0 : ℝ := 24/2^104

section
variable {U V W d d' : ℕ} {a b c : ℝ → ℝ}
theorem Is.mono (h : Is U d a) (hd : d ≤ d') : Is U d' a := let ⟨p,h1,h2,h3⟩ := h; ⟨p,h1,fun k hk => h2 k (by omega),h3⟩
theorem Is.has (h : Is U d a) {f : ℝ → ℝ} {r : ℝ} (hf : ∀ v : ℝ, |v| ≤ 1 → |f v - a v| ≤ r) : Has U f r :=
  let ⟨p,h1,_,h3⟩ := h; ⟨p,h1,fun v hv => by rw [← h3]; exact hf v hv⟩
end

def Runs {α : Type} (c : ∀ β : Type, β → (α → β) → β) (P : α → Prop) : Prop :=
  (∀ (β : Type) (z : β) (k : α → β), c β z k = z) ∨ ∃ U, (∀ (β : Type) (z : β) (k : α → β), c β z k = k U) ∧ P U
section
variable {α α' : Type}
theorem Runs.hit {c : ∀ β : Type, β → (α → β) → β} {P : α → Prop} (h : Runs c P) {β : Type} {z w : β} {K : α → β} (h' : c β z K = w) (hz : z ≠ w) :
    ∃ U, (∀ (β : Type) (z : β) (k : α → β), c β z k = k U) ∧ P U ∧ K U = w := by
  rcases h with h | ⟨U,h1,h2⟩
  · exact absurd ((h β z K).symm.trans h') hz
  · exact ⟨U,h1,h2,(h1 β z K).symm.trans h'⟩
theorem Runs.imp {c : ∀ β : Type, β → (α → β) → β} {P Q : α → Prop} (h : Runs c P) (hPQ : ∀ U, P U → Q U) : Runs c Q :=
  Or.imp id (fun ⟨U,h1,h2⟩ => ⟨U,h1,hPQ U h2⟩) h
theorem Runs.bind {c : ∀ β : Type, β → (α → β) → β} {P : α → Prop} {f : α → ∀ β : Type, β → (α' → β) → β} {Q : α' → Prop} (h : Runs c P)
    (hf : ∀ U, P U → Runs (f U) Q) : Runs (fun β z k => c β z (fun U => f U β z k)) Q := by
  rcases h with h | ⟨U,h1,h2⟩
  · exact Or.inl fun β z k => h β z _
  · rcases hf U h2 with h | ⟨V,h3,h4⟩
    · exact Or.inl fun β z k => (h1 β z _).trans (h β z k)
    · exact Or.inr ⟨V,fun β z k => (h1 β z _).trans (h3 β z k),h4⟩
theorem Runs.ret {P : α → Prop} {a : α} (h : P a) : Runs (fun _ _ k => k a) P := Or.inr ⟨a,fun _ _ _ => rfl,h⟩
end

theorem red_all (T M s E : ℕ) : (∀ (β : Type) (z : β) (k : ℕ → β), red T M s z E k = z) ∨
    ∀ (β : Type) (z : β) (k : ℕ → β), red T M s z E k = k (Nat.shiftRight (Nat.land E M) s) := by
  by_cases hc : Nat.beq (Nat.land E T) PP = true
  · right; intro β z k; rw [red, fc_eq, gd_eq, if_pos hc, fc_eq]
  · left; intro β z k; rw [red, fc_eq, gd_eq, if_neg hc]

theorem red_is {T M s t B : ℕ} (hc : RC T M s t B) {a b : ℕ} {q : ℤ[X]} (hq0 : ∀ k, 48 ≤ k → q.coeff k = 0)
    (hq : ∀ k, |q.coeff k| ≤ 2^254) (hE : (a : ℤ) - b = pkz q + B) :
    Runs (fun _ z k => red T M s z (Nat.sub a b) k) fun W => ∃ c, Is W 23 c ∧ (∀ v : ℝ, |v| ≤ 1 → |c v - aeval v q/2^(s+104)| ≤ ep s t) ∧
      ∀ d ≤ 23, (∀ k, d < k → q.coeff k = 0) → Is W d c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v - aeval v q/2^(s+104)| ≤ e0 := by
  have h0 := bias_pos hc.hB hq0 hq
  have hE' : ((Nat.sub a b : ℕ) : ℤ) = pkz q + B := by
    rw [← hE] at h0 ⊢; exact Nat.cast_sub (by exact_mod_cast sub_nonneg.mp h0)
  rcases red_all T M s (Nat.sub a b) with h | h
  · exact Or.inl h
  refine Or.inr ⟨_, h, ?_⟩
  rcases red_ok hc.hT hc.hM hc.hB hc.hs hc.ht (z := (none : Option ℕ)) (k := some) hq0 hq hE' with h' | ⟨U, p, h1, h2, h3, h4⟩
  · rw [h] at h'; exact absurd h' (Option.some_ne_none _)
  rw [h] at h1; rw [Option.some.inj h1]
  have hvk : ∀ v : ℝ, |v| ≤ 1 → ∀ k, |v^k| ≤ 1 := fun v hv k => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hv
  have key : ∀ v : ℝ, |v| ≤ 1 → |aeval v p / 2^104 - aeval v q / 2^(s+104)| ≤ e0 + ∑ k ∈ Finset.range 24, |(q.coeff (24+k) : ℝ)|/2^(s+104) := by
    intro v hv
    rw [abs_sub_comm, aeval_eq (n := 24+24) (by norm_num) (fun k hk => hq0 k hk), aeval_eq (n := 24) (by norm_num) h2.deg, sum_range_add, add_div, add_sub_right_comm, sum_div, sum_div,
      ← sum_sub_distrib, sum_div]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 1/2^104) fun k hk => ?_).trans (by simp [e0]; norm_num))
      rw [h3 k (Finset.mem_range.mp hk)]
      have hs : (0:ℤ) < 2^s := by positivity
      have e1 := Int.emod_add_mul_ediv (q.coeff k) (2^s)
      have e2 := Int.emod_nonneg (q.coeff k) hs.ne'
      have e3 := Int.emod_lt_of_pos (q.coeff k) hs
      set m := q.coeff k % 2^s
      set d := q.coeff k / 2^s
      have e4 : (q.coeff k : ℝ) = m + 2^s * d := by rw [← e1]; push_cast; ring
      have e5 : (0:ℝ) ≤ m := by exact_mod_cast e2
      have e6 : (m:ℝ) ≤ 2^s := by exact_mod_cast e3.le
      have : (q.coeff k : ℝ) * v^k / 2^(s+104) - (d:ℝ) * v^k / 2^104 = (m / 2^s) * v^k / 2^104 := by
        rw [e4, pow_add]; field_simp; (try ring)
      rw [this, abs_div, abs_mul, abs_of_nonneg (div_nonneg e5 (by positivity)), abs_of_pos (show (0:ℝ) < 2^104 by positivity)]
      exact div_le_div_of_nonneg_right (mul_le_one₀ ((div_le_one (by positivity)).mpr e6) (abs_nonneg _) (hvk v hv k)) (by positivity)
    · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      rw [abs_div, abs_mul, abs_of_pos (show (0:ℝ) < 2^(s+104) by positivity)]
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (hvk v hv _) (abs_nonneg _)).trans (by rw [mul_one])) (by positivity)
  have hz : ∀ k, q.coeff k = 0 → p.coeff k = 0 := fun k hk => by
    by_cases h24 : k < 24
    · rw [h3 k h24, hk, Int.zero_ediv]
    · exact h2.deg k (by omega)
  refine ⟨fun v => aeval v p/2^104, ⟨p, h2, fun k hk => h2.deg k (by omega), fun _ => rfl⟩, fun v hv => (key v hv).trans ?_, fun d hd hq' =>
    ⟨⟨p, h2, fun k hk => hz k (hq' k hk), fun _ => rfl⟩, fun v hv => (key v hv).trans (le_of_eq ?_)⟩⟩
  · unfold ep e0
    refine add_le_add le_rfl ((sum_le_sum (g := fun _ => (2:ℝ)^t/2^(s+104)) fun k _ => div_le_div_of_nonneg_right ?_ (by positivity)).trans (by simp; rw [mul_div_assoc]))
    exact_mod_cast h4 (24+k) (by omega)
  · rw [sum_eq_zero fun k _ => by rw [hq' (24+k) (by omega), Int.cast_zero, abs_zero, zero_div], add_zero]

/-! ### Products -/
theorem mul_deg {p q : ℤ[X]} {d d' : ℕ} (hp : ∀ k, d < k → p.coeff k = 0) (hq : ∀ k, d' < k → q.coeff k = 0) (k : ℕ) (hk : d+d' < k) : (p*q).coeff k = 0 := by
  rw [coeff_mul]; refine sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h : d < x.1
  · rw [hp _ h, zero_mul]
  · rw [hq x.2 (by omega), mul_zero]

theorem mul_is {T M s t B C : ℕ} (hc : RC T M s t B) (hC : C = N0*N0+B) {U V d d' : ℕ} {a b : ℝ → ℝ} (hU : Is U d a) (hV : Is V d' b) :
    Runs (fun _ z k => red T M s z (Nat.sub (Nat.add (Nat.mul U V) C) (Nat.mul N0 (Nat.add U V))) k) fun W => ∃ c, Is W 23 c ∧
      (∀ v : ℝ, |v| ≤ 1 → |c v - a v*b v*(2^104/2^s)| ≤ ep s t) ∧ (d+d' ≤ 23 → Is W (d+d') c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v - a v*b v*(2^104/2^s)| ≤ e0) := by
  obtain ⟨p, hp, hpd, hpa⟩ := hU
  obtain ⟨q, hq, hqd, hqa⟩ := hV
  have e : ∀ v : ℝ, aeval v (p*q) / (2:ℝ)^(s+104) = a v*b v*(2^104/2^s) := fun v => by rw [hpa, hqa, map_mul, pow_add]; field_simp; (try ring)
  refine (red_is hc (q := p*q) (mul_coeff_zero hp.deg hq.deg)
    (fun k => (mul_coeff_abs hp.deg hp.coeff_abs hq.coeff_abs k).trans (by norm_num)) ?_).imp fun W => ?_
  · have h1 := hp.eq; have h2 := hq.eq
    show ((U*V+C : ℕ) : ℤ) - ((N0*(U+V) : ℕ) : ℤ) = _
    rw [hC]; push_cast; rw [h1, h2, show pkz (p*q) = pkz p * pkz q from eval_mul]; ring
  · rintro ⟨c, h1, h2, h3⟩
    simp only [e] at h2 h3
    exact ⟨c, h1, h2, fun hd => h3 _ hd (mul_deg hpd hqd)⟩

theorem mr_is {U V d d' : ℕ} {a b : ℝ → ℝ} (hU : Is U d a) (hV : Is V d' b) :
    Runs (fun _ z k => mr z U V k) fun W => ∃ c, Is W 23 c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v - a v*b v| ≤ ep 104 120 :=
  (mul_is rc4 C4_eq hU hV).imp fun _ ⟨c, h1, h2, _⟩ => ⟨c, h1, fun v hv => by simpa using h2 v hv⟩

/-- `2 a b - w` without dropped digits -/
theorem dbl_is {T M t B K : ℕ} (hc : RC T M 104 t B) (hC : K = 2*(N0*N0)+N0*2^104+B) {U V W d₁ d₂ d₃ d : ℕ} {a b w : ℝ → ℝ} (hU : Is U d₁ a) (hV : Is V d₂ b) (hW : Is W d₃ w)
    (h12 : d₁+d₂ ≤ d) (h3 : d₃ ≤ d) (hd : d ≤ 23) : Runs (fun _ z k => red T M 104 z (Nat.sub (Nat.add (Nat.shiftLeft (Nat.mul U V) 1) K)
    (Nat.add (Nat.mul N0 (Nat.shiftLeft (Nat.add U V) 1)) (Nat.shiftLeft W 104))) k)
      fun Y => ∃ c, Is Y d c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v - (2*(a v*b v) - w v)| ≤ e0 := by
  obtain ⟨p, hp, hpd, hpa⟩ := hU
  obtain ⟨q, hq, hqd, hqa⟩ := hV
  obtain ⟨w', hw, hwd, hwa⟩ := hW
  have e : ∀ v : ℝ, aeval v (C 2*(p*q) - C (2^104)*w' : ℤ[X]) / (2:ℝ)^(104+104) = 2*(a v*b v) - w v := fun v => by
    rw [hpa, hqa, hwa, map_sub, map_mul, map_mul, map_mul, aeval_C, aeval_C, pow_add]; simp only [algebraMap_int_eq, eq_intCast]; push_cast; field_simp; (try ring)
  refine (red_is hc (q := C 2*(p*q) - C (2^104)*w') (fun k hk => ?_) (fun k => ?_) ?_).imp fun Y => ?_
  · rw [coeff_sub, coeff_C_mul, coeff_C_mul, mul_coeff_zero hp.deg hq.deg k hk, hw.deg k (by omega)]; simp
  · rw [coeff_sub, coeff_C_mul, coeff_C_mul]
    refine (abs_coeff_sub (A := 2*(24*(2^124*2^124))) (B := 2^104*2^124) ?_ ?_).trans (by norm_num)
    · rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (mul_coeff_abs hp.deg hp.coeff_abs hq.coeff_abs k) (by norm_num)
    · rw [abs_mul, abs_of_pos (show (0:ℤ) < 2^104 by positivity)]; exact mul_le_mul_of_nonneg_left (hw.coeff_abs k) (by positivity)
  · have h1 := hp.eq; have h2 := hq.eq; have h3 := hw.eq
    show ((((U*V) <<< 1)+_ : ℕ) : ℤ) - ((N0*((U+V) <<< 1) + W <<< 104 : ℕ) : ℤ) = _
    have h4 : pkz (C 2*(p*q) - C (2^104)*w') = 2*(pkz p*pkz q) - 2^104*pkz w' := by simp only [pkz, eval_sub, eval_mul, eval_C]
    rw [h4, hC, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]; push_cast; rw [h1, h2, h3]; ring
  · rintro ⟨c, _, _, h5⟩
    simp only [e] at h5
    refine ⟨c, h5 d hd fun k hk => ?_⟩
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, mul_deg hpd hqd k (by omega), hwd k (by omega)]; simp
theorem mrd_is {U V W d₁ d₂ d₃ : ℕ} (d : ℕ) {a b w : ℝ → ℝ} (hU : Is U d₁ a) (hV : Is V d₂ b) (hW : Is W d₃ w)
    (h12 : d₁+d₂ ≤ d) (h3 : d₃ ≤ d) (hd : d ≤ 23) : Runs (fun _ z k => mrd z U V W k)
      fun Y => ∃ c, Is Y d c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v - (2*(a v*b v) - w v)| ≤ e0 := dbl_is rc4 CD_eq hU hV hW h12 h3 hd

/-! ### Linear steps: a number `P-N` with the polynomial `q` -/
theorem lin_is {T M s t B : ℕ} (hc : RC T M s t B) {P N d : ℕ} {q : ℤ[X]} (h : (P:ℤ) - N = pkz q) (hd : d ≤ 23) (hq0 : ∀ k, d < k → q.coeff k = 0)
    (hq : ∀ k, |q.coeff k| ≤ 2^254) : Runs (fun _ z k => red T M s z (Nat.sub (Nat.add P B) N) k)
      fun Y => ∃ c, Is Y d c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v - aeval v q/2^(s+104)| ≤ e0 := by
  refine (red_is hc (q := q) (fun k hk => hq0 k (by omega)) hq ?_).imp fun Y ⟨c, _, _, h5⟩ => ⟨c, h5 d hd hq0⟩
  show ((P+B : ℕ):ℤ) - N = _
  push_cast; rw [← h]; ring

/-- product with a constant -/
theorem mc_is {U d : ℕ} {a : ℝ → ℝ} (hU : Is U d a) (hd : d ≤ 23) {q : ℕ} (hq : q ≤ 2^130) :
    Runs (fun _ z k => mc z q U k) fun Y => ∃ c, Is Y d c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v - a v*(q/2^104)| ≤ e0 := by
  obtain ⟨p, hp, hpd, hpa⟩ := hU
  refine (lin_is rc4 (P := U*q) (N := N0*q) (q := C (q:ℤ)*p) (d := d) ?_ hd (fun k hk => ?_) fun k => ?_).imp fun Y ⟨c, h1, h2⟩ => ⟨c, h1, fun v hv => ?_⟩
  · simp only [pkz, eval_mul, eval_C]; push_cast; rw [hp.eq, pkz]; ring
  · rw [coeff_C_mul, hpd k hk, mul_zero]
  · rw [coeff_C_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg q)]
    have : (q:ℤ) ≤ 2^130 := by exact_mod_cast hq
    exact (mul_le_mul this (hp.coeff_abs k) (abs_nonneg _) (by positivity)).trans (by norm_num)
  · have := h2 v hv
    rwa [map_mul, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_natCast, show (q:ℝ)*aeval v p/2^(104+104) = a v*(q/2^104) by rw [hpa, pow_add]; field_simp; (try ring)] at this

/-- the exact combination in `dotI` -/
theorem dotI_is (d D : ℕ) (cs : List ℤ) : ∀ {Us : List ℕ} {a : ℕ → ℝ → ℝ}, (∀ n < Us.length, Is (Us.getD n 0) D (a n)) → ∀ (P N : ℕ),
    ∃ (P' N' : ℕ) (q : ℤ[X]), (∀ (β : Type) (k : ℕ → ℕ → β), dotI d cs Us P N k = k P' N') ∧ (P':ℤ) - N' = P - N + pkz q ∧ (∀ k, D < k → q.coeff k = 0) ∧
      (∀ k, |q.coeff k| ≤ ia d cs * 2^124) ∧ ∀ v : ℝ, aeval v q/2^(104+104) = ∑ n ∈ Finset.range (min cs.length Us.length), (ic d (cs.getD n 0):ℝ)/2^104*a n v := by
  induction cs with
  | nil => 
    intro Us a _ P N
    exact ⟨P, N, 0, fun _ _ => rfl, by simp [pkz], fun k _ => coeff_zero k, fun k => by simp [ia], fun v => by simp⟩
  | cons c cs ih =>
    intro Us a hU P N
    cases Us with
    | nil =>
      refine ⟨P, N, 0, fun _ _ => rfl, by simp [pkz], fun k _ => coeff_zero k, fun k => ?_, fun v => by simp⟩
      rw [coeff_zero, abs_zero]; exact mul_nonneg (List.sum_nonneg (by simp)) (by positivity)
    | cons U Us =>
      obtain ⟨p, hp, hpd, hpa⟩ : Is U D (a 0) := by simpa using hU 0 (by simp)
      have hU' : ∀ n < Us.length, Is (Us.getD n 0) D (fun v => a (n+1) v) := fun n hn => by simpa using hU (n+1) (by simpa using hn)
      have key : ∃ P1 N1 : ℕ, (∀ (β : Type) (k : ℕ → ℕ → β), dotI d (c::cs) (U::Us) P N k = dotI d cs Us P1 N1 k) ∧ (P1:ℤ) - N1 = P - N + ic d c * pkz p := by
        cases c with
        | ofNat c =>
          refine ⟨P + U*(c <<< 104 / d), N + N0*(c <<< 104 / d), fun β k => ?_, ?_⟩
          · exact fc3 (c <<< 104 / d) (fun c => P + U*c) (fun c => N + N0*c) fun P N => dotI d cs Us P N k
          · rw [ic]; push_cast; rw [hp.eq]; ring
        | negSucc c =>
          refine ⟨P + N0*((c+1) <<< 104 / d), N + U*((c+1) <<< 104 / d), fun β k => ?_, ?_⟩
          · exact fc3 ((c+1) <<< 104 / d) (fun c => P + N0*c) (fun c => N + U*c) fun P N => dotI d cs Us P N k
          · rw [ic]; push_cast; rw [hp.eq]; ring
      obtain ⟨P1, N1, e1, e2⟩ := key
      obtain ⟨P', N', q, h1, h2, h3, h4, h5⟩ := ih hU' P1 N1
      refine ⟨P', N', C (ic d c)*p + q, fun β k => (e1 β k).trans (h1 β k), ?_, fun k hk => ?_, fun k => ?_, fun v => ?_⟩
      · rw [h2, e2]; simp only [pkz, eval_add, eval_mul, eval_C]; ring
      · rw [coeff_add, coeff_C_mul, hpd k hk, h3 k hk]; simp
      · rw [coeff_add, coeff_C_mul]
        refine (abs_add_le _ _).trans ?_
        rw [show ia d (c::cs) * 2^124 = |ic d c| * 2^124 + ia d cs * 2^124 by simp only [ia, List.map_cons, List.sum_cons]; ring, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hp.coeff_abs k) (abs_nonneg _)) (h4 k)
      · rw [map_add, map_mul, aeval_C, add_div, h5, List.length_cons, List.length_cons, Nat.succ_min_succ, sum_range_succ', List.getD_cons_zero, hpa, pow_add]
        simp only [algebraMap_int_eq, eq_intCast, List.getD_cons_succ]
        rw [add_comm]; congr 1; field_simp

/-- **a linear combination with a start** `q0` -/
theorem dot_is (d : ℕ) {D : ℕ} (hD : D ≤ 23) (cs : List ℤ) {Us : List ℕ} {a : ℕ → ℝ → ℝ} (hU : ∀ n < Us.length, Is (Us.getD n 0) D (a n)) {P N : ℕ} {q0 : ℤ[X]}
    (h0 : (P:ℤ) - N = pkz q0) (hq0 : ∀ k, D < k → q0.coeff k = 0) (hq1 : ∀ k, |q0.coeff k| ≤ 2^253) (hia : ia d cs ≤ 2^129) :
    Runs (fun _ z k => dotI d cs Us P N fun P N => red T4 M4 104 z (Nat.sub (Nat.add P B4) N) k) fun Y =>
      ∃ c, Is Y D c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v - (aeval v q0/2^(104+104) + ∑ n ∈ Finset.range (min cs.length Us.length), (ic d (cs.getD n 0):ℝ)/2^104*a n v)| ≤ e0 := by
  obtain ⟨P', N', q, h1, h2, h3, h4, h5⟩ := dotI_is d D cs hU P N
  have := (lin_is rc4 (P := P') (N := N') (q := q0+q) (d := D) (by rw [show pkz (q0+q) = pkz q0 + pkz q from eval_add, h2, h0]) hD
    (fun k hk => by rw [coeff_add, hq0 k hk, h3 k hk, add_zero]) (fun k => ?_)).imp fun Y ⟨c, h6, h7⟩ => (⟨c, h6, fun v hv => by
      have := h7 v hv; rwa [map_add, add_div, h5] at this⟩ : ∃ c, Is Y D c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v - (aeval v q0/2^(104+104) + ∑ n ∈ Finset.range (min cs.length Us.length), (ic d (cs.getD n 0):ℝ)/2^104*a n v)| ≤ e0)
  · rcases this with h | ⟨U, h, h'⟩
    · exact Or.inl fun β z k => (h1 β _).trans (h β z k)
    · exact Or.inr ⟨U, fun β z k => (h1 β _).trans (h β z k), h'⟩
  · rw [coeff_add]
    have h6 : ia d cs * 2^124 ≤ 2^129*2^124 := Int.mul_le_mul_of_nonneg_right hia (by positivity)
    exact ((abs_add_le _ _).trans (add_le_add (hq1 k) ((h4 k).trans h6))).trans (by norm_num)

theorem comb_is {D : ℕ} (hD : D ≤ 23) (cs : List ℤ) {Us : List ℕ} {a : ℕ → ℝ → ℝ} (hU : ∀ n < Us.length, Is (Us.getD n 0) D (a n)) (hia : ia SC cs ≤ 2^129) :
    Runs (fun _ z k => comb z Us 0 0 cs k) fun Y =>
      ∃ c, Is Y D c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v - ∑ n ∈ Finset.range (min cs.length Us.length), (ic SC (cs.getD n 0):ℝ)/2^104*a n v| ≤ e0 :=
  (dot_is SC hD cs hU (P := 0) (N := 0) (q0 := 0) (by simp [pkz]) (fun k _ => coeff_zero k) (fun k => by simp) hia).imp fun _ ⟨c, h1, h2⟩ =>
    ⟨c, h1, fun v hv => by simpa using h2 v hv⟩
theorem combC_is {D : ℕ} (hD : D ≤ 23) (cs : List ℤ) {Us : List ℕ} {a : ℕ → ℝ → ℝ} (hU : ∀ n < Us.length, Is (Us.getD n 0) D (a n)) (hia : ia (2^104) cs ≤ 2^129) :
    Runs (fun _ z k => combC z Us cs k) fun Y =>
      ∃ c, Is Y D c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v - ∑ n ∈ Finset.range (min cs.length Us.length), (ic (2^104) (cs.getD n 0):ℝ)/2^104*a n v| ≤ e0 :=
  (dot_is (2^104) hD cs hU (P := 0) (N := 0) (q0 := 0) (by simp [pkz]) (fun k _ => coeff_zero k) (fun k => by simp) hia).imp fun _ ⟨c, h1, h2⟩ =>
    ⟨c, h1, fun v hv => by simpa using h2 v hv⟩
end Pan
