/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PL2

@[expose] public section

/-! Layer 3: linear combinations with integer coefficients (trial velocities, cuts, sites). -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace Pan
open Polynomial Finset

/-- the scaled integer coefficient used by `dotI` -/
def ic (d : ℕ) : ℤ → ℤ
  | Int.ofNat c => ((c <<< 104 / d : ℕ) : ℤ)
  | Int.negSucc c => -(((c+1) <<< 104 / d : ℕ) : ℤ)

theorem quot_err (d c : ℕ) (hd : 0 < d) : |(c:ℝ)/d - ((c <<< 104 / d : ℕ) : ℝ)/2^104| ≤ 1/2^104 := by
  rw [Nat.shiftLeft_eq]
  have h1 := Nat.div_add_mod (c*2^104) d
  have h2 := Nat.mod_lt (c*2^104) hd
  have h3 : (d:ℝ) * ((c*2^104/d : ℕ):ℝ) + ((c*2^104 % d : ℕ):ℝ) = c*2^104 := by exact_mod_cast h1
  have h4 : ((c*2^104 % d : ℕ):ℝ) ≤ d := by exact_mod_cast h2.le
  have h5 : (0:ℝ) ≤ ((c*2^104 % d : ℕ):ℝ) := Nat.cast_nonneg _
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  generalize ((c*2^104/d : ℕ):ℝ) = q at *
  generalize ((c*2^104 % d : ℕ):ℝ) = e at *
  have h6 : (c:ℝ)/d - q/2^104 = (e/d)/2^104 := by field_simp; (try linarith)
  rw [h6, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right ((div_le_one hd').mpr h4) (by positivity)

theorem ic_ofNat (d c : ℕ) : ic d (Int.ofNat c) = ((c <<< 104 / d : ℕ) : ℤ) := rfl
theorem ic_negSucc (d c : ℕ) : ic d (Int.negSucc c) = -(((c+1) <<< 104 / d : ℕ) : ℤ) := rfl
theorem ic_err (d : ℕ) (hd : 0 < d) (c : ℤ) : |(c:ℝ)/d - (ic d c : ℝ)/2^104| ≤ 1/2^104 := by
  cases c with
  | ofNat c =>
    have e : ((Int.ofNat c : ℤ):ℝ) = (c:ℝ) := Int.cast_natCast c
    rw [ic_ofNat,Int.cast_natCast,e]; exact quot_err d c hd
  | negSucc c =>
    have h := quot_err d (c+1) hd
    have e1 : ((Int.negSucc c : ℤ):ℝ) = -((c+1:ℕ):ℝ) := Int.cast_negSucc c
    have e2 : ((ic d (Int.negSucc c) : ℤ):ℝ) = -(((c+1) <<< 104 / d : ℕ) : ℝ) := by rw [ic_negSucc, Int.cast_neg, Int.cast_natCast]
    rw [e1, e2, neg_div, neg_div, ← neg_sub', abs_neg]; exact h

/-- the real linear combination -/
noncomputable def lc (d : ℕ) : List ℤ → List (ℝ → ℝ) → ℝ → ℝ
  | c::cs, f::fs, v => (c:ℝ)/d * f v + lc d cs fs v
  | _, _, _ => 0
/-- the sum of the absolute scaled coefficients -/
def ia (d : ℕ) (cs : List ℤ) : ℤ := (cs.map fun c => |ic d c|).sum
/-- the sum of the absolute coefficients -/
noncomputable def ra (d : ℕ) (cs : List ℤ) : ℝ := (cs.map fun c => |(c:ℝ)/d|).sum

theorem ra_nonneg (d : ℕ) (cs : List ℤ) : 0 ≤ ra d cs := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
  exact abs_nonneg _

theorem fc3 {β : Sort*} (a : ℕ) (b c : ℕ → ℕ) (k : ℕ → ℕ → β) : (fc a fun a => fc (b a) fun P => fc (c a) fun N => k P N) = k (b a) (c a) := by
  rw [fc_eq, fc_eq, fc_eq]

theorem dotI_ok {β : Sort*} (d : ℕ) (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) (cs : List ℤ) : ∀ {Us : List ℕ} {fs : List (ℝ → ℝ)},
    List.Forall₂ (fun U f => Has U f r ∧ ∀ v : ℝ, |v| ≤ 1 → |f v| ≤ 1) Us fs → ∀ (P N : ℕ) (k : ℕ → ℕ → β),
    ∃ (P' N' : ℕ) (q : ℤ[X]), dotI d cs Us P N k = k P' N' ∧ (P':ℤ) - N' = P - N + pkz q ∧ (∀ k, 24 ≤ k → q.coeff k = 0) ∧
      (∀ k, |q.coeff k| ≤ ia d cs * 2^124) ∧ ∀ v : ℝ, |v| ≤ 1 → |lc d cs fs v - aeval v q/2^(104+104)| ≤ ra d cs * r + cs.length * ((1+r)/2^104) := by
  induction cs with
  | nil => 
    intro Us fs _ P N k
    exact ⟨P, N, 0, rfl, by simp [pkz], fun k _ => coeff_zero k, fun k => by simp [ia], fun v _ => by simp [lc, ra]⟩
  | cons c cs ih =>
    intro Us fs hU P N k
    cases hU with
    | nil =>
      refine ⟨P, N, 0, rfl, by simp [pkz], fun k _ => coeff_zero k, fun k => ?_, fun v _ => ?_⟩
      · rw [coeff_zero, abs_zero]; exact mul_nonneg (List.sum_nonneg (by simp)) (by positivity)
      · have : 0 ≤ ra d (c::cs) := ra_nonneg _ _
        simp only [lc, map_zero, zero_div, sub_zero, abs_zero]; positivity
    | @cons U f Us fs hf hU =>
      obtain ⟨⟨p, hp, hp'⟩, hF⟩ := hf
      have key : ∃ P1 N1 : ℕ, dotI d (c::cs) (U::Us) P N k = dotI d cs Us P1 N1 k ∧ (P1:ℤ) - N1 = P - N + ic d c * pkz p := by
        cases c with
        | ofNat c =>
          refine ⟨P + U*(c <<< 104 / d), N + N0*(c <<< 104 / d), ?_, ?_⟩
          · exact fc3 (c <<< 104 / d) (fun c => P + U*c) (fun c => N + N0*c) fun P N => dotI d cs Us P N k
          · rw [ic]; push_cast; rw [hp.eq]; ring
        | negSucc c =>
          refine ⟨P + N0*((c+1) <<< 104 / d), N + U*((c+1) <<< 104 / d), ?_, ?_⟩
          · exact fc3 ((c+1) <<< 104 / d) (fun c => P + N0*c) (fun c => N + U*c) fun P N => dotI d cs Us P N k
          · rw [ic]; push_cast; rw [hp.eq]; ring
      obtain ⟨P1, N1, e1, e2⟩ := key
      obtain ⟨P', N', q, h1, h2, h3, h4, h5⟩ := ih hU P1 N1 k
      refine ⟨P', N', C (ic d c)*p + q, e1.trans h1, ?_, fun k hk => ?_, fun k => ?_, fun v hv => ?_⟩
      · rw [h2, e2]; simp only [pkz, eval_add, eval_mul, eval_C]; ring
      · rw [coeff_add, coeff_C_mul, hp.deg k hk, h3 k hk]; simp
      · rw [coeff_add, coeff_C_mul]
        refine (abs_add_le _ _).trans ?_
        rw [show ia d (c::cs) * 2^124 = |ic d c| * 2^124 + ia d cs * 2^124 by simp only [ia, List.map_cons, List.sum_cons]; ring, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hp.coeff_abs k) (abs_nonneg _)) (h4 k)
      · have g1 := h5 v hv
        have g2 := hp' v hv
        have g3 := ic_err d hd c
        have g4 := hF v hv
        set y := aeval v p / (2:ℝ)^104 with hy
        have e : lc d (c::cs) (f::fs) v - aeval v (C (ic d c)*p + q)/2^(104+104) = ((c:ℝ)/d * (f v - y) + ((c:ℝ)/d - (ic d c : ℝ)/2^104)*y) + (lc d cs fs v - aeval v q/2^(104+104)) := by
          rw [map_add, map_mul, aeval_C, hy, pow_add]; simp only [algebraMap_int_eq, eq_intCast, lc]; ring
        have g5 : |y| ≤ 1 + r := by
          have := abs_sub_abs_le_abs_sub y (f v); rw [abs_sub_comm] at this; linarith
        rw [e]; refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (b := |(c:ℝ)/d| * r) (d := (1+r)/2^104) ?_ ?_)) g1).trans (le_of_eq ?_))
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left g2 (abs_nonneg _)
        · rw [abs_mul]; exact (mul_le_mul g3 g5 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
        · rw [show ra d (c::cs) = |(c:ℝ)/d| + ra d cs from List.sum_cons, List.length_cons, Nat.cast_succ]; ring

/-- **a linear combination of packed functions**, with a start `q0` -/
theorem lin_ok {β : Sort*} (z : β) {d : ℕ} (hd : 0 < d) {r r0 : ℝ} (hr : 0 ≤ r) (cs : List ℤ) {Us : List ℕ} {fs : List (ℝ → ℝ)}
    (hU : List.Forall₂ (fun U f => Has U f r ∧ ∀ v : ℝ, |v| ≤ 1 → |f v| ≤ 1) Us fs) {P N : ℕ} {q0 : ℤ[X]} {f0 : ℝ → ℝ} (h0 : (P:ℤ) - N = pkz q0)
    (hq0 : ∀ k, 48 ≤ k → q0.coeff k = 0) (hq1 : ∀ k, |q0.coeff k| ≤ 2^253) (hf0 : ∀ v : ℝ, |v| ≤ 1 → |f0 v - aeval v q0/2^(104+104)| ≤ r0) (hia : ia d cs ≤ 2^129) :
    Step z (fun k => dotI d cs Us P N fun P N => red T4 M4 104 z (Nat.sub (Nat.add P B4) N) k) fun Y =>
      Has Y (fun v => f0 v + lc d cs fs v) (r0 + (ra d cs * r + cs.length * ((1+r)/2^104)) + ep 104 120) := by
  intro k
  obtain ⟨P', N', q, h1, h2, h3, h4, h5⟩ := dotI_ok d hd hr cs hU P N fun P N => red T4 M4 104 z (Nat.sub (Nat.add P B4) N) k
  show dotI d cs Us P N _ = z ∨ ∃ Y, dotI d cs Us P N _ = _ ∧ _
  rw [h1]
  refine red_has rc4 (q := q0 + q) (fun k hk => by rw [coeff_add, hq0 k hk, h3 k (by omega), add_zero]) (fun k => ?_) ?_ fun v hv => ?_
  · rw [coeff_add]
    have h6 : ia d cs * 2^124 ≤ 2^129*2^124 := Int.mul_le_mul_of_nonneg_right hia (by positivity)
    exact ((abs_add_le _ _).trans (add_le_add (hq1 k) ((h4 k).trans h6))).trans (by norm_num)
  · show ((P'+B4 : ℕ):ℤ) - (N':ℤ) = _
    have : pkz (q0+q) = pkz q0 + pkz q := eval_add
    rw [this, ← h0]; push_cast; linarith
  · rw [map_add, add_div, show f0 v + lc d cs fs v - (aeval v q0/2^(104+104) + aeval v q/2^(104+104)) = (f0 v - aeval v q0/2^(104+104)) + (lc d cs fs v - aeval v q/2^(104+104)) by ring]
    exact (abs_add_le _ _).trans (add_le_add (hf0 v hv) (h5 v hv))

/-- the form used for the cuts and the values of the trial velocity -/
theorem comb_ok {β : Sort*} (z : β) {r : ℝ} (hr : 0 ≤ r) (cs : List ℤ) {Us : List ℕ} {fs : List (ℝ → ℝ)}
    (hU : List.Forall₂ (fun U f => Has U f r ∧ ∀ v : ℝ, |v| ≤ 1 → |f v| ≤ 1) Us fs) (hia : ia SC cs ≤ 2^129) :
    Step z (comb z Us 0 0 cs) fun Y => Has Y (lc SC cs fs) (ra SC cs * r + cs.length * ((1+r)/2^104) + ep 104 120) := by
  intro k
  rcases lin_ok z (d := SC) (by decide +kernel) hr cs hU (P := 0) (N := 0) (q0 := 0) (f0 := fun _ => 0) (r0 := 0) (by simp [pkz]) (fun k _ => coeff_zero k)
    (fun k => by simp) (fun v _ => by simp) hia k with h | ⟨Y, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨Y, h1, (h2.congr fun v _ => by simp).mono (by simp)⟩
end Pan
