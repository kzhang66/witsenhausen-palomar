/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.TblMesh_T_M

@[expose] public section

/-! ### V13EndNodeRoundTerms -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

def units : ℝ := 2^184
theorem units_pos : 0 < units := by unfold units;positivity

def botTerm (x : ℝ) : ℕ → ℝ
  | 0 => units
  | k+1 => ⌊botTerm x k * x / ((k:ℝ)+1)⌋

def topTerm (x : ℝ) : ℕ → ℝ
  | 0 => units
  | k+1 => ⌈topTerm x k * x / ((k:ℝ)+1)⌉

theorem term_borders {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    botTerm x n ≤ units * (x^n / (n.factorial:ℝ)) ∧
    units * (x^n / (n.factorial:ℝ)) ≤ topTerm x n := by
  induction n with
  | zero => simp [botTerm,topTerm]
  | succ k ih =>
    have hp : 0 < (k:ℝ)+1 := by positivity
    have he : units * (x^(k+1)/((k+1).factorial:ℝ)) =
        units * (x^k/(k.factorial:ℝ)) * x / ((k:ℝ)+1) := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ,div_eq_mul_inv _ (((k:ℝ)+1)*_),mul_inv]
      ring
    rw [botTerm,topTerm,he]
    exact ⟨(Int.floor_le _).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ih.1 hx) hp.le),
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ih.2 hx) hp.le).trans
        (Int.le_ceil _)⟩

def termLo (x : ℝ) (k : ℕ) := if Even k then botTerm x k else -topTerm x k
def termHi (x : ℝ) (k : ℕ) := if Even k then topTerm x k else -botTerm x k
def lowSum (n : ℕ) (x : ℝ) := ∑ k ∈ Finset.range n, termLo x k
def highSum (n : ℕ) (x : ℝ) := ∑ k ∈ Finset.range n, termHi x k

theorem signed_term {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    termLo x k ≤ units * ((-x)^k/(k.factorial:ℝ)) ∧
    units * ((-x)^k/(k.factorial:ℝ)) ≤ termHi x k := by
  obtain ⟨h₁,h₂⟩ := term_borders hx k
  by_cases h : Even k
  · rw [termLo,termHi,if_pos h,if_pos h,h.neg_pow]
    exact ⟨h₁,h₂⟩
  · rw [termLo,termHi,if_neg h,if_neg h,(Nat.not_even_iff_odd.mp h).neg_pow,neg_div,mul_neg]
    exact ⟨neg_le_neg h₂,neg_le_neg h₁⟩

theorem low_exp {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : Even n) :
    lowSum n x ≤ units * Real.exp (-x) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (odd_lower n hn hx) units_pos.le)
  rw [polynomial,Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => (signed_term hx k).1

theorem high_exp {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : Odd n) :
    units * Real.exp (-x) ≤ highSum n x := by
  refine (mul_le_mul_of_nonneg_left (even_upper n hn hx) units_pos.le).trans ?_
  rw [polynomial,Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => (signed_term hx k).2

theorem priced_exp {x : ℝ} (hx : 0 ≤ x) :
    lowSum 16 x ≤ units * Real.exp (-x) ∧
    lowSum 1490 x ≤ units * Real.exp (-x) ∧
    units * Real.exp (-x) ≤ highSum 1489 x :=
  ⟨low_exp hx (by decide),low_exp hx (by decide),high_exp hx (by decide)⟩

end Wits.Gaussian.V13.Discrete
end
end

/-! ### V14OuterIntegralPrimitive -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13
namespace Rows
def sourceShape (x : ℝ) := Real.exp (-(x^2/50))
def Harea (x : ℝ) := ∫ y in (0:ℝ)..x, sourceShape y
def termG (x : ℝ) (k : ℕ) :=
  x^(2*k+1) / ((2*(k:ℝ)+1)*50^k*(k.factorial:ℝ))
def areaPoly (x : ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, (-1:ℝ)^k*termG x k

theorem area_integrand (n : ℕ) (x : ℝ) :
    IntervalIntegrable (fun y : ℝ => Discrete.polynomial n (y^2/50)) volume 0 x := by
  exact Continuous.intervalIntegrable (by unfold Discrete.polynomial;fun_prop) _ _

theorem area_identity (n : ℕ) (x : ℝ) :
    (∫ y in (0:ℝ)..x, Discrete.polynomial n (y^2/50)) = areaPoly x n := by
  unfold Discrete.polynomial areaPoly
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have he (y : ℝ) : (-(y^2/50))^k/(k.factorial:ℝ) =
        ((-1:ℝ)^k/(50^k*(k.factorial:ℝ)))*y^(2*k) := by
      rw [←neg_one_mul (y^2/50),mul_pow,div_pow,pow_mul]
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
    unfold termG
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · exact fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _

theorem area_sandwich {x : ℝ} (hx : 0 ≤ x) :
    areaPoly x 220 ≤ Harea x ∧ Harea x ≤ areaPoly x 221 := by
  have hi : IntervalIntegrable sourceShape volume 0 x :=
    Continuous.intervalIntegrable (by unfold sourceShape;fun_prop) _ _
  rw [←area_identity,←area_identity]
  exact ⟨intervalIntegral.integral_mono_on hx (area_integrand _ _) hi
    (fun _ _ => Discrete.odd_lower 220 (by decide) (by positivity)),
    intervalIntegral.integral_mono_on hx hi (area_integrand _ _)
    (fun _ _ => Discrete.even_upper 221 (by decide) (by positivity))⟩

theorem area_reflect (x : ℝ) : Harea (-x) = -Harea x := by
  have he := intervalIntegral.integral_comp_neg (a:=0) (b:=x) sourceShape
  rw [neg_zero] at he
  simp only [show ∀ y, sourceShape (-y) = sourceShape y by intro y;unfold sourceShape;rw [neg_sq]] at he
  unfold Harea
  rw [he,intervalIntegral.integral_symm (a:=(-x)) (b:=0)]

theorem area_mono : Monotone Harea := by
  have hi (a b : ℝ) : IntervalIntegrable sourceShape volume a b :=
    Continuous.intervalIntegrable (by unfold sourceShape;fun_prop) _ _
  intro x y hxy
  unfold Harea
  rw [←intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x y)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hxy
    (fun x _ => (Real.exp_pos _).le))


end Rows

end Wits.Gaussian.V14.Outer
end
end
