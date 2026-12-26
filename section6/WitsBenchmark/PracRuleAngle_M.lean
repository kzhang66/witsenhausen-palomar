/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracRuleData_M

@[expose] public section

/-! ### PracRuleAngle -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Real (arctan)

def angle : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k+1, x => angle k x + (-1:ℝ)^k * x^(2*k+1) / ((2*k+1:ℕ):ℝ)

theorem angle_deriv (k : ℕ) (x : ℝ) : HasDerivAt (angle k)
    ((1-(-1:ℝ)^k*x^(2*k))/(1+x^2)) x := by
  induction k with
  | zero =>
    simp only [angle,pow_zero,one_mul,Nat.mul_zero,sub_self,zero_div]
    exact hasDerivAt_const _ _
  | succ k ih =>
    have hh := ((((hasDerivAt_id' x).pow (2*k+1)).const_mul ((-1:ℝ)^k)).div_const
      ((2*k+1:ℕ):ℝ))
    have hp : (0:ℝ) < 1+x^2 := by positivity
    have hq : (0:ℝ) < ((2*k+1:ℕ):ℝ) := by positivity
    refine HasDerivAt.congr_deriv (ih.add hh) (Eq.symm ?_)
    simp only [Nat.add_sub_cancel,Nat.mul_succ,pow_add,pow_succ (-1:ℝ) k]
    field_simp
    ring

theorem angle_zero (k : ℕ) : angle k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [angle,ih]

theorem diff_estimate (h : ∀ t : ℝ, HasDerivAt f (g t) t)
    (hp : ∀ t, 0 ≤ t → 0 ≤ g t) (hx : 0 ≤ x) : f 0 ≤ f x := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) hc.continuousOn
      (fun t _ => (h t).hasDerivWithinAt) (fun t ht => hp t (interior_subset ht))
  exact hm self_mem_Ici hx hx

end Wits.Gaussian.Reference.Rule
end
end

/-! ### PracRuleFixed -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def S : ℕ := 2^226
def C : ℕ := 43021850411576323723422383121900936123471835983483132761238488771872
def unitErr : ℝ := 1/S
def cents (i : ℤ) := (i:ℝ)/S
def round (x : ℝ) := ⌊x*S⌋
def snapped (x : ℝ) := cents (round x)

theorem positive : (0:ℝ) < S := by norm_num [S]
theorem unit_positive : 0 < unitErr := one_div_pos.mpr positive
theorem unit_small : unitErr < 1/10^68 := by norm_num [unitErr,S]

theorem round_interval (x : ℝ) : snapped x ≤ x ∧ x < snapped x+unitErr := by
  unfold snapped cents round unitErr
  rw [← add_div,div_le_iff₀ positive,lt_div_iff₀ positive]
  exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

theorem round_pos (h : 0 ≤ x) : 0 ≤ snapped x := by
  unfold snapped cents round
  exact div_nonneg (Int.cast_nonneg (Int.floor_nonneg.mpr (mul_nonneg h positive.le))) positive.le

theorem round_zero : snapped 0 = 0 := by simp [snapped,cents,round]
theorem round_width (x : ℝ) : |snapped x-x| ≤ unitErr := by
  obtain ⟨h1,h2⟩ := round_interval x
  rw [abs_of_nonpos (sub_nonpos.mpr h1)]
  linarith

end Wits.Gaussian.Reference.Rule
end
end

/-! ### PracRuleMoment -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

set_option maxRecDepth 26000
set_option maxHeartbeats 44000000

theorem moment_table : (List.range 96).all testMoment = true := by decide +kernel

theorem check_each (hi : i < 96) : testMoment i = true :=
  List.all_eq_true.mp moment_table i (List.mem_range.mpr hi)

theorem each_node {c : Node} (hc : c ∈ nodes) :
    c.1.natAbs < scale ∧ 2*scale < 1000*c.2 ∧ c.2 < scale :=
  of_decide_eq_true (List.all_eq_true.mp data_checked.2 c hc)

end Wits.Gaussian.Reference.Rule
end
end
