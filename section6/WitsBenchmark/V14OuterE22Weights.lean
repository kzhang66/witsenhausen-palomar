/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterCharge
public import WitsBenchmark.V14OuterPositions
public import WitsBenchmark.V14OuterRays
public import WitsBenchmark.V14OuterNominal13

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Central Parameters Rows.Thirteen Local13
variable {p : Parameters} {θ m : ℝ} {c : Cut → ℝ}

def extreme (i : Fin 11) : Bool := i = 0 || i = 10
def radius (i : Fin 11) : ℤ := if extreme i then 403730 else 319740
def refcut (θ : ℝ) (j : Cut) := location j (argument θ)
def diffcut (c : Cut → ℝ) (θ : ℝ) (i : Fin 11) := c (free i)-refcut θ (free i)
def part (p : Parameters) (θ : ℝ) (c : Cut → ℝ) (side : Bool) :=
  Real.sqrt (∑ i : Fin 11, if extreme i = side then
    dens p (refcut θ (free i)) * (diffcut c θ i)^2 else 0)

theorem check_radius : ∀ i : Fin 11,
    Outer.lower phaseB 650 (-radius i) (cuts (free i)) = true ∧
    Outer.lower phaseB 650 (-radius i) (minus [] (cuts (free i))) = true := by
  decide +kernel

theorem cut_radius (hθ : |θ-phase| ≤ 0.00026) (i : Fin 11) :
    |refcut θ (free i)| ≤ (if extreme i then (40.373:ℝ) else 31.974) := by
  have he : |argument θ| ≤ (650:ℕ)/(10000:ℝ) := by
    change |(θ-phase)/0.004| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.004),div_le_iff₀ (by norm_num)]
    norm_num
    linarith only [hθ]
  have hh {C : List ℤ} (h : Outer.lower phaseB 650 (-radius i) C = true) :
      ((-radius i:ℤ):ℝ)/10000 < curve C (argument θ) :=
    lower_curve (by decide) (by norm_num [phaseB,Axis.value])
      (he.trans (by norm_num [phaseB,Axis.value])) he h
  have h₁ := hh (check_radius i).1
  have h₂ := hh (check_radius i).2
  rw [curve_minus,show curve [] (argument θ) = 0 from rfl] at h₂
  change |curve (cuts (free i)) (argument θ)| ≤ _
  unfold radius at h₁ h₂
  split <;> rename_i ht <;> simp [ht] at h₁ h₂ <;>
    apply abs_le.mpr <;> constructor <;> linarith only [h₁,h₂]

theorem part_weight (p : Parameters) (θ : ℝ) (c : Cut → ℝ) (i : Fin 11) :
    dens p (refcut θ (free i)) * (diffcut c θ i)^2 ≤ (part p θ c (extreme i))^2 := by
  let f := fun j : Fin 11 => if extreme j = extreme i then
    dens p (refcut θ (free j)) * (diffcut c θ j)^2 else 0
  have hl (j : Fin 11) (_ : j ∈ Finset.univ) : 0 ≤ f j := by
    unfold f
    split
    · exact mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)
    exact le_rfl
  have hh := Finset.single_le_sum hl (Finset.mem_univ i)
  rw [show f i = _ from if_pos (rfl : extreme i = extreme i)] at hh
  rw [part,Real.sq_sqrt (Finset.sum_nonneg hl)]
  exact hh

theorem part_cost (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (c : Cut → ℝ) (i : Fin 11) :
    0.06*5.53e-16*(diffcut c θ i)^2 ≤
      0.017*(part p θ c false)^2 + 0.060*(part p θ c true)^2 := by
  have hh := part_weight p θ c i
  have hr := cut_radius hθ i
  cases h : extreme i <;> rw [h] at hh hr
  · have hh' := (mul_le_mul_of_nonneg_right (cut_inner hp hr) (sq_nonneg _)).trans hh
    linarith only [hh',sq_nonneg (part p θ c true),sq_nonneg (diffcut c θ i)]
  have hh' := (mul_le_mul_of_nonneg_right (cut_outer hp hr) (sq_nonneg _)).trans hh
  linarith only [hh',sq_nonneg (part p θ c false)]

theorem row_norm {v : Fin 11 → ℝ} (hv : ∀ i, |v i| ≤ m) (j : Fin 13) :
    |Lift.shift v j| ≤ 1.10*m := by
  have hm := (abs_nonneg _).trans (hv 0)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans ?_
    (mul_le_mul_of_nonneg_right (Lift.norm13 j).le hm))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_div_right_comm,abs_mul]
  exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
end Debit

end Wits.Gaussian.V14.Outer
