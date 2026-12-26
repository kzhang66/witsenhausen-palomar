/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreBox
public import WitsBenchmark.V14BridgeCoreWeights

@[expose] public section

open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath ClassicalBounds Central
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
variable {θ x a : ℝ} {v : Fin 14 → ℝ}

def extension (z D : ℝ) :=
  let t := (49.4-z)*z/25
  0.08*D*dens classical z*(25/z)^2*(1-(1+t)*Real.exp (-t))

theorem extension_bound :
    2*extension 48.5 11.2 + 4.394e-23 ≤ 1.18e-22 := by
  have h : dens classical 48.5 ∈ Icc 0 (2.978e-22:ℝ) := by
    apply density_window 47 0.045 0.045 <;> norm_num [lowExp,highExp,Finset.sum_range_succ,Nat.factorial]
  have he := (exp_window (z:=1.746) 1 (x:=0) (y:=0.746)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have ht : 0.1744 ≤ Real.exp (-1.746) := by
    rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)]
    have ha : highExp 1 0.746 ≤ 5.732 := by norm_num [highExp,Finset.sum_range_succ,Nat.factorial]
    linarith only [he,ha]
  unfold extension
  dsimp only
  rw [show ((49.4:ℝ)-48.5)*48.5/25 = 1.746 by norm_num]
  linarith only [h.2,mul_le_mul_of_nonneg_left ht h.1]

theorem lower_density {q : ℝ} (h : q ≤ dens classical a) (hx : |x| ≤ a) :
    q ≤ dens classical x := by
  refine h.trans ?_
  rw [density_identity,density_identity]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity))) (by have := classical.hs; positivity)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2

theorem periphery : 5.545e-16 ≤ dens classical 40.373 := by
  have h : dens classical 40.373 ∈ Icc 5.545e-16 1 := by
    apply density_window 32 0.5995 0.5996 <;>
      norm_num [lowExp,highExp,Finset.sum_range_succ,Nat.factorial]
  exact h.1

theorem inside_density : 1.051e-10 ≤ dens classical 31.974 := by
  have h : dens classical 31.974 ∈ Icc 1.051e-10 1 := by
    apply density_window 20 0.4467 0.4468 <;>
      norm_num [lowExp,highExp,Finset.sum_range_succ,Nat.factorial]
  exact h.1

def weight (j : Fin 14) : ℝ := if j = 1 ∨ j = 12 then 0.060 else 0.017
def charge (θ : ℝ) (v : Fin 14 → ℝ) (j : Fin 14) :=
  weight j * dens classical (phaseCut θ j) * v j^2
def budget (θ : ℝ) (v : Fin 14 → ℝ) (w : ℝ) :=
  benchmark-classical.optimum+1e-7*(θ-pinned)^2 + (∑ j, charge θ v j) + 0.007*w^2 ≤
    2*extension 48.5 11.2 + 4.394e-23

theorem charge_nonneg (θ : ℝ) (v : Fin 14 → ℝ) (j : Fin 14) :
    0 ≤ charge θ v j := by
  rw [charge,weight,density_identity];have := classical.hs;split <;> positivity

theorem split_budget (h : budget θ v a) :
    |θ-pinned| ≤ 3.45e-8 ∧ |a| ≤ 1.30e-10 ∧ ∀ j, charge θ v j ≤ 1.18e-22 := by
  have hc := h.trans extension_bound
  have hj := eq_6_4_left
  have hn := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => charge_nonneg θ v j)
  constructor
  · rw [←sq_le_sq₀ (abs_nonneg _) (by norm_num),sq_abs]
    linarith only [hn,hc,hj,sq_nonneg a]
  constructor
  · rw [←sq_le_sq₀ (abs_nonneg _) (by norm_num),sq_abs]
    linarith only [hn,hc,hj,sq_nonneg (θ-pinned)]
  intro j
  refine (Finset.single_le_sum (f:=charge θ v) (fun i _ => charge_nonneg θ v i)
    (Finset.mem_univ j)).trans ?_
  linarith only [hc,hj,sq_nonneg a,sq_nonneg (θ-pinned)]

end Wits.Gaussian.V14.Inward.Reach
