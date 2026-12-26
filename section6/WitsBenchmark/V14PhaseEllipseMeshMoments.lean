/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseMeshSymmetry
public import WitsBenchmark.V13EndPathKFirst

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

theorem mirror_window {x y : ℝ} (hx : |x-y| ≤ 0.004) (u : ℝ) :
    2*gauss (y-u) ≤ 1.001*(gauss (x-u)+gauss (2*y-x-u)) := by
  have h := mirror_bell hx (y-u)
  rwa [show y-u+(x-y) = x-u by ring,show y-u-(x-y) = 2*y-x-u by ring] at h

def absCover (u x : ℝ) := 1.001*(gauss (x-u)*0.504+gauss (x-u)*(x-u)^2*0.5)

theorem window_cover {x y : ℝ} (hx : |x-y| ≤ 0.004) (u : ℝ) :
    1.001*(gauss (x-u)*|y-u|) ≤ absCover u x := by
  have h₁ : |y-u| ≤ |x-u|+0.004 := by
    linarith only [hx,abs_sub_le y x u,abs_sub_comm y x]
  have h₂ : |y-u| ≤ 0.504+(x-u)^2*0.5 := by
    nlinarith only [h₁,sq_nonneg (|x-u|-1),sq_abs (x-u)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂
    (bell_positive _).le) (by norm_num : (0:ℝ) ≤ 1.001)).trans_eq ?_
  unfold absCover
  ring

theorem mesh_moments (u : ℝ) :
    (∑ k ∈ retained125, gauss (grid125 k-u))/125 < 1.02 ∧
    (∑ k ∈ retained125, gauss (grid125 k-u)*|grid125 k-u|)/125 < 1.02 := by
  have hp : Integrable (fun y => gauss (y-u)) := by
    simp_rw [gauss_eq]
    exact integrable_gaussianPDFReal _ _
  have hm : Integrable (fun y => gauss (y-u)*(y-u)^2) :=
    shift_integrable u (Growth.id.sub (Growth.con u)).sq
  have h₁ : (∫ y, gauss (y-u)) = 1 := by
    simp_rw [gauss_eq]
    exact integral_gaussianPDFReal_eq_one _ one_ne_zero
  have h₂ : (∫ y, gauss (y-u)*(y-u)^2) = 1 := by
    rw [integral_sub_right_eq_self (fun y => gauss y*y^2) u]
    have he := unit_second.2
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at he
    simp only [smul_eq_mul,←gauss_eq,sub_zero] at he
    exact he
  constructor
  · refine (weighted_mesh (f:=fun x => gauss (x-u)) (g:=fun x => 1.001*gauss (x-u))
      (by unfold gauss;fun_prop) (hp.const_mul _) (fun x => mul_nonneg
        (by norm_num) (bell_positive _).le) ?_).trans_lt ?_
    · intro y x hx
      simpa only [mul_add] using mirror_window hx u
    rw [integral_const_mul,h₁]
    norm_num
  have hi : Integrable (absCover u) := ((hp.mul_const _).add (hm.mul_const _)).const_mul _
  refine (weighted_mesh (f:=fun x => gauss (x-u)*|x-u|) (g:=absCover u)
    (by unfold absCover gauss;fun_prop) hi ?_ ?_).trans_lt ?_
  · intro x
    have hx := bell_positive (x-u)
    unfold absCover
    positivity
  · intro y x hx
    have hh : |2*y-x-y| ≤ 0.004 := by rwa [show 2*y-x-y = -(x-y) by ring,abs_neg]
    refine le_trans ?_ (add_le_add (window_cover hx u) (window_cover hh u))
    linarith only [mul_le_mul_of_nonneg_right (mirror_window hx u) (abs_nonneg (y-u))]
  unfold absCover
  rw [integral_const_mul,integral_add (hp.mul_const _) (hm.mul_const _),
    integral_mul_const,integral_mul_const,h₁,h₂]
  norm_num

end Ellipse

end Wits.Gaussian.V14.Phase
