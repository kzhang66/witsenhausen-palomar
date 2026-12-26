/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathACBody

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

def cSeam (k : Fin 12) (τ : ℂ) :=
  cPdf (diskNode k.castSucc τ 1)*(phaseOp (indexCut k.succ.castSucc) (phaseD τ)*cJump false k τ)

def cForce (τ : ℂ) := (∑ i, cBody i τ) + ∑ k, cSeam k τ

theorem cSeam_diff (ht : phaseOk τ) (k : Fin 12) : DifferentiableAt ℂ (cSeam k) τ := by
  have hn := (disk_derivatives k.castSucc τ 1).2.2.1.differentiableAt
  have hs := (phaseOp_diff (g:=phaseD) (indexCut k.succ.castSucc) (ph_second τ)).differentiableAt
  exact ((((hn.pow 2).div_const _).neg.cexp).const_mul _).mul
    (hs.mul (cJump_diff (phase_regular ht false) k))

theorem cForce_diff (ht : phaseOk τ) : DifferentiableAt ℂ cForce τ := by
  unfold cForce
  exact (DifferentiableAt.fun_sum fun i _ => cBody_diff ht i).add
    (DifferentiableAt.fun_sum fun k _ => cSeam_diff ht k)

theorem cSeam_bound (ht : phaseOk τ) (k : Fin 12) :
    ‖cSeam k τ‖ ≤ 18000 := by
  have h := (phase_node_bounds ht (by norm_num : |(1:ℝ)|≤1) k.castSucc).2.1
  rw [Complex.ofReal_one] at h
  rw [cSeam,norm_mul,norm_mul]
  exact (mul_le_mul (cPdf_bound h)
    (mul_le_mul (switch_control ht _).1.le (cJump_bound ht false k).le
      (norm_nonneg _) (by norm_num)) (by positivity) (by norm_num)).trans (by norm_num)

theorem cBody_bound (ht : phaseOk τ) (i : Fin 13) : ‖cBody i τ‖ ≤ 480000 := by
  have hm (x : ℝ) (hx : |x| ≤ 1) : ‖cBodyRow i τ x‖ ≤ 240000 := by
    rw [cBodyRow,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
    exact (mul_le_mul (phase_source_bound ht hx i)
      (mul_le_mul (mul_le_mul_of_nonneg_left (cRow_bound ht hx false true i).le (by norm_num))
        (phase_ell_bound ht hx i).le (norm_nonneg _) (by norm_num))
      (by positivity) (by norm_num)).trans (by norm_num)
  unfold cBody
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=240000) ?_).trans (by norm_num)
  intro x hx
  rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
  exact hm x (abs_le.mpr ⟨hx.1.le,hx.2⟩)

end Wits.Gaussian.V13.FixedPath
