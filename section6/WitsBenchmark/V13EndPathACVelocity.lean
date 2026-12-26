/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathACScale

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

theorem length_nonzero (ht : phaseOk τ) (i : Fin 13) : diskLength i τ ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ)<6.57).trans_le (length_disk_bound ht i).1)

theorem phase_ell_bound (ht : phaseOk τ) (hx : |x| ≤ 1) (i : Fin 13) :
    ‖ell i τ x‖ < 4 := by
  have hz : ‖(x:ℂ)‖ ≤ 3.5 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hx]
  obtain ⟨_,hv,hs,_⟩ := analytic_cell ht hz i
  have hn : ‖nodeRate i τ x‖ < 3.7 := node_complex_bound ht hz i
  have hl := (length_disk_bound ht i).1
  rw [ell]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_div,norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  have h₀ : ‖nodeRate i τ x‖*‖slopeDisk i τ x‖*2/‖diskLength i τ‖ ≤ 1 := by
    rw [div_le_iff₀ (by linarith : 0 < ‖diskLength i τ‖)]
    linarith [mul_le_mul hn.le hs.le (norm_nonneg _) (by norm_num)]
  linarith

theorem phase_ell_diff (hl : diskLength i τ ≠ 0) (x : ℝ) :
    DifferentiableAt ℂ (fun z => ell i z x) τ := by
  have hs := signal_calculus i τ x
  have hd := disk_derivatives i τ x
  exact hs.2.1.differentiableAt.sub
    ((((hd.2.2.2.differentiableAt.mul hs.2.2.2.2.differentiableAt).mul_const _)).div
      hd.1.differentiableAt hl)

theorem phase_source_diff (i : Fin 13) (τ : ℂ) (x : ℝ) :
    DifferentiableAt ℂ (fun z => phaseSource i z x) τ := by
  have hn := (disk_derivatives i τ x).2.2.1.differentiableAt
  exact ((disk_derivatives i τ x).1.differentiableAt.div_const _).mul
    ((((hn.pow 2).div_const _).neg.cexp).const_mul _)

end Wits.Gaussian.V13.FixedPath
