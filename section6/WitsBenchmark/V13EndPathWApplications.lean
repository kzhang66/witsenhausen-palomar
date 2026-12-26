/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWRoot

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable {y u b c : ℝ} {j : Fin 48}

variable {h : ℝ → ℝ} {z w : ℂ} {R : ℝ}

def sourceTest (sq : Bool) (h : ℝ → ℝ) (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  sourceW (phaseCut θ) i x*(if sq then (rowG h θ i x)^2
    else 2*rowG h θ i x*(ell i θ x).re)
def analyticTest (sq : Bool) (h : ℝ → ℝ) (θ : ℝ) (i : Fin 13) (z : ℂ) :=
  complexSource (phaseCut θ) i z*(if sq then (functionRow true h θ i z)^2
    else 2*functionRow true h θ i z*ell i θ z)

theorem slope_analytic (τ : ℂ) (i : Fin 13) : Differentiable ℂ (slopeDisk i τ) :=
  fun z => (signal_calculus i τ z).2.2.2.1.differentiableAt

theorem ell_analytic (τ : ℂ) (i : Fin 13) : Differentiable ℂ (ell i τ) := by
  have hv : Differentiable ℂ (velocityDisk i τ) := fun z =>
    (row_diff (h:=rowT) (phaseD τ) (dh:=rowD z) (fun k => first_T k z) i).differentiableAt
  have hn : Differentiable ℂ (nodeRate i τ) := by
    unfold nodeRate nodeOp;fun_prop
  have hs := slope_analytic τ i
  unfold ell
  fun_prop

theorem source_disk_test (ht : |θ-pinned| ≤ 0.000000035) (hm : Measurable h)
    (hh : ∀ y, |h y| ≤ 45) (sq : Bool) (i : Fin 13) :
    DiskBound (sourceTest sq h θ i) (analyticTest sq h θ i) 600000000000 where
  diff := by
    have hr : Differentiable ℂ (complexSource (phaseCut θ) i) := by
      unfold complexSource complexNode;fun_prop
    have hg := function_row_diff true hm hh θ i
    have he := ell_analytic θ i
    unfold analyticTest
    cases sq <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  bound := by
    intro z hz
    have hg : ‖functionRow true h θ i z‖ < 10^5 := complex_row_limit ht hh hz i true
    have hr := (physical_disk (ht.trans (by norm_num)) i).bound z hz
    have he := ell_limit (ht.trans (by norm_num)) hz i
    rw [analyticTest,norm_mul]
    refine le_trans (mul_le_mul hr ?_ (norm_nonneg _) (by norm_num)) (by norm_num :
      (60:ℝ)*(10^5)^2 ≤ 600000000000)
    split
    · rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) hg.le _
    · rw [norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hg.le (by norm_num : (0:ℝ) ≤ 2))
        he.le (norm_nonneg _) (by norm_num)).trans (by norm_num)
  agrees := by
    intro x _
    unfold analyticTest sourceTest
    rw [real_source,real_G]
    cases sq <;> simp [Complex.mul_re,Complex.mul_im,pow_two]

theorem quadrature_rows (ht : |θ-pinned| ≤ 0.000000035) (hm : Measurable h)
    (hh : ∀ y, |h y| ≤ 45) (sq : Bool) :
    ∑ i, |discreteW (sourceTest sq h θ i)-referenceW (sourceTest sq h θ i)| < 3/10^39 := by
  have hr := all_cells (source_disk_test ht hm hh sq) (by norm_num)
  exact (hr.1.trans_lt hr.2).trans (by norm_num)

theorem both_receivers (ht : |θ-pinned| ≤ 0.000000035) (sq : Bool) :
    (∑ i, |discreteW (sourceTest sq (fitted0 θ) θ i)-
       referenceW (sourceTest sq (fitted0 θ) θ i)|) < 3/10^39 ∧
    (∑ i, |discreteW (sourceTest sq (gridFit θ) θ i)-
       referenceW (sourceTest sq (gridFit θ) θ i)|) < 3/10^39 :=
  ⟨quadrature_rows ht (measurable_fit θ) (fitted_range ht) sq,
    quadrature_rows ht (measurable_grid θ) (grid_fit_range ht) sq⟩

end Wits.Gaussian.V13.FixedPath
