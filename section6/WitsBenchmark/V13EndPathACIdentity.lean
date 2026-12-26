/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathACTrunc_M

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

theorem body60_cont (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) : Continuous (body60 θ i) :=
  (Complex.continuous_re.comp (cBodyRow_continuous (disk_real ht) i)).congr
    (fun x => cBodyRow_real ht i x)

theorem truncForce_identity (ht : |θ-pinned| ≤ 0.004) :
    truncForce θ = (∑ i, referenceW (body60 θ i)) + ∑ k, seam60 θ k := by
  have hi (i : Fin 13) : (cBody i θ).re = referenceW (body60 θ i) := by
    simp only [cBody,phase_re (cBodyRow_continuous (disk_real ht) i),cBodyRow_real ht,referenceW]
  simp only [truncForce,cForce,Complex.add_re,Complex.re_sum,hi,cSeam_real ht]

theorem costEnd_cut (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) :
    |costEnd false θ i x-cutRow60 θ i x| ≤ 1/10^42 := by
  have hu := (original_geometry ht (near_node ht i he).1).2.1.1
  exact (real_trunc (measurable_fit θ) (fitted_range ht) (hu.le.trans (by norm_num)) false x).le

theorem seam_cut_error (ht : |θ-pinned| ≤ 0.000000035) (k : Fin 12) :
    |costTerm false false θ k-seam60 θ k| ≤ 1/10^42 := by
  have hc : |costJump false θ k-jump60 θ k| ≤ 2/10^42 := by
    rw [costJump,jump60,sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add
      (costEnd_cut ht k.castSucc (x:=seam θ k) (Or.inr rfl))
      (costEnd_cut ht k.succ (x:=seam θ k) (Or.inl rfl))).trans (by norm_num))
  simp only [costTerm,seam60,Bool.false_eq_true,if_false,←mul_sub,abs_mul,
    abs_of_pos (sourcePdf_pos _)]
  exact (mul_le_mul (source_upper _) (mul_le_mul (seam_speed ht k).2.le hc
    (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)).trans (by norm_num)

end Wits.Gaussian.V13.FixedPath
