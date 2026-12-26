/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathXTransfer
public import WitsBenchmark.V13EndPathWCostCheck

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}


variable {θ : ℝ}
def weightedField (θ : ℝ) (i : Fin 13) := weightedG (fitted0 θ) θ i

theorem weighted_cont (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    Continuous (weightedField θ i) := by
  have hs : Continuous (sourceW (phaseCut θ) i) := by
    unfold sourceW pointW sourceShape;fun_prop
  have hc := (function_row_diff true (measurable_fit θ) (fitted_range ht) θ i).continuous
  have he : Continuous (rowG (fitted0 θ) θ i) := by
    have hr := Complex.continuous_re.comp (hc.comp Complex.continuous_ofReal)
    simpa only [Function.comp_def,real_G,Complex.ofReal_re] using hr
  exact hs.sqrt.mul he

theorem weighted_square (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (t : ℝ) :
    weightedField θ i t ^ 2 = sourceTest true (fitted0 θ) θ i t := by
  have hp : 0 ≤ sourceW (phaseCut θ) i t :=
    mul_nonneg (div_nonneg (width_pos ht i).le (by norm_num)) (sourcePdf_pos _).le
  rw [weightedField,weightedG,mul_pow,Real.sq_sqrt hp]
  simp only [sourceTest,if_true]

theorem inner_total (ht : |θ-pinned| ≤ 0.000000035) :
    (∑ i, innerW (weightedField θ i)) = exactBody true θ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  exact intervalIntegral.integral_congr (fun t _ => weighted_square ht i t)

theorem each_total (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    wideW (weightedField θ i) ≤ 6.03*innerW (weightedField θ i)+8/10^36 := by
  exact near_poly_energy (a:=tcoeff (analyticG (fitted0 θ) θ i))
    (weighted_cont ht i) (fun _ hx => (weighted_error45 ht i hx).le)

theorem extended_total (ht : |θ-pinned| ≤ 0.000000035) :
    (∑ i, wideW (weightedField θ i)) ≤ 6.03*exactBody true θ + 13*(8/10^36) := by
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each_total ht i)).trans_eq ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,inner_total ht,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

end Wits.Gaussian.V13.FixedPath
