/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowRowIntegral

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem pair_gap (C : ι → Cell) (f : ℝ → ℝ) (v q a z : ℝ) :
    gap C f v q a z = v+a*q-postAt C f a (v+a*q+z) := by
  rw [gap,(follow C f q (v+z) a).1,show v+z+a*q = v+a*q+z by ring]

theorem row_shift (C : ι → Cell) (f : ℝ → ℝ) (v q a K x : ℝ) :
    rowSlope K (postAt C f a) x (v+a*q) =
      K*(v+a*q-x) + ∫ z, rowI C f v q a z := by
  rw [rowSlope,←integral_add_left_eq_self _ (v+a*q)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [rowI,pair_gap,add_sub_cancel_left]

theorem charge_shift (C : ι → Cell) (f : ℝ → ℝ) (v q a K x : ℝ) :
    rowPrice K (postAt C f a) x (v+a*q) =
      K*(v+a*q-x)^2 + ∫ z, valueI C f v q a z := by
  rw [rowPrice,←integral_add_left_eq_self _ (v+a*q)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [valueI,pair_gap,add_sub_cancel_left]

theorem fixed_point [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ j, left (C j) t < right (C j) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K x v q : ℝ) :
    HasDerivAt (fun a => rowSlope K (postAt C f a) x (v+a*q))
      (K*q - ∫ z, rowII C f v q t z) t ∧
    HasDerivAt (fun a => rowPrice K (postAt C f a) x (v+a*q))
      (2*(K*(v+t*q-x)*q - ∫ z, valueII C f v q t z)) t := by
  have hv : HasDerivAt (fun a => v+a*q-x) q t := by
    simpa only [one_mul] using ((((hasDerivAt_id' t).mul_const q).const_add v).sub_const x)
  obtain ⟨h₁,h₂⟩ := integral_derivs hf hp hs hc v q
  simp_rw [row_shift,charge_shift]
  constructor
  · exact (hv.const_mul K).add h₁
  · convert (((hv.pow 2).const_mul K).add h₂) using 1
    ring

end Wits.Gaussian.V13.Flow
