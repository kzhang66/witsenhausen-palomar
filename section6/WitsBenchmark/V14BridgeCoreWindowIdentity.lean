/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeV14AnchorPolicies
public import WitsBenchmark.V14BridgeSixOffBand

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Link
open Parameters Search Reference V13 V13.FixedPath V13.Flow
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

open Rule Central
variable {θ : ℝ} {v : Fin 14 → ℝ}

def ends (θ : ℝ) (v : Fin 14 → ℝ) :=
  displaced θ v 0 = -49.4 ∧ displaced θ v (Fin.last 13) = 49.4

theorem at_pinned : ends pinned 0 := by
  unfold ends displaced
  simp only [Pi.zero_apply,add_zero,switch_zero]
  norm_num [cutRef,cutZ,FixedPath.arcScale,Fin.last,Matrix.cons_val]

theorem pdf_eq (x : ℝ) : sourcePdf x = dens classical x := by
  rw [Wits.Gaussian.V14.density_identity,show classical.σ = 5 by rfl,sourcePdf,sourceShape,unitFactor,
    mul_inv_rev,div_eq_mul_inv,neg_div]
  norm_num
  ring

theorem join_intervals {f : ℝ → ℝ} (hi : Integrable f)
    (L : Fin 14 → ℝ) :
    (∑ j : Fin 13, ∫ x in L j.castSucc..L j.succ, f x) =
      ∫ x in (L 0)..L (Fin.last 13), f x := by
  let G := fun i : Fin 14 => ∫ x in (0:ℝ)..L i, f x
  have eq (i j : Fin 14) : (∫ x in L i..L j,f x) = G j - G i := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable
  have h := (Fin.sum_univ_succ G).symm.trans (Fin.sum_univ_castSucc G)
  simp only [eq,Finset.sum_sub_distrib]
  linarith

theorem whole_rule (he : ends θ v) (hi : Integrable F classical.source) :
    whole θ v (fun _ x => F x) = ∫ x in coreD, F x ∂classical.source := by
  have h := (Gain.to_density hi).1
  unfold whole
  simp_rw [pdf_eq]
  rw [join_intervals h,he.1,he.2,intervalIntegral.integral_of_le (by norm_num),
    ←integral_Icc_eq_integral_Ioc]
  have hs : MeasurableSet coreD := measurableSet_Icc
  change (∫ x in coreD, dens classical x*F x) = _
  rw [←integral_indicator hs,←integral_indicator hs,←(Gain.to_density (hi.indicator hs)).2]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ coreD <;> simp [hx]

theorem whole_ae {g : Fin 13 → ℝ → ℝ} (hi : Integrable F classical.source)
    (hg : ∀ i : Fin 13, ∀ x ∈ Ioo (phaseCut pinned i.castSucc) (phaseCut pinned i.succ),
      g i x = F x) :
    whole pinned 0 g = ∫ x in coreD, F x ∂classical.source := by
  rw [←whole_rule at_pinned hi]
  unfold whole
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := proper_interval (θ:=pinned) (v:=0) (by norm_num) (by intro;norm_num) i
  rw [intervalIntegral.integral_of_le hp.le,intervalIntegral.integral_of_le hp.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp only
  rw [hg i x (by simpa only [displaced,Pi.zero_apply,add_zero] using hx)]

end Wits.Gaussian.V14.Link
