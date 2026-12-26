/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreWindowReceiver

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Link
open Parameters Search Reference V13 V13.FixedPath V13.Flow
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

open Rule
variable {θ : ℝ} {v : Fin 14 → ℝ} {A : ℝ → ℝ} {s : ℝ}

theorem physical_cost (he : represents θ v (onPath θ v A s) T)
    (ha : Admissible classical.source T (post (coreLaw.map T)))
    (hb : Admissible coreLaw T (post (coreLaw.map T))) :
    physicalF θ v A s = mass * J coreLaw 0.04 T (post (coreLaw.map T)) := by
  haveI := core_prob
  have hm := ha.sig
  let H := post (coreLaw.map T)
  have eq (y : ℝ) : weightedReceiver θ v A s y = H y :=
    posterior_formula hm he y
  have hv := he (fun x u => 0.04*(u-x)^2) (ha.effort.const_mul 0.04)
  have hw := weighted_int ha
  rw [physicalF,J,hv,integral_const_mul,(law_risk hb).2,mul_add,risk]
  congr 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(integrable_prod_iff' hw.aestronglyMeasurable).mp hw |>.1] with y hy
  rw [law_density hm,eq]
  simp_rw [gauss_eq]
  exact he (fun _ u => (u-H y)^2*gaussianPDFReal u 1 y) hy

theorem phase_stationary (θ : ℝ) :
    actualL θ 0 1 = phaseCost θ := by
  simp only [phaseCost,actualL,Flow.fitted,payment,estimation,Flow.best,receiver,
    linear,total,inside,Flow.density,zed,square,slab,effort,Flow.loss,left,right,cut,val,
    trialCells,lifted,Pi.zero_apply,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]

/-- The anchored value used by the two independent numerical proofs is identical. -/
theorem central_identity : phaseCost pinned = centralOpt := by
  rw [←phase_stationary,←join_cost pinned 0 anchorSignal,
    physical_cost represents_anchor (bounded_policy (choose_meas _ _) anchor_abs core_receiver)
      (core_admissible core_receiver),
    central_attained,core_j (core_admissible core_receiver)]
  rfl

theorem window_identity (he : ends θ v)
    (ha : Admissible classical.source T (post (coreLaw.map T)))
    (hb : Admissible coreLaw T (post (coreLaw.map T))) :
    finalCost θ v T = ∫ x in coreD, row 0.04 (R (post (coreLaw.map T))) x (T x) ∂classical.source := by
  haveI := core_prob
  rw [←final_identity,physical_cost (represents_final he T) ha hb,J_row hb,restricted]

end Wits.Gaussian.V14.Link
