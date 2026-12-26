/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreWeights
public import WitsBenchmark.V14BridgeCoreWindowSplit

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference (classical)
open V13 V13.FixedPath V13.Flow Link ClassicalBounds Central
set_option maxHeartbeats 5800000
set_option maxRecDepth 16000
variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13} {T : ℝ → ℝ} {L : Fin 13 → ℝ}

theorem core_mid : mid = Reference.Rule.coreD := by
  ext y;change (¬ (49.4:ℝ) < |y|) ↔ _
  rw [not_lt,abs_le];rfl

theorem Box.on_cell (b : Box θ v) (hx : x ∈ Ioo (lo θ v i) (hi θ v i)) :
    x ∈ mid ∧ Arc.label θ v x = i := by
  have he := endpoint_pair θ b.first b.last
  have h0 : displaced θ v 0 ≤ x :=
    (b.ordered.monotone (Fin.zero_le i.castSucc)).trans hx.1.le
  have hN : x ≤ displaced θ v (Fin.last 13) :=
    hx.2.le.trans (b.ordered.monotone (Fin.le_last i.succ))
  have hm : x ∈ mid := by
    rw [core_mid]
    rw [he.1] at h0
    rw [he.2] at hN
    exact ⟨h0,hN⟩
  refine ⟨hm,?_⟩
  rw [Arc.label,b.interior_eq,same_displaced]
  let k := Arc.indexUpTo (displaced θ v) 12 (by decide) x
  have hk : x ∈ Icc (lo θ v k) (hi θ v k) := Arc.index_mem (displaced θ v) 12 (by decide) h0 hN
  change k = i
  apply le_antisymm
  · apply le_of_not_gt;intro ht
    have hh : i.succ ≤ k.castSucc := ht
    exact not_le_of_gt hx.2 ((b.ordered.monotone hh).trans hk.1)
  · apply le_of_not_gt;intro ht
    have hh : k.succ ≤ i.castSucc := ht
    exact not_le_of_gt hx.1 (hk.2.trans (b.ordered.monotone hh))

/-- Compare the unnormalised integral along the variational path to the
    signal error on the original Gaussian. The moving endpoints have zero
    mass and the rule at a shared endpoint is immaterial. -/
theorem w_agree (ht : T ∈ classical.canonical) (b : Box θ v)
    (ha : permitted θ v T L) :
    actualW θ v T = Arc.Wcost T θ v (Arc.label θ v) := by
  let e := Arc.residualD T θ v (Arc.label θ v)
  have hi : Integrable (fun x => e x ^ 2) classical.source :=
    (Arc.residual_regular ht θ v (Arc.index_meas _ _ _)).2
  have hm : (∫ x in Reference.Rule.coreD, e x^2 ∂classical.source) =
      ∫ x, e x^2 ∂classical.source := by
    rw [←core_mid,←integral_indicator mid_meas]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hh : x ∈ mid
    · rw [indicator_of_mem hh]
    · rw [indicator_of_notMem hh];simp [e,Arc.residualD,hh]
  have he := endpoint_pair θ b.first b.last
  have hp := (path_data b.small b.smallV ht.1.sig ha).1
  have ht' : travelSq θ v T =
      whole θ v (fun i x => (T x-raised θ v i x)^2) :=
    test_labels b.small b.smallV hp (F:=fun p => p.2^2) (by fun_prop)
  unfold actualW Arc.Wcost Reference.rms
  congr 1
  rw [ht',←hm,←whole_rule he hi]
  unfold whole
  refine Finset.sum_congr rfl fun j _ => ?_
  have hu := proper_interval b.small b.smallV j
  rw [intervalIntegral.integral_of_le hu.le,intervalIntegral.integral_of_le hu.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  obtain ⟨hm',hj⟩ := b.on_cell (i:=j) hy
  simp only [e,Arc.residualD,indicator_of_mem hm',hj,same_profile]

theorem cost_agree (ht : T ∈ classical.canonical) (b : Box θ v) :
    finalCost θ v T = Allocation.inside classical TwoPass.D T := by
  obtain ⟨_,hb,hc⟩ := window_admissible ht
  rw [←final_identity,physical_cost (represents_final (endpoint_pair θ b.first b.last) T) hb hc,
    Allocation.inside,show classical.k^2 = 0.04 by norm_num [classical]]
  rfl

end Wits.Gaussian.V14.Inward.Reach
