/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapCrossError
public import WitsBenchmark.V14OuterGapCrossScore
public import WitsBenchmark.V14OuterGapCrossIntegral
public import WitsBenchmark.V14OuterTraces13

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Cross

variable {p : Parameters} {r s d v : ℝ} {R L A B j k : ℕ} {T : ℝ → ℝ}

theorem scale (ha : 350 ≤ A) (hb : A ≤ B) (hj : j+60 ≤ A) :
    3 ≤ tick (A-50) ∧ tick (A-50)+0.5 ≤ tick B ∧
      tick (A-50) = tick A-0.5 ∧ tick j + 0.1 ≤ tick (A-50) := by
  have hh : (350:ℝ) ≤ A := by exact_mod_cast ha
  have hi : (A:ℝ) ≤ B := by exact_mod_cast hb
  have hk : (j:ℝ)+60 ≤ A := by exact_mod_cast hj
  unfold tick
  rw [Nat.cast_sub (by omega : 50 ≤ A)]
  push_cast
  constructor
  · linarith
  refine ⟨by linarith,by ring,by linarith⟩

theorem node (hp : p.σ = 5) (hs : 3.25 ≤ s) (hr : 39.76 ≤ r)
    (hx : tick R ≤ r) (ht : tick L ≤ s)
    (h : Before p T r (r+s) v (d-0.5)) (hd : d ∈ Icc (tick A) (tick B))
    (ha : 350 ≤ A) (hb : A ≤ B) (hj : j+60 ≤ A) (k : ℕ) :
    Node R L A B j k (post (p.source.map T)) v := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr inferInstance
  obtain ⟨hg,hh,he,hu⟩ := scale ha hb hj
  have hf := force_bound (by linarith : 0 < tick (A-50)) hp hs hr hx ht B j
  intro z hz hz'
  refine le_trans (trace_error h hg hh (by linarith only [he,hd.1]) (by linarith only [hd.2])
    le_rfl hu hz' (val_nonneg _) hf.1 hf.2) ?_
  exact sub_le_sub_left (post_mono _ (sub_le_sub_left hz.1 v)) v

theorem sum_cost (h : Before p T r (r+s) v (d-0.5)) {n c : ℕ}
    (he : ∀ i : ℕ, i < n → Node R L A B (c+i*k) k (post (p.source.map T)) v) :
    val (costSum R L A B c k n) ≤ Wits.Gaussian.R (post (p.source.map T)) v := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr inferInstance
  have hf : Integrable (fun y => y^2) (p.source.map T) :=
    (integrable_map_measure (by apply Continuous.aestronglyMeasurable;fun_prop)
      h.measurable.aemeasurable).mpr h.finite
  have hi := R_integrable (post_cont _) (Real.sqrt_nonneg _) (post_growth hf) v
  apply le_trans (sum_terms (post_cont _) he)
  apply le_trans _ (setIntegral_le_integral hi (s:=Ioc (-tick (c+n*k)) (-tick c))
    (.of_forall fun _ => sq_nonneg _))
  rw [intervalIntegral.integral_of_le (neg_le_neg (tick_mono (by omega))),
    ←integral_indicator measurableSet_Ioc,←integral_indicator measurableSet_Ioc,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with z
  simp only [integrand,smul_eq_mul,indicator]
  split <;> simp

end Cross
end Gap

end Wits.Gaussian.V14.Outer
