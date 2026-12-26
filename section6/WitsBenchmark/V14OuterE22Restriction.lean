/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterE22Floor_M
public import WitsBenchmark.V14OuterTransition
public import Wits.RemoteReflect

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Central Parameters Rows.Thirteen Local13
variable {p : Parameters} {T h : ℝ → ℝ} {θ z a b : ℝ} {c : Cut → ℝ}

theorem anchor_lp (p : Parameters) (θ : ℝ) (c : Cut → ℝ) :
    MemLp (anchorSignal θ c) 2 p.source := by
  unfold anchorSignal Rows.Thirteen.piecewise
  refine memLp_finsetSum _ ?_
  intro i _
  apply (memLp_indicator_iff_restrict (μ:=p.source) (measurableSet_Ioc (a:=c i.castSucc) (b:=c i.succ)).nullMeasurableSet).mpr
  have hc : Continuous (fun x => localPoly cells (argument θ) (refcut θ) i x + shift c (refcut θ) i) := by
    apply Continuous.add _ continuous_const
    exact (Rows.Thirteen.trial_cont (cells i) (argument θ)).comp (show Continuous (fun x => 2*(x-refcut θ i.castSucc)/
      (refcut θ i.succ-refcut θ i.castSucc)-1) by fun_prop)
  exact (memLp_two_iff_integrable_sq hc.measurable.aestronglyMeasurable).mpr
    ((hc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)

theorem admissible_norm (ht : Admissible (p.source.restrict (Icc (-49.4) 49.4)) T h)
    (θ : ℝ) (c : Cut → ℝ) :
    IntegrableOn (fun x => (T x-anchorSignal θ c x)^2) (Icc (-49.4) 49.4) p.source := by
  have hi := (signal_moment p.source_moment.1.integrableOn ht).1
  have hh := (memLp_two_iff_integrable_sq ht.sig.aestronglyMeasurable).mpr hi
  exact (hh.sub ((anchor_lp p θ c).restrict _)).integrable_sq

def orient (alt : Bool) (T : ℝ → ℝ) : ℝ → ℝ := if alt then T else Rows.leftward T
def position (alt : Bool) (c : Cut → ℝ) : ℝ := if alt then c 12 else -c 1
def translate (alt : Bool) (θ : ℝ) (c : Cut → ℝ) :=
  if alt then shift c (refcut θ) 12 else -shift c (refcut θ) 0

theorem orient_bound {U : ℝ → ℝ} (ht : Measurable T) (hu : Measurable U)
    (hi : IntegrableOn (fun x => (T x-U x)^2) (Icc (-49.4) 49.4) p.source)
    (alt : Bool) (ha : -49.4 ≤ a) (hb : b ≤ 49.4) :
    (∫ x in Ioc a b, (orient alt T x-orient alt U x)^2 ∂p.source) ≤ (norm p 49.4 U T)^2 := by
  letI : NullSingletonClass p.source := ⟨fun z => gaussianReal_absolutelyContinuous 0
    p.Vpos (measure_singleton z)⟩
  rw [norm_sq,setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  cases alt
  · have he : p.source.map (fun x => -x) = p.source := Remote.reflect_map _
    have hs : (fun x : ℝ => -x) ⁻¹' Ioo (-b) (-a) = Ioo a b := by
      ext x
      simp [and_comm]
    have hh := setIntegral_map (μ:=p.source) (g:=fun x => -x)
      (s:=Ioo (-b) (-a)) measurableSet_Ioo
      (((ht.sub hu).pow_const 2).aestronglyMeasurable) measurable_neg.aemeasurable
    rw [he,hs] at hh
    refine le_trans ?_ (setIntegral_mono_set hi (.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (show Ioo (-b) (-a) ⊆ Icc (-49.4) 49.4 from
        fun _ h => ⟨by linarith only [hb,h.1],by linarith only [ha,h.2]⟩)))
    refine le_trans (le_of_eq ?_) hh.symm.le
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x _
    change (-T (-x)- -U (-x))^2 = (T (-x)-U (-x))^2
    ring
  exact setIntegral_mono_set hi (.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall (show Ioo a b ⊆ Icc (-49.4) 49.4 from
      fun _ h => ⟨ha.trans h.1.le,h.2.le.trans hb⟩))
end Debit

end Wits.Gaussian.V14.Outer
