/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterE22Continued

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Central Parameters Rows Rows.Thirteen Local13
variable {p : Parameters} {θ x : ℝ} {c : Cut → ℝ} {T h : ℝ → ℝ}

theorem anchor_distance (p : Parameters) (θ : ℝ) (c : Cut → ℝ) :
    MemLp (fun x => anchorSignal θ c x-continued θ c x) 2 p.source := by
  simp only [continued,sub_sub_cancel]
  exact correction_lp p.source θ c

theorem lift_distance (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.003) (hc : Moved c (refcut θ))
    (ht : Admissible (p.source.restrict (Icc (-49.4) 49.4)) T h) :
    norm p 49.4 (continued θ c) T ≤ |norm p 49.4 (anchorSignal θ c) T|+2.8*V p θ c := by
  have hi := (signal_moment p.source_moment.1.integrableOn ht).1
  have hh := (memLp_two_iff_integrable_sq ht.sig.aestronglyMeasurable).mpr hi
  have hl := Tail.rms_triangle (μ:=p.source.restrict (Icc (-49.4) 49.4))
    (f:=T) (g:=anchorSignal θ c) (h:=continued θ c) (hh.sub ((anchor_lp p θ c).restrict _))
    ((anchor_distance p θ c).restrict _)
  refine hl.trans (add_le_add (le_abs_self _) ?_)
  simp only [continued,sub_sub_cancel]
  exact Real.sqrt_le_iff.mpr ⟨by unfold V;positivity,lift_cost hp hθ hc⟩

def innerError (p : Parameters) (T : ℝ → ℝ) (θ : ℝ) (c : Cut → ℝ) :=
  Real.sqrt (∫ x in Ioc (c 1) (c 12), (T x - continued θ c x)^2 ∂p.source)

theorem interior_transfer (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.003) (hc : Moved c (refcut θ))
    (ht : Admissible (p.source.restrict (Icc (-49.4) 49.4)) (stopped T 48.5) h) :
    innerError p T θ c ≤ |rowError p T θ c 48.5|+2.8*V p θ c := by
  have hi := (signal_moment p.source_moment.1.integrableOn ht).1
  have hh := (memLp_two_iff_integrable_sq ht.sig.aestronglyMeasurable).mpr hi
  have hc' : MemLp (continued θ c) 2 p.source :=
    (anchor_lp p θ c).sub (correction_lp _ θ c)
  have he : IntegrableOn (fun x => (stopped T 48.5 x - continued θ c x)^2)
      (Icc (-49.4) 49.4) p.source := (hh.sub (hc'.restrict _)).integrable_sq
  have hd := final_coordinates ((family (small_argument hθ)).cuts c hc)
  have hs : Ioc (c 1) (c 12) ⊆ Icc (-49.4) 49.4 := fun x hx =>
    ⟨by linarith only [hd.1.2,hx.1],by linarith only [hd.2.2,hx.2]⟩
  refine le_trans ?_ (lift_distance hp hθ hc ht)
  apply Real.sqrt_le_sqrt
  refine le_trans (le_of_eq ?_) (setIntegral_mono_set he (.of_forall fun _ =>
    sq_nonneg _) (Eventually.of_forall hs))
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  change (T x-continued θ c x)^2 = (stopped T 48.5 x-continued θ c x)^2
  rw [stop_kept _ ⟨by linarith only [hd.1.2,hx.1],by linarith only [hd.2.2,hx.2]⟩]
end Debit

end Wits.Gaussian.V14.Outer
