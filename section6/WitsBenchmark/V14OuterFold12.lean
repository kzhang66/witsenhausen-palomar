/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterSignal12

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Twelve

def Curvature (p : Parameters) (U T : ℝ → ℝ) : Prop :=
  ∀ α ∈ Icc (0:ℝ) 1,
    let φ := fun s => fittedJ (p.source.restrict (Icc (-44) 44)) 0.04 (along U T s)
    DifferentiableAt ℝ φ α ∧ DifferentiableAt ℝ (deriv φ) α ∧
      (1/2)*deriv (deriv φ) α ≥ 0.04*(∫ z in Icc (-44) 44, (T z-U z)^2 ∂p.source)

theorem arc {p : Parameters} {θ : ℝ} {c : Cut → ℝ} {T : ℝ → ℝ} {l h : Cell → ℝ}
    (hp : p.σ = 5) (hθ : 0 ≤ θ) (he : θ ≤ 3.356)
    (hc : Moved c (2*θ/3.29462462351828166-1))
    (hs : Candidate p c (2*θ/3.29462462351828166-1) l h T) (n : Panel) :
    Curvature p (piecewise n c (2*θ/3.29462462351828166-1)) T := by
  intro α hα
  let x := 2*θ/3.29462462351828166-1
  obtain ⟨f,s,hf,hr,ht⟩ := regions x
  have hx := phase_ellipse hθ he
  have hd := actual_cuts hx ht hc hr
  refine adaptive (B:=interval n c x l h) hp hd hf (trial_measurable _ _ _) hs.measurable
    ?_ (narrow n hs) (fun i => ⟨first_gap hx ht hr hc n i,final_gap hx ht hr hc hf hs i⟩) hα
  intro i
  have hm : ∀ᵐ z ∂laws p c i, z ∈ Ioc (c i.castSucc) (c i.succ) :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [hm,hs.range i] with z hz hu
  refine ⟨?_,hu⟩
  have hi : |localPoly x i z-Arc.value i x| < envelope i := radius_fit hθ he hc hz
  simp only [interval,piecewise_eq hd hz]
  dsimp only [x] at hi ⊢
  constructor <;> linarith only [(abs_lt.mp hi).1,(abs_lt.mp hi).2]

end Rows.Twelve

end Wits.Gaussian.V14.Outer
