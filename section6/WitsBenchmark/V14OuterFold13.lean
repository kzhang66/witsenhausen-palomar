/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterSide13
public import WitsBenchmark.V14OuterWide13Family
public import WitsBenchmark.V14OuterLocal13Family

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Thirteen
variable {P : Cell → Polynomial} {t : ℝ} {a c : Cut → ℝ}
    {p : Parameters} {l h : Cell → ℝ} {T : ℝ → ℝ}

def Curvature (p : Parameters) (U T : ℝ → ℝ) : Prop :=
    ∀ α ∈ Icc (0:ℝ) 1,
    let φ := fun s => fittedJ (p.source.restrict (Icc (-49.4) 49.4)) 0.04 (along U T s)
    DifferentiableAt ℝ φ α ∧ DifferentiableAt ℝ (deriv φ) α ∧
      (1/2)*deriv (deriv φ) α ≥ 0.04*(∫ x in Icc (-49.4) 49.4, (T x-U x)^2 ∂p.source)

theorem from_family (hp : p.σ = 5) (hf : Family P t a) (hc : Moved c a)
    (hs : Candidate p c (centers P t) l h T) :
    Curvature p (piecewise P t a c) T := by
  intro α hα
  apply adaptive (B:=interval P t a c l h) hp (hf.cuts c hc) (trial_measurable _ _ _ _)
    hs.measurable _ _ _ (terminal_side hf hc hs) hα
  · intro i
    have hm : ∀ᵐ x ∂laws p c i, x ∈ Ioc (c i.castSucc) (c i.succ) :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [hm,hs.range i] with x hx ht
    refine ⟨⟨?_,?_⟩,ht⟩
    · change centers P t i + shift c a i - 0.17 ≤ piecewise P t a c x
      linarith only [(abs_lt.mp (trial_fit hf hc hx)).1]
    · change piecewise P t a c x ≤ centers P t i + shift c a i + 0.17
      linarith only [(abs_lt.mp (trial_fit hf hc hx)).2]
  · intro i
    have hi := hs.width i
    simp only [Window.short,interval,Input.W,design,pick,Bool.or_eq_true,beq_iff_eq]
    split <;> rename_i he <;> simp only [he,if_true,if_false] at hi <;>
      push_cast <;> constructor <;> linarith
  · exact fun i => ⟨envelope hf hc i,final_gap hf hs i⟩

theorem wide {θ : ℝ} (hp : p.σ = 5) (hθ : |θ-3.29462462351828166| ≤ 0.12)
    (hc : Moved c (fun i => Wide13.location i ((θ-3.29462462351828166)/0.16)))
    (hs : Candidate p c (centers Wide13.cells ((θ-3.29462462351828166)/0.16)) l h T) :
    Curvature p (piecewise Wide13.cells ((θ-3.29462462351828166)/0.16)
      (fun i => Wide13.location i ((θ-3.29462462351828166)/0.16)) c) T := by
  apply from_family hp (Wide13.family _) hc hs
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_le_iff₀ (by norm_num)]
  linarith

theorem local_arc {θ : ℝ} (hp : p.σ = 5) (hθ : |θ-3.29462462351828166| ≤ 0.003)
    (hc : Moved c (fun i => Local13.location i ((θ-3.29462462351828166)/0.004)))
    (hs : Candidate p c (centers Local13.cells ((θ-3.29462462351828166)/0.004)) l h T) :
    Curvature p (piecewise Local13.cells ((θ-3.29462462351828166)/0.004)
      (fun i => Local13.location i ((θ-3.29462462351828166)/0.004)) c) T := by
  apply from_family hp (Local13.family _) hc hs
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.004),div_le_iff₀ (by norm_num)]
  linarith

end Rows.Thirteen

end Wits.Gaussian.V14.Outer
