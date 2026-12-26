/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterTraces12
public import WitsBenchmark.V14OuterRetained13
public import WitsBenchmark.Switches

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
variable {p : Parameters} {L : ℝ} {U T : ℝ → ℝ}

def path (p : Parameters) (L : ℝ) (U T : ℝ → ℝ) (a : ℝ) :=
  fittedJ (p.source.restrict (Icc (-L) L)) 0.04 (along U T a)

def norm (p : Parameters) (L : ℝ) (U T : ℝ → ℝ) :=
  Real.sqrt (∫ x in Icc (-L) L, (T x-U x)^2 ∂p.source)

theorem norm_sq (p : Parameters) (L : ℝ) (U T : ℝ → ℝ) :
    (norm p L U T)^2 = ∫ x in Icc (-L) L, (T x-U x)^2 ∂p.source :=
  Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

def Curved (p : Parameters) (L : ℝ) (U T : ℝ → ℝ) :=
  Variation.Curvature (path p L U T) (0.08*(norm p L U T)^2)

theorem twelve (h : Rows.Twelve.Curvature p U T) : Curved p 44 U T := by
  intro a ha
  obtain ⟨h₁,h₂,h₃⟩ := h a ha
  refine ⟨h₁,h₂,?_⟩
  rw [norm_sq]
  unfold path
  linarith only [h₃]

theorem thirteen (h : Rows.Thirteen.Curvature p U T) : Curved p 49.4 U T := by
  intro a ha
  obtain ⟨h₁,h₂,h₃⟩ := h a ha
  refine ⟨h₁,h₂,?_⟩
  rw [norm_sq]
  unfold path
  linarith only [h₃]

structure Gram (p : Parameters) (L : ℝ) (U T : ℝ → ℝ) (j u v V A dc ζ : ℝ) : Prop where
  forms : ∃ B M g : ℝ, g^2 ≤ M ∧ 0.020*u^2+0.063*v^2 ≤ B-M/(0.04-0.008) ∧
    j+B-5.6*A*V-dc*ζ*V ≤ path p L U T 0 ∧ -2*(A+g)*norm p L U T ≤ deriv (path p L U T) 0

variable {j I u v V A dc ζ η β δ ε : ℝ}

theorem lower (h : Curved p L U T) (hg : Gram p L U T j u v V A dc ζ) :
    j+0.020*u^2+0.063*v^2+0.008*(norm p L U T)^2-5.6*A*V-2*A*norm p L U T-dc*ζ*V ≤
      fittedJ (p.source.restrict (Icc (-L) L)) 0.04 T := by
  obtain ⟨_,_,_,hg',hb,hl,hs⟩ := hg.forms
  have h₁ := Variation.moving_gram h (by norm_num : (0.008:ℝ) < 0.04) hg' hb hl hs
  rw [path,show along U T 1 = T by ext; simp [along]] at h₁
  exact h₁

theorem energy (h : Curved p L U T) (hg : Gram p L U T j u v V A dc ζ)
    (he : V^2 = u^2+v^2) (ha : A^2 = η^2+2.3*β^2*V)
    (hε : 4920*η^2+(11316*β^2+dc*ζ)^2/0.004 ≤ ε)
    (hu : fittedJ (p.source.restrict (Icc (-L) L)) 0.04 T ≤ p.optimum+δ) :
    I-p.optimum+Switches.energy u v (norm p L U T) ≤ I-j+ε+δ := by
  have hl := lower h hg
  let W := norm p L U T
  change I-p.optimum+Switches.energy u v W ≤ _
  unfold Switches.energy W
  ring_nf at hε
  linarith only [he,ha,hε,hu,hl,sq_nonneg (0.002*V-2.8*A),
    sq_nonneg (0.001*norm p L U T-A),sq_nonneg (0.002*V-(11316*β^2+dc*ζ))]

end Debit

end Wits.Gaussian.V14.Outer
