/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP53Boxes
public import WitsBenchmark.BWCP53Fresh

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near GateCount
set_option maxHeartbeats 22000000
set_option maxRecDepth 62000
set_option Elab.async false
variable {s b i j k r t z l u x h f n a m N d e K A X J B : ℕ}

def Far (a A b x h G : ℕ) : Prop :=
  ∀ {p : Parameters} {s i j k : ℕ} {y w : ℝ}, p.σ=5 → a ≤ s → s ≤ A → x ≤ j → j ≤ h →
    j+4 ≤ i → 620 ≤ spanGap i j → 27 ≤ k →
    Necessary p false s i j k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40) (shift b) (pad b) y w →
    G ≤ spanGap i j

variable {G : ℕ}

theorem far_clause (hl : l ≤ max (x+4) ((x+620)/5+1)) (hu : (h+G)/5 ≤ u)
    (hw : Calc.BackProof.Window B J b X K t)
    (h₁ : B ≤ a) (h₂ : A ≤ J) (h₃ : X ≤ x) (h₄ : h ≤ K)
    (hr : Against a x b t h l u 27) : Far a A b x h G := by
  intro p s i j k y w hp hs hS hj hJ hi hg hk hn
  by_contra hx
  obtain ⟨_,_,he⟩ := hw _ (h₁.trans hs) (hS.trans h₂) _ (h₃.trans hj) (hJ.trans h₄)
  unfold spanGap at hg hx
  exact hr hp hs hj hJ (by omega) (by omega) hk he hn

theorem far_x (h₁ : Far a A b x f G) (h₂ : Far a A b (f+1) h G) :
    Far a A b x h G := by
  intro p s i j k y w hp hs hS hj hJ hi hg hk hn
  rcases le_or_gt j f with h'|h'
  · exact h₁ hp hs hS hj h' hi hg hk hn
  exact h₂ hp hs hS h' hJ hi hg hk hn

theorem far_a (h₁ : Far a f b x h G) (h₂ : Far (f+1) A b x h G) :
    Far a A b x h G := by
  intro p s i j k y w hp hs hS hj hJ hi hg hk hn
  rcases le_or_gt s f with h'|h'
  · exact h₁ hp hs h' hj hJ hi hg hk hn
  exact h₂ hp h' hS hj hJ hi hg hk hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
