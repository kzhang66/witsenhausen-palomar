/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWCP79LiftTable_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}


variable {V : ℕ}


theorem jump12v29g4500 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (ha : centerLo 12 ≤ a) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < ((29:ℕ):ℝ)/100)
    (hq : node 109 ≤ q) (hu : q < 4.55) :
    4500/1000 < u-a-0.20*q ∧ 4500/1000 < u-leftSignal T (a+q) := by
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have H {J K D z w B : ℕ} {xs : List ℕ} (h : Panel 12 J K 29 D z w B xs) :=
    cross ht hp hk hi ho hc ha he hd hr h
  have hx : 4500/1000 < u-a-0.20*q := by
    rcases le_total q (node 114) with h|h114
    · have hb' := H jump12v29g4500_109 hq (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 120) with h|h120
    · have hb' := H jump12v29g4500_114 h114 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 128) with h|h128
    · have hb' := H jump12v29g4500_120 h120 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 138) with h|h138
    · have hb' := H jump12v29g4500_128 h128 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 150) with h|h150
    · have hb' := H jump12v29g4500_138 h138 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 164) with h|h164
    · have hb' := H jump12v29g4500_150 h150 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 180) with h|h180
    · have hb' := H jump12v29g4500_164 h164 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 182) with h|h182
    · have hb' := H jump12v29g4500_180 h180 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    norm_num [node] at h182
    linarith only [h182,hu]
  exact ⟨hx,by linarith only [hx,h₁]⟩
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
