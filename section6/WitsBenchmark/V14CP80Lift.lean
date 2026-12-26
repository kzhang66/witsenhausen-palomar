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


theorem jump0v29g4200 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (ha : centerLo 0 ≤ a) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < ((29:ℕ):ℝ)/100)
    (hq : node 109 ≤ q) (hu : q < 4.55) :
    4200/1000 < u-a-0.20*q ∧ 4200/1000 < u-leftSignal T (a+q) := by
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have H {J K D z w B : ℕ} {xs : List ℕ} (h : Panel 0 J K 29 D z w B xs) :=
    cross ht hp hk hi ho hc ha he hd hr h
  have hx : 4200/1000 < u-a-0.20*q := by
    rcases le_total q (node 114) with h|h114
    · have hb' := H jump0v29g4200_109 hq (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 121) with h|h121
    · have hb' := H jump0v29g4200_114 h114 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 129) with h|h129
    · have hb' := H jump0v29g4200_121 h121 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 139) with h|h139
    · have hb' := H jump0v29g4200_129 h129 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 151) with h|h151
    · have hb' := H jump0v29g4200_139 h139 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 165) with h|h165
    · have hb' := H jump0v29g4200_151 h151 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 180) with h|h180
    · have hb' := H jump0v29g4200_165 h165 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    rcases le_total q (node 182) with h|h182
    · have hb' := H jump0v29g4200_180 h180 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hb' h
      linarith only [hb',h]
    norm_num [node] at h182
    linarith only [h182,hu]
  exact ⟨hx,by linarith only [hx,h₁]⟩

theorem gap42 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (ha : a ∈ Ico (10:ℝ) 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.29)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) :
    4.2 < u-a-0.20*q ∧ 4.2 < u-leftSignal T (a+q) ∧
      1.48 < u-(a+q) := by
  have ha' : centerLo 0 ≤ a := by norm_num [centerLo];linarith only [ha.1]
  have hq' : node 109 ≤ q := by norm_num [node];linarith only [hq.1]
  obtain ⟨hg,hs⟩ := jump0v29g4200 ht hp hk hi ho hc ha' ha.2 hd
    (by norm_num;linarith only [hr]) hq' hq.2
  refine ⟨by linarith only [hg],by linarith only [hs],?_⟩
  by_contra! hu
  have h₀ : 0 ≤ R (p.fit T) a := integral_nonneg fun _ => sq_nonneg _
  have h₃ : 0 ≤ 1.48+(u-(a+q)) := by linarith only [hd,hq.2]
  rcases le_total q 3.4 with hl|hl
  · linarith only [hl,hg,hu]
  rcases le_total q 3.45 with hm|hm
  · have hpivot : Panel 0 136 690 29 4930 13292 5179 77 [4596,4829,4919,4951] := by decide +kernel
    have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
    simp only [sideValue,if_true] at hb
    have hd' := cross ht hp hk hi ho hc ha' ha.2 hd (by norm_num;linarith only [hr])
      hpivot (by norm_num [node];linarith only [hl])
      (by norm_num;linarith only [hb.2.2.2.1,hm])
    push_cast at hd'
    linarith only [hd',hm,hu]
  have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.45 by norm_num) hm 2
  linarith only [hc.low,h₀,hr,h₄,mul_nonneg (sub_nonneg.mpr hu) h₃]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.High
