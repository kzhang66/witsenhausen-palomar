/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWCP83Bands
public import WitsBenchmark.V14CP80Lift

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Refine
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 180000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b l h z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

variable {B w t D : ℕ}


variable {V : ℕ}

variable {E : ℕ}


variable {G : ℕ}


theorem early44 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.29)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) :
    (q ≤ 3 → 4.4 < u-a-0.18*q ∧ 4.4 < u-leftSignal T (a+q)) ∧
    4.3 < u-a-Saving.Near.rate q*q ∧ 4.3 < u-leftSignal T (a+q) ∧
    1.5 < u-(a+q) := by
  have ha : centerLo 0 ≤ a := by norm_num [centerLo];linarith only [hi.first]
  have hq' : node 109 ≤ q := by norm_num [node];linarith only [hq.1]
  have hV : R (p.fit T) u < ((29:ℕ):ℝ)/100 := by norm_num;linarith only [hr]
  have hz := (High.jump0v29g4200 ht hp hk hi ho hc ha he hd hV hq' hq.2).1
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have H {G J K E z w : ℕ} {xs : List ℕ} (h : Band 0 29 G J K E z w xs)
      (hj : node J ≤ q) (hb' : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
      ((G:ℝ)+(K:ℝ))/1000 < u-a := by
    apply project ht hp hk hi ho hc ha he hV h hj hb'
    unfold node at hj
    linarith only [hz,hj]
  have hlow : q ≤ 3 → 4.4 < u-a-0.18*q ∧ 4.4 < u-leftSignal T (a+q) := by
    intro hlo
    have h₀ := hb.2.2.2.2 ⟨by linarith only [ho.lower],hlo⟩
    rcases le_total q (node 111) with h|h111
    · have hm := H cells109 hq' (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      constructor <;> linarith only [hm,h,h₀]
    rcases le_total q (node 114) with h|h114
    · have hm := H cells111 h111 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      constructor <;> linarith only [hm,h,h₀]
    rcases le_total q (node 118) with h|h118
    · have hm := H cells114 h114 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      constructor <;> linarith only [hm,h,h₀]
    have h : q ≤ node 120 := by norm_num [node];exact hlo
    · have hm := H cells118 h118 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      constructor <;> linarith only [hm,h,h₀]

  have hg : 4.3 < u-a-Saving.Near.rate q*q := by
    by_cases hlo : q ≤ 3
    · rw [Saving.Near.rate,if_pos hlo]
      linarith only [(hlow hlo).1]
    rw [Saving.Near.rate,if_neg hlo]
    have h120 : node 120 ≤ q := by norm_num [node];linarith only [not_le.mp hlo]
    rcases le_total q (node 127) with h|h127
    · have hm := H cells120 h120 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 136) with h|h136
    · have hm := H cells127 h127 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 146) with h|h146
    · have hm := H cells136 h136 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 158) with h|h158
    · have hm := H cells146 h146 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 171) with h|h171
    · have hm := H cells158 h158 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 182) with h|h182
    · have hm := H cells171 h171 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]

    norm_num [node] at h182
    linarith only [h182,hq.2]
  refine ⟨hlow,hg,hg.trans_le hc.gap,?_⟩
  by_contra! hu
  have h₀ : 0 ≤ R (p.fit T) a := integral_nonneg fun _ => sq_nonneg _
  have h₃ : 0 ≤ 1.5+(u-(a+q)) := by linarith only [hd,hq.2]
  rcases le_total q 3.5 with hl|hl
  · by_cases h : q ≤ 3
    · linarith only [(hlow h).1,h,hu]
    rw [Saving.Near.rate,if_neg h] at hg
    linarith only [hl,hg,hu]
  have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.5 by norm_num) hl 2
  linarith only [hc.low,h₀,hr,h₄,mul_nonneg (sub_nonneg.mpr hu) h₃]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Refine
