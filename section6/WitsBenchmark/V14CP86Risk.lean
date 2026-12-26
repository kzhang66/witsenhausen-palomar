/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWCP86Cells
public import WitsBenchmark.V14CP86Floor

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Polish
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


theorem jump43 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.31)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) :
    4.3 < u-a-Saving.Near.rate q*q := by
  have ha : centerLo 0 ≤ a := by norm_num [centerLo];linarith only [hi.first]
  have h109 : node 109 ≤ q := by norm_num [node];linarith only [hq.1]
  have hV : R (p.fit T) u < ((31:ℕ):ℝ)/100 := by norm_num;linarith only [hr]
  have h35 : R (p.fit T) u < ((35:ℕ):ℝ)/100 := by norm_num;linarith only [hr]
  have hz := (High.jump0v35g3970 ht hp hk hi ho hc ha he hd h35 h109 hq.2).1
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have H {G J K E z w : ℕ} {xs : List ℕ} (h : Band 31 G J K E z w xs)
      (hj : node J ≤ q) (hb' : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
      ((G:ℝ)+(K:ℝ))/1000 < u-a := by
    apply project ht hp hk hi ho hc he hV h hj hb'
    unfold node at hj
    linarith only [hz,hj]
  by_cases hlo : q ≤ 3
  · rw [Saving.Near.rate,if_pos hlo]
    have h₀ := hb.2.2.2.2 ⟨by linarith only [ho.lower],hlo⟩
    rcases le_total q (node 119) with h|h119
    · have hm := H cells31j109 h109 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    have h : q ≤ node 120 := by norm_num [node];exact hlo
    · have hm := H cells31j119 h119 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
  rw [Saving.Near.rate,if_neg hlo]
  have h120 : node 120 ≤ q := by norm_num [node];linarith only [not_le.mp hlo]
  rcases le_total q (node 127) with h|h127
  · have hm := H cells31j120 h120 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 136) with h|h136
  · have hm := H cells31j127 h127 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 145) with h|h145
  · have hm := H cells31j136 h136 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 146) with h|h146
  · have hm := H cells31j145 h145 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  have hq₀ : 3.65 ≤ q := by norm_num [node] at h146;linarith only [h146]
  by_contra! hu
  have h₀ : 0 ≤ R (p.fit T) a := integral_nonneg fun _ => sq_nonneg _
  have h₂ : u-(a+q) ≤ 1.38 := by linarith only [hu,hq₀]
  have h₃ : 0 ≤ 1.38+(u-(a+q)) := by linarith only [hd,hq.2]
  have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.65 by norm_num) hq₀ 2
  linarith only [hc.low,h₀,hr,h₄,mul_nonneg (sub_nonneg.mpr h₂) h₃]

theorem jump42 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.35)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) :
    4.2 < u-a-Saving.Near.rate q*q := by
  have ha : centerLo 0 ≤ a := by norm_num [centerLo];linarith only [hi.first]
  have h109 : node 109 ≤ q := by norm_num [node];linarith only [hq.1]
  have hV : R (p.fit T) u < ((35:ℕ):ℝ)/100 := by norm_num;linarith only [hr]
  have h35 : R (p.fit T) u < ((35:ℕ):ℝ)/100 := by norm_num;linarith only [hr]
  have hz := (High.jump0v35g3970 ht hp hk hi ho hc ha he hd h35 h109 hq.2).1
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have H {G J K E z w : ℕ} {xs : List ℕ} (h : Band 35 G J K E z w xs)
      (hj : node J ≤ q) (hb' : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
      ((G:ℝ)+(K:ℝ))/1000 < u-a := by
    apply project ht hp hk hi ho hc he hV h hj hb'
    unfold node at hj
    linarith only [hz,hj]
  by_cases hlo : q ≤ 3
  · rw [Saving.Near.rate,if_pos hlo]
    have h₀ := hb.2.2.2.2 ⟨by linarith only [ho.lower],hlo⟩
    rcases le_total q (node 117) with h|h117
    · have hm := H cells35j109 h109 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    have h : q ≤ node 120 := by norm_num [node];exact hlo
    · have hm := H cells35j117 h117 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
  rw [Saving.Near.rate,if_neg hlo]
  have h120 : node 120 ≤ q := by norm_num [node];linarith only [not_le.mp hlo]
  rcases le_total q (node 122) with h|h122
  · have hm := H cells35j120 h120 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 125) with h|h125
  · have hm := H cells35j122 h122 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 130) with h|h130
  · have hm := H cells35j125 h125 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 136) with h|h136
  · have hm := H cells35j130 h130 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 142) with h|h142
  · have hm := H cells35j136 h136 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 146) with h|h146
  · have hm := H cells35j142 h142 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  have hq₀ : 3.65 ≤ q := by norm_num [node] at h146;linarith only [h146]
  by_contra! hu
  have h₀ : 0 ≤ R (p.fit T) a := integral_nonneg fun _ => sq_nonneg _
  have h₂ : u-(a+q) ≤ 1.28 := by linarith only [hu,hq₀]
  have h₃ : 0 ≤ 1.28+(u-(a+q)) := by linarith only [hd,hq.2]
  have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.65 by norm_num) hq₀ 2
  linarith only [hc.low,h₀,hr,h₄,mul_nonneg (sub_nonneg.mpr h₂) h₃]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Polish
