/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP77Moment
public import WitsBenchmark.V14CP76Half

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Drift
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


theorem gap46 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (ha : a ∈ Ico (13:ℝ) 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.29)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) :
    4.6 < u-a-Saving.Near.rate q*q ∧ 4.6 < u-leftSignal T (a+q) ∧
      1.72 < u-(a+q) := by
  have ha' : centerLo 12 ≤ a := by norm_num [centerLo];linarith only [ha.1]
  have hq' : node 109 ≤ q := by norm_num [node];linarith only [hq.1]
  have hz := (High.jump12v29g4500 ht hp hk hi ho hc ha' ha.2 hd
    (by norm_num;linarith only [hr]) hq' hq.2).1
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have H {J K E z w : ℕ} {xs : List ℕ} (h : Panel J K E z w xs)
      (hj : node J ≤ q) (hb' : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
      (4600+(K:ℝ))/1000 < u-a := by
    apply project ht hp hk hi ho hc ha' ha.2 hr h hj hb'
    unfold node at hj
    linarith only [hz,hj]
  have hg : 4.6 < u-a-Saving.Near.rate q*q := by
    by_cases h : q ≤ 3
    · rw [Saving.Near.rate,if_pos h]
      have hb0 := hb.2.2.2.2 ⟨by linarith only [ho.lower],h⟩
      have hm := H interval109 hq' (by norm_num;linarith only [h,hb0])
      push_cast at hm
      linarith only [hm,h]
    rw [Saving.Near.rate,if_neg h]
    have h120 : node 120 ≤ q := by norm_num [node];linarith only [not_le.mp h]
    rcases le_total q (node 122) with h|h122
    · have hm := H interval120 h120 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 124) with h|h124
    · have hm := H interval122 h122 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 127) with h|h127
    · have hm := H interval124 h124 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 130) with h|h130
    · have hm := H interval127 h127 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 134) with h|h134
    · have hm := H interval130 h130 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 139) with h|h139
    · have hm := H interval134 h134 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 144) with h|h144
    · have hm := H interval139 h139 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 150) with h|h150
    · have hm := H interval144 h144 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 153) with h|h153
    · have hm := H interval150 h150 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 156) with h|h156
    · have hm := H interval153 h153 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 160) with h|h160
    · have hm := H interval156 h156 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 164) with h|h164
    · have hm := H interval160 h160 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 169) with h|h169
    · have hm := H interval164 h164 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 174) with h|h174
    · have hm := H interval169 h169 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 180) with h|h180
    · have hm := H interval174 h174 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    rcases le_total q (node 182) with h|h182
    · have hm := H interval180 h180 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]

    norm_num [node] at h182
    linarith only [h182,hq.2]
  refine ⟨hg,hg.trans_le hc.gap,?_⟩
  by_contra! hu
  have h₀ : 0 ≤ R (p.fit T) a := integral_nonneg fun _ => sq_nonneg _
  have h₃ : 0 ≤ 1.72+(u-(a+q)) := by linarith only [hd,hq.2]
  rcases le_total q 3.59 with hl|hl
  · by_cases h : q ≤ 3
    · rw [Saving.Near.rate,if_pos h] at hg
      linarith only [h,hg,hu]
    rw [Saving.Near.rate,if_neg h] at hg
    linarith only [hl,hg,hu]
  have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.59 by norm_num) hl 2
  linarith only [hc.low,h₀,hr,h₄,mul_nonneg (sub_nonneg.mpr hu) h₃]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Drift
