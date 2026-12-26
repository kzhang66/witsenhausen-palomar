/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP89Proof
public import WitsBenchmark.V14CP87Risk

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Polish.Plus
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

theorem jump40 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.44)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) :
    4.0 < u-a-Saving.Near.rate q*q := by
  have h109 : node 109 ≤ q := by norm_num [node];linarith only [hq.1]
  have hV : R (p.fit T) u < ((44:ℕ):ℝ)/100 := by norm_num;linarith only [hr]
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have hnn : 0 ≤ R (p.fit T) a := integral_nonneg fun _ => sq_nonneg _
  have H {A G J K E z w : ℕ} {xs : List ℕ} (h : Course A 44 G J K E z w xs)
      (hj : node J ≤ q) (hd' : (A:ℝ)/1000 ≤ u-a)
      (hb' : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
      ((G:ℝ)+(K:ℝ))/1000 < u-a :=
    advance ht hp hk hi ho hc he hV h hj hb' hd'
  have hbase := Polish.jump39 ht hp hk hi ho hc he hd hr hq
  by_cases hlo : q ≤ 3
  · rw [Saving.Near.rate,if_pos hlo] at hbase ⊢
    have h₀ := hb.2.2.2.2 ⟨by linarith only [ho.lower],hlo⟩
    rcases le_total q (node 114) with h|h114
    · have hm := H leaf109 h109
          (by unfold node at h109;push_cast at h109 ⊢;linarith only [hbase,h109])
          (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    have h : q ≤ node 120 := by norm_num [node];exact hlo
    · have hm := H leaf114 h114
          (by unfold node at h114;push_cast at h114 ⊢;linarith only [hbase,h114])
          (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
  rw [Saving.Near.rate,if_neg hlo] at hbase ⊢
  have h120 : node 120 ≤ q := by norm_num [node];linarith only [not_le.mp hlo]
  rcases le_total q (node 121) with h|h121
  · have hm := H leaf120 h120
        (by unfold node at h120;push_cast at h120 ⊢;linarith only [hbase,h120])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 123) with h|h123
  · have hm := H leaf121 h121
        (by unfold node at h121;push_cast at h121 ⊢;linarith only [hbase,h121])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 125) with h|h125
  · have hm := H leaf123 h123
        (by unfold node at h123;push_cast at h123 ⊢;linarith only [hbase,h123])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 127) with h|h127
  · have hm := H leaf125 h125
        (by unfold node at h125;push_cast at h125 ⊢;linarith only [hbase,h125])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 129) with h|h129
  · have hm := H leaf127 h127
        (by unfold node at h127;push_cast at h127 ⊢;linarith only [hbase,h127])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 132) with h|h132
  · have hm := H leaf129 h129
        (by unfold node at h129;push_cast at h129 ⊢;linarith only [hbase,h129])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 135) with h|h135
  · have hm := H leaf132 h132
        (by unfold node at h132;push_cast at h132 ⊢;linarith only [hbase,h132])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 138) with h|h138
  · have hm := H leaf135 h135
        (by unfold node at h135;push_cast at h135 ⊢;linarith only [hbase,h135])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 142) with h|h142
  · have hm := H leaf138 h138
        (by unfold node at h138;push_cast at h138 ⊢;linarith only [hbase,h138])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 146) with h|h146
  · have hm := H leaf142 h142
        (by unfold node at h142;push_cast at h142 ⊢;linarith only [hbase,h142])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 151) with h|h151
  · have hm := H leaf146 h146
        (by unfold node at h146;push_cast at h146 ⊢;linarith only [hbase,h146])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 154) with h|h154
  · have hm := H leaf151 h151
        (by unfold node at h151;push_cast at h151 ⊢;linarith only [hbase,h151])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  have hq₀ : 3.85 ≤ q := by norm_num [node] at h154;linarith only [h154]
  by_contra! hu
  have h₂ : u-(a+q) ≤ 0.92 := by linarith only [hu,hq₀]
  have h₃ : 0 ≤ 0.92+(u-(a+q)) := by linarith only [hd,hq.2]
  have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.85 by norm_num) hq₀ 2
  linarith only [hc.low,hnn,hr,h₄,mul_nonneg (sub_nonneg.mpr h₂) h₃]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Polish.Plus
