/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWCP87Proof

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

theorem jump41 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.38)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) :
    4.1 < u-a-Saving.Near.rate q*q := by
  have h109 : node 109 ≤ q := by norm_num [node];linarith only [hq.1]
  have hV : R (p.fit T) u < ((38:ℕ):ℝ)/100 := by norm_num;linarith only [hr]
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have hnn : 0 ≤ R (p.fit T) a := integral_nonneg fun _ => sq_nonneg _
  have H {A G J K E z w : ℕ} {xs : List ℕ} (h : Course A 38 G J K E z w xs)
      (hj : node J ≤ q) (hd' : (A:ℝ)/1000 ≤ u-a)
      (hb' : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
      ((G:ℝ)+(K:ℝ))/1000 < u-a :=
    advance ht hp hk hi ho hc he hV h hj hb' hd'
  have h4110 : ((4110:ℕ):ℝ)/1000 ≤ u-a := by push_cast;linarith only [hd]
  by_cases hlo : q ≤ 3
  · rw [Saving.Near.rate,if_pos hlo]
    have h₀ := hb.2.2.2.2 ⟨by linarith only [ho.lower],hlo⟩
    rcases le_total q (node 119) with h|h119
    · have hm := H anchor38j109 h109 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    have h : q ≤ node 120 := by norm_num [node];exact hlo
    · have hm := H anchor38j119 h119 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
  rw [Saving.Near.rate,if_neg hlo]
  have h120 : node 120 ≤ q := by norm_num [node];linarith only [not_le.mp hlo]
  rcases le_total q (node 124) with h|h124
  · have hm := H anchor38j120 h120 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 130) with h|h130
  · have hm := H anchor38j124 h124 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 135) with h|h135
  · have hm := H anchor38j130 h130 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 140) with h|h140
  · have hm := H anchor38j135 h135 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 144) with h|h144
  · have hm := H anchor38j140 h140 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 148) with h|h148
  · have hm := H anchor38j144 h144 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  have hq₀ : 3.700 ≤ q := by norm_num [node] at h148;linarith only [h148]
  by_contra! hu
  have h₂ : u-(a+q) ≤ 1.140 := by linarith only [hu,hq₀]
  have h₃ : 0 ≤ 1.140+(u-(a+q)) := by linarith only [hd,hq.2]
  have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.700 by norm_num) hq₀ 2
  linarith only [hc.low,hnn,hr,h₄,mul_nonneg (sub_nonneg.mpr h₂) h₃]
theorem jump40 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.42)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) :
    4.0 < u-a-Saving.Near.rate q*q := by
  have h109 : node 109 ≤ q := by norm_num [node];linarith only [hq.1]
  have hV : R (p.fit T) u < ((42:ℕ):ℝ)/100 := by norm_num;linarith only [hr]
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have hnn : 0 ≤ R (p.fit T) a := integral_nonneg fun _ => sq_nonneg _
  have H {A G J K E z w : ℕ} {xs : List ℕ} (h : Course A 42 G J K E z w xs)
      (hj : node J ≤ q) (hd' : (A:ℝ)/1000 ≤ u-a)
      (hb' : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
      ((G:ℝ)+(K:ℝ))/1000 < u-a :=
    advance ht hp hk hi ho hc he hV h hj hb' hd'
  have h4110 : ((4110:ℕ):ℝ)/1000 ≤ u-a := by push_cast;linarith only [hd]
  by_cases hlo : q ≤ 3
  · rw [Saving.Near.rate,if_pos hlo]
    have h₀ := hb.2.2.2.2 ⟨by linarith only [ho.lower],hlo⟩
    rcases le_total q (node 116) with h|h116
    · have hm := H anchor42j109 h109 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    have h : q ≤ node 120 := by norm_num [node];exact hlo
    · have hm := H anchor42j116 h116 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
  rw [Saving.Near.rate,if_neg hlo]
  have h120 : node 120 ≤ q := by norm_num [node];linarith only [not_le.mp hlo]
  rcases le_total q (node 122) with h|h122
  · have hm := H anchor42j120 h120 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 125) with h|h125
  · have hm := H anchor42j122 h122 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 129) with h|h129
  · have hm := H anchor42j125 h125 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 133) with h|h133
  · have hm := H anchor42j129 h129 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 137) with h|h137
  · have hm := H anchor42j133 h133 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 140) with h|h140
  · have hm := H anchor42j137 h137 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 143) with h|h143
  · have hm := H anchor42j140 h140 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 146) with h|h146
  · have hm := H anchor42j143 h143 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 148) with h|h148
  · have hm := H anchor42j146 h146 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  have h4200 : ((4200:ℕ):ℝ)/1000 ≤ u-a := by
    have hq₀ : 3.700 ≤ q := by norm_num [node] at h148;linarith only [h148]
    by_contra! h
    push_cast at h
    have hl : 0 ≤ 0.5+(u-(a+q)) := by linarith only [hd,hq.2]
    have hu : 0 ≤ 0.5-(u-(a+q)) := by linarith only [h,hq₀]
    have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.700 by norm_num) hq₀ 2
    linarith only [hc.low,hnn,hr,hsq,mul_nonneg hu hl]
  rcases le_total q (node 151) with h|h151
  · have hm := H anchor42j148 h148 h4200 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 152) with h|h152
  · have hm := H anchor42j151 h151 h4200 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  have hq₀ : 3.800 ≤ q := by norm_num [node] at h152;linarith only [h152]
  by_contra! hu
  have h₂ : u-(a+q) ≤ 0.960 := by linarith only [hu,hq₀]
  have h₃ : 0 ≤ 0.960+(u-(a+q)) := by linarith only [hd,hq.2]
  have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.800 by norm_num) hq₀ 2
  linarith only [hc.low,hnn,hr,h₄,mul_nonneg (sub_nonneg.mpr h₂) h₃]
theorem jump39 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.44)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) :
    3.9 < u-a-Saving.Near.rate q*q := by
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
  have h4110 : ((4110:ℕ):ℝ)/1000 ≤ u-a := by push_cast;linarith only [hd]
  by_cases hlo : q ≤ 3
  · rw [Saving.Near.rate,if_pos hlo]
    have h₀ := hb.2.2.2.2 ⟨by linarith only [ho.lower],hlo⟩
    rcases le_total q (node 119) with h|h119
    · have hm := H anchor44j109 h109 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
    have h : q ≤ node 120 := by norm_num [node];exact hlo
    · have hm := H anchor44j119 h119 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
  rw [Saving.Near.rate,if_neg hlo]
  have h120 : node 120 ≤ q := by norm_num [node];linarith only [not_le.mp hlo]
  rcases le_total q (node 129) with h|h129
  · have hm := H anchor44j120 h120 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 139) with h|h139
  · have hm := H anchor44j129 h129 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 148) with h|h148
  · have hm := H anchor44j139 h139 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 150) with h|h150
  · have hm := H anchor44j148 h148 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  have h4200 : ((4200:ℕ):ℝ)/1000 ≤ u-a := by
    have hq₀ : 3.750 ≤ q := by norm_num [node] at h150;linarith only [h150]
    by_contra! h
    push_cast at h
    have hl : 0 ≤ 0.5+(u-(a+q)) := by linarith only [hd,hq.2]
    have hu : 0 ≤ 0.5-(u-(a+q)) := by linarith only [h,hq₀]
    have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.750 by norm_num) hq₀ 2
    linarith only [hc.low,hnn,hr,hsq,mul_nonneg hu hl]
  rcases le_total q (node 154) with h|h154
  · have hm := H anchor44j150 h150 h4200 (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  have hq₀ : 3.850 ≤ q := by norm_num [node] at h154;linarith only [h154]
  by_contra! hu
  have h₂ : u-(a+q) ≤ 0.820 := by linarith only [hu,hq₀]
  have h₃ : 0 ≤ 0.820+(u-(a+q)) := by linarith only [hd,hq.2]
  have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.850 by norm_num) hq₀ 2
  linarith only [hc.low,hnn,hr,h₄,mul_nonneg (sub_nonneg.mpr h₂) h₃]
theorem jump41early (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.40)
    (hq : q ∈ Icc (2.775:ℝ) 3) :
    4.1 < u-a-Saving.Near.rate q*q := by
  have h111 : node 111 ≤ q := by norm_num [node];linarith only [hq.1]
  have hV : R (p.fit T) u < ((40:ℕ):ℝ)/100 := by norm_num;linarith only [hr]
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have H {A G J K E z w : ℕ} {xs : List ℕ} (h : Course A 40 G J K E z w xs)
      (hj : node J ≤ q) (hd' : (A:ℝ)/1000 ≤ u-a)
      (hb' : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
      ((G:ℝ)+(K:ℝ))/1000 < u-a :=
    advance ht hp hk hi ho hc he hV h hj hb' hd'
  have h4110 : ((4110:ℕ):ℝ)/1000 ≤ u-a := by push_cast;linarith only [hd]
  rw [Saving.Near.rate,if_pos hq.2]
  have h₀ := hb.2.2.2.2 ⟨by linarith only [ho.lower],hq.2⟩
  rcases le_total q (node 112) with h|h112
  · have hm := H anchor40j111 h111 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 114) with h|h114
  · have hm := H anchor40j112 h112 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 117) with h|h117
  · have hm := H anchor40j114 h114 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  have h : q ≤ node 120 := by norm_num [node];exact hq.2
  · have hm := H anchor40j117 h117 h4110 (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Polish
