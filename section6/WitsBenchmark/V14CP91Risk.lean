/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP91Grid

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

theorem level51 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hd : 4.11 < u-a) (hr : R (p.fit T) u < 0.51)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) :
    3.700 < u-a-Saving.Near.rate q*q := by
  have h109 : node 109 ≤ q := by norm_num [node];linarith only [hq.1]
  have hV : R (p.fit T) u < ((51:ℕ):ℝ)/100 := by norm_num;linarith only [hr]
  have hb := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
  simp only [sideValue,if_true] at hb
  have h₁ := hb.2.2.2.1
  have hnn : 0 ≤ R (p.fit T) a := integral_nonneg fun _ => sq_nonneg _
  have H {A G J K E z w : ℕ} {xs : List ℕ} (h : Course A 51 G J K E z w xs)
      (hj : node J ≤ q) (hd' : (A:ℝ)/1000 ≤ u-a)
      (hb' : leftSignal T (a+q)-a ≤ (K:ℝ)/1000) :
      ((G:ℝ)+(K:ℝ))/1000 < u-a :=
    advance ht hp hk hi ho hc he hV h hj hb' hd'
  by_cases hlo : q ≤ 3
  · rw [Saving.Near.rate,if_pos hlo]
    have h₀ := hb.2.2.2.2 ⟨by linarith only [ho.lower],hlo⟩
    have h : q ≤ node 120 := by norm_num [node];exact hlo
    · have hm := H climb51j109 h109 (by push_cast;linarith only [hd])
          (by unfold node at h;push_cast at h ⊢;linarith only [h₀,h])
      unfold node at h
      push_cast at hm h
      linarith only [hm,h]
  rw [Saving.Near.rate,if_neg hlo]
  have h120 : node 120 ≤ q := by norm_num [node];linarith only [not_le.mp hlo]
  rcases le_total q (node 133) with h|h133
  · have hm := H climb51j120 h120 (by push_cast;linarith only [hd])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 148) with h|h148
  · have hm := H climb51j133 h133 (by push_cast;linarith only [hd])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  rcases le_total q (node 162) with h|h162
  · have hm := H climb51j148 h148 (by push_cast;linarith only [hd])
        (by unfold node at h;push_cast at h ⊢;linarith only [h₁,h])
    unfold node at h
    push_cast at hm h
    linarith only [hm,h]
  have hq₀ : 4.050 ≤ q := by norm_num [node] at h162;linarith only [h162]
  by_contra! hu
  by_cases ht' : q ≤ 4.41
  · have h₂ : u-(a+q) ≤ 0.460 := by linarith only [hu,hq₀]
    have h₃ : 0 ≤ 0.460+(u-(a+q)) := by linarith only [hd,ht']
    have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 4.050 by norm_num) hq₀ 2
    linarith only [hc.low,hnn,hr,h₄,mul_nonneg (sub_nonneg.mpr h₂) h₃]
  have hq₁ := (not_le.mp ht').le
  have h₂ : u-(a+q) ≤ 0.45 := by linarith only [hu,hq₁]
  have h₃ : 0 ≤ 0.45+(u-(a+q)) := by linarith only [hd,hq.2]
  have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ 4.41 by norm_num) hq₁ 2
  linarith only [hc.low,hnn,hr,h₄,mul_nonneg (sub_nonneg.mpr h₂) h₃]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Polish.Plus
