/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40HarmMean

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Harm
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 35000000
set_option maxRecDepth 54000
set_option Elab.async false

open Saving.Near Saving.Hard.Price
open Calc (pt)
open Rows60Rapid (radius width rightRate leftRate rightCost
  price_order mean_order rate_left rate_right tail_price)
variable {q : Quote} {p : Parameters} {s i j k K r R d D a : ℕ}
variable {m L β ξ c y w : ℝ}
private theorem pt_le {a b : ℕ} (h : a ≤ b) : pt a ≤ pt b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

variable {u h C : ℕ}
def HarmStrict (q : Quote) (k r d a u h C : ℕ) : Prop :=
  1000000*k*q.l + 100000000*q.p +
    Saving.Hard.Price.scale*(200*q.j*(d+r+300)+2500*q.j^2+8*(a+10)*u+6500*C) <
  1000000*k*Saving.Hard.Price.scale + Saving.Hard.Price.scale*(200*q.j*h)

theorem harmScalar (hm : HarmStrict q k r d a u h C) :
    0 < (1-asDyadic q.l)*floorV k-asDyadic q.p-
      0.08*((q.j:ℝ)/40)*(pt d+0.025-(pt h-pt (r+275)))-
      0.04*((q.j:ℝ)/40)^2-(0.08*(pt a+0.01)*pt u+0.065*pt C) := by
  have hn := Nat.cast_lt (α:=ℝ) |>.mpr hm
  unfold asDyadic floorV pt
  norm_num [Saving.Hard.Price.scale] at hn
  push_cast
  linarith only [hn]

def HarmBand (q : Quote) (K r R d D a : ℕ) : Prop :=
  35 ≤ q.m ∧ 0 < r ∧ 400 ≤ d ∧ D+a ≤ 4400 ∧ q.k ≤ 47 ∧
  (1400 ≤ a ∨ 1300 ≤ a ∧ q.k ≤ 42 ∨ 1200 ≤ a ∧ q.k ≤ 38) ∧
  250000*(q.k+1)+25 ≤ 4160000 + a*(2*(d-400)+a) ∧
  HarmStrict q K R D a (leftRate r) (rightRate R) (rightCost r (d-400) a)

instance (q : Quote) (K r R d D a : ℕ) : Decidable (HarmBand q K r R d D a) := by
  unfold HarmBand HarmStrict
  infer_instance

theorem harmMean (hp : p.σ=5) (h : HarmBand q K r R d D a) {ρ δ : ℕ}
    (hr : r ≤ ρ) (hd : d ≤ δ) (hu : δ ≤ D) (hk : k ≤ q.k) :
    floorV k+0.01 ≤ 0.48 ∧ 0.4 ≤ pt δ ∧ Size (floorV k+0.01) (pt a) ∧
    floorV k+0.01 ≤ proxy (pt δ) (pt a)+0.1664 ∧
    Saving.Aupper p (pt ρ) (floorV k+0.01)
      (savedCeil false (floorV k+0.01) (pt δ) (costs (proxy (pt δ) (pt a)) (pt δ-0.4))) ≤
    0.08*(pt a+0.01)*pt (leftRate r)+0.065*pt (rightCost r (d-400) a) := by
  obtain ⟨_,hr₀,hd₀,hD,hK,ha,he,_⟩ := h
  have he' := Nat.cast_le (α:=ℝ) |>.mpr he
  have hv := Nat.cast_le (α:=ℝ) |>.mpr hk
  have hδ := pt_le hd
  have hd' : 0.4 ≤ pt δ := by
    have hx := pt_le (hd₀.trans hd)
    norm_num [pt] at hx ⊢
    exact hx
  have hV : floorV k+0.01 ≤ 0.48 := by
    have hx : (k:ℝ) ≤ 47 := by exact_mod_cast (hk.trans hK)
    unfold floorV
    linarith only [hx]
  have hS : Size (floorV k+0.01) (pt a) := by
    rcases ha with ha|⟨ha,hq⟩|⟨ha,hq⟩
    · exact Or.inl (by unfold pt; linarith only [show (1400:ℝ) ≤ a by exact_mod_cast ha])
    · refine Or.inr (Or.inl ⟨?_,?_⟩)
      · unfold pt
        linarith only [show (1300:ℝ) ≤ a by exact_mod_cast ha]
      have hx : (k:ℝ) ≤ 42 := by exact_mod_cast (hk.trans hq)
      unfold floorV
      linarith only [hx]
    refine Or.inr (Or.inr ⟨?_,?_⟩)
    · unfold pt
      linarith only [show (1200:ℝ) ≤ a by exact_mod_cast ha]
    have hx : (k:ℝ) ≤ 38 := by exact_mod_cast (hk.trans hq)
    unfold floorV
    linarith only [hx]
  have h₀ : 0 ≤ pt a := by unfold pt;positivity
  have h₁ : pt a ≤ 8 := by
    have hx := pt_le (show a ≤ 8000 by omega)
    norm_num [pt] at hx ⊢
    exact hx
  have h₂ : pt δ -0.4+pt a ≤ 4 := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr (show δ+a ≤ 4400 by omega)
    push_cast at hx
    unfold pt
    linarith only [hx]
  have h₃ : 50 ≤ d-400+a := by omega
  have h₄ : 0.05 ≤ pt (d-400)+pt a := by
    have hx := pt_le h₃
    rw [Calc.sum_val] at hx
    norm_num [pt] at hx ⊢
    exact hx
  have h₅ : pt (d-400) ≤ pt δ-0.4 := by
    rw [Calc.delta_val hd₀]
    norm_num [pt] at hδ ⊢
    linarith only [hδ]
  have hW : floorV k+0.01 ≤ proxy (pt δ) (pt a)+0.1664 := by
    push_cast at he'
    have hm := mul_le_mul_of_nonneg_right h₅ h₀
    unfold proxy price floorV
    unfold pt at hm ⊢
    linarith only [he',hv,hm]
  have hy := (mean_order hp (pt_le hr)).trans (rate_left hp hr₀)
  have hx := (price_order hp (pt_le hr) (sub_nonneg.mpr h₄)
    (by linarith only [h₅] : pt (d-400)+pt a-0.05 ≤ pt δ-0.4+pt a-0.05)).trans
    (tail_price hp hr₀ h₃)
  refine ⟨hV,hd',hS,hW,?_⟩
  have hA : 1.20 ≤ pt a := by unfold Size at hS; rcases hS with h|⟨h,_⟩|⟨h,_⟩ <;> linarith only [h]
  exact (shifted_average hp hA h₁ h₂ (by linarith only [h₄,h₅])
    hV hW (pt ρ)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hy (by positivity))
        (mul_le_mul_of_nonneg_left hx (by norm_num)))

theorem reject (hp : p.σ=5) (hq : Good q) (h : HarmBand q K r R d D a)
    (hg : 20*q.m ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hi : i ≤ 416)
    (hr₁ : r ≤ radius s j) (hr₂ : radius s j ≤ R)
    (hlo : d ≤ width i j) (hhi : width i j ≤ D)
    (hk₁ : K ≤ k) (hk : k ≤ q.k) :
    ¬Necessary p false s i j k m L β ξ c y w := by
  intro hn
  have hm := h.1
  obtain ⟨_,hi',_,_,hj',_⟩ := hn.indices
  have hg' : (q.m:ℝ)/10 ≤ gapFloor i j := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hg
    push_cast at hx
    apply le_trans _ (FineGate.Force.span_lower hi' hj')
    linarith only [hx]
  have h₁ : 3.5 ≤ gapFloor i j := by
    have hx : (35:ℝ) ≤ q.m := by exact_mod_cast hm
    linarith only [hx,hg']
  have h₂ : gapFloor i j ≤ 10.4 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    have hy : 0 ≤ slopeEdge j := by unfold slopeEdge Saving.Near.rate;split <;> norm_num
    have hz := mul_nonneg hy (show 0 ≤ Saving.Near.node j+0.025 by unfold Saving.Near.node;positivity)
    unfold gapFloor
    have hi'' : Saving.Near.node i ≤ 10.4 := by unfold Saving.Near.node;linarith only [hx]
    linarith only [hz,hi'']
  have h₃ : floorV k+0.01 ≤ ((q.k:ℝ)+1)/100 := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hk
    unfold floorV
    linarith only [hx]
  have h₅ : false = true → floorV k+0.01 ≤ 0.35 := by simp
  have hd₁ : 0 ≤ floorD i j := by
    unfold floorD Saving.Near.node
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by norm_num))
  have hd₂ : floorD i j+0.025 ≤ 32 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    unfold floorD Saving.Near.node
    linarith only [hx,Nat.cast_nonneg (α:=ℝ) j]
  have hd : floorD i j = pt (width i j) := by
    unfold floorD Saving.Near.node pt width
    rw [Nat.cast_mul,Nat.cast_sub hij]
    push_cast
    ring
  have hr : centerLo s+Saving.Near.node j=pt (radius s j) := by
    unfold centerLo Saving.Near.node pt radius
    push_cast
    ring
  have hr' : centerHi s+(Saving.Near.node j+0.025)=pt (radius s j+275) := by
    unfold centerHi centerLo Saving.Near.node pt radius
    push_cast
    ring
  obtain ⟨ht₁,ht₂,hb₁,hb₂,hb₃⟩ := allowed hq
  obtain ⟨H,W,hh₁,hh₂,hpay⟩ := paid hq hg' h₃
  obtain ⟨hV,hd₀,ha₀,hpr,hav⟩ := harmMean hp h hr₁ hlo hhi hk
  have hsaving := hn.saving hd₁ hd₂ h₅
  rw [hd,hr,hr'] at hsaving
  have hlim := (hsaving _ (usable hV hd₀ ha₀ hpr _)).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  have hu := mean_order hp (pt_le (Nat.add_le_add_right hr₂ 275))
  have hs := (sub_le_sub_left (rate_right hp R) 0)
  have hd₃ := pt_le hhi
  have hm₁ : pt (width i j)+0.025-(Calc.rate p (pt (radius s j+275))-pt (radius s j+275)) ≤
      pt D+0.025-(pt (rightRate R)-pt (R+275)) := by
    linarith only [hd₃,hu,hs]
  have ho := mul_le_mul_of_nonneg_left hm₁
    (show 0 ≤ 0.08*((q.j:ℝ)/40) by positivity)
  have hv := mul_le_mul_of_nonneg_left
    (show floorV K ≤ floorV k from div_le_div_of_nonneg_right (Nat.cast_le.mpr hk₁) (by norm_num))
    (sub_nonneg.mpr hb₃)
  unfold Calc.rate at ho
  linarith only [hlim,hav,ho,hpay,hv,harmScalar h.2.2.2.2.2.2.2]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Harm
