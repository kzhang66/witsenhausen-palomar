/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40LowLedger

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40LowCost
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price Calc.Rows60RayCap
open Calc (pt)
open Rows60Rapid (radius width leftRate rightRate rate_left rate_right mean_order price_order)
set_option maxHeartbeats 25000000
set_option maxRecDepth 45000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k K r R d D u h C E : ℕ}
variable {m L β ξ c y w : ℝ}

def firstCost (r : ℕ) := thousand (Calc.charge r r)+1
def lastCost (r : ℕ) := thousand (Calc.charge r (r+2450))+1

def Strict (q : Quote) (k r d u h C E : ℕ) : Prop :=
  1000000*k*q.l + 100000000*q.p +
    Saving.Hard.Price.scale*(200*q.j*(d+r+300)+2500*q.j^2+80*u+
      1600*E+2500+4000*C) <
  1000000*k*Saving.Hard.Price.scale + Saving.Hard.Price.scale*(200*q.j*h)

def Region (q : Quote) (K r R D : ℕ) : Prop :=
  35 ≤ q.m ∧ 0 < r ∧
  Strict q K R (25*D) (leftRate r) (rightRate R) (lastCost r) (firstCost r)

instance (q : Quote) (K r R D : ℕ) : Decidable (Region q K r R D) := by
  unfold Region Strict
  infer_instance

private theorem pt_mono {a b : ℕ} (h : a ≤ b) : pt a ≤ pt b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem first_cost (hp : p.σ=5) (hr : 0 < r) :
    rightEffort p (pt r) 0 ≤ pt (firstCost r) :=
  (Calc.charge_upper hp hr le_rfl (add_zero (pt r))).trans (round_up _).le

theorem scalar (hm : Strict q k r d u h C E) :
    0 < (1-asDyadic q.l)*floorV k-asDyadic q.p-
      0.08*((q.j:ℝ)/40)*(pt d+0.025-(pt h-pt (r+275)))-
      0.04*((q.j:ℝ)/40)^2-
      (0.0008*pt u+0.016*pt E+0.000025+0.04*pt C) := by
  have hn := Nat.cast_lt (α:=ℝ) |>.mpr hm
  unfold asDyadic floorV pt
  norm_num [Saving.Hard.Price.scale] at hn
  push_cast
  linarith only [hn]

theorem last_cost (hp : p.σ=5) (hr : 0 < r) :
    rightEffort p (pt r) 2.45 ≤ pt (lastCost r) :=
  (Calc.charge_upper hp hr (Nat.le_add_right r 2450)
    (show pt r+2.45=pt (r+2450) by unfold pt;push_cast;ring)).trans (round_up _).le

theorem uniform (hp : p.σ=5) (hr : 0 < r) (hR : r ≤ R)
    (hd : 95 ≤ d) (hk : k < 30) :
    Saving.Aupper p (pt R) (((k:ℝ)+1)/100) (savedCeil false (((k:ℝ)+1)/100)
      ((d:ℝ)/40) ledger) ≤
      0.0008*pt (leftRate r)+0.016*pt (firstCost r)+0.000025+
        0.04*pt (lastCost r) := by
  have hy := (mean_order hp (pt_mono hR)).trans (rate_left hp hr)
  have he := (price_order hp (pt_mono hR) le_rfl le_rfl).trans (first_cost hp hr)
  have hx := (price_order hp (pt_mono hR) (by norm_num : (0:ℝ) ≤ 2.45) le_rfl).trans
    (last_cost hp hr)
  exact (average hp hd hk (pt R)).trans
    (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hy (by norm_num))
      (mul_le_mul_of_nonneg_left he (by norm_num)))
      le_rfl) (mul_le_mul_of_nonneg_left hx (by norm_num)))

theorem reject (hp : p.σ=5) (hq : Good q) (h : Region q K r R D)
    (hg : 20*q.m ≤ FineGate.Force.spanGap i j) (hij : j+2 ≤ i) (hi : i ≤ 416)
    (hr₁ : r ≤ radius s j) (hr₂ : radius s j ≤ R)
    (hlo : 95 ≤ i-j) (hhi : i-j ≤ D)
    (hk₁ : K ≤ k) (hk : k ≤ q.k) (hpr : k < 30) :
    ¬Necessary p false s i j k m L β ξ c y w := by
  intro hn
  obtain ⟨hm,hr₀,ht⟩ := h
  have hij' : j ≤ i := by omega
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
    have hz := mul_nonneg hy (show 0 ≤ node j+0.025 by unfold node;positivity)
    unfold gapFloor
    have hi'' : node i ≤ 10.4 := by unfold node;linarith only [hx]
    linarith only [hz,hi'']
  have h₃ : floorV k+0.01 ≤ ((q.k:ℝ)+1)/100 := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hk
    unfold floorV
    linarith only [hx]
  have h₅ : false = true → floorV k+0.01 ≤ 0.35 := by simp
  have hd₁ : 0 ≤ floorD i j := by
    unfold floorD node
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij') (by norm_num))
  have hd₂ : floorD i j+0.025 ≤ 32 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    unfold floorD node
    linarith only [hx,Nat.cast_nonneg (α:=ℝ) j]
  have hd : floorD i j = ((i-j:ℕ):ℝ)/40 := by
    unfold floorD node
    rw [Nat.cast_sub hij']
    ring
  have he : ((i-j:ℕ):ℝ)/40 = pt (width i j) := by
    unfold pt width
    push_cast
    ring
  have hf : floorV k+0.01 = ((k:ℝ)+1)/100 := by unfold floorV;ring
  have hr : centerLo s+node j=pt (radius s j) := by
    unfold centerLo node pt radius
    push_cast
    ring
  have hr' : centerHi s+(node j+0.025)=pt (radius s j+275) := by
    unfold centerHi centerLo node pt radius
    push_cast
    ring
  obtain ⟨ht₁,ht₂,hb₁,hb₂,hb₃⟩ := allowed hq
  obtain ⟨H,W,hh₁,hh₂,hpay⟩ := paid hq hg' h₃
  have hs := hn.saving hd₁ hd₂ h₅
  rw [hd,hf] at hs
  rw [hf] at hh₂
  have hlim := (hs _ (usable hlo hpr _)).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hr,hr'] at hlim
  have hav := uniform hp hr₀ hr₁ hlo hpr
  rw [he] at hav hlim
  have hu := mean_order hp (pt_mono (Nat.add_le_add_right hr₂ 275))
  have hs' := sub_le_sub_left (rate_right hp R) 0
  have hd₃ : pt (width i j) ≤ pt (25*D) := pt_mono (Nat.mul_le_mul_left 25 hhi)
  have hm₁ : pt (width i j)+0.025-(Calc.rate p (pt (radius s j+275))-pt (radius s j+275)) ≤
      pt (25*D)+0.025-(pt (rightRate R)-pt (R+275)) := by
    linarith only [hd₃,hu,hs']
  have ho := mul_le_mul_of_nonneg_left hm₁
    (show 0 ≤ 0.08*((q.j:ℝ)/40) by positivity)
  have hv := mul_le_mul_of_nonneg_left
    (show floorV K ≤ floorV k from div_le_div_of_nonneg_right (Nat.cast_le.mpr hk₁) (by norm_num))
    (sub_nonneg.mpr hb₃)
  unfold Calc.rate at ho
  linarith only [hlim,hav,ho,hpay,hv,scalar ht]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40LowCost
