/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP94Depot033_T
public import WitsBenchmark.BP_V14CP94Depot033_M

@[expose] public section

/- V14NewAtlasMint9022Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint9022
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_684_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint9022
end

/- V14NewAtlasMint5323Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5323
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_690_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5323
end

/- V14NewAtlasMintJ -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem p94_691_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def mint4922 : Quote := ⟨49,22,14,2375018299490104832,139743637281090964,621,384,56,197843557387134304256⟩
theorem mint4922_ok : Good mint4922 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_691_use_entries (q:=mint4922) (h:=580) (by decide +kernel) Acc.Mint4922.trialOK_here Acc.Mint4922.pricing⟩


def mint4923 : Quote := ⟨49,23,16,2259726149029420032,131805495017074103,641,363,60,117035417677800275968⟩
theorem mint4923_ok : Good mint4923 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_691_use_entries (q:=mint4923) (h:=600) (by decide +kernel) Acc.Mint4923.trialOK_here Acc.Mint4923.pricing⟩


def mint5022 : Quote := ⟨50,22,14,2375018299490104832,127371969328614109,620,379,56,174596326590449942528⟩
theorem mint5022_ok : Good mint5022 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_691_use_entries (q:=mint5022) (h:=580) (by decide +kernel) Acc.Mint5022.trialOK_here Acc.Mint5022.pricing⟩


def mint9022 : Quote := ⟨90,22,7,2951479051793528320,25442595728775499,493,399,34,287860677435803860992⟩
theorem mint9022_ok : Good mint9022 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_691_use_entries (q:=mint9022) (h:=470) (by decide +kernel) Acc.Mint9022.trialOK_here Acc.Mint9022.pricing⟩


def mint5323 : Quote := ⟨53,23,14,2375018299490104832,104303550266913713,618,368,56,132618502495620923392⟩
theorem mint5323_ok : Good mint5323 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_691_use_entries (q:=mint5323) (h:=580) (by decide +kernel) Acc.Mint5323.trialOK_here Acc.Mint5323.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasMint4726Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4726
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_697_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4726
end

/- V14NewAtlasMint4823Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4823
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_703_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4823
end

/- V14NewAtlasMintK -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
set_option Elab.async false
private theorem p94_704_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def mint4726 : Quote := ⟨47,26,21,1798557547186681344,198736280154418085,653,372,62,146566112156880683008⟩
theorem mint4726_ok : Good mint4726 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_704_use_entries (q:=mint4726) (h:=610) (by decide +kernel) Acc.Mint4726.trialOK_here Acc.Mint4726.pricing⟩


def mint4823 : Quote := ⟨48,23,18,2029141848108050688,156720528953677412,642,368,60,132618502495620923392⟩
theorem mint4823_ok : Good mint4823 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_704_use_entries (q:=mint4823) (h:=600) (by decide +kernel) Acc.Mint4823.trialOK_here Acc.Mint4823.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end

/- V14NewAtlasRebateSlice -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
open Rapid (radius width rightRate rightCost tail_price rate_right)
open Calc.RayCap (thousand round_up)
set_option maxHeartbeats 15000000
set_option maxRecDepth 26000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k r d a b u h C E : ℕ} {next : Bool}




open Rapid (mean_order price_order)
variable {K R D : ℕ} {m L β ξ c y w : ℝ}
theorem reject_slice (hp : p.σ=5) (hq : Good q) (h : Region q K r R d D)
    (hg : 20*q.m ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hi : i < j+225)
    (hr₁ : r ≤ Rapid.radius s j) (hr₂ : Rapid.radius s j ≤ R)
    (hlo : d ≤ width i j) (hhi : width i j ≤ D)
    (hk₁ : K ≤ k) (hk : k ≤ q.k) (hk' : k ≤ 22) :
    ¬Necessary p true s i j k m L β ξ c y w := by
  intro hn
  have hm := h.1
  obtain ⟨_,hi',_,_,hj',hk₀⟩ := hn.indices
  have hg' : (q.m:ℝ)/10 ≤ gapFloor i j := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hg
    push_cast at hx
    apply le_trans _ (FineGate.Force.span_lower hi' hj')
    linarith only [hx]
  have h₁ : 3.5 ≤ gapFloor i j := by
    have hx : (35:ℝ) ≤ q.m := by exact_mod_cast hm
    linarith only [hx,hg']
  have h₂ : gapFloor i j ≤ 10.4 := by
    have hx : (i:ℝ) ≤ j+224 := by exact_mod_cast (show i ≤ j+224 by omega)
    have hy : (j:ℝ) ≤ 229 := by exact_mod_cast hj'
    unfold gapFloor slopeEdge Saving.Near.rate node
    split <;> linarith only [hx,hy,Nat.cast_nonneg (α:=ℝ) j]
  have h₃ : floorV k+0.01 ≤ ((q.k:ℝ)+1)/100 := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hk
    unfold floorV
    linarith only [hx]
  have h₄ : floorV k+0.01 ≤ 0.23 := by
    have hx : (k:ℝ) ≤ 22 := by exact_mod_cast hk'
    unfold floorV
    linarith only [hx]
  have h₅ : true = true → floorV k+0.01 ≤ 0.35 :=
    fun _ => h₄.trans (by norm_num)
  have hd₁ : 0 ≤ floorD i j := by
    unfold floorD node
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by norm_num))
  have hd₂ : floorD i j+0.025 ≤ 32 := by
    have hx : (i:ℝ) ≤ j+224 := by exact_mod_cast (show i ≤ j+224 by omega)
    unfold floorD node
    linarith only [hx,Nat.cast_nonneg (α:=ℝ) j]
  have hd : floorD i j = pt (width i j) := by
    unfold floorD node pt width
    rw [Nat.cast_mul,Nat.cast_sub hij]
    push_cast
    ring
  have hr : centerLo s+node j=pt (Rapid.radius s j) := by
    unfold centerLo node pt radius
    push_cast
    ring
  have hr' : centerHi s+(node j+0.025)=pt (Rapid.radius s j+275) := by
    unfold centerHi centerLo node pt radius
    push_cast
    ring
  obtain ⟨ht₁,ht₂,hb₁,hb₂,hb₃⟩ := allowed hq
  obtain ⟨H,W,hh₁,hh₂,hpay⟩ := paid hq hg' h₃
  have hlim := (hn.saving hd₁ hd₂ h₅ _ (ready h₄ _)).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hd,hr,hr'] at hlim
  have hav := regional_mean hp h hr₁ hlo h₄
  have hh : pt (Rapid.radius s j+275) ≤ pt (R+275) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_right hr₂ 275)) (by norm_num)
  have hu := mean_order hp hh
  have hs := (sub_le_sub_left (rate_right hp R) 0)
  have hd₃ : pt (width i j) ≤ pt D := div_le_div_of_nonneg_right (Nat.cast_le.mpr hhi) (by norm_num)
  have hm₁ : pt (width i j)+0.025-(Calc.rate p (pt (Rapid.radius s j+275))-pt (Rapid.radius s j+275)) ≤
      pt D+0.025-(pt (rightRate R)-pt (R+275)) := by
    linarith only [hd₃,hu,hs]
  have ho := mul_le_mul_of_nonneg_left hm₁
    (show 0 ≤ 0.08*((q.j:ℝ)/40) by positivity)
  have hv := mul_le_mul_of_nonneg_left
    (show floorV K ≤ floorV k from div_le_div_of_nonneg_right (Nat.cast_le.mpr hk₁) (by norm_num))
    (sub_nonneg.mpr hb₃)
  unfold Calc.rate at ho
  linarith only [hlim,hav,ho,hpay,hv,scalar h.2.2.2]



open FineGate.Force (spanGap)

theorem offset_le (hh : priceGate i j k) (hj : j ≤ i) (hk : 22 ≤ k) : i ≤ 2*j := by
  have h : 400*(k:ℤ)+(if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j)^2 else ((i:ℤ)-j+1)^2) <
      8800+((j:ℤ)+1)^2 := hh.2.1
  rw [if_pos (by omega : 0 ≤ (i:ℤ)-j)] at h
  by_contra! he
  have hx := pow_le_pow_left₀ (show (0:ℤ) ≤ j+1 by omega) (show (j:ℤ)+1 ≤ (i:ℤ)-j by omega) 2
  omega

def Clear (r R d D f F M : ℕ) : Prop :=
  ∀ {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ},
  p.σ=5 → j ≤ i → i < j+225 → 22 ≤ k → k ≤ 22 →
  M ≤ spanGap i j → r ≤ Rapid.radius s j → Rapid.radius s j ≤ R →
  d ≤ i-j → i-j ≤ D → f ≤ k → k ≤ F → ¬Necessary p true s i j k m L β ξ c y w

variable {f F M t : ℕ}
theorem cover (hq : Good q) (hl : Region q f r R (25*d) (25*D))
    (hg : 20*q.m ≤ max M (9*d-1)) (hk : F ≤ q.k) : Clear r R d D f F M := by
  intro p s i j k m L β ξ c y w hp hj hi hv hu hm ha hb hd he hf hF hn
  have hl' := offset_le hn.gate hj hv
  have hz : 20*q.m ≤ spanGap i j := by unfold spanGap at *;omega
  exact reject_slice hp hq hl hz hj hi ha hb (by unfold width;omega)
    (by unfold width;omega) hf (hF.trans hk) hu hn

theorem radius_split (t : ℕ) (ha : Clear r t d D f F M)
    (hb : Clear t R d D f F M) : Clear r R d D f F M := by
  intro p s i j k m L β ξ c y w hp hj hi hv hu hm hr hR hd hD hf hF hn
  rcases le_total (Rapid.radius s j) t with h|h
  · exact ha hp hj hi hv hu hm hr h hd hD hf hF hn
  exact hb hp hj hi hv hu hm h hR hd hD hf hF hn

theorem offset_split (t : ℕ) (ha : Clear r R d t f F M)
    (hb : Clear r R (t+1) D f F M) : Clear r R d D f F M := by
  intro p s i j k m L β ξ c y w hp hj hi hv hu hm hr hR hd hD hf hF hn
  by_cases h : i-j ≤ t
  · exact ha hp hj hi hv hu hm hr hR hd h hf hF hn
  exact hb hp hj hi hv hu hm hr hR (by omega) hD hf hF hn

theorem risk_split (t : ℕ) (ha : Clear r R d D f t M)
    (hb : Clear r R d D (t+1) F M) : Clear r R d D f F M := by
  intro p s i j k m L β ξ c y w hp hj hi hv hu hm hr hR hd hD hf hF hn
  by_cases h : k ≤ t
  · exact ha hp hj hi hv hu hm hr hR hd hD hf h hn
  exact hb hp hj hi hv hu hm hr hR hd hD (by omega) hF hn

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Rebate
end
end
