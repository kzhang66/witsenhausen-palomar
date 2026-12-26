/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP94Depot030
public import WitsBenchmark.V14CP94Depot026_T

@[expose] public section

/- V14NewAtlasFareRegion -/
section
/-! Rectangular gain tests for first pass, valid on the full first-grid range. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid.FareGrid
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
open Gain.Fare
set_option maxHeartbeats 24000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k K r R d D u h C E : ℕ} {b : Fare.Plan} {xs : Fare.Strip}
variable {m L β ξ c y w : ℝ}


def Strict (q : Quote) (k r d h C : ℕ) : Prop :=
  10^18*k*q.l + 10^20*q.p +
    Saving.Hard.Price.scale*(10^12*(200*q.j*(d+r+300)+2500*q.j^2)+C) <
  10^18*k*Saving.Hard.Price.scale + Saving.Hard.Price.scale*(10^12*(200*q.j*h))

def Region (xs : Fare.Strip) (q : Quote) (K r R D : ℕ) : Prop :=
  35 ≤ q.m ∧ 0 < r ∧ Strict q K R (25*D) (rightRate R) (tab r xs)

instance (xs : Fare.Strip) (q : Quote) (K r R D : ℕ) : Decidable (Region xs q K r R D) := by
  unfold Region Strict
  infer_instance

private theorem p94_636_pt_mono {a b : ℕ} (h : a ≤ b) : pt a ≤ pt b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem scalar (hm : Strict q k r d h C) :
    0 < (1-asDyadic q.l)*floorV k-asDyadic q.p-
      0.08*((q.j:ℝ)/40)*(pt d+0.025-(pt h-pt (r+275)))-
      0.04*((q.j:ℝ)/40)^2-(C:ℝ)/10^20 := by
  have hn := Nat.cast_lt (α:=ℝ) |>.mpr hm
  unfold asDyadic floorV pt
  norm_num [Saving.Hard.Price.scale] at hn
  push_cast
  linarith only [hn]

theorem reject (hp : p.σ=5) (hb : Tariff b xs) (htail : Tail b xs) (hbK : b.K ≤ 27) (hq : Good q) (h : Region xs q K r R D)
    (hg : 20*q.m ≤ FineGate.Force.spanGap i j) (hij : j+2 ≤ i) (hi : i ≤ 416)
    (hr₁ : r ≤ radius s j) (hr₂ : radius s j ≤ R)
    (hlo : b.L ≤ i-j) (hhi : i-j ≤ D)
    (hk₁ : K ≤ k) (hk : k ≤ q.k) (hpr : k < b.K) :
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
  have hlim := (hs _ (Fare.ready (b:=b) (next:=false) hlo hpr hbK _)).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hr,hr'] at hlim
  have hvk : ((k:ℝ)+1)/100 ≤ (b.K:ℝ)/100 := by
    have hi' : (k:ℝ)+1 ≤ b.K := by exact_mod_cast (show k+1 ≤ b.K by omega)
    exact div_le_div_of_nonneg_right hi' (by norm_num)
  have hav := Fare.payment (next:=false) hp hb htail hlo hvk hbK hr₀ (p94_636_pt_mono hr₁)
  rw [he] at hav hlim
  have hu := mean_order hp (p94_636_pt_mono (Nat.add_le_add_right hr₂ 275))
  have hs' := sub_le_sub_left (rate_right hp R) 0
  have hd₃ : pt (width i j) ≤ pt (25*D) := p94_636_pt_mono (Nat.mul_le_mul_left 25 hhi)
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


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid.FareGrid
end
end

/- V14NewAtlasFareOne -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Fare
set_option maxHeartbeats 900000000
set_option maxRecDepth 48000
set_option Elab.async false

def band2174 : Plan := ⟨74,21⟩
def strip2174 : Strip :=
  [(0,214930),
   (10,337410),
   (20,322147),
   (30,313579),
   (40,310487),
   (50,310435),
   (60,314728),
   (70,1873429),
   (80,8046680),
   (90,7025680),
   (100,530495),
   (110,618859),
   (120,663729),
   (130,895669),
   (140,1132655),
   (150,1256918),
   (160,2472170),
   (180,3948800),
   (200,3662400),
   (220,4348800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem fees2174 : Tariff band2174 strip2174 := by decide +kernel
theorem tail2174 : Tail band2174 strip2174 := by decide +kernel

def band2272 : Plan := ⟨72,22⟩
def strip2272 : Strip :=
  [(0,225627),
   (10,355996),
   (20,339478),
   (30,329770),
   (40,325844),
   (50,327331),
   (60,332106),
   (70,3177938),
   (80,7661735),
   (90,6065680),
   (100,458495),
   (110,694859),
   (120,706369),
   (130,838389),
   (140,1240167),
   (150,1177174),
   (160,2583042),
   (180,3911800),
   (200,3736400),
   (220,4311800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem fees2272 : Tariff band2272 strip2272 := by decide +kernel
theorem tail2272 : Tail band2272 strip2272 := by decide +kernel

def band2370 : Plan := ⟨70,23⟩
def strip2370 : Strip :=
  [(0,237387),
   (10,377347),
   (20,358058),
   (30,347882),
   (40,343606),
   (50,344034),
   (60,351969),
   (70,4423478),
   (80,7324064),
   (90,5105680),
   (100,444055),
   (110,681738),
   (120,755931),
   (130,810972),
   (140,1350202),
   (150,1095352),
   (160,2688245),
   (180,3864800),
   (200,3830400),
   (220,4264800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem fees2370 : Tariff band2370 strip2370 := by decide +kernel
theorem tail2370 : Tail band2370 strip2370 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Fare
end

/- V14NewAtlasFareTwo -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Fare
set_option maxHeartbeats 900000000
set_option maxRecDepth 48000
set_option Elab.async false

def band2468 : Plan := ⟨68,24⟩
def strip2468 : Strip :=
  [(0,250604),
   (10,401464),
   (20,378628),
   (30,367417),
   (40,362956),
   (50,364719),
   (60,372995),
   (70,5598321),
   (80,7042721),
   (90,4145680),
   (100,440055),
   (110,681644),
   (120,748119),
   (130,855973),
   (140,1398167),
   (150,1042137),
   (160,2788400),
   (180,3807800),
   (200,3944400),
   (220,4207800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem fees2468 : Tariff band2468 strip2468 := by decide +kernel
theorem tail2468 : Tail band2468 strip2468 := by decide +kernel

def band2566 : Plan := ⟨66,25⟩
def strip2566 : Strip :=
  [(0,266204),
   (10,427280),
   (20,403094),
   (30,388888),
   (40,383319),
   (50,387336),
   (60,1183466),
   (70,5120413),
   (80,7611825),
   (90,3185680),
   (100,436055),
   (110,681644),
   (120,740119),
   (130,915091),
   (140,1419931),
   (150,1019255),
   (160,2870400),
   (180,3740800),
   (200,4078400),
   (220,4140800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem fees2566 : Tariff band2566 strip2566 := by decide +kernel
theorem tail2566 : Tail band2566 strip2566 := by decide +kernel

def band2663 : Plan := ⟨63,26⟩
def strip2663 : Strip :=
  [(0,284050),
   (10,458748),
   (20,429314),
   (30,415360),
   (40,409441),
   (50,413538),
   (60,2779978),
   (70,3369571),
   (80,9165209),
   (90,1734912),
   (100,435439),
   (110,681644),
   (120,730369),
   (130,1003682),
   (140,1445999),
   (150,1026746),
   (160,2956000),
   (180,3621600),
   (200,4316850),
   (220,4021550),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem fees2663 : Tariff band2663 strip2663 := by decide +kernel
theorem tail2663 : Tail band2663 strip2663 := by decide +kernel

def band2761 : Plan := ⟨61,27⟩
def strip2761 : Strip :=
  [(0,304665),
   (10,493542),
   (20,459214),
   (30,441484),
   (40,436244),
   (50,441949),
   (60,3887682),
   (70,2495864),
   (80,9407921),
   (90,1151556),
   (100,443439),
   (110,681644),
   (120,738369),
   (130,1048910),
   (140,1447543),
   (150,1071974),
   (160,2988000),
   (180,3600050),
   (200,4359950),
   (220,4000000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem fees2761 : Tariff band2761 strip2761 := by decide +kernel
theorem tail2761 : Tail band2761 strip2761 := by decide +kernel

def band2768 : Plan := ⟨68,27⟩
def strip2768 : Strip :=
  [(0,303328),
   (10,486807),
   (20,449147),
   (30,427852),
   (40,418288),
   (50,420228),
   (60,1157624),
   (70,4896726),
   (80,6579825),
   (90,4145680),
   (100,440055),
   (110,681644),
   (120,748119),
   (130,855973),
   (140,1398167),
   (150,1042137),
   (160,2788400),
   (180,3807800),
   (200,3944400),
   (220,4207800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem fees2768 : Tariff band2768 strip2768 := by decide +kernel
theorem tail2768 : Tail band2768 strip2768 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Fare
end

/- V14NewAtlasStrikes0 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid.FareGrid
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
open Gain.Fare
set_option maxHeartbeats 500000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k K r R d D u h C E : ℕ} {b : Fare.Plan} {xs : Fare.Strip}
variable {m L β ξ c y w : ℝ}


def run20 : Quote := ⟨44,20,33,1106804644422573056,181311458992981764,686,335,68,58118068441884729344⟩
private theorem p94_639_check2174_0 : Region strip2174 run20 20 13250 13850 75 := by
  decide +kernel
private theorem p94_639_check2174_1 : Region strip2174 run20 20 13875 14900 75 := by
  decide +kernel
private theorem p94_639_check2174_2 : Region strip2174 run20 20 14925 16575 75 := by
  decide +kernel
private theorem p94_639_check2174_3 : Region strip2174 run20 20 16600 19075 75 := by
  decide +kernel
private theorem p94_639_check2174_4 : Region strip2174 run20 20 19100 19575 75 := by
  decide +kernel

theorem strike2174 (hp : p.σ=5) (hq : Good run20) (hk : k = 20)
    (hs : s < 25) (hj : 130 ≤ j) (hu : j ≤ 143)
    (hd : j+74 ≤ i) (hD : i ≤ j+75)
    (hg : 880 ≤ FineGate.Force.spanGap i j)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he : band2174.L = 74 := rfl
  have hv : band2174.K = 21 := rfl
  have hm : run20.m = 44 := rfl
  have hv' : run20.k = 20 := rfl
  by_cases h0 : radius s j ≤ 13850
  · exact reject hp fees2174 tail2174 (by decide) hq p94_639_check2174_0
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  by_cases h1 : radius s j ≤ 14900
  · exact reject hp fees2174 tail2174 (by decide) hq p94_639_check2174_1
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  by_cases h2 : radius s j ≤ 16575
  · exact reject hp fees2174 tail2174 (by decide) hq p94_639_check2174_2
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  by_cases h3 : radius s j ≤ 19075
  · exact reject hp fees2174 tail2174 (by decide) hq p94_639_check2174_3
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  exact reject hp fees2174 tail2174 (by decide) hq p94_639_check2174_4
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
def run21 : Quote := ⟨44,21,32,1106804644422573056,200753758867827402,681,343,67,70985569093854257152⟩
private theorem p94_639_check2272_0 : Region strip2272 run21 21 13200 14350 75 := by
  decide +kernel
private theorem p94_639_check2272_1 : Region strip2272 run21 21 14375 16550 75 := by
  decide +kernel
private theorem p94_639_check2272_2 : Region strip2272 run21 21 16575 19575 75 := by
  decide +kernel

theorem strike2272 (hp : p.σ=5) (hq : Good run21) (hk : k = 21)
    (hs : s < 25) (hj : 128 ≤ j) (hu : j ≤ 143)
    (hd : j+72 ≤ i) (hD : i ≤ j+75)
    (hg : 880 ≤ FineGate.Force.spanGap i j)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he : band2272.L = 72 := rfl
  have hv : band2272.K = 22 := rfl
  have hm : run21.m = 44 := rfl
  have hv' : run21.k = 21 := rfl
  by_cases h0 : radius s j ≤ 14350
  · exact reject hp fees2272 tail2272 (by decide) hq p94_639_check2272_0
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  by_cases h1 : radius s j ≤ 16550
  · exact reject hp fees2272 tail2272 (by decide) hq p94_639_check2272_1
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  exact reject hp fees2272 tail2272 (by decide) hq p94_639_check2272_2
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid.FareGrid
end
end

/- V14NewAtlasStrikes1 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid.FareGrid
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
open Gain.Fare
set_option maxHeartbeats 500000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k K r R d D u h C E : ℕ} {b : Fare.Plan} {xs : Fare.Strip}
variable {m L β ξ c y w : ℝ}


def run22 : Quote := ⟨43,22,33,1106804644422573056,219065917600666963,692,342,69,69232929148192743424⟩
private theorem p94_640_check2370_0 : Region strip2370 run22 22 13125 13775 75 := by
  decide +kernel
private theorem p94_640_check2370_1 : Region strip2370 run22 22 13800 15025 75 := by
  decide +kernel
private theorem p94_640_check2370_2 : Region strip2370 run22 22 15050 17275 75 := by
  decide +kernel
private theorem p94_640_check2370_3 : Region strip2370 run22 22 17300 19575 75 := by
  decide +kernel

theorem strike2370 (hp : p.σ=5) (hq : Good run22) (hk : k = 22)
    (hs : s < 25) (hj : 125 ≤ j) (hu : j ≤ 143)
    (hd : j+70 ≤ i) (hD : i ≤ j+75)
    (hg : 860 ≤ FineGate.Force.spanGap i j)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he : band2370.L = 70 := rfl
  have hv : band2370.K = 23 := rfl
  have hm : run22.m = 43 := rfl
  have hv' : run22.k = 22 := rfl
  by_cases h0 : radius s j ≤ 13775
  · exact reject hp fees2370 tail2370 (by decide) hq p94_640_check2370_0
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  by_cases h1 : radius s j ≤ 15025
  · exact reject hp fees2370 tail2370 (by decide) hq p94_640_check2370_1
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  by_cases h2 : radius s j ≤ 17275
  · exact reject hp fees2370 tail2370 (by decide) hq p94_640_check2370_2
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  exact reject hp fees2370 tail2370 (by decide) hq p94_640_check2370_3
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
def run23 : Quote := ⟨43,23,36,991512493961888384,221226437872653608,702,336,71,59589334349127401472⟩
private theorem p94_640_check2468_0 : Region strip2468 run23 23 13075 14050 75 := by
  decide +kernel
private theorem p94_640_check2468_1 : Region strip2468 run23 23 14075 15825 75 := by
  decide +kernel
private theorem p94_640_check2468_2 : Region strip2468 run23 23 15850 18925 75 := by
  decide +kernel
private theorem p94_640_check2468_3 : Region strip2468 run23 23 18950 19575 75 := by
  decide +kernel

theorem strike2468 (hp : p.σ=5) (hq : Good run23) (hk : k = 23)
    (hs : s < 25) (hj : 123 ≤ j) (hu : j ≤ 143)
    (hd : j+68 ≤ i) (hD : i ≤ j+75)
    (hg : 860 ≤ FineGate.Force.spanGap i j)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he : band2468.L = 68 := rfl
  have hv : band2468.K = 24 := rfl
  have hm : run23.m = 43 := rfl
  have hv' : run23.k = 23 := rfl
  by_cases h0 : radius s j ≤ 14050
  · exact reject hp fees2468 tail2468 (by decide) hq p94_640_check2468_0
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  by_cases h1 : radius s j ≤ 15825
  · exact reject hp fees2468 tail2468 (by decide) hq p94_640_check2468_1
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  by_cases h2 : radius s j ≤ 18925
  · exact reject hp fees2468 tail2468 (by decide) hq p94_640_check2468_2
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  exact reject hp fees2468 tail2468 (by decide) hq p94_640_check2468_3
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid.FareGrid
end
end

/- V14NewAtlasStrikes2 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid.FareGrid
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
open Gain.Fare
set_option maxHeartbeats 500000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k K r R d D u h C E : ℕ} {b : Fare.Plan} {xs : Fare.Strip}
variable {m L β ξ c y w : ℝ}


def run24 : Quote := ⟨42,24,37,991512493961888384,242057117918589581,713,335,73,58118068441884729344⟩
private theorem p94_641_check2566_0 : Region strip2566 run24 24 13000 13350 75 := by
  decide +kernel
private theorem p94_641_check2566_1 : Region strip2566 run24 24 13375 14000 75 := by
  decide +kernel
private theorem p94_641_check2566_2 : Region strip2566 run24 24 14025 15150 75 := by
  decide +kernel
private theorem p94_641_check2566_3 : Region strip2566 run24 24 15175 17075 75 := by
  decide +kernel
private theorem p94_641_check2566_4 : Region strip2566 run24 24 17100 19575 75 := by
  decide +kernel

theorem strike2566 (hp : p.σ=5) (hq : Good run24) (hk : k = 24)
    (hs : s < 25) (hj : 120 ≤ j) (hu : j ≤ 143)
    (hd : j+66 ≤ i) (hD : i ≤ j+75)
    (hg : 840 ≤ FineGate.Force.spanGap i j)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he : band2566.L = 66 := rfl
  have hv : band2566.K = 25 := rfl
  have hm : run24.m = 42 := rfl
  have hv' : run24.k = 24 := rfl
  by_cases h0 : radius s j ≤ 13350
  · exact reject hp fees2566 tail2566 (by decide) hq p94_641_check2566_0
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  by_cases h1 : radius s j ≤ 14000
  · exact reject hp fees2566 tail2566 (by decide) hq p94_641_check2566_1
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  by_cases h2 : radius s j ≤ 15150
  · exact reject hp fees2566 tail2566 (by decide) hq p94_641_check2566_2
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  by_cases h3 : radius s j ≤ 17075
  · exact reject hp fees2566 tail2566 (by decide) hq p94_641_check2566_3
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  exact reject hp fees2566 tail2566 (by decide) hq p94_641_check2566_4
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
def run25 : Quote := ⟨42,25,37,991512493961888384,252676853508411971,713,338,73,62644544853529616384⟩
private theorem p94_641_check2663_0 : Region strip2663 run25 25 12950 13350 75 := by
  decide +kernel
private theorem p94_641_check2663_1 : Region strip2663 run25 25 13375 14150 75 := by
  decide +kernel
private theorem p94_641_check2663_2 : Region strip2663 run25 25 14175 15625 75 := by
  decide +kernel
private theorem p94_641_check2663_3 : Region strip2663 run25 25 15650 18325 75 := by
  decide +kernel
private theorem p94_641_check2663_4 : Region strip2663 run25 25 18350 19575 75 := by
  decide +kernel

theorem strike2663 (hp : p.σ=5) (hq : Good run25) (hk : k = 25)
    (hs : s < 25) (hj : 118 ≤ j) (hu : j ≤ 143)
    (hd : j+63 ≤ i) (hD : i ≤ j+75)
    (hg : 840 ≤ FineGate.Force.spanGap i j)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he : band2663.L = 63 := rfl
  have hv : band2663.K = 26 := rfl
  have hm : run25.m = 42 := rfl
  have hv' : run25.k = 25 := rfl
  by_cases h0 : radius s j ≤ 13350
  · exact reject hp fees2663 tail2663 (by decide) hq p94_641_check2663_0
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  by_cases h1 : radius s j ≤ 14150
  · exact reject hp fees2663 tail2663 (by decide) hq p94_641_check2663_1
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  by_cases h2 : radius s j ≤ 15625
  · exact reject hp fees2663 tail2663 (by decide) hq p94_641_check2663_2
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  by_cases h3 : radius s j ≤ 18325
  · exact reject hp fees2663 tail2663 (by decide) hq p94_641_check2663_3
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  exact reject hp fees2663 tail2663 (by decide) hq p94_641_check2663_4
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid.FareGrid
end
end

/- V14NewAtlasStrikes3 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid.FareGrid
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
open Gain.Fare
set_option maxHeartbeats 500000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k K r R d D u h C E : ℕ} {b : Fare.Plan} {xs : Fare.Strip}
variable {m L β ξ c y w : ℝ}


def run26 : Quote := ⟨41,26,40,876220343501203712,282439444736297049,724,337,75,61097845530141564928⟩
private theorem p94_642_check2761_0 : Region strip2761 run26 26 12900 15200 67 := by
  decide +kernel
private theorem p94_642_check2761_1 : Region strip2761 run26 26 15225 19575 67 := by
  decide +kernel

theorem strike2761 (hp : p.σ=5) (hq : Good run26) (hk : k = 26)
    (hs : s < 25) (hj : 116 ≤ j) (hu : j ≤ 143)
    (hd : j+61 ≤ i) (hD : i ≤ j+67)
    (hg : 820 ≤ FineGate.Force.spanGap i j)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he : band2761.L = 61 := rfl
  have hv : band2761.K = 27 := rfl
  have hm : run26.m = 41 := rfl
  have hv' : run26.k = 26 := rfl
  by_cases h0 : radius s j ≤ 15200
  · exact reject hp fees2761 tail2761 (by decide) hq p94_642_check2761_0
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  exact reject hp fees2761 tail2761 (by decide) hq p94_642_check2761_1
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
private theorem p94_642_check2768_0 : Region strip2768 run26 26 12900 13600 75 := by
  decide +kernel
private theorem p94_642_check2768_1 : Region strip2768 run26 26 13625 14825 75 := by
  decide +kernel
private theorem p94_642_check2768_2 : Region strip2768 run26 26 14850 16825 75 := by
  decide +kernel
private theorem p94_642_check2768_3 : Region strip2768 run26 26 16850 19575 75 := by
  decide +kernel

theorem strike2768 (hp : p.σ=5) (hq : Good run26) (hk : k = 26)
    (hs : s < 25) (hj : 116 ≤ j) (hu : j ≤ 143)
    (hd : j+68 ≤ i) (hD : i ≤ j+75)
    (hg : 820 ≤ FineGate.Force.spanGap i j)
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  have he : band2768.L = 68 := rfl
  have hv : band2768.K = 27 := rfl
  have hm : run26.m = 41 := rfl
  have hv' : run26.k = 26 := rfl
  by_cases h0 : radius s j ≤ 13600
  · exact reject hp fees2768 tail2768 (by decide) hq p94_642_check2768_0
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  by_cases h1 : radius s j ≤ 14825
  · exact reject hp fees2768 tail2768 (by decide) hq p94_642_check2768_1
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  by_cases h2 : radius s j ≤ 16825
  · exact reject hp fees2768 tail2768 (by decide) hq p94_642_check2768_2
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
  exact reject hp fees2768 tail2768 (by decide) hq p94_642_check2768_3
      (by omega) (by omega) (by omega)
      (by unfold radius at *;omega) (by unfold radius at *;omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hn
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid.FareGrid
end
end
