module
public import WitsBounds.C3PairFew
public import WitsBounds.C3Thirds
public import WitsBounds.Projected
public import WitsBounds.C3LinkFloor
public import WitsBounds.C3LinkCheck
@[expose] public section
/- Kaiqing Zhang, AI-assisted. k = 4/10 from 2 contact phases and the unequal weight pair, without a
   bound for a smaller k. Generated from the audited row searches. -/
namespace ContactsV3.Few.K4
open Four Finset ContactsV3.Link
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
def stepSize : ℝ := (397/2000 : ℝ)
def dilation : ℝ := (1001645814577353369/1000000000000000000 : ℝ)
def spacing : ℝ := (794000000000000000/1001645814577353369 : ℝ)
def target : ℝ := (4739682537791/10000000000000 : ℝ)
def center : ℝ := (456423/50000000 : ℝ)
def young : ℝ := (318355611/20000000 : ℝ)
def weight : ℝ := (65511/20000000 : ℝ)
def wN (i : ℕ) : ℕ := [10182420527549054, 20719396011231546, 41098895539785899, 79472344057273454, 149809792806871187, 275301067680840511, 493201091677185167, 861377014647293725, 1466628369312464492, 2434493688901901263, 3939698636714780018, 6215655611139729169, 9560577157914155830, 14336989488019061391, 20960991181719720469, 29877813337599415613, 41521397519371904512, 56257982472288170537, 74316994375817440674, 95716442777657131994, 120193759015546608417, 147155554829658950019, 175660089237412874454, 204443572009002941640, 231995671519326636625, 256681411000598935957, 276897504410215052476, 291243103800220165516, 298679950769549020794, 298656561069700041336, 291175821828589372231, 276794496743211604720, 256554747376895009577, 231859362834410116805, 204311428927414248233, 175543816418419667077, 147063407566436293292, 120129935392935805534, 95681211169854840256, 74307408599270434100, 56268946978579933278, 41546823960410172863, 29911648940446533633, 20997976293168289988, 14373089549541120918, 9593110279607562270, 6243186917465305037, 3961793024955234375, 2451414181570111627, 1479046964456319334, 870138652061958931, 499156837278411971, 279208395016747441, 152287268712132498, 80992195423235216, 42001803837049449, 21239223660596305].getD i 0
def vN (i : ℕ) : ℕ := [72031069557044590, 135627714191250731, 248612947546044052, 443629252989992201, 770571611862105906, 1302803934141186957, 2143866277211073792, 3433618384187634826, 5352178782158324878, 8119505646380390588, 11988241221307306715, 17227758744902660933, 24098424465951329213, 32816986815282464519, 43516543767379368281, 56207211868306146629, 70745636748195181781, 86821943871720974697, 103970912772530794540, 121609880481069701958, 139099745873943800556, 155818891967820700026, 171234848820244362874, 184957024599690079476, 196757004276150646959, 206550549417814174058, 214345757630770799539, 220171896502362923296, 224009963077161765596, 225746625241463238794, 225167249787396768301, 221992732419504711799, 215952071012254573081, 206871986985872531949, 194759658110749186479, 179856275557844040625, 162646962531522113530, 143824003679825533377, 124211839291804773000, 104670669031348841744, 85998842994732054661, 68852253354007593649, 53692966288388855848, 40771532184829614744, 30140052629867753980, 21687853953855474912, 15189276577353959428, 10353475694496978720, 6868441221830012179, 4434633148240283662, 2786741547870530189, 1704482167958168353, 1014766190524057272, 588085818909338597, 331773400836437122, 182219279145065385, 97437254342279673].getD i 0
def w (i : ℕ) : ℝ := (wN i:ℝ)/2^72
def v (i : ℕ) : ℝ := (vN i:ℝ)/2^72
def mass0 : ℝ := 4722337702624263240698/2^72
def mass1 : ℝ := 4654366575899605001220/2^72
def coef : ℝ := (16/100 : ℝ)*PhaseLift.eta stepSize dilation 7
def A : ℕ := 321213749751152624634410241892241179832455540761770527831
def B : ℕ := 820548251301767879884800000000000000000000000000000000000000
def p0N (i : ℕ) : ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15993, 4756, 0, 10017, 13001, 0, 0, 7829, 1399, 0, 1399, 7829, 0, 0, 13001, 10017, 0, 4756, 15993, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD i 0
def p0 (x : ℤ) : ℝ := if -23 ≤ x ∧ x ≤ 23 then (p0N (x+23).toNat:ℝ)/10^6 else 0
def p12N (i : ℕ) : ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12727, 1267, 0, 0, 16165, 736, 0, 5978, 11474, 0, 0, 11474, 5978, 0, 736, 16165, 0, 0, 1267, 12727, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD i 0
def p12 (x : ℤ) : ℝ := if -23 ≤ x ∧ x ≤ 23 then (p12N (x+23).toNat:ℝ)/10^6 else 0
def floorRows : ℝ :=
  Pair.m0 spacing*((47671365796+47650259730)/(2*10^11)-mass0*PhaseLift.err stepSize)+
  Pair.m1 spacing*((44685894141+44653557200)/(2*10^11)-mass1*PhaseLift.err stepSize)-coef*stepSize^2/24
def mainScale : ℝ := dilation^2*PhaseLift.eta stepSize dilation 7
def penalty : ℝ := Projected.delta stepSize dilation 7 center young weight
def shiftCost : ℝ := Projected.debit (16/100 : ℝ) stepSize dilation 7 center young weight

theorem parameters :
    0 < stepSize ∧ stepSize < 1/4 ∧ 0 < dilation ∧ 1 ≤ dilation^2 ∧
    1 ≤ dilation^2*(1-PhaseLift.t stepSize) ∧ 0 ≤ PhaseLift.r stepSize ∧
    0 < PhaseLift.eta stepSize dilation 7 ∧ PhaseLift.eta stepSize dilation 7 < 1 ∧
    spacing = 4*stepSize/dilation ∧ 0 < spacing ∧ spacing < 2 ∧
    dilation^2*(stepSize^2/20-3*stepSize^4/1120) ≥
      (dilation^2-1)*PhaseLift.r stepSize*(1-PhaseLift.rho) ∧
    dilation^4*stepSize^4*(1-stepSize^2/8)/1120 ≥
      (dilation^2-1)^2*PhaseLift.r stepSize*(1/2-PhaseLift.rho) := by
  norm_num [stepSize,spacing,dilation,PhaseLift.eta,PhaseLift.m,PhaseLift.t,PhaseLift.r,PhaseLift.rho]

theorem certificates (i : ℕ) (hi : i ∈ range (2*28+1)) :
    Pair.Pointwise spacing (Four.Source.X 28 spacing i) (w i) (v i) ∧ 0 < w i ∧ 0 < v i := by
  have ok : Pair.verify 794000000000000000 1001645814577353369 28 wN vN (2*28+1) = true := by decide +kernel
  exact Pair.covers (D := spacing) (by decide) (by norm_num [spacing]) ok i hi

theorem weights : Pair.Weights 28 spacing w v := fun i hi => (certificates i hi).1

theorem sums : (∑ i ∈ range (2*28+1), w i) = mass0 ∧ (∑ i ∈ range (2*28+1), v i) = mass1 := by
  have h0 : sumN wN (2*28+1) = 4722337702624263240698 := by decide +kernel
  have h1 : sumN vN (2*28+1) = 4654366575899605001220 := by decide +kernel
  simpa only [Nat.cast_ofNat, w, v, mass0, mass1] using
    And.intro (Four.Source.mass_sum h0) (Four.Source.mass_sum h1)

theorem coefficient : (A:ℝ)/B = coef*stepSize^2/16 ∧ 0 ≤ coef := by
  norm_num [A,B,coef,stepSize,dilation,PhaseLift.eta,PhaseLift.t,PhaseLift.m,PhaseLift.r]

theorem valid0 : Row.PriceOK 23 1 A B p0N coef stepSize 0 :=
  ⟨by decide,by norm_num,by decide,coefficient.1,coefficient.2,by decide +kernel⟩
theorem bounds0 (j : ℤ) : 0 ≤ p0 j ∧ p0 j ≤ coef*stepSize^2*((j:ℝ)+0)^2 := by
  simpa only [Row.price,p0,Nat.cast_ofNat] using valid0.bounds j

theorem valid12 : Row.PriceOK 23 3 A B p12N coef stepSize (1/2) :=
  ⟨by decide,by norm_num,by decide,coefficient.1,coefficient.2,by decide +kernel⟩
theorem bounds12 (j : ℤ) : 0 ≤ p12 j ∧ p12 j ≤ coef*stepSize^2*((j:ℝ)+(1/2))^2 := by
  simpa only [Row.price,p12,Nat.cast_ofNat] using valid12.bounds j

theorem flip0 (j : ℤ) : p0 (-j) = p0 j := by
  have he := symmetry (r:=23) (k:=0) (f:=p0N) (g:=p0N) (by decide) (by decide +kernel) j
  rw [sub_zero] at he
  exact he

theorem flip12 (j : ℤ) : p12 (-j-1) = p12 j :=
  symmetry (r:=23) (k:=1) (f:=p12N) (g:=p12N) (by decide) (by decide +kernel) j

/-- The 4 finite row statements give the row floor. -/
theorem floor_bound {R : ℝ → ℝ} (hr : Regular R)
    (h0_0 : BothTest 28 4 coef stepSize 0 w p0 R mass0 47671365796)
    (h0_12 : BothTest 28 4 coef stepSize (1/2) w p12 R mass0 47650259730)
    (h1_0 : BothTest 28 4 coef stepSize 0 v p0 R mass1 44685894141)
    (h1_12 : BothTest 28 4 coef stepSize (1/2) v p12 R mass1 44653557200) :
    floorRows ≤ average coef dilation stepSize R := by
  obtain ⟨hh,_,hb,_,_,_,ht,_,he,hD,hu,_⟩ := parameters
  have hc : 0 < coef := by unfold coef; positivity
  have hd : spacing = (4:ℕ)*(stepSize/dilation) := by rw [he]; push_cast; ring
  have h := Pair.rows_two hc hb hh (by decide : 2 ≤ 4) hD hu.le hd hr weights flip0 flip12
    (knot_from_tests bounds0 h0_0 h1_0)
    (knot_from_tests bounds12 h0_12 h1_12)
  apply le_trans _ h
  unfold floorRows
  push_cast
  exact le_of_eq (by ring)

theorem conditions : 0 < young ∧ 0 ≤ weight ∧ weight ≤ 1 ∧ 0 < mainScale ∧ 0 ≤ penalty := by
  norm_num [young,weight,mainScale,penalty,Projected.delta,Projected.slope,stepSize,dilation,
    PhaseLift.eta,PhaseLift.m,PhaseLift.t,PhaseLift.r,Projected.T,Projected.a,PhaseLift.rho,center]

theorem numbers : mainScale*target < floorRows-shiftCost := by
  norm_num [target,young,weight,mainScale,coef,stepSize,dilation,
    PhaseLift.eta,PhaseLift.m,PhaseLift.t,PhaseLift.r,Projected.T,PhaseLift.rho,center,
    floorRows,spacing,Pair.m0,Pair.m1,Pair.moment0,Pair.moment2,mass0,mass1,PhaseLift.err,
    shiftCost,Projected.debit,Projected.d0]

/-- The bound at the leaderboard value, from the row floor alone. -/
theorem combine {J R : ℝ} (hR : 0 ≤ R)
    (hr : floorRows ≤ mainScale*J-penalty*R+shiftCost) : target < J := by
  obtain ⟨_,_,_,ha,hb⟩ := conditions
  have := mul_nonneg hb hR
  exact lt_of_mul_lt_mul_left (a := mainScale) (by linarith only [numbers,hr,this]) ha.le
end
end ContactsV3.Few.K4
#print axioms ContactsV3.Few.K4.floor_bound
#print axioms ContactsV3.Few.K4.combine
