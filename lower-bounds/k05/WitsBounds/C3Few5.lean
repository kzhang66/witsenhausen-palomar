module
public import WitsBounds.C3PairFew
public import WitsBounds.C3Thirds
public import WitsBounds.Projected
public import WitsBounds.C3LinkFloor
public import WitsBounds.C3LinkCheck
@[expose] public section
/- Kaiqing Zhang, AI-assisted. k = 5/10 from 3 contact phases and the unequal weight pair, without a
   bound for a smaller k. Generated from the audited row searches. -/
namespace ContactsV3.Few.K5
open Four Finset ContactsV3.Link
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
def stepSize : ℝ := (409/2000 : ℝ)
def dilation : ℝ := (250436769549525739/250000000000000000 : ℝ)
def spacing : ℝ := (204500000000000000/250436769549525739 : ℝ)
def target : ℝ := (6353741076769/10000000000000 : ℝ)
def center : ℝ := (4119261/100000000 : ℝ)
def young : ℝ := (1156841721/100000000 : ℝ)
def weight : ℝ := (173877/50000000 : ℝ)
def wN (i : ℕ) : ℕ := [5551416451722701, 11805718985476925, 24434815378438133, 49222231088351269, 96506443787062703, 184162358469418709, 342059242818188263, 618391781134287297, 1088162322120870454, 1863788504853356434, 3107260253074049596, 5042448933433386954, 7965129478396855810, 12247176231052269105, 18330529849271542796, 26706312146116992094, 37875328829815258981, 52288484399585445886, 70269399466186613023, 91926392393420158614, 117066078944042546579, 145124843583505648136, 175135876895519252281, 205747158793166237698, 235299243457686426049, 261961612309989471743, 283914515394496928636, 299552286050373383796, 307676954823780481250, 307649837497515506885, 299474482126904584689, 283796024803691210635, 261817103237622637449, 235145534808804952452, 205600518896912327067, 175009687790989388612, 145028045098249895457, 117002586661850679277, 91895446782031968861, 70266613783087664862, 52307257213500728487, 37908282241366179126, 26746489893020830199, 18372204478474044290, 12286232912714801544, 7999086417137656162, 5070226241807080123, 3128820816233374335, 1879756143493186928, 1099488851729165019, 626108561063232635, 347119423505021873, 187361169691856230, 98458354000509881, 50373107628052329, 25091057446470324, 12167856062829717].getD i 0
def vN (i : ℕ) : ℕ := [44721530091899888, 87782021318696256, 167466859403635472, 310495716553836436, 559441839679369784, 979482589634932861, 1666296704496645320, 2754202363023197742, 4422883607965604333, 6900265874326351146, 10458520309978797120, 15400143622928191735, 22031936237288329276, 30626726032432400548, 41375800404406512482, 54338713583087940348, 69400449691905230846, 86247551229637875900, 104373540982242621013, 123119139410202441595, 141744857951128652058, 159524273132259196953, 175838423561356794940, 190248323781785974789, 202525675249874015617, 212631673150831900070, 220648152155614117643, 226679982589414858532, 230757716117835360937, 232771147504934102292, 232456490066976783799, 229444335097711257569, 223357282120655106198, 213930963498395850251, 201124993535345325725, 185193258303422443228, 166694642014222240401, 146441698600507578405, 125400673190022427772, 104567086590975277199, 84844350907484196858, 66948736345863460081, 51354767969613243566, 38284163772370778134, 27731916580940081223, 19517154560210811233, 13344612154613685045, 8864259025240581536, 5720482707179132843, 3586677712258966816, 2184959479851127362, 1293337557884660025, 743920694967286769, 415832045642484644, 225900320257875290, 119276372339645633, 61215505673567517].getD i 0
def w (i : ℕ) : ℝ := (wN i:ℝ)/2^72
def v (i : ℕ) : ℝ := (vN i:ℝ)/2^72
def mass0 : ℝ := 4722351523294535957363/2^72
def mass1 : ℝ := 4722488772536265359054/2^72
def coef : ℝ := (25/100 : ℝ)*PhaseLift.eta stepSize dilation 5
def A : ℕ := 319519408909038804829481287767875036549688764078667430429
def B : ℕ := 276963032180211505274880000000000000000000000000000000000000
def p0N (i : ℕ) : ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9973, 0, 0, 6305, 0, 0, 3872, 0, 3872, 0, 0, 6305, 0, 0, 9973, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD i 0
def p0 (x : ℤ) : ℝ := if -21 ≤ x ∧ x ≤ 21 then (p0N (x+21).toNat:ℝ)/10^6 else 0
def p13N (i : ℕ) : ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1627, 0, 1712, 0, 1996, 0, 0, 0, 682, 0, 318, 0, 6021, 358, 0, 6021, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD i 0
def p13 (x : ℤ) : ℝ := if -21 ≤ x ∧ x ≤ 21 then (p13N (x+21).toNat:ℝ)/10^6 else 0
def pm13N (i : ℕ) : ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6021, 0, 358, 6021, 0, 318, 0, 682, 0, 0, 0, 1996, 0, 1712, 0, 1627, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD i 0
def pm13 (x : ℤ) : ℝ := if -21 ≤ x ∧ x ≤ 21 then (pm13N (x+21).toNat:ℝ)/10^6 else 0
def floorRows : ℝ :=
  Pair.m0 spacing*((63765900056+63781511176+63781497342)/(3*10^11)-mass0*PhaseLift.err stepSize)+
  Pair.m1 spacing*((62969246981+62986642462+62988904390)/(3*10^11)-mass1*PhaseLift.err stepSize)-coef*stepSize^2/54
def mainScale : ℝ := dilation^2*PhaseLift.eta stepSize dilation 5
def penalty : ℝ := Projected.delta stepSize dilation 5 center young weight
def shiftCost : ℝ := Projected.debit (25/100 : ℝ) stepSize dilation 5 center young weight

theorem parameters :
    0 < stepSize ∧ stepSize < 1/4 ∧ 0 < dilation ∧ 1 ≤ dilation^2 ∧
    1 ≤ dilation^2*(1-PhaseLift.t stepSize) ∧ 0 ≤ PhaseLift.r stepSize ∧
    0 < PhaseLift.eta stepSize dilation 5 ∧ PhaseLift.eta stepSize dilation 5 < 1 ∧
    spacing = 4*stepSize/dilation ∧ 0 < spacing ∧ spacing < 2 ∧
    dilation^2*(stepSize^2/20-3*stepSize^4/1120) ≥
      (dilation^2-1)*PhaseLift.r stepSize*(1-PhaseLift.rho) ∧
    dilation^4*stepSize^4*(1-stepSize^2/8)/1120 ≥
      (dilation^2-1)^2*PhaseLift.r stepSize*(1/2-PhaseLift.rho) := by
  norm_num [stepSize,spacing,dilation,PhaseLift.eta,PhaseLift.m,PhaseLift.t,PhaseLift.r,PhaseLift.rho]

theorem certificates (i : ℕ) (hi : i ∈ range (2*28+1)) :
    Pair.Pointwise spacing (Four.Source.X 28 spacing i) (w i) (v i) ∧ 0 < w i ∧ 0 < v i := by
  have ok : Pair.verify 204500000000000000 250436769549525739 28 wN vN (2*28+1) = true := by decide +kernel
  exact Pair.covers (D := spacing) (by decide) (by norm_num [spacing]) ok i hi

theorem weights : Pair.Weights 28 spacing w v := fun i hi => (certificates i hi).1

theorem sums : (∑ i ∈ range (2*28+1), w i) = mass0 ∧ (∑ i ∈ range (2*28+1), v i) = mass1 := by
  have h0 : sumN wN (2*28+1) = 4722351523294535957363 := by decide +kernel
  have h1 : sumN vN (2*28+1) = 4722488772536265359054 := by decide +kernel
  simpa only [Nat.cast_ofNat, w, v, mass0, mass1] using
    And.intro (Four.Source.mass_sum h0) (Four.Source.mass_sum h1)

theorem coefficient : (A:ℝ)/B = coef*stepSize^2/9 ∧ 0 ≤ coef := by
  norm_num [A,B,coef,stepSize,dilation,PhaseLift.eta,PhaseLift.t,PhaseLift.m,PhaseLift.r]

theorem valid0 : Thirds.PriceOK 21 1 A B p0N coef stepSize 0 :=
  ⟨by decide,by norm_num,by decide,coefficient.1,coefficient.2,by decide +kernel⟩
theorem bounds0 (j : ℤ) : 0 ≤ p0 j ∧ p0 j ≤ coef*stepSize^2*((j:ℝ)+0)^2 := by
  simpa only [Row.price,p0,Nat.cast_ofNat] using valid0.bounds j

theorem valid13 : Thirds.PriceOK 21 2 A B p13N coef stepSize (1/3) :=
  ⟨by decide,by norm_num,by decide,coefficient.1,coefficient.2,by decide +kernel⟩
theorem bounds13 (j : ℤ) : 0 ≤ p13 j ∧ p13 j ≤ coef*stepSize^2*((j:ℝ)+(1/3))^2 := by
  simpa only [Row.price,p13,Nat.cast_ofNat] using valid13.bounds j

theorem validm13 : Thirds.PriceOK 21 0 A B pm13N coef stepSize (-1/3) :=
  ⟨by decide,by norm_num,by decide,coefficient.1,coefficient.2,by decide +kernel⟩
theorem boundsm13 (j : ℤ) : 0 ≤ pm13 j ∧ pm13 j ≤ coef*stepSize^2*((j:ℝ)+(-1/3))^2 := by
  simpa only [Row.price,pm13,Nat.cast_ofNat] using validm13.bounds j

theorem flip0 (j : ℤ) : p0 (-j) = p0 j := by
  have he := symmetry (r:=21) (k:=0) (f:=p0N) (g:=p0N) (by decide) (by decide +kernel) j
  rw [sub_zero] at he
  exact he

theorem flip13 (j : ℤ) : pm13 (-j) = p13 j := by
  have he := symmetry (r:=21) (k:=0) (f:=p13N) (g:=pm13N) (by decide) (by decide +kernel) j
  rw [sub_zero] at he
  exact he

/-- The 6 finite row statements give the row floor. -/
theorem floor_bound {R : ℝ → ℝ} (hr : Regular R)
    (h0_0 : BothTest 28 4 coef stepSize 0 w p0 R mass0 63765900056)
    (h0_13 : BothTest 28 4 coef stepSize (1/3) w p13 R mass0 63781511176)
    (h0_m13 : BothTest 28 4 coef stepSize (-1/3) w pm13 R mass0 63781497342)
    (h1_0 : BothTest 28 4 coef stepSize 0 v p0 R mass1 62969246981)
    (h1_13 : BothTest 28 4 coef stepSize (1/3) v p13 R mass1 62986642462)
    (h1_m13 : BothTest 28 4 coef stepSize (-1/3) v pm13 R mass1 62988904390) :
    floorRows ≤ average coef dilation stepSize R := by
  obtain ⟨hh,_,hb,_,_,_,ht,_,he,hD,hu,_⟩ := parameters
  have hc : 0 < coef := by unfold coef; positivity
  have hd : spacing = (4:ℕ)*(stepSize/dilation) := by rw [he]; push_cast; ring
  have h := Pair.rows_three hc hb hh (by decide : 2 ≤ 4) hD hu.le hd hr weights flip0 flip13
    (knot_from_tests bounds0 h0_0 h1_0)
    (knot_from_tests bounds13 h0_13 h1_13)
    (knot_from_tests boundsm13 h0_m13 h1_m13)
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
end ContactsV3.Few.K5
#print axioms ContactsV3.Few.K5.floor_bound
#print axioms ContactsV3.Few.K5.combine
