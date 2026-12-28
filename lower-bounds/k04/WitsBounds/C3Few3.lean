module
public import WitsBounds.C3PairFew
public import WitsBounds.C3Thirds
public import WitsBounds.Projected
public import WitsBounds.C3LinkFloor
public import WitsBounds.C3LinkCheck
@[expose] public section
/- Kaiqing Zhang, AI-assisted. k = 3/10 from 1 contact phase and the unequal weight pair, without a
   bound for a smaller k. Generated from the audited row searches. -/
namespace ContactsV3.Few.K3
open Four Finset ContactsV3.Link
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
def stepSize : ℝ := (17/100 : ℝ)
def dilation : ℝ := (200241269213416681/200000000000000000 : ℝ)
def spacing : ℝ := (170000000000000000/200241269213416681 : ℝ)
def target : ℝ := (1563917402599/5000000000000 : ℝ)
def center : ℝ := (86609/5000000 : ℝ)
def young : ℝ := (533303383/25000000 : ℝ)
def weight : ℝ := (120173/50000000 : ℝ)
def wN (i : ℕ) : ℕ := [5333653168080174, 11720842969946955, 25011578533394295, 51830074013149353, 104301523087873228, 203833973817905435, 386854838225691188, 713038463234653864, 1276376476580388121, 2218975677951272629, 3746630034014706071, 6143980424443009398, 9785554980751535530, 15137469570458319080, 22743565435770379813, 33189922672057902441, 47043657907049185869, 64766072266117075905, 86606388753201486353, 112489566245397256814, 141918283221697593631, 173912948852601992655, 207012442225968725454, 239351014983075199093, 268813809388485953875, 293257004832633784527, 310762521711981938858, 319885888023509952630, 319852969883675200811, 310668415775668189901, 293114746230972094277, 268642315995297393818, 239171602504405052642, 206845174937019602430, 173773615288788021977, 141816554083874313301, 112428543161674355785, 86583400889877150823, 64774321260864520992, 47074203439399912123, 33233540426003393179, 22792152602962288019, 15184857084795582308, 9827751732090609870, 6178985401302369411, 3773992717173171674, 2239273640548429264, 1290734088207539336, 722755044539323855, 393161895008037386, 207768068291052626, 106663148433236532, 53196038883393655, 25773567715486780, 12131127076510713].getD i 0
def vN (i : ℕ) : ℕ := [47170420563006664, 95207347813813344, 186326967613125391, 353546798325800704, 650346758103591418, 1159660958582752569, 2004321053869754964, 3357518038671231044, 5450710012736560795, 8575254556659479716, 13073319755981129006, 19313906531376472251, 27651659173767763643, 38369826500072272914, 51613941478808952152, 67328381693472955458, 85212073213127786216, 104710021168468589692, 125052426840945154481, 145342696592975484226, 164681625870868764772, 182301499203441305062, 197675866012377164004, 210572590182965040207, 221030847802231261127, 229264388365748727196, 235517096892312624988, 239914416017632464472, 242358545230564203686, 242503849373323378650, 239824640060084059179, 233758400572815898316, 223883551381540399607, 210080131278100459554, 192627552516368011852, 172213208514869052736, 149851906541264874477, 126740013631029319676, 104082719696241242593, 82934818139642603518, 64086240932858588034, 48007876551860655802, 34856659685677499522, 24526271757481929433, 16723482969622050046, 11050191398394586609, 7075780367847832693, 4391009674212385037, 2641015313052919743, 1539675753825723455, 870116336078415094, 476709858888982439, 253220577724889597, 130421971299450573, 65139944461120208].getD i 0
def w (i : ℕ) : ℝ := (wN i:ℝ)/2^72
def v (i : ℕ) : ℝ := (vN i:ℝ)/2^72
def mass0 : ℝ := 4722352598665344586727/2^72
def mass1 : ℝ := 4818059796238643560605/2^72
def coef : ℝ := (9/100 : ℝ)*PhaseLift.eta stepSize dilation 9
def A : ℕ := 6634769960801954822584025548702336382447592854487
def B : ℕ := 41009411934907736268800000000000000000000000000000000
def p0N (i : ℕ) : ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3886, 13089, 4883, 723, 0, 786, 8745, 2353, 0, 3272, 11252, 7997, 1882, 0, 1882, 7997, 11252, 3272, 0, 2353, 8745, 786, 0, 723, 4883, 13089, 3886, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD i 0
def p0 (x : ℤ) : ℝ := if -26 ≤ x ∧ x ≤ 26 then (p0N (x+26).toNat:ℝ)/10^6 else 0
def floorRows : ℝ :=
  Pair.m0 spacing*((31521022988)/(1*10^11)-mass0*PhaseLift.err stepSize)+
  Pair.m1 spacing*((31262246407)/(1*10^11)-mass1*PhaseLift.err stepSize)-coef*stepSize^2/6
def mainScale : ℝ := dilation^2*PhaseLift.eta stepSize dilation 9
def penalty : ℝ := Projected.delta stepSize dilation 9 center young weight
def shiftCost : ℝ := Projected.debit (9/100 : ℝ) stepSize dilation 9 center young weight

theorem parameters :
    0 < stepSize ∧ stepSize < 1/4 ∧ 0 < dilation ∧ 1 ≤ dilation^2 ∧
    1 ≤ dilation^2*(1-PhaseLift.t stepSize) ∧ 0 ≤ PhaseLift.r stepSize ∧
    0 < PhaseLift.eta stepSize dilation 9 ∧ PhaseLift.eta stepSize dilation 9 < 1 ∧
    spacing = 5*stepSize/dilation ∧ 0 < spacing ∧ spacing < 2 ∧
    dilation^2*(stepSize^2/20-3*stepSize^4/1120) ≥
      (dilation^2-1)*PhaseLift.r stepSize*(1-PhaseLift.rho) ∧
    dilation^4*stepSize^4*(1-stepSize^2/8)/1120 ≥
      (dilation^2-1)^2*PhaseLift.r stepSize*(1/2-PhaseLift.rho) := by
  norm_num [stepSize,spacing,dilation,PhaseLift.eta,PhaseLift.m,PhaseLift.t,PhaseLift.r,PhaseLift.rho]

theorem certificates (i : ℕ) (hi : i ∈ range (2*27+1)) :
    Pair.Pointwise spacing (Four.Source.X 27 spacing i) (w i) (v i) ∧ 0 < w i ∧ 0 < v i := by
  have ok : Pair.verify 170000000000000000 200241269213416681 27 wN vN (2*27+1) = true := by decide +kernel
  exact Pair.covers (D := spacing) (by decide) (by norm_num [spacing]) ok i hi

theorem weights : Pair.Weights 27 spacing w v := fun i hi => (certificates i hi).1

theorem sums : (∑ i ∈ range (2*27+1), w i) = mass0 ∧ (∑ i ∈ range (2*27+1), v i) = mass1 := by
  have h0 : sumN wN (2*27+1) = 4722352598665344586727 := by decide +kernel
  have h1 : sumN vN (2*27+1) = 4818059796238643560605 := by decide +kernel
  simpa only [Nat.cast_ofNat, w, v, mass0, mass1] using
    And.intro (Four.Source.mass_sum h0) (Four.Source.mass_sum h1)

theorem coefficient : (A:ℝ)/B = coef*stepSize^2/16 ∧ 0 ≤ coef := by
  norm_num [A,B,coef,stepSize,dilation,PhaseLift.eta,PhaseLift.t,PhaseLift.m,PhaseLift.r]

theorem valid0 : Row.PriceOK 26 1 A B p0N coef stepSize 0 :=
  ⟨by decide,by norm_num,by decide,coefficient.1,coefficient.2,by decide +kernel⟩
theorem bounds0 (j : ℤ) : 0 ≤ p0 j ∧ p0 j ≤ coef*stepSize^2*((j:ℝ)+0)^2 := by
  simpa only [Row.price,p0,Nat.cast_ofNat] using valid0.bounds j

theorem flip0 (j : ℤ) : p0 (-j) = p0 j := by
  have he := symmetry (r:=26) (k:=0) (f:=p0N) (g:=p0N) (by decide) (by decide +kernel) j
  rw [sub_zero] at he
  exact he

/-- The 2 finite row statements give the row floor. -/
theorem floor_bound {R : ℝ → ℝ} (hr : Regular R)
    (h0_0 : BothTest 27 5 coef stepSize 0 w p0 R mass0 31521022988)
    (h1_0 : BothTest 27 5 coef stepSize 0 v p0 R mass1 31262246407) :
    floorRows ≤ average coef dilation stepSize R := by
  obtain ⟨hh,_,hb,_,_,_,ht,_,he,hD,hu,_⟩ := parameters
  have hc : 0 < coef := by unfold coef; positivity
  have hd : spacing = (5:ℕ)*(stepSize/dilation) := by rw [he]; push_cast; ring
  have h := Pair.rows_one hc hb hh (by decide : 2 ≤ 5) hD hu.le hd hr weights flip0
    (knot_from_tests bounds0 h0_0 h1_0)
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
end ContactsV3.Few.K3
#print axioms ContactsV3.Few.K3.floor_bound
#print axioms ContactsV3.Few.K3.combine
