/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWTrial
public import WitsBenchmark.CP62NoiseJoint

@[expose] public section

-- V14StablePartialAverage.lean
section
/-! The upper bound on the outward offset is available separately for
the two halves of the price integral. In particular intervals contained
in [0,0.225] use cap 0.225 throughout their fixed prior certificates. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
set_option maxHeartbeats 13000000
set_option maxRecDepth 65000
set_option autoImplicit false
set_option Elab.async false
variable {k : CenterRange} {i j : ℕ} {p : Parameters}
variable {x y z v t n₁ n₂ V F : ℝ}

theorem OutwardSum.increasing (h : OutwardSum k n₁ n₂ V F x y v) : x < y := by
  induction h with
  | one xy _ _ _ => exact xy
  | add _ _ ih jh => exact ih.trans jh

theorem OutwardSum.capped (h : OutwardSum k n₁ n₂ V F x y v)
    (hs : Sources p k 0.46 0.90 0.093 0.20 0 t n₁ n₂ V F)
    (hi : i < k.columns) (hj : j < k.rows) (he : y ≤ t) : OffsetSum p k i j x y v := by
  induction h with
  | one xy hx hy estimate =>
    refine .one xy ?_
    intro z hz
    exact hs.point hi hj (by norm_num) (by norm_num)
      ⟨by linarith only [hx,hz.1],hz.2.trans he⟩ (by linarith only [hz.2,hy]) (estimate z hz)
  | add _ r ih jh => exact .add (ih (r.increasing.le.trans he)) (jh he)

def AverageSegment (k : CenterRange) (x y v : ℝ) :=
  ∃ n₁ n₂ V F, 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ n₂ ≤ 2 ∧ 0 ≤ F ∧
    WideSource k 0.46 0.90 0.093 0.20 0 y n₁ n₂ V F ∧
    AverageTree k n₁ n₂ V F x y v

theorem AverageSegment.sound (h : AverageSegment k x y v)
    (hp : p.σ=5) (hi : i < k.columns) (hj : j < k.rows) : OffsetSum p k i j x y v := by
  obtain ⟨n₁,n₂,V,F,h₁,h₂,h₃,hF,hs,ht⟩ := h
  exact (ht.sound h₁ h₂ h₃ hF).capped (hs.sound hp (by norm_num) (by norm_num)) hi hj le_rfl

theorem Seven.corners (H : Seven p k) (hi : i < k.columns) (hj : j < k.rows) :
    CornerStages p k i j := by
  refine ⟨?_,H.one.sound hi hj (by norm_num) (by norm_num),
    H.two.sound hi hj (by norm_num) (by norm_num),H.three.sound hi hj (by norm_num) (by norm_num),
    H.four.sound hi hj (by norm_num) (by norm_num),H.five.sound hi hj (by norm_num) (by norm_num),
    H.six.sound hi hj (by norm_num) (by norm_num)⟩
  obtain ⟨n₁,n₂,V,F,v,hs,hv,hv'⟩ := H.start
  exact ⟨v,hv.sound hs hi hj,hv'⟩

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableCluster0At10.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
open Fees.Fixed
set_option maxHeartbeats 500000000
set_option maxRecDepth 120000
set_option autoImplicit false
set_option Elab.async false

theorem row0a10p0_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0 1 0 1 := by
  apply PartitionTest.one
  have h := row0a10p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p1 : Trial :=
  ⟨460,900,93,200,0,
    450,1100,1000,210,230,
    90319483068246901,129239911203134128,82577783740814046,123418079468266318,0,
    0,13796300336110081,68781483404703965,13796300336110081,103538076453756025⟩

theorem row0a10p1_valid : row0a10p1.Valid := by decide +kernel

theorem row0a10p1_flux : row0a10p1.Flux := by decide +kernel

theorem row0a10p1_verified : row0a10p1.claim :=
  BW.Trial.claim_of row0a10p1_valid row0a10p1_flux (by decide +kernel)

theorem row0a10p1_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0 1 1 2 := by
  apply PartitionTest.one
  have h := row0a10p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p2 : Trial :=
  ⟨460,900,93,200,0,
    450,1100,1000,230,250,
    102326305077440214,119215532212800767,80505986533713083,120050623743644099,0,
    0,17059477834170914,63446508699542169,17059477834170914,97035110629161200⟩

theorem row0a10p2_valid : row0a10p2.Valid := by decide +kernel

theorem row0a10p2_flux : row0a10p2.Flux := by decide +kernel

theorem row0a10p2_verified : row0a10p2.claim :=
  BW.Trial.claim_of row0a10p2_valid row0a10p2_flux (by decide +kernel)

theorem row0a10p2_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0 1 2 3 := by
  apply PartitionTest.one
  have h := row0a10p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p3 : Trial :=
  ⟨460,900,93,200,0,
    450,1100,1000,250,290,
    127206600618751355,110130339355189109,83172334299207637,124473898150898424,20000000000000000,
    0,20017077992237428,63155256306970209,24790212101747743,92724751610270334⟩

theorem row0a10p3_valid : row0a10p3.Valid := by decide +kernel

theorem row0a10p3_flux : row0a10p3.Flux := by decide +kernel

theorem row0a10p3_verified : row0a10p3.claim :=
  BW.Trial.claim_of row0a10p3_valid row0a10p3_flux (by decide +kernel)

theorem row0a10p3_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0 1 3 5 := by
  apply PartitionTest.one
  have h := row0a10p3_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p3,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p4 : Trial :=
  ⟨460,900,93,200,0,
    450,1100,1000,290,330,
    153004099114092641,94393463632097061,81345435664204773,124435483337654061,50000000000000000,
    20000000000000000,20886157276791946,60459278387412827,28376195881896974,88357079493821258⟩

theorem row0a10p4_valid : row0a10p4.Valid := by decide +kernel

theorem row0a10p4_flux : row0a10p4.Flux := by decide +kernel

theorem row0a10p4_verified : row0a10p4.claim :=
  BW.Trial.claim_of row0a10p4_valid row0a10p4_flux (by decide +kernel)

theorem row0a10p4_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0 1 5 7 := by
  apply PartitionTest.one
  have h := row0a10p4_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p4,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p5 : Trial :=
  ⟨460,900,93,200,0,
    450,1100,1000,330,370,
    179490011810575201,81367579353184504,79857551425086673,125478299550158815,90000000000000000,
    50000000000000000,19554726962465413,60302824462621260,29367802704182565,87686104121972781⟩

theorem row0a10p5_valid : row0a10p5.Valid := by decide +kernel

theorem row0a10p5_flux : row0a10p5.Flux := by decide +kernel

theorem row0a10p5_verified : row0a10p5.claim :=
  BW.Trial.claim_of row0a10p5_valid row0a10p5_flux (by decide +kernel)

theorem row0a10p5_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0 1 7 9 := by
  apply PartitionTest.one
  have h := row0a10p5_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p5,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p6 : Trial :=
  ⟨460,900,93,200,0,
    450,1100,1000,370,410,
    206483551394311191,70532743264569049,78724640916785628,127046880202514606,120000000000000000,
    90000000000000000,20429502953015965,58295137963769663,27662522996006164,90464873938152988⟩

theorem row0a10p6_valid : row0a10p6.Valid := by decide +kernel

theorem row0a10p6_flux : row0a10p6.Flux := by decide +kernel

theorem row0a10p6_verified : row0a10p6.claim :=
  BW.Trial.claim_of row0a10p6_valid row0a10p6_flux (by decide +kernel)

theorem row0a10p6_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0 1 9 11 := by
  apply PartitionTest.one
  have h := row0a10p6_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p6,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p7 : Trial :=
  ⟨460,900,93,200,0,
    450,1100,1000,410,430,
    220123952641875362,61477948912173556,74394736849372828,121528517029121554,150000000000000000,
    120000000000000000,17721478618707094,56673258230665734,24345518455023999,88875895955719661⟩

theorem row0a10p7_valid : row0a10p7.Valid := by decide +kernel

theorem row0a10p7_flux : row0a10p7.Flux := by decide +kernel

theorem row0a10p7_verified : row0a10p7.claim :=
  BW.Trial.claim_of row0a10p7_valid row0a10p7_flux (by decide +kernel)

theorem row0a10p7_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0 1 11 12 := by
  apply PartitionTest.one
  have h := row0a10p7_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p7,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p8 : Trial :=
  ⟨460,900,93,200,0,
    450,1100,1000,430,450,
    233838671357107301,57513220389501075,74148728830680557,122788296235207389,160000000000000000,
    130000000000000000,19160481874533611,54988246956146946,26055788443941805,87745415785371150⟩

theorem row0a10p8_valid : row0a10p8.Valid := by decide +kernel

theorem row0a10p8_flux : row0a10p8.Flux := by decide +kernel

theorem row0a10p8_verified : row0a10p8.claim :=
  BW.Trial.claim_of row0a10p8_valid row0a10p8_flux (by decide +kernel)

theorem row0a10p8_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0 1 12 13 := by
  apply PartitionTest.one
  have h := row0a10p8_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p8,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p9 : Trial :=
  ⟨460,900,93,200,0,
    450,1100,1000,450,470,
    247613402574313911,53876483475625449,73973307436160376,124209056340424900,180000000000000000,
    150000000000000000,18553158929642308,55420148506518068,25284951952989096,89646340369112151⟩

theorem row0a10p9_valid : row0a10p9.Valid := by decide +kernel

theorem row0a10p9_flux : row0a10p9.Flux := by decide +kernel

theorem row0a10p9_verified : row0a10p9.claim :=
  BW.Trial.claim_of row0a10p9_valid row0a10p9_flux (by decide +kernel)

theorem row0a10p9_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0 1 13 14 := by
  apply PartitionTest.one
  have h := row0a10p9_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p9,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p10 : Trial :=
  ⟨460,900,93,200,0,
    450,1100,1000,470,490,
    261435039173773036,50537013441540176,73908498515716828,125830631835939305,200000000000000000,
    170000000000000000,17962481372047280,55946017143669548,24533919470199180,91716501866648957⟩

theorem row0a10p10_valid : row0a10p10.Valid := by decide +kernel

theorem row0a10p10_flux : row0a10p10.Flux := by decide +kernel

theorem row0a10p10_verified : row0a10p10.claim :=
  BW.Trial.claim_of row0a10p10_valid row0a10p10_flux (by decide +kernel)

theorem row0a10p10_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 0 1 14 15 := by
  apply PartitionTest.one
  have h := row0a10p10_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p10,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p11 : Trial :=
  ⟨460,900,93,200,0,
    450,1300,1100,190,250,
    109864387735462396,126271923373570515,83994726094011316,125647623131878885,0,
    0,18556194784661232,65438531309350084,18556194784661232,100497996529252567⟩

theorem row0a10p11_valid : row0a10p11.Valid := by decide +kernel

theorem row0a10p11_flux : row0a10p11.Flux := by decide +kernel

theorem row0a10p11_verified : row0a10p11.claim :=
  BW.Trial.claim_of row0a10p11_valid row0a10p11_flux (by decide +kernel)

theorem row0a10p11_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 1 3 0 3 := by
  apply PartitionTest.one
  have h := row0a10p11_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p11,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p12 : Trial :=
  ⟨460,900,93,200,0,
    450,1300,1100,250,310,
    150204847213521923,97137053695805854,79829493387829929,121156369834804691,50000000000000000,
    10000000000000000,18929297335416752,60900196052413177,28967259455967339,84715583389002970⟩

theorem row0a10p12_valid : row0a10p12.Valid := by decide +kernel

theorem row0a10p12_flux : row0a10p12.Flux := by decide +kernel

theorem row0a10p12_verified : row0a10p12.claim :=
  BW.Trial.claim_of row0a10p12_valid row0a10p12_flux (by decide +kernel)

theorem row0a10p12_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 1 3 3 6 := by
  apply PartitionTest.one
  have h := row0a10p12_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p12,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p13 : Trial :=
  ⟨460,900,93,200,0,
    450,1300,1100,310,370,
    192443609465531033,75716189832403712,76639700167300354,121263963891622816,100000000000000000,
    70000000000000000,19348293374553141,57291406792747213,26619902850397293,86581922672329381⟩

theorem row0a10p13_valid : row0a10p13.Valid := by decide +kernel

theorem row0a10p13_flux : row0a10p13.Flux := by decide +kernel

theorem row0a10p13_verified : row0a10p13.claim :=
  BW.Trial.claim_of row0a10p13_valid row0a10p13_flux (by decide +kernel)

theorem row0a10p13_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 1 3 6 9 := by
  apply PartitionTest.one
  have h := row0a10p13_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p13,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p14 : Trial :=
  ⟨460,900,93,200,0,
    450,1300,1100,370,430,
    235901960602812768,59782344867612223,74400767904180484,122810510860009780,160000000000000000,
    130000000000000000,17665574014338865,56735193889841619,24476750858121554,89550201260298752⟩

theorem row0a10p14_valid : row0a10p14.Valid := by decide +kernel

theorem row0a10p14_flux : row0a10p14.Flux := by decide +kernel

theorem row0a10p14_verified : row0a10p14.claim :=
  BW.Trial.claim_of row0a10p14_valid row0a10p14_flux (by decide +kernel)

theorem row0a10p14_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 1 3 9 12 := by
  apply PartitionTest.one
  have h := row0a10p14_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p14,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a10p15 : Trial :=
  ⟨460,900,93,200,0,
    450,1300,1100,430,490,
    280100421839364542,47798518604337001,73032755661240751,125917849108133464,210000000000000000,
    180000000000000000,18097279447255591,54935476213985160,24914430831244248,90834880379105163⟩

theorem row0a10p15_valid : row0a10p15.Valid := by decide +kernel

theorem row0a10p15_flux : row0a10p15.Flux := by decide +kernel

theorem row0a10p15_verified : row0a10p15.claim :=
  BW.Trial.claim_of row0a10p15_valid row0a10p15_flux (by decide +kernel)

theorem row0a10p15_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) 1 3 12 15 := by
  apply PartitionTest.one
  have h := row0a10p15_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 85599501014563787)) (G:=(coeff 127969596893406830)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a10p15,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem block0a10_source : WideSource .early 0.46 0.90 0.093 0.20 0 0.45 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 85599501014563787) (coeff 127969596893406830) :=
  PartitionTest.sound (PartitionTest.vertical (y:=1) (by decide) (PartitionTest.horizontal (y:=1) (by decide) row0a10p0_promoted (PartitionTest.horizontal (y:=2) (by decide) row0a10p1_promoted (PartitionTest.horizontal (y:=3) (by decide) row0a10p2_promoted (PartitionTest.horizontal (y:=5) (by decide) row0a10p3_promoted (PartitionTest.horizontal (y:=7) (by decide) row0a10p4_promoted (PartitionTest.horizontal (y:=9) (by decide) row0a10p5_promoted (PartitionTest.horizontal (y:=11) (by decide) row0a10p6_promoted (PartitionTest.horizontal (y:=12) (by decide) row0a10p7_promoted (PartitionTest.horizontal (y:=13) (by decide) row0a10p8_promoted (PartitionTest.horizontal (y:=14) (by decide) row0a10p9_promoted row0a10p10_promoted)))))))))) (PartitionTest.horizontal (y:=3) (by decide) row0a10p11_promoted (PartitionTest.horizontal (y:=6) (by decide) row0a10p12_promoted (PartitionTest.horizontal (y:=9) (by decide) row0a10p13_promoted (PartitionTest.horizontal (y:=12) (by decide) row0a10p14_promoted row0a10p15_promoted)))))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
