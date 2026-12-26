/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWTrial
public import WitsBenchmark.CP85Dispatch
public import WitsBenchmark.CP62NoiseJoint
public import WitsBenchmark.BWJ0A10Source

@[expose] public section

-- V14StableCap225.lean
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

def half225p0 : Trial :=
  ⟨460,900,93,200,0,
    225,1300,1000,190,210,
    84502875475915432,140315564645073032,86544875355335581,111736378338472610,0,
    0,11868928960668658,74675946394666923,11868928960668658,94092387266626788⟩

theorem half225p0_valid : half225p0.Valid := by decide +kernel

theorem half225p0_flux : half225p0.Flux := by decide +kernel

theorem half225p0_verified : half225p0.claim :=
  BW.Trial.claim_of half225p0_valid half225p0_flux (by decide +kernel)

theorem half225p0_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.225 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) 0 3 0 1 := by
  apply PartitionTest.one
  have h := half225p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 87337678189365197)) (G:=(coeff 114041293465002946)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [half225p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def half225p1 : Trial :=
  ⟨460,900,93,200,0,
    225,1300,1000,210,250,
    109864387735462396,129239911203134128,87337678189365197,113962813653443527,0,
    0,18556194784661232,68781483404703965,18556194784661232,89068777452047213⟩

theorem half225p1_valid : half225p1.Valid := by decide +kernel

theorem half225p1_flux : half225p1.Flux := by decide +kernel

theorem half225p1_verified : half225p1.claim :=
  BW.Trial.claim_of half225p1_valid half225p1_flux (by decide +kernel)

theorem half225p1_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.225 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) 0 3 1 3 := by
  apply PartitionTest.one
  have h := half225p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 87337678189365197)) (G:=(coeff 114041293465002946)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [half225p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def half225p2 : Trial :=
  ⟨460,900,93,200,0,
    225,1300,1000,250,290,
    136505823382917902,110130339355189109,85016595538938746,111626457114169685,20000000000000000,
    0,21861339231968537,63155256306970209,26992760455523023,78238905420099444⟩

theorem half225p2_valid : half225p2.Valid := by decide +kernel

theorem half225p2_flux : half225p2.Flux := by decide +kernel

theorem half225p2_verified : half225p2.claim :=
  BW.Trial.claim_of half225p2_valid half225p2_flux (by decide +kernel)

theorem half225p2_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.225 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) 0 3 3 5 := by
  apply PartitionTest.one
  have h := half225p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 87337678189365197)) (G:=(coeff 114041293465002946)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [half225p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def half225p3 : Trial :=
  ⟨460,900,93,200,0,
    225,1300,1000,290,330,
    164112207922477854,94393463632097061,83272784202122800,111673782217929001,60000000000000000,
    30000000000000000,20560326829644445,62712457372478355,28158383118469940,77104379796200927⟩

theorem half225p3_valid : half225p3.Valid := by decide +kernel

theorem half225p3_flux : half225p3.Flux := by decide +kernel

theorem half225p3_verified : half225p3.claim :=
  BW.Trial.claim_of half225p3_valid half225p3_flux (by decide +kernel)

theorem half225p3_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.225 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) 0 3 5 7 := by
  apply PartitionTest.one
  have h := half225p3_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 87337678189365197)) (G:=(coeff 114041293465002946)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [half225p3,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def half225p4 : Trial :=
  ⟨460,900,93,200,0,
    225,1300,1000,330,370,
    192443609465531033,81367579353184504,81883691269973489,112760162152013735,100000000000000000,
    60000000000000000,19348293374553141,62535397895420348,29361745126015369,76418947090665547⟩

theorem half225p4_valid : half225p4.Valid := by decide +kernel

theorem half225p4_flux : half225p4.Flux := by decide +kernel

theorem half225p4_verified : half225p4.claim :=
  BW.Trial.claim_of half225p4_valid half225p4_flux (by decide +kernel)

theorem half225p4_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.225 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) 0 3 7 9 := by
  apply PartitionTest.one
  have h := half225p4_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 87337678189365197)) (G:=(coeff 114041293465002946)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [half225p4,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def half225p5 : Trial :=
  ⟨460,900,93,200,0,
    225,1300,1000,370,410,
    221313077960491618,70532743264569049,80832463137863997,114041293465002946,130000000000000000,
    100000000000000000,20378636894757997,60453826243106000,27802355670910147,78835337687223896⟩

theorem half225p5_valid : half225p5.Valid := by decide +kernel

theorem half225p5_flux : half225p5.Flux := by decide +kernel

theorem half225p5_verified : half225p5.claim :=
  BW.Trial.claim_of half225p5_valid half225p5_flux (by decide +kernel)

theorem half225p5_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.225 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) 0 3 9 11 := by
  apply PartitionTest.one
  have h := half225p5_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 87337678189365197)) (G:=(coeff 114041293465002946)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [half225p5,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def half225p6 : Trial :=
  ⟨460,900,93,200,0,
    225,1300,1000,410,430,
    235901960602812768,61477948912173556,76444488049156161,109216733469714761,160000000000000000,
    120000000000000000,17665574014338865,58778914034817296,27053683567697150,74959962836667561⟩

theorem half225p6_valid : half225p6.Valid := by decide +kernel

theorem half225p6_flux : half225p6.Flux := by decide +kernel

theorem half225p6_verified : half225p6.claim :=
  BW.Trial.claim_of half225p6_valid half225p6_flux (by decide +kernel)

theorem half225p6_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.225 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) 0 3 11 12 := by
  apply PartitionTest.one
  have h := half225p6_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 87337678189365197)) (G:=(coeff 114041293465002946)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [half225p6,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def half225p7 : Trial :=
  ⟨460,900,93,200,0,
    225,1300,1000,430,450,
    250572060514544406,57513220389501075,76243198389507508,110286738338903010,170000000000000000,
    140000000000000000,19208560689244776,57034637700262732,26323624335972734,76506526814906115⟩

theorem half225p7_valid : half225p7.Valid := by decide +kernel

theorem half225p7_flux : half225p7.Flux := by decide +kernel

theorem half225p7_verified : half225p7.claim :=
  BW.Trial.claim_of half225p7_valid half225p7_flux (by decide +kernel)

theorem half225p7_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.225 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) 0 3 12 13 := by
  apply PartitionTest.one
  have h := half225p7_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 87337678189365197)) (G:=(coeff 114041293465002946)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [half225p7,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def half225p8 : Trial :=
  ⟨460,900,93,200,0,
    225,1300,1000,450,470,
    265309174711261202,53876483475625449,76136564927932184,111537277714067205,190000000000000000,
    160000000000000000,18646014288387844,57490550639544340,25610904245574591,78202187927425161⟩

theorem half225p8_valid : half225p8.Valid := by decide +kernel

theorem half225p8_flux : half225p8.Flux := by decide +kernel

theorem half225p8_verified : half225p8.claim :=
  BW.Trial.claim_of half225p8_valid half225p8_flux (by decide +kernel)

theorem half225p8_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.225 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) 0 3 13 14 := by
  apply PartitionTest.one
  have h := half225p8_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 87337678189365197)) (G:=(coeff 114041293465002946)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [half225p8,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def half225p9 : Trial :=
  ⟨460,900,93,200,0,
    225,1300,1000,470,490,
    280100421839364542,50537013441540176,76142565209448291,112979721416582289,210000000000000000,
    180000000000000000,18097279447255591,58045285762192700,24914430831244248,80058457256224044⟩

theorem half225p9_valid : half225p9.Valid := by decide +kernel

theorem half225p9_flux : half225p9.Flux := by decide +kernel

theorem half225p9_verified : half225p9.claim :=
  BW.Trial.claim_of half225p9_valid half225p9_flux (by decide +kernel)

theorem half225p9_promoted : PartitionTest .early 0.46 0.90 0.093 0.20 0 0.225 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) 0 3 14 15 := by
  apply PartitionTest.one
  have h := half225p9_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 280100421839364542)) (m₂:=(coeff 140315564645073032)) (R:=(coeff 87337678189365197)) (G:=(coeff 114041293465002946)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [half225p9,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem half225_source : WideSource .early 0.46 0.90 0.093 0.20 0 0.225 (coeff 280100421839364542) (coeff 140315564645073032) (coeff 87337678189365197) (coeff 114041293465002946) :=
  PartitionTest.sound (PartitionTest.horizontal (y:=9) (by decide) (PartitionTest.horizontal (y:=3) (by decide) (PartitionTest.horizontal (y:=1) (by decide) half225p0_promoted half225p1_promoted) (PartitionTest.horizontal (y:=5) (by decide) half225p2_promoted (PartitionTest.horizontal (y:=7) (by decide) half225p3_promoted half225p4_promoted))) (PartitionTest.horizontal (y:=12) (by decide) (PartitionTest.horizontal (y:=11) (by decide) half225p5_promoted half225p6_promoted) (PartitionTest.horizontal (y:=13) (by decide) half225p7_promoted (PartitionTest.horizontal (y:=14) (by decide) half225p8_promoted half225p9_promoted))))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
