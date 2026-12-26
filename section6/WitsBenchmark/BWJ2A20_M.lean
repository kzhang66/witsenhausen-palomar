/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWTrial
public import WitsBenchmark.CP75Rapid
public import WitsBenchmark.CP62NoiseJoint

@[expose] public section

/-! ### BWJ2A20 -/
section
-- V14StableCluster2At20.lean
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

def row2a20p0 : Trial :=
  ⟨460,450,74,80,460,
    450,4100,2000,190,330,
    200376045633715131,19192119145024308,20866614383462979,26985534287599522,120000000000000000,
    120000000000000000,7956652832639126,12909961550823853,7956652832639126,16694959932603906⟩

theorem row2a20p0_valid : row2a20p0.Valid := by decide +kernel

theorem row2a20p0_flux : row2a20p0.Flux := by decide +kernel

theorem row2a20p0_verified : row2a20p0.claim :=
  BW.Trial.claim_of row2a20p0_valid row2a20p0_flux (by decide +kernel)

theorem row2a20p0_promoted : PartitionTest .late 0.46 0.45 0.080 0.080 0.46 0.45 (coeff 406491646295721796) (coeff 19192119145024308) (coeff 24111157571842526) (coeff 35404326794152227) 0 21 0 7 := by
  apply PartitionTest.one
  have h := row2a20p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 406491646295721796)) (m₂:=(coeff 19192119145024308)) (R:=(coeff 24111157571842526)) (G:=(coeff 35404326794152227)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row2a20p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row2a20p1 : Trial :=
  ⟨460,450,74,80,460,
    450,4100,2000,330,470,
    303458421910685106,6743178623847351,22285360097858444,29429371338201445,220000000000000000,
    220000000000000000,8382858424274175,13902501673584269,8382858424274175,18566908049252161⟩

theorem row2a20p1_valid : row2a20p1.Valid := by decide +kernel

theorem row2a20p1_flux : row2a20p1.Flux := by decide +kernel

theorem row2a20p1_verified : row2a20p1.claim :=
  BW.Trial.claim_of row2a20p1_valid row2a20p1_flux (by decide +kernel)

theorem row2a20p1_promoted : PartitionTest .late 0.46 0.45 0.080 0.080 0.46 0.45 (coeff 406491646295721796) (coeff 19192119145024308) (coeff 24111157571842526) (coeff 35404326794152227) 0 21 7 14 := by
  apply PartitionTest.one
  have h := row2a20p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 406491646295721796)) (m₂:=(coeff 19192119145024308)) (R:=(coeff 24111157571842526)) (G:=(coeff 35404326794152227)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row2a20p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row2a20p2 : Trial :=
  ⟨460,450,74,80,460,
    450,4100,2000,470,610,
    406491646295721796,2551203929953121,24111157571842526,35404326794152227,320000000000000000,
    320000000000000000,8808299557493922,15302858014348604,8808299557493922,22503516620207411⟩

theorem row2a20p2_valid : row2a20p2.Valid := by decide +kernel

theorem row2a20p2_flux : row2a20p2.Flux := by decide +kernel

theorem row2a20p2_verified : row2a20p2.claim :=
  BW.Trial.claim_of row2a20p2_valid row2a20p2_flux (by decide +kernel)

theorem row2a20p2_promoted : PartitionTest .late 0.46 0.45 0.080 0.080 0.46 0.45 (coeff 406491646295721796) (coeff 19192119145024308) (coeff 24111157571842526) (coeff 35404326794152227) 0 21 14 21 := by
  apply PartitionTest.one
  have h := row2a20p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 406491646295721796)) (m₂:=(coeff 19192119145024308)) (R:=(coeff 24111157571842526)) (G:=(coeff 35404326794152227)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row2a20p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem block2a20_source : WideSource .late 0.46 0.45 0.080 0.080 0.46 0.45 (coeff 406491646295721796) (coeff 19192119145024308) (coeff 24111157571842526) (coeff 35404326794152227) :=
  PartitionTest.sound (PartitionTest.horizontal (y:=7) (by decide) row2a20p0_promoted (PartitionTest.horizontal (y:=14) (by decide) row2a20p1_promoted row2a20p2_promoted))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableSlab2At20.lean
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

def offer2a20p0 : Offer := ⟨.late,460000000000000000,450000000000000000,-460000000000000000,-5000000000000000,406491646295721796,19192119145024308,24111157571842526,35404326794152227,4200000000000000000⟩
def offer2a20p0_knots : List ℕ := ([256,384,500,564,628,692,756,788,847,886,948,1036,1142,1245,1325,1378] ++ [1408,1444,1494,1558,1622,1686,1750,1814,1878,1942,2070,2198,2326,2710,3350,5000])

theorem offer2a20p0_grid : offer2a20p0.grid 0 offer2a20p0_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer2a20p0_due : offer2a20p0.bill 0 offer2a20p0_knots ≤ 277166927034655533886938973693076642968000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer2a20p0_verified :
    coeff 622706096357802552 ≤ debit offer2a20p0.k.start (coeff offer2a20p0.w) (coeff offer2a20p0.W)
      (coeff offer2a20p0.X) (coeff offer2a20p0.Y) (coeff offer2a20p0.m₁) (coeff offer2a20p0.m₂)
      (coeff offer2a20p0.V) (coeff offer2a20p0.F) (coeff offer2a20p0.D) :=
  Offer.by_slabs (p:=offer2a20p0) (by decide +kernel) (by decide +kernel)
    offer2a20p0_grid (by decide +kernel) offer2a20p0_due (by decide +kernel)

theorem offer2a20p0_leaf : PriceTree .late 0.46 0.45 0.6157 (coeff 406491646295721796) (coeff 19192119145024308) (coeff 24111157571842526) (coeff 35404326794152227) (-0.46) ((-5:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 622706096357802552)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer2a20p0_verified
  norm_num [offer2a20p0,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer2a20p1 : Offer := ⟨.late,460000000000000000,450000000000000000,-5000000000000000,450000000000000000,406491646295721796,19192119145024308,24111157571842526,35404326794152227,4200000000000000000⟩
def offer2a20p1_knots : List ℕ := ((([64,128,192,224,256,288,320,352,384,400,416,432,448,464,480,500,516,532] ++ [548,564,580,596,612,628,644,660,676,684,692,700,708,716,727,735,751,783,815]) ++ ([847,879,911,943,959,975,991,1007,1023,1039,1055,1071,1087,1103,1119,1135,1151,1159,1167] ++ [1175,1183,1191,1199,1207,1215,1223,1231,1239,1247,1255,1263,1271,1279,1287,1295,1303,1311,1321])) ++ (([1329,1337,1345,1353,1361,1369,1377,1385,1393,1401,1409,1417,1425,1433,1441,1449,1457,1465,1473] ++ [1481,1489,1497,1505,1513,1521,1529,1537,1545,1553,1561,1569,1577,1585,1601,1617,1633,1649,1665]) ++ ([1681,1697,1713,1729,1745,1753,1766,1782,1798,1814,1830,1846,1862,1878,1894,1910,1926,1942,1958] ++ [1974,1990,2006,2038,2070,2102,2134,2166,2198,2230,2262,2326,2390,2454,2582,2710,2966,3350,5000])))

theorem offer2a20p1_grid : offer2a20p1.grid 0 offer2a20p1_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer2a20p1_due : offer2a20p1.bill 0 offer2a20p1_knots ≤ 284008561237407873612356608938544107154000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer2a20p1_verified :
    coeff 615864462155050213 ≤ debit offer2a20p1.k.start (coeff offer2a20p1.w) (coeff offer2a20p1.W)
      (coeff offer2a20p1.X) (coeff offer2a20p1.Y) (coeff offer2a20p1.m₁) (coeff offer2a20p1.m₂)
      (coeff offer2a20p1.V) (coeff offer2a20p1.F) (coeff offer2a20p1.D) :=
  Offer.by_slabs (p:=offer2a20p1) (by decide +kernel) (by decide +kernel)
    offer2a20p1_grid (by decide +kernel) offer2a20p1_due (by decide +kernel)

theorem offer2a20p1_leaf : PriceTree .late 0.46 0.45 0.6157 (coeff 406491646295721796) (coeff 19192119145024308) (coeff 24111157571842526) (coeff 35404326794152227) (((-5:ℝ)/1000)) 0.45 := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 615864462155050213)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer2a20p1_verified
  norm_num [offer2a20p1,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem block2a20_test : BranchTest .late 0.46 0.45 0.080 0.080 0.6157 := by
  refine ⟨_,_,_,_,?_,?_,?_,block2a20_source,(PriceTree.join offer2a20p0_leaf offer2a20p1_leaf)⟩ <;> norm_num [coeff,Fees.Fixed.scale]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
end

/-! ### BWJ3A20 -/
section
-- V14StableCluster3At20.lean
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

def row3a20p0 : Trial :=
  ⟨380,360,62,62,380,
    360,4100,2000,190,310,
    155575769399087084,14874414281159211,12544308825845240,14862842264423153,100000000000000000,
    100000000000000000,4108002397095976,8436306428749264,4108002397095976,9968727352256696⟩

theorem row3a20p0_valid : row3a20p0.Valid := by decide +kernel

theorem row3a20p0_flux : row3a20p0.Flux := by decide +kernel

theorem row3a20p0_verified : row3a20p0.claim :=
  BW.Trial.claim_of row3a20p0_valid row3a20p0_flux (by decide +kernel)

theorem row3a20p0_promoted : PartitionTest .late 0.38 0.36 0.062 0.062 0.38 0.36 (coeff 340574082031550694) (coeff 14874414281159211) (coeff 13854201907411735) (coeff 17746764877466151) 0 21 0 6 := by
  apply PartitionTest.one
  have h := row3a20p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 340574082031550694)) (m₂:=(coeff 14874414281159211)) (R:=(coeff 13854201907411735)) (G:=(coeff 17746764877466151)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row3a20p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row3a20p1 : Trial :=
  ⟨380,360,62,62,380,
    360,4100,2000,310,430,
    229561888808266144,6040847012428957,13599189519014913,16220310648640099,170000000000000000,
    170000000000000000,4547421292578156,9051768226436757,4547421292578156,10832178814177328⟩

theorem row3a20p1_valid : row3a20p1.Valid := by decide +kernel

theorem row3a20p1_flux : row3a20p1.Flux := by decide +kernel

theorem row3a20p1_verified : row3a20p1.claim :=
  BW.Trial.claim_of row3a20p1_valid row3a20p1_flux (by decide +kernel)

theorem row3a20p1_promoted : PartitionTest .late 0.38 0.36 0.062 0.062 0.38 0.36 (coeff 340574082031550694) (coeff 14874414281159211) (coeff 13854201907411735) (coeff 17746764877466151) 0 21 6 12 := by
  apply PartitionTest.one
  have h := row3a20p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 340574082031550694)) (m₂:=(coeff 14874414281159211)) (R:=(coeff 13854201907411735)) (G:=(coeff 17746764877466151)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row3a20p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row3a20p2 : Trial :=
  ⟨380,360,62,62,380,
    360,4100,2000,430,530,
    291264938684945180,2590667582633435,13285770187917801,16457028385639423,230000000000000000,
    230000000000000000,4719055544064817,8566714643852984,4719055544064817,10643317579872799⟩

theorem row3a20p2_valid : row3a20p2.Valid := by decide +kernel

theorem row3a20p2_flux : row3a20p2.Flux := by decide +kernel

theorem row3a20p2_verified : row3a20p2.claim :=
  BW.Trial.claim_of row3a20p2_valid row3a20p2_flux (by decide +kernel)

theorem row3a20p2_promoted : PartitionTest .late 0.38 0.36 0.062 0.062 0.38 0.36 (coeff 340574082031550694) (coeff 14874414281159211) (coeff 13854201907411735) (coeff 17746764877466151) 0 21 12 17 := by
  apply PartitionTest.one
  have h := row3a20p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 340574082031550694)) (m₂:=(coeff 14874414281159211)) (R:=(coeff 13854201907411735)) (G:=(coeff 17746764877466151)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row3a20p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row3a20p3 : Trial :=
  ⟨380,360,62,62,380,
    360,4100,2000,530,610,
    340574082031550694,1333203140011999,12881702604108065,16685631983297898,290000000000000000,
    290000000000000000,3486560953723046,9395141650385019,3486560953723046,12152432464978977⟩

theorem row3a20p3_valid : row3a20p3.Valid := by decide +kernel

theorem row3a20p3_flux : row3a20p3.Flux := by decide +kernel

theorem row3a20p3_verified : row3a20p3.claim :=
  BW.Trial.claim_of row3a20p3_valid row3a20p3_flux (by decide +kernel)

theorem row3a20p3_promoted : PartitionTest .late 0.38 0.36 0.062 0.062 0.38 0.36 (coeff 340574082031550694) (coeff 14874414281159211) (coeff 13854201907411735) (coeff 17746764877466151) 0 21 17 21 := by
  apply PartitionTest.one
  have h := row3a20p3_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 340574082031550694)) (m₂:=(coeff 14874414281159211)) (R:=(coeff 13854201907411735)) (G:=(coeff 17746764877466151)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row3a20p3,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem block3a20_source : WideSource .late 0.38 0.36 0.062 0.062 0.38 0.36 (coeff 340574082031550694) (coeff 14874414281159211) (coeff 13854201907411735) (coeff 17746764877466151) :=
  PartitionTest.sound (PartitionTest.horizontal (y:=6) (by decide) row3a20p0_promoted (PartitionTest.horizontal (y:=12) (by decide) row3a20p1_promoted (PartitionTest.horizontal (y:=17) (by decide) row3a20p2_promoted row3a20p3_promoted)))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableSlab3At20.lean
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

def offer3a20p0 : Offer := ⟨.late,380000000000000000,360000000000000000,-380000000000000000,-10000000000000000,340574082031550694,14874414281159211,13854201907411735,17746764877466151,4200000000000000000⟩
def offer3a20p0_knots : List ℕ := ([256,320,384,448,500,564,596,628,660,692,724,756,789,805,836,892,984,1112,1251,1366,1440,1480] ++ [1508,1542,1558,1590,1622,1654,1686,1718,1750,1782,1814,1878,1942,2006,2070,2134,2198,2326,2454,2710,3350,5000])

theorem offer3a20p0_grid : offer3a20p0.grid 0 offer3a20p0_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer3a20p0_due : offer3a20p0.bill 0 offer3a20p0_knots ≤ 144674335442630810510661967597040243516000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer3a20p0_verified :
    coeff 810114006354536423 ≤ debit offer3a20p0.k.start (coeff offer3a20p0.w) (coeff offer3a20p0.W)
      (coeff offer3a20p0.X) (coeff offer3a20p0.Y) (coeff offer3a20p0.m₁) (coeff offer3a20p0.m₂)
      (coeff offer3a20p0.V) (coeff offer3a20p0.F) (coeff offer3a20p0.D) :=
  Offer.by_slabs (p:=offer3a20p0) (by decide +kernel) (by decide +kernel)
    offer3a20p0_grid (by decide +kernel) offer3a20p0_due (by decide +kernel)

theorem offer3a20p0_leaf : PriceTree .late 0.38 0.36 0.8090 (coeff 340574082031550694) (coeff 14874414281159211) (coeff 13854201907411735) (coeff 17746764877466151) (-0.38) ((-10:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 810114006354536423)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer3a20p0_verified
  norm_num [offer3a20p0,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer3a20p1 : Offer := ⟨.late,380000000000000000,360000000000000000,-10000000000000000,175000000000000000,340574082031550694,14874414281159211,13854201907411735,17746764877466151,4200000000000000000⟩
def offer3a20p1_knots : List ℕ := ([256,320,384,448,500,564,596,628,660,692,718,750,782,859,942,1012,1097,1184,1259,1314,1349,1394,1426] ++ [1447,1479,1511,1543,1575,1607,1639,1671,1703,1735,1782,1814,1878,1942,2006,2070,2134,2198,2326,2454,2710,3350,5000])

theorem offer3a20p1_grid : offer3a20p1.grid 0 offer3a20p1_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer3a20p1_due : offer3a20p1.bill 0 offer3a20p1_knots ≤ 146675387905949199035599250332953104696000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer3a20p1_verified :
    coeff 810542486002943150 ≤ debit offer3a20p1.k.start (coeff offer3a20p1.w) (coeff offer3a20p1.W)
      (coeff offer3a20p1.X) (coeff offer3a20p1.Y) (coeff offer3a20p1.m₁) (coeff offer3a20p1.m₂)
      (coeff offer3a20p1.V) (coeff offer3a20p1.F) (coeff offer3a20p1.D) :=
  Offer.by_slabs (p:=offer3a20p1) (by decide +kernel) (by decide +kernel)
    offer3a20p1_grid (by decide +kernel) offer3a20p1_due (by decide +kernel)

theorem offer3a20p1_leaf : PriceTree .late 0.38 0.36 0.8090 (coeff 340574082031550694) (coeff 14874414281159211) (coeff 13854201907411735) (coeff 17746764877466151) (((-10:ℝ)/1000)) ((175:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 810542486002943150)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer3a20p1_verified
  norm_num [offer3a20p1,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer3a20p2 : Offer := ⟨.late,380000000000000000,360000000000000000,175000000000000000,360000000000000000,340574082031550694,14874414281159211,13854201907411735,17746764877466151,4200000000000000000⟩
def offer3a20p2_knots : List ℕ := ((([128,192,256,288,320,352,384,416,448,464,480,500,516,532,548,564,580] ++ [596,612,628,644,660,676,684,700,716,748,780,812,844,884,922,950,970,994]) ++ ([1021,1050,1080,1108,1133,1155,1172,1185,1195,1203,1215,1223,1231,1239,1247,1255,1263] ++ [1271,1279,1287,1295,1303,1311,1319,1327,1335,1343,1351,1359,1367,1375,1383,1391,1399,1407])) ++ (([1415,1423,1431,1439,1447,1455,1463,1471,1479,1487,1495,1503,1511,1519,1527,1535,1543] ++ [1551,1559,1567,1575,1583,1591,1599,1607,1615,1623,1631,1639,1647,1663,1679,1695,1711,1727]) ++ ([1743,1759,1775,1791,1807,1823,1839,1855,1871,1887,1903,1919,1935,1951,1967,1990,2006,2022] ++ [2038,2070,2102,2134,2166,2198,2230,2262,2294,2326,2390,2454,2518,2582,2710,2966,3350,5000])))

theorem offer3a20p2_grid : offer3a20p2.grid 0 offer3a20p2_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer3a20p2_due : offer3a20p2.bill 0 offer3a20p2_knots ≤ 145745258634475909183850423620181467836000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer3a20p2_verified :
    coeff 809043083162691324 ≤ debit offer3a20p2.k.start (coeff offer3a20p2.w) (coeff offer3a20p2.W)
      (coeff offer3a20p2.X) (coeff offer3a20p2.Y) (coeff offer3a20p2.m₁) (coeff offer3a20p2.m₂)
      (coeff offer3a20p2.V) (coeff offer3a20p2.F) (coeff offer3a20p2.D) :=
  Offer.by_slabs (p:=offer3a20p2) (by decide +kernel) (by decide +kernel)
    offer3a20p2_grid (by decide +kernel) offer3a20p2_due (by decide +kernel)

theorem offer3a20p2_leaf : PriceTree .late 0.38 0.36 0.8090 (coeff 340574082031550694) (coeff 14874414281159211) (coeff 13854201907411735) (coeff 17746764877466151) (((175:ℝ)/1000)) 0.36 := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 809043083162691324)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer3a20p2_verified
  norm_num [offer3a20p2,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem block3a20_test : BranchTest .late 0.38 0.36 0.062 0.062 0.8090 := by
  refine ⟨_,_,_,_,?_,?_,?_,block3a20_source,(PriceTree.join offer3a20p0_leaf (PriceTree.join offer3a20p1_leaf offer3a20p2_leaf))⟩ <;> norm_num [coeff,Fees.Fixed.scale]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
end

/-! ### BWJ4A13 -/
section
-- V14StableCluster4At13.lean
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

def row4a13p0 : Trial :=
  ⟨305,290,50,50,305,
    290,2000,1300,190,250,
    71829354917390132,25786854648675042,8403375217101505,9423683364608897,40000000000000000,
    40000000000000000,2407087323845709,5996287893255796,2407087323845709,6698750409469329⟩

theorem row4a13p0_valid : row4a13p0.Valid := by decide +kernel

theorem row4a13p0_flux : row4a13p0.Flux := by decide +kernel

theorem row4a13p0_verified : row4a13p0.claim :=
  BW.Trial.claim_of row4a13p0_valid row4a13p0_flux (by decide +kernel)

theorem row4a13p0_promoted : PartitionTest .middle 0.305 0.29 0.050 0.050 0.305 0.29 (coeff 177961569684720157) (coeff 25786854648675042) (coeff 11236476718667011) (coeff 12715259734711155) 0 7 0 3 := by
  apply PartitionTest.one
  have h := row4a13p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 177961569684720157)) (m₂:=(coeff 25786854648675042)) (R:=(coeff 11236476718667011)) (G:=(coeff 12715259734711155)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row4a13p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row4a13p1 : Trial :=
  ⟨305,290,50,50,305,
    290,2000,1300,250,350,
    114881413510263869,19031993088373776,10859723950677548,12201239674912053,70000000000000000,
    70000000000000000,4084517526698612,6775206423978936,4084517526698612,7598466031806154⟩

theorem row4a13p1_valid : row4a13p1.Valid := by decide +kernel

theorem row4a13p1_flux : row4a13p1.Flux := by decide +kernel

theorem row4a13p1_verified : row4a13p1.claim :=
  BW.Trial.claim_of row4a13p1_valid row4a13p1_flux (by decide +kernel)

theorem row4a13p1_promoted : PartitionTest .middle 0.305 0.29 0.050 0.050 0.305 0.29 (coeff 177961569684720157) (coeff 25786854648675042) (coeff 11236476718667011) (coeff 12715259734711155) 0 7 3 8 := by
  apply PartitionTest.one
  have h := row4a13p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 177961569684720157)) (m₂:=(coeff 25786854648675042)) (R:=(coeff 11236476718667011)) (G:=(coeff 12715259734711155)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row4a13p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row4a13p2 : Trial :=
  ⟨305,290,50,50,305,
    290,2000,1300,350,430,
    150711348384389751,11815422819203382,11142420369579430,12554724219459097,110000000000000000,
    110000000000000000,3951141094007650,7191279275571780,3951141094007650,8116662691687414⟩

theorem row4a13p2_valid : row4a13p2.Valid := by decide +kernel

theorem row4a13p2_flux : row4a13p2.Flux := by decide +kernel

theorem row4a13p2_verified : row4a13p2.claim :=
  BW.Trial.claim_of row4a13p2_valid row4a13p2_flux (by decide +kernel)

theorem row4a13p2_promoted : PartitionTest .middle 0.305 0.29 0.050 0.050 0.305 0.29 (coeff 177961569684720157) (coeff 25786854648675042) (coeff 11236476718667011) (coeff 12715259734711155) 0 7 8 12 := by
  apply PartitionTest.one
  have h := row4a13p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 177961569684720157)) (m₂:=(coeff 25786854648675042)) (R:=(coeff 11236476718667011)) (G:=(coeff 12715259734711155)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row4a13p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row4a13p3 : Trial :=
  ⟨305,290,50,50,305,
    290,2000,1300,430,490,
    177961569684720157,8281039851927252,11236476718667011,12715259734711155,140000000000000000,
    140000000000000000,3854361438336212,7382115280330799,3854361438336212,8392188930239800⟩

theorem row4a13p3_valid : row4a13p3.Valid := by decide +kernel

theorem row4a13p3_flux : row4a13p3.Flux := by decide +kernel

theorem row4a13p3_verified : row4a13p3.claim :=
  BW.Trial.claim_of row4a13p3_valid row4a13p3_flux (by decide +kernel)

theorem row4a13p3_promoted : PartitionTest .middle 0.305 0.29 0.050 0.050 0.305 0.29 (coeff 177961569684720157) (coeff 25786854648675042) (coeff 11236476718667011) (coeff 12715259734711155) 0 7 12 15 := by
  apply PartitionTest.one
  have h := row4a13p3_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 177961569684720157)) (m₂:=(coeff 25786854648675042)) (R:=(coeff 11236476718667011)) (G:=(coeff 12715259734711155)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row4a13p3,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem block4a13_source : WideSource .middle 0.305 0.29 0.050 0.050 0.305 0.29 (coeff 177961569684720157) (coeff 25786854648675042) (coeff 11236476718667011) (coeff 12715259734711155) :=
  PartitionTest.sound (PartitionTest.horizontal (y:=3) (by decide) row4a13p0_promoted (PartitionTest.horizontal (y:=8) (by decide) row4a13p1_promoted (PartitionTest.horizontal (y:=12) (by decide) row4a13p2_promoted row4a13p3_promoted)))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableSlab4At13.lean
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

def offer4a13p0 : Offer := ⟨.middle,305000000000000000,290000000000000000,-305000000000000000,-10000000000000000,177961569684720157,25786854648675042,11236476718667011,12715259734711155,4200000000000000000⟩
def offer4a13p0_knots : List ℕ := ((([64,128,160,192,224,256,288,304,320,336,352,368,384,400,416,432,448,456] ++ [464,472,480,488,500,508,516,524,532,540,548,556,564,572,580,588,596,604]) ++ ([612,620,628,636,644,652,660,668,676,684,692,700,708,716,724,732,740,748] ++ [753,759,768,778,799,841,919,1045,1207,1360,1465,1522,1549,1560,1569,1578,1586,1594,1598])) ++ (([1606,1614,1622,1630,1638,1646,1654,1662,1670,1678,1686,1694,1702,1710,1718,1726,1734,1742] ++ [1750,1758,1766,1774,1782,1790,1798,1806,1814,1822,1830,1838,1846,1854,1862,1870,1878,1886,1894]) ++ ([1902,1910,1918,1926,1942,1958,1974,1990,2006,2022,2038,2054,2070,2086,2102,2118,2134,2150] ++ [2166,2182,2198,2230,2262,2294,2326,2358,2390,2422,2454,2518,2582,2646,2710,2838,2966,3350,5000])))

theorem offer4a13p0_grid : offer4a13p0.grid 0 offer4a13p0_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer4a13p0_due : offer4a13p0.bill 0 offer4a13p0_knots ≤ 78450138485909242369692720852255668210000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer4a13p0_verified :
    coeff 891617822216087330 ≤ debit offer4a13p0.k.start (coeff offer4a13p0.w) (coeff offer4a13p0.W)
      (coeff offer4a13p0.X) (coeff offer4a13p0.Y) (coeff offer4a13p0.m₁) (coeff offer4a13p0.m₂)
      (coeff offer4a13p0.V) (coeff offer4a13p0.F) (coeff offer4a13p0.D) :=
  Offer.by_slabs (p:=offer4a13p0) (by decide +kernel) (by decide +kernel)
    offer4a13p0_grid (by decide +kernel) offer4a13p0_due (by decide +kernel)

theorem offer4a13p0_leaf : PriceTree .middle 0.305 0.29 0.8916 (coeff 177961569684720157) (coeff 25786854648675042) (coeff 11236476718667011) (coeff 12715259734711155) (-0.305) ((-10:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 891617822216087330)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer4a13p0_verified
  norm_num [offer4a13p0,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer4a13p1 : Offer := ⟨.middle,305000000000000000,290000000000000000,-10000000000000000,140000000000000000,177961569684720157,25786854648675042,11236476718667011,12715259734711155,4200000000000000000⟩
def offer4a13p1_knots : List ℕ := ((([64,128,192,224,256,288,320,352,368,384,400,416,432] ++ [448,464,480,488,500,516,532,548,564,580,596,612,628,644]) ++ ([652,660,668,676,684,692,700,708,716,725,733,749,781,812] ++ [840,890,971,1084,1211,1323,1400,1444,1467,1478,1487,1500,1508,1516])) ++ (([1524,1532,1540,1548,1556,1564,1572,1588,1604,1620,1636,1652,1668] ++ [1684,1700,1716,1732,1748,1764,1774,1782,1798,1814,1830,1846,1862,1878]) ++ ([1894,1910,1926,1942,1958,1974,1990,2006,2022,2038,2054,2070,2102,2134] ++ [2166,2198,2230,2262,2294,2326,2390,2454,2518,2582,2710,2966,3350,5000])))

theorem offer4a13p1_grid : offer4a13p1.grid 0 offer4a13p1_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer4a13p1_due : offer4a13p1.bill 0 offer4a13p1_knots ≤ 79487576154665864384032613027654413678000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer4a13p1_verified :
    coeff 891715221478653679 ≤ debit offer4a13p1.k.start (coeff offer4a13p1.w) (coeff offer4a13p1.W)
      (coeff offer4a13p1.X) (coeff offer4a13p1.Y) (coeff offer4a13p1.m₁) (coeff offer4a13p1.m₂)
      (coeff offer4a13p1.V) (coeff offer4a13p1.F) (coeff offer4a13p1.D) :=
  Offer.by_slabs (p:=offer4a13p1) (by decide +kernel) (by decide +kernel)
    offer4a13p1_grid (by decide +kernel) offer4a13p1_due (by decide +kernel)

theorem offer4a13p1_leaf : PriceTree .middle 0.305 0.29 0.8916 (coeff 177961569684720157) (coeff 25786854648675042) (coeff 11236476718667011) (coeff 12715259734711155) (((-10:ℝ)/1000)) ((140:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 891715221478653679)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer4a13p1_verified
  norm_num [offer4a13p1,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer4a13p2 : Offer := ⟨.middle,305000000000000000,290000000000000000,140000000000000000,215000000000000000,177961569684720157,25786854648675042,11236476718667011,12715259734711155,4200000000000000000⟩
def offer4a13p2_knots : List ℕ := (([128,192,256,320,352,384,416,448,480,500,532,548,564,580,596,612,628,644,660,676,688,705] ++ [721,769,799,827,850,888,948,1033,1134,1233,1312,1365,1396,1413,1422,1430,1439,1447,1455,1463,1471,1479]) ++ ([1495,1511,1527,1543,1559,1575,1591,1607,1623,1639,1655,1671,1687,1703,1719,1735,1751,1767,1783,1799,1815,1831] ++ [1847,1863,1895,1927,1958,1974,2006,2038,2070,2102,2134,2166,2198,2230,2262,2326,2390,2454,2582,2710,2966,3350,5000]))

theorem offer4a13p2_grid : offer4a13p2.grid 0 offer4a13p2_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer4a13p2_due : offer4a13p2.bill 0 offer4a13p2_knots ≤ 78987272415498689740004797975510729934000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer4a13p2_verified :
    coeff 891648106752159368 ≤ debit offer4a13p2.k.start (coeff offer4a13p2.w) (coeff offer4a13p2.W)
      (coeff offer4a13p2.X) (coeff offer4a13p2.Y) (coeff offer4a13p2.m₁) (coeff offer4a13p2.m₂)
      (coeff offer4a13p2.V) (coeff offer4a13p2.F) (coeff offer4a13p2.D) :=
  Offer.by_slabs (p:=offer4a13p2) (by decide +kernel) (by decide +kernel)
    offer4a13p2_grid (by decide +kernel) offer4a13p2_due (by decide +kernel)

theorem offer4a13p2_leaf : PriceTree .middle 0.305 0.29 0.8916 (coeff 177961569684720157) (coeff 25786854648675042) (coeff 11236476718667011) (coeff 12715259734711155) (((140:ℝ)/1000)) ((215:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 891648106752159368)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer4a13p2_verified
  norm_num [offer4a13p2,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer4a13p3 : Offer := ⟨.middle,305000000000000000,290000000000000000,215000000000000000,253000000000000000,177961569684720157,25786854648675042,11236476718667011,12715259734711155,4200000000000000000⟩
def offer4a13p3_knots : List ℕ := ((([105,169,233,297,329,361,393,425,441,457,473,500,516,532] ++ [548,564,580,596,612,628,644,660,678,694,726,758,790,809,832]) ++ ([849,878,923,988,1072,1163,1245,1307,1348,1372,1385,1392,1400,1408] ++ [1416,1424,1432,1440,1448,1456,1464,1472,1480,1488,1496,1504,1512,1520,1528])) ++ (([1536,1544,1552,1560,1568,1576,1584,1592,1600,1608,1616,1624,1632,1640] ++ [1648,1656,1664,1672,1680,1696,1712,1728,1744,1760,1776,1792,1808,1824,1840]) ++ ([1856,1872,1888,1904,1920,1936,1952,1968,1984,2000,2016,2038,2054,2070,2102] ++ [2134,2166,2198,2230,2262,2294,2326,2390,2454,2518,2582,2710,2966,3350,5000])))

theorem offer4a13p3_grid : offer4a13p3.grid 0 offer4a13p3_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer4a13p3_due : offer4a13p3.bill 0 offer4a13p3_knots ≤ 78713403335120606442556094716124912620000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer4a13p3_verified :
    coeff 891634483809935632 ≤ debit offer4a13p3.k.start (coeff offer4a13p3.w) (coeff offer4a13p3.W)
      (coeff offer4a13p3.X) (coeff offer4a13p3.Y) (coeff offer4a13p3.m₁) (coeff offer4a13p3.m₂)
      (coeff offer4a13p3.V) (coeff offer4a13p3.F) (coeff offer4a13p3.D) :=
  Offer.by_slabs (p:=offer4a13p3) (by decide +kernel) (by decide +kernel)
    offer4a13p3_grid (by decide +kernel) offer4a13p3_due (by decide +kernel)

theorem offer4a13p3_leaf : PriceTree .middle 0.305 0.29 0.8916 (coeff 177961569684720157) (coeff 25786854648675042) (coeff 11236476718667011) (coeff 12715259734711155) (((215:ℝ)/1000)) ((253:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 891634483809935632)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer4a13p3_verified
  norm_num [offer4a13p3,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer4a13p4 : Offer := ⟨.middle,305000000000000000,290000000000000000,253000000000000000,290000000000000000,177961569684720157,25786854648675042,11236476718667011,12715259734711155,4200000000000000000⟩
def offer4a13p4_knots : List ℕ := ((((([54,86,118,150,166,182,198,214,230,246,262,278,294] ++ [310,318,326,334,342,350,358,366,374,382,390,398,406]) ++ ([414,422,430,438,446,454,462,470,474,478,482,486,490] ++ [494,500,508,516,520,524,528,532,536,540,544,548,552])) ++ (([556,560,564,568,572,576,580,584,588,592,596,600,604] ++ [608,612,616,620,624,628,632,636,640,644,648,652,656]) ++ ([660,664,668,673,677,685,693,701,709,717,725,733,741] ++ [749,757,765,773,781,789,797,805,813,820,827,832,841,855]))) ++ ((([878,914,966,1034,1112,1189,1253,1299,1329,1347,1357,1363,1366] ++ [1368,1370,1372,1374,1376,1378,1380,1382,1384,1386,1388,1390,1392]) ++ ([1394,1396,1398,1400,1402,1404,1406,1408,1410,1412,1414,1416,1418] ++ [1420,1422,1424,1426,1428,1430,1432,1434,1436,1438,1440,1442,1444,1446])) ++ (([1448,1450,1452,1454,1456,1458,1460,1462,1464,1466,1468,1470,1472] ++ [1474,1476,1478,1480,1482,1484,1486,1488,1490,1492,1494,1496,1498]) ++ ([1500,1502,1504,1506,1508,1510,1512,1514,1516,1518,1520,1522,1524] ++ [1526,1528,1530,1532,1534,1536,1538,1540,1542,1544,1546,1548,1550,1552])))) ++ (((([1554,1556,1558,1560,1562,1564,1566,1568,1570,1572,1574,1576,1578] ++ [1580,1582,1584,1586,1588,1590,1592,1594,1596,1598,1600,1602,1604]) ++ ([1606,1608,1610,1612,1614,1616,1618,1620,1622,1624,1626,1628,1630] ++ [1632,1634,1636,1638,1640,1642,1644,1646,1648,1650,1652,1654,1656])) ++ (([1658,1660,1662,1664,1666,1668,1670,1672,1674,1676,1678,1680,1684] ++ [1688,1692,1696,1700,1704,1708,1712,1716,1720,1724,1728,1732,1736]) ++ ([1740,1744,1748,1752,1756,1760,1764,1768,1772,1776,1780,1784,1788] ++ [1792,1796,1800,1804,1808,1812,1816,1820,1824,1828,1832,1836,1840,1844]))) ++ ((([1848,1852,1856,1860,1864,1868,1872,1876,1880,1884,1888,1892,1896] ++ [1900,1904,1908,1912,1916,1920,1924,1928,1932,1936,1940,1944,1948]) ++ ([1952,1956,1960,1964,1968,1972,1976,1980,1984,1988,1992,1996,2000] ++ [2004,2008,2012,2016,2020,2028,2036,2044,2052,2060,2068,2074,2078,2086])) ++ (([2094,2102,2110,2118,2126,2134,2142,2150,2158,2166,2174,2182,2190] ++ [2198,2206,2214,2222,2230,2238,2246,2254,2262,2270,2278,2286,2294]) ++ ([2302,2310,2326,2342,2358,2374,2390,2406,2422,2438,2454,2470,2486] ++ [2502,2518,2550,2582,2614,2646,2678,2710,2774,2838,2966,3094,3350,5000])))))

theorem offer4a13p4_grid : offer4a13p4.grid 0 offer4a13p4_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer4a13p4_due : offer4a13p4.bill 0 offer4a13p4_knots ≤ 78462216869973271994831088214097711942000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer4a13p4_verified :
    coeff 891605743832023301 ≤ debit offer4a13p4.k.start (coeff offer4a13p4.w) (coeff offer4a13p4.W)
      (coeff offer4a13p4.X) (coeff offer4a13p4.Y) (coeff offer4a13p4.m₁) (coeff offer4a13p4.m₂)
      (coeff offer4a13p4.V) (coeff offer4a13p4.F) (coeff offer4a13p4.D) :=
  Offer.by_slabs (p:=offer4a13p4) (by decide +kernel) (by decide +kernel)
    offer4a13p4_grid (by decide +kernel) offer4a13p4_due (by decide +kernel)

theorem offer4a13p4_leaf : PriceTree .middle 0.305 0.29 0.8916 (coeff 177961569684720157) (coeff 25786854648675042) (coeff 11236476718667011) (coeff 12715259734711155) (((253:ℝ)/1000)) 0.29 := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 891605743832023301)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer4a13p4_verified
  norm_num [offer4a13p4,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem block4a13_test : BranchTest .middle 0.305 0.29 0.050 0.050 0.8916 := by
  refine ⟨_,_,_,_,?_,?_,?_,block4a13_source,(PriceTree.join (PriceTree.join offer4a13p0_leaf offer4a13p1_leaf) (PriceTree.join offer4a13p2_leaf (PriceTree.join offer4a13p3_leaf offer4a13p4_leaf)))⟩ <;> norm_num [coeff,Fees.Fixed.scale]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
end

/-! ### BWJ4A20 -/
section
-- V14StableCluster4At20.lean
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

def row4a20p0 : Trial :=
  ⟨305,290,50,50,305,
    290,4100,2000,190,310,
    125464330160554100,11995495388031622,8156210736928174,9099830048736562,80000000000000000,
    80000000000000000,2731884292722255,5424326444205919,2731884292722255,6042128351367010⟩

theorem row4a20p0_valid : row4a20p0.Valid := by decide +kernel

theorem row4a20p0_flux : row4a20p0.Flux := by decide +kernel

theorem row4a20p0_verified : row4a20p0.claim :=
  BW.Trial.claim_of row4a20p0_valid row4a20p0_flux (by decide +kernel)

theorem row4a20p0_promoted : PartitionTest .late 0.305 0.29 0.050 0.050 0.305 0.29 (coeff 274656517767379592) (coeff 11995495388031622) (coeff 9021792831857319) (coeff 10596790484317751) 0 21 0 6 := by
  apply PartitionTest.one
  have h := row4a20p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 274656517767379592)) (m₂:=(coeff 11995495388031622)) (R:=(coeff 9021792831857319)) (G:=(coeff 10596790484317751)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row4a20p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row4a20p1 : Trial :=
  ⟨305,290,50,50,305,
    290,4100,2000,310,430,
    185130555490537213,4871650816474965,8860953353722343,9931995795294192,140000000000000000,
    140000000000000000,2681320213763472,6179633139958871,2681320213763472,6936541792895010⟩

theorem row4a20p1_valid : row4a20p1.Valid := by decide +kernel

theorem row4a20p1_flux : row4a20p1.Flux := by decide +kernel

theorem row4a20p1_verified : row4a20p1.claim :=
  BW.Trial.claim_of row4a20p1_valid row4a20p1_flux (by decide +kernel)

theorem row4a20p1_promoted : PartitionTest .late 0.305 0.29 0.050 0.050 0.305 0.29 (coeff 274656517767379592) (coeff 11995495388031622) (coeff 9021792831857319) (coeff 10596790484317751) 0 21 6 12 := by
  apply PartitionTest.one
  have h := row4a20p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 274656517767379592)) (m₂:=(coeff 11995495388031622)) (R:=(coeff 9021792831857319)) (G:=(coeff 10596790484317751)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row4a20p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row4a20p2 : Trial :=
  ⟨305,290,50,50,305,
    290,4100,2000,430,530,
    234891079584633209,2089248050510835,8626241513092283,9915638461344193,190000000000000000,
    190000000000000000,2638427786939969,5987813726152314,2638427786939969,6888334249966914⟩

theorem row4a20p2_valid : row4a20p2.Valid := by decide +kernel

theorem row4a20p2_flux : row4a20p2.Flux := by decide +kernel

theorem row4a20p2_verified : row4a20p2.claim :=
  BW.Trial.claim_of row4a20p2_valid row4a20p2_flux (by decide +kernel)

theorem row4a20p2_promoted : PartitionTest .late 0.305 0.29 0.050 0.050 0.305 0.29 (coeff 274656517767379592) (coeff 11995495388031622) (coeff 9021792831857319) (coeff 10596790484317751) 0 21 12 17 := by
  apply PartitionTest.one
  have h := row4a20p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 274656517767379592)) (m₂:=(coeff 11995495388031622)) (R:=(coeff 9021792831857319)) (G:=(coeff 10596790484317751)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row4a20p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row4a20p3 : Trial :=
  ⟨305,290,50,50,305,
    290,4100,2000,530,610,
    274656517767379592,1075163822590322,8362002058275715,9890178292638634,230000000000000000,
    230000000000000000,2603489093910500,5758512964365215,2603489093910500,6808665742161975⟩

theorem row4a20p3_valid : row4a20p3.Valid := by decide +kernel

theorem row4a20p3_flux : row4a20p3.Flux := by decide +kernel

theorem row4a20p3_verified : row4a20p3.claim :=
  BW.Trial.claim_of row4a20p3_valid row4a20p3_flux (by decide +kernel)

theorem row4a20p3_promoted : PartitionTest .late 0.305 0.29 0.050 0.050 0.305 0.29 (coeff 274656517767379592) (coeff 11995495388031622) (coeff 9021792831857319) (coeff 10596790484317751) 0 21 17 21 := by
  apply PartitionTest.one
  have h := row4a20p3_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 274656517767379592)) (m₂:=(coeff 11995495388031622)) (R:=(coeff 9021792831857319)) (G:=(coeff 10596790484317751)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row4a20p3,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem block4a20_source : WideSource .late 0.305 0.29 0.050 0.050 0.305 0.29 (coeff 274656517767379592) (coeff 11995495388031622) (coeff 9021792831857319) (coeff 10596790484317751) :=
  PartitionTest.sound (PartitionTest.horizontal (y:=6) (by decide) row4a20p0_promoted (PartitionTest.horizontal (y:=12) (by decide) row4a20p1_promoted (PartitionTest.horizontal (y:=17) (by decide) row4a20p2_promoted row4a20p3_promoted)))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableSlab4At20.lean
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

def offer4a20p0 : Offer := ⟨.late,305000000000000000,290000000000000000,-305000000000000000,-10000000000000000,274656517767379592,11995495388031622,9021792831857319,10596790484317751,4200000000000000000⟩
def offer4a20p0_knots : List ℕ := (([128,192,256,320,352,384,416,448,480,500,532,548,564,580,596,612,628,644,660] ++ [676,692,708,724,740,757,772,789,824,891,1006,1165,1330,1452,1521,1554,1568,1582,1590]) ++ ([1606,1622,1638,1654,1670,1686,1702,1718,1734,1750,1766,1782,1798,1814,1830,1846,1862,1878,1894] ++ [1910,1942,1974,2006,2038,2070,2102,2134,2166,2198,2262,2326,2390,2454,2582,2710,2966,3350,5000]))

theorem offer4a20p0_grid : offer4a20p0.grid 0 offer4a20p0_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer4a20p0_due : offer4a20p0.bill 0 offer4a20p0_knots ≤ 83211007645984110715177791823091786088000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer4a20p0_verified :
    coeff 891843882633169795 ≤ debit offer4a20p0.k.start (coeff offer4a20p0.w) (coeff offer4a20p0.W)
      (coeff offer4a20p0.X) (coeff offer4a20p0.Y) (coeff offer4a20p0.m₁) (coeff offer4a20p0.m₂)
      (coeff offer4a20p0.V) (coeff offer4a20p0.F) (coeff offer4a20p0.D) :=
  Offer.by_slabs (p:=offer4a20p0) (by decide +kernel) (by decide +kernel)
    offer4a20p0_grid (by decide +kernel) offer4a20p0_due (by decide +kernel)

theorem offer4a20p0_leaf : PriceTree .late 0.305 0.29 0.8916 (coeff 274656517767379592) (coeff 11995495388031622) (coeff 9021792831857319) (coeff 10596790484317751) (-0.305) ((-10:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 891843882633169795)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer4a20p0_verified
  norm_num [offer4a20p0,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer4a20p1 : Offer := ⟨.late,305000000000000000,290000000000000000,-10000000000000000,140000000000000000,274656517767379592,11995495388031622,9021792831857319,10596790484317751,4200000000000000000⟩
def offer4a20p1_knots : List ℕ := (([128,192,256,320,352,384,416,448,480,500,532,564,596,612,628,644,660] ++ [676,692,716,732,748,781,840,890,971,1084,1211,1323,1400,1444,1467,1487,1504,1520]) ++ ([1536,1552,1568,1584,1600,1616,1632,1648,1664,1680,1712,1744,1760,1782,1798,1814,1846,1878] ++ [1910,1942,1974,2006,2038,2070,2102,2134,2198,2262,2326,2390,2454,2582,2710,2966,3350,5000]))

theorem offer4a20p1_grid : offer4a20p1.grid 0 offer4a20p1_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer4a20p1_due : offer4a20p1.bill 0 offer4a20p1_knots ≤ 84392320310875653788475315312988825298000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer4a20p1_verified :
    coeff 891608333519003611 ≤ debit offer4a20p1.k.start (coeff offer4a20p1.w) (coeff offer4a20p1.W)
      (coeff offer4a20p1.X) (coeff offer4a20p1.Y) (coeff offer4a20p1.m₁) (coeff offer4a20p1.m₂)
      (coeff offer4a20p1.V) (coeff offer4a20p1.F) (coeff offer4a20p1.D) :=
  Offer.by_slabs (p:=offer4a20p1) (by decide +kernel) (by decide +kernel)
    offer4a20p1_grid (by decide +kernel) offer4a20p1_due (by decide +kernel)

theorem offer4a20p1_leaf : PriceTree .late 0.305 0.29 0.8916 (coeff 274656517767379592) (coeff 11995495388031622) (coeff 9021792831857319) (coeff 10596790484317751) (((-10:ℝ)/1000)) ((140:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 891608333519003611)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer4a20p1_verified
  norm_num [offer4a20p1,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer4a20p2 : Offer := ⟨.late,305000000000000000,290000000000000000,140000000000000000,215000000000000000,274656517767379592,11995495388031622,9021792831857319,10596790484317751,4200000000000000000⟩
def offer4a20p2_knots : List ℕ := (([128,256,320,384,416,448,480,500,532,564,596,628,660,688,720] ++ [768,850,888,948,1033,1134,1233,1312,1365,1396,1422,1438,1458,1474,1490,1506]) ++ ([1522,1538,1554,1570,1586,1602,1618,1634,1650,1682,1714,1746,1778,1810,1842,1874] ++ [1906,1938,1974,2006,2038,2070,2134,2198,2262,2326,2454,2582,2710,2966,3350,5000]))

theorem offer4a20p2_grid : offer4a20p2.grid 0 offer4a20p2_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer4a20p2_due : offer4a20p2.bill 0 offer4a20p2_knots ≤ 83753069693594412461429122414811686588000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer4a20p2_verified :
    coeff 891774702360922173 ≤ debit offer4a20p2.k.start (coeff offer4a20p2.w) (coeff offer4a20p2.W)
      (coeff offer4a20p2.X) (coeff offer4a20p2.Y) (coeff offer4a20p2.m₁) (coeff offer4a20p2.m₂)
      (coeff offer4a20p2.V) (coeff offer4a20p2.F) (coeff offer4a20p2.D) :=
  Offer.by_slabs (p:=offer4a20p2) (by decide +kernel) (by decide +kernel)
    offer4a20p2_grid (by decide +kernel) offer4a20p2_due (by decide +kernel)

theorem offer4a20p2_leaf : PriceTree .late 0.305 0.29 0.8916 (coeff 274656517767379592) (coeff 11995495388031622) (coeff 9021792831857319) (coeff 10596790484317751) (((140:ℝ)/1000)) ((215:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 891774702360922173)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer4a20p2_verified
  norm_num [offer4a20p2,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer4a20p3 : Offer := ⟨.late,305000000000000000,290000000000000000,215000000000000000,290000000000000000,274656517767379592,11995495388031622,9021792831857319,10596790484317751,4200000000000000000⟩
def offer4a20p3_knots : List ℕ := ((([105,169,233,265,297,329,361,393,409,425,441,457,473,489,500,516,532,548] ++ [564,580,596,612,628,644,660,677,693,709,741,773,789,820,855,878,914,966]) ++ ([1034,1112,1189,1253,1299,1329,1347,1357,1363,1370,1378,1386,1394,1402,1406,1410,1414,1418] ++ [1422,1428,1432,1436,1440,1448,1456,1464,1472,1480,1488,1496,1504,1512,1520,1528,1536,1544,1552])) ++ (([1560,1568,1576,1584,1592,1600,1608,1616,1624,1632,1640,1648,1656,1664,1672,1680,1688,1696] ++ [1704,1712,1720,1728,1736,1744,1752,1760,1768,1776,1784,1792,1800,1808,1816,1824,1832,1848]) ++ ([1864,1880,1896,1912,1928,1944,1960,1976,1992,2008,2024,2036,2054,2070,2086,2102,2118,2134] ++ [2150,2166,2182,2198,2230,2262,2294,2326,2358,2390,2422,2454,2518,2582,2710,2838,2966,3350,5000])))

theorem offer4a20p3_grid : offer4a20p3.grid 0 offer4a20p3_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer4a20p3_due : offer4a20p3.bill 0 offer4a20p3_knots ≤ 83443236851342508538271551384123016240000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer4a20p3_verified :
    coeff 891611653427811397 ≤ debit offer4a20p3.k.start (coeff offer4a20p3.w) (coeff offer4a20p3.W)
      (coeff offer4a20p3.X) (coeff offer4a20p3.Y) (coeff offer4a20p3.m₁) (coeff offer4a20p3.m₂)
      (coeff offer4a20p3.V) (coeff offer4a20p3.F) (coeff offer4a20p3.D) :=
  Offer.by_slabs (p:=offer4a20p3) (by decide +kernel) (by decide +kernel)
    offer4a20p3_grid (by decide +kernel) offer4a20p3_due (by decide +kernel)

theorem offer4a20p3_leaf : PriceTree .late 0.305 0.29 0.8916 (coeff 274656517767379592) (coeff 11995495388031622) (coeff 9021792831857319) (coeff 10596790484317751) (((215:ℝ)/1000)) 0.29 := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 891611653427811397)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer4a20p3_verified
  norm_num [offer4a20p3,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem block4a20_test : BranchTest .late 0.305 0.29 0.050 0.050 0.8916 := by
  refine ⟨_,_,_,_,?_,?_,?_,block4a20_source,(PriceTree.join (PriceTree.join offer4a20p0_leaf offer4a20p1_leaf) (PriceTree.join offer4a20p2_leaf offer4a20p3_leaf))⟩ <;> norm_num [coeff,Fees.Fixed.scale]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
end

/-! ### BWJ5A13 -/
section
-- V14StableCluster5At13.lean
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

def row5a13p0 : Trial :=
  ⟨275,260,45,45,275,
    260,2000,1300,190,250,
    64646419425651119,23208169183807538,6800178333492014,7463116095783614,30000000000000000,
    30000000000000000,2395454686970877,4404723646521137,2395454686970877,4819546968017903⟩

theorem row5a13p0_valid : row5a13p0.Valid := by decide +kernel

theorem row5a13p0_flux : row5a13p0.Flux := by decide +kernel

theorem row5a13p0_verified : row5a13p0.claim :=
  BW.Trial.claim_of row5a13p0_valid row5a13p0_flux (by decide +kernel)

theorem row5a13p0_promoted : PartitionTest .middle 0.275 0.26 0.045 0.045 0.275 0.26 (coeff 160165412716248141) (coeff 23208169183807538) (coeff 9093658463234520) (coeff 10055927130601067) 0 7 0 3 := by
  apply PartitionTest.one
  have h := row5a13p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 160165412716248141)) (m₂:=(coeff 23208169183807538)) (R:=(coeff 9093658463234520)) (G:=(coeff 10055927130601067)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row5a13p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row5a13p1 : Trial :=
  ⟨275,260,45,45,275,
    260,2000,1300,250,350,
    103393272159237482,17128793779536399,8793172569005494,9666906005694315,70000000000000000,
    70000000000000000,2685810694361588,6107361874643906,2685810694361588,6699417856671578⟩

theorem row5a13p1_valid : row5a13p1.Valid := by decide +kernel

theorem row5a13p1_flux : row5a13p1.Flux := by decide +kernel

theorem row5a13p1_verified : row5a13p1.claim :=
  BW.Trial.claim_of row5a13p1_valid row5a13p1_flux (by decide +kernel)

theorem row5a13p1_promoted : PartitionTest .middle 0.275 0.26 0.045 0.045 0.275 0.26 (coeff 160165412716248141) (coeff 23208169183807538) (coeff 9093658463234520) (coeff 10055927130601067) 0 7 3 8 := by
  apply PartitionTest.one
  have h := row5a13p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 160165412716248141)) (m₂:=(coeff 23208169183807538)) (R:=(coeff 9093658463234520)) (G:=(coeff 10055927130601067)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row5a13p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row5a13p2 : Trial :=
  ⟨275,260,45,45,275,
    260,2000,1300,350,430,
    135640213545950776,10633880537283044,9019016154792375,9935558347034613,100000000000000000,
    100000000000000000,3109395852193936,5909620302598439,3109395852193936,6517137541452790⟩

theorem row5a13p2_valid : row5a13p2.Valid := by decide +kernel

theorem row5a13p2_flux : row5a13p2.Flux := by decide +kernel

theorem row5a13p2_verified : row5a13p2.claim :=
  BW.Trial.claim_of row5a13p2_valid row5a13p2_flux (by decide +kernel)

theorem row5a13p2_promoted : PartitionTest .middle 0.275 0.26 0.045 0.045 0.275 0.26 (coeff 160165412716248141) (coeff 23208169183807538) (coeff 9093658463234520) (coeff 10055927130601067) 0 7 8 12 := by
  apply PartitionTest.one
  have h := row5a13p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 160165412716248141)) (m₂:=(coeff 23208169183807538)) (R:=(coeff 9093658463234520)) (G:=(coeff 10055927130601067)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row5a13p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row5a13p3 : Trial :=
  ⟨275,260,45,45,275,
    260,2000,1300,430,490,
    160165412716248141,7452935866734526,9093658463234520,10055927130601067,130000000000000000,
    130000000000000000,2775036515630751,6318621947603769,2775036515630751,7004809465790691⟩

theorem row5a13p3_valid : row5a13p3.Valid := by decide +kernel

theorem row5a13p3_flux : row5a13p3.Flux := by decide +kernel

theorem row5a13p3_verified : row5a13p3.claim :=
  BW.Trial.claim_of row5a13p3_valid row5a13p3_flux (by decide +kernel)

theorem row5a13p3_promoted : PartitionTest .middle 0.275 0.26 0.045 0.045 0.275 0.26 (coeff 160165412716248141) (coeff 23208169183807538) (coeff 9093658463234520) (coeff 10055927130601067) 0 7 12 15 := by
  apply PartitionTest.one
  have h := row5a13p3_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 160165412716248141)) (m₂:=(coeff 23208169183807538)) (R:=(coeff 9093658463234520)) (G:=(coeff 10055927130601067)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row5a13p3,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem block5a13_source : WideSource .middle 0.275 0.26 0.045 0.045 0.275 0.26 (coeff 160165412716248141) (coeff 23208169183807538) (coeff 9093658463234520) (coeff 10055927130601067) :=
  PartitionTest.sound (PartitionTest.horizontal (y:=3) (by decide) row5a13p0_promoted (PartitionTest.horizontal (y:=8) (by decide) row5a13p1_promoted (PartitionTest.horizontal (y:=12) (by decide) row5a13p2_promoted row5a13p3_promoted)))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableSlab5At13.lean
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

def offer5a13p0 : Offer := ⟨.middle,275000000000000000,260000000000000000,-275000000000000000,-142000000000000000,160165412716248141,23208169183807538,9093658463234520,10055927130601067,4200000000000000000⟩
def offer5a13p0_knots : List ℕ := ((([64,128,192,224,256,288,320,336,352,368,384,400,416,432] ++ [448,464,480,488,500,516,532,548,564,572,580,588,596,604,612]) ++ ([620,628,636,644,652,660,668,676,684,692,700,708,716,724,729] ++ [737,745,753,764,777,804,858,957,1109,1286,1432,1520,1563,1581,1589])) ++ (([1600,1608,1616,1624,1632,1640,1656,1672,1688,1696,1704,1710,1718,1726,1734] ++ [1742,1750,1758,1766,1774,1782,1790,1798,1806,1814,1830,1846,1862,1878,1894]) ++ ([1910,1926,1942,1958,1974,1990,2006,2022,2038,2054,2070,2086,2102,2118,2134] ++ [2166,2198,2230,2262,2294,2326,2358,2390,2454,2518,2582,2710,2966,3350,5000])))

theorem offer5a13p0_grid : offer5a13p0.grid 0 offer5a13p0_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer5a13p0_due : offer5a13p0.bill 0 offer5a13p0_knots ≤ 63063527874847285439749444151055793094000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer5a13p0_verified :
    coeff 913946360119994290 ≤ debit offer5a13p0.k.start (coeff offer5a13p0.w) (coeff offer5a13p0.W)
      (coeff offer5a13p0.X) (coeff offer5a13p0.Y) (coeff offer5a13p0.m₁) (coeff offer5a13p0.m₂)
      (coeff offer5a13p0.V) (coeff offer5a13p0.F) (coeff offer5a13p0.D) :=
  Offer.by_slabs (p:=offer5a13p0) (by decide +kernel) (by decide +kernel)
    offer5a13p0_grid (by decide +kernel) offer5a13p0_due (by decide +kernel)

theorem offer5a13p0_leaf : PriceTree .middle 0.275 0.26 0.9139 (coeff 160165412716248141) (coeff 23208169183807538) (coeff 9093658463234520) (coeff 10055927130601067) (-0.275) ((-142:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 913946360119994290)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer5a13p0_verified
  norm_num [offer5a13p0,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer5a13p1 : Offer := ⟨.middle,275000000000000000,260000000000000000,-142000000000000000,-10000000000000000,160165412716248141,23208169183807538,9093658463234520,10055927130601067,4200000000000000000⟩
def offer5a13p1_knots : List ℕ := (([128,192,256,288,320,352,384,400,416,432,448,464,480,500,516,532,548,564,580,596,612] ++ [628,644,660,676,692,708,716,724,733,747,764,784,826,908,1047,1231,1404,1518,1575,1600,1619]) ++ ([1635,1651,1667,1683,1694,1702,1718,1734,1750,1766,1782,1798,1814,1830,1846,1862,1878,1894,1910,1926,1942] ++ [1958,1974,1990,2006,2038,2070,2102,2134,2166,2198,2230,2262,2294,2326,2390,2454,2518,2582,2710,2966,3350,5000]))

theorem offer5a13p1_grid : offer5a13p1.grid 0 offer5a13p1_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer5a13p1_due : offer5a13p1.bill 0 offer5a13p1_knots ≤ 63814671196978266423298562834469203338000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer5a13p1_verified :
    coeff 913910746292841228 ≤ debit offer5a13p1.k.start (coeff offer5a13p1.w) (coeff offer5a13p1.W)
      (coeff offer5a13p1.X) (coeff offer5a13p1.Y) (coeff offer5a13p1.m₁) (coeff offer5a13p1.m₂)
      (coeff offer5a13p1.V) (coeff offer5a13p1.F) (coeff offer5a13p1.D) :=
  Offer.by_slabs (p:=offer5a13p1) (by decide +kernel) (by decide +kernel)
    offer5a13p1_grid (by decide +kernel) offer5a13p1_due (by decide +kernel)

theorem offer5a13p1_leaf : PriceTree .middle 0.275 0.26 0.9139 (coeff 160165412716248141) (coeff 23208169183807538) (coeff 9093658463234520) (coeff 10055927130601067) (((-142:ℝ)/1000)) ((-10:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 913910746292841228)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer5a13p1_verified
  norm_num [offer5a13p1,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer5a13p2 : Offer := ⟨.middle,275000000000000000,260000000000000000,-10000000000000000,125000000000000000,160165412716248141,23208169183807538,9093658463234520,10055927130601067,4200000000000000000⟩
def offer5a13p2_knots : List ℕ := (((([64,96,128,160,192,208,224,240,256,272,288,304,320] ++ [336,352,360,368,376,384,392,400,408,416,424,432,440]) ++ ([448,456,464,472,480,488,496,500,508,516,524,532,540] ++ [548,556,564,572,580,588,596,604,608,612,616,620,624])) ++ (([628,632,636,640,644,648,652,656,660,664,668,672,676] ++ [680,684,688,692,696,700,704,708,712,717,721,725,733]) ++ ([749,771,787,803,834,891,985,1116,1259,1376,1450,1489,1508] ++ [1516,1520,1524,1528,1532,1536,1540,1544,1548,1552,1556,1560,1564,1568]))) ++ ((([1572,1576,1580,1584,1588,1592,1596,1600,1604,1608,1612,1616,1620] ++ [1624,1628,1632,1636,1640,1648,1656,1664,1672,1680,1688,1696,1704]) ++ ([1712,1720,1728,1736,1744,1752,1760,1768,1774,1782,1790,1798,1806] ++ [1814,1822,1830,1838,1846,1854,1862,1870,1878,1886,1894,1902,1910])) ++ (([1918,1926,1934,1942,1950,1958,1966,1974,1982,1990,1998,2006,2014] ++ [2022,2030,2038,2046,2054,2062,2070,2078,2086,2094,2102,2118,2134]) ++ ([2150,2166,2182,2198,2214,2230,2246,2262,2278,2294,2310,2326,2342] ++ [2358,2390,2422,2454,2486,2518,2550,2582,2646,2710,2838,2966,3350,5000]))))

theorem offer5a13p2_grid : offer5a13p2.grid 0 offer5a13p2_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer5a13p2_due : offer5a13p2.bill 0 offer5a13p2_knots ≤ 63824494385053967382906929560685730008000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer5a13p2_verified :
    coeff 913911682946795270 ≤ debit offer5a13p2.k.start (coeff offer5a13p2.w) (coeff offer5a13p2.W)
      (coeff offer5a13p2.X) (coeff offer5a13p2.Y) (coeff offer5a13p2.m₁) (coeff offer5a13p2.m₂)
      (coeff offer5a13p2.V) (coeff offer5a13p2.F) (coeff offer5a13p2.D) :=
  Offer.by_slabs (p:=offer5a13p2) (by decide +kernel) (by decide +kernel)
    offer5a13p2_grid (by decide +kernel) offer5a13p2_due (by decide +kernel)

theorem offer5a13p2_leaf : PriceTree .middle 0.275 0.26 0.9139 (coeff 160165412716248141) (coeff 23208169183807538) (coeff 9093658463234520) (coeff 10055927130601067) (((-10:ℝ)/1000)) ((125:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 913911682946795270)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer5a13p2_verified
  norm_num [offer5a13p2,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer5a13p3 : Offer := ⟨.middle,275000000000000000,260000000000000000,125000000000000000,190000000000000000,160165412716248141,23208169183807538,9093658463234520,10055927130601067,4200000000000000000⟩
def offer5a13p3_knots : List ℕ := ((([128,192,256,288,320,352,384,400,416,432,448,464,480] ++ [500,516,532,548,564,580,596,612,628,644,660,676,692,707]) ++ ([723,755,785,816,844,893,971,1079,1201,1309,1385,1430,1453,1465] ++ [1471,1481,1489,1497,1505,1513,1521,1529,1537,1545,1553,1561,1569,1577])) ++ (([1585,1593,1601,1609,1617,1625,1633,1641,1649,1657,1665,1673,1689] ++ [1705,1721,1737,1753,1769,1785,1801,1817,1833,1849,1865,1881,1897,1913]) ++ ([1925,1942,1958,1974,1990,2006,2022,2038,2054,2070,2086,2102,2134,2166] ++ [2198,2230,2262,2294,2326,2358,2390,2454,2518,2582,2710,2966,3350,5000])))

theorem offer5a13p3_grid : offer5a13p3.grid 0 offer5a13p3_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer5a13p3_due : offer5a13p3.bill 0 offer5a13p3_knots ≤ 63395433779408161703694403939862784150000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer5a13p3_verified :
    coeff 913991048686474423 ≤ debit offer5a13p3.k.start (coeff offer5a13p3.w) (coeff offer5a13p3.W)
      (coeff offer5a13p3.X) (coeff offer5a13p3.Y) (coeff offer5a13p3.m₁) (coeff offer5a13p3.m₂)
      (coeff offer5a13p3.V) (coeff offer5a13p3.F) (coeff offer5a13p3.D) :=
  Offer.by_slabs (p:=offer5a13p3) (by decide +kernel) (by decide +kernel)
    offer5a13p3_grid (by decide +kernel) offer5a13p3_due (by decide +kernel)

theorem offer5a13p3_leaf : PriceTree .middle 0.275 0.26 0.9139 (coeff 160165412716248141) (coeff 23208169183807538) (coeff 9093658463234520) (coeff 10055927130601067) (((125:ℝ)/1000)) ((190:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 913991048686474423)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer5a13p3_verified
  norm_num [offer5a13p3,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer5a13p4 : Offer := ⟨.middle,275000000000000000,260000000000000000,190000000000000000,225000000000000000,160165412716248141,23208169183807538,9093658463234520,10055927130601067,4200000000000000000⟩
def offer5a13p4_knots : List ℕ := ((([71,135,199,231,263,295,327,359,375,391,407,423,439,455,471,487,500] ++ [516,532,548,564,580,596,612,628,644,652,660,668,680,689,697,713,729,745]) ++ ([761,777,793,808,821,845,886,951,1043,1153,1258,1339,1390,1419,1434,1442,1450] ++ [1457,1465,1473,1481,1489,1497,1505,1513,1521,1529,1537,1545,1553,1561,1569,1577,1585,1593])) ++ (([1601,1609,1617,1625,1633,1641,1649,1657,1665,1673,1681,1689,1697,1705,1713,1721,1729] ++ [1737,1745,1753,1761,1769,1777,1785,1793,1801,1809,1817,1825,1833,1849,1865,1881,1897,1913]) ++ ([1929,1945,1961,1977,1993,2001,2014,2022,2038,2054,2070,2086,2102,2118,2134,2150,2166] ++ [2182,2198,2230,2262,2294,2326,2358,2390,2422,2454,2518,2582,2646,2710,2838,2966,3350,5000])))

theorem offer5a13p4_grid : offer5a13p4.grid 0 offer5a13p4_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer5a13p4_due : offer5a13p4.bill 0 offer5a13p4_knots ≤ 63265423318723733058332558471188018110000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer5a13p4_verified :
    coeff 913932761911638347 ≤ debit offer5a13p4.k.start (coeff offer5a13p4.w) (coeff offer5a13p4.W)
      (coeff offer5a13p4.X) (coeff offer5a13p4.Y) (coeff offer5a13p4.m₁) (coeff offer5a13p4.m₂)
      (coeff offer5a13p4.V) (coeff offer5a13p4.F) (coeff offer5a13p4.D) :=
  Offer.by_slabs (p:=offer5a13p4) (by decide +kernel) (by decide +kernel)
    offer5a13p4_grid (by decide +kernel) offer5a13p4_due (by decide +kernel)

theorem offer5a13p4_leaf : PriceTree .middle 0.275 0.26 0.9139 (coeff 160165412716248141) (coeff 23208169183807538) (coeff 9093658463234520) (coeff 10055927130601067) (((190:ℝ)/1000)) ((225:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 913932761911638347)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer5a13p4_verified
  norm_num [offer5a13p4,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer5a13p5 : Offer := ⟨.middle,275000000000000000,260000000000000000,225000000000000000,260000000000000000,160165412716248141,23208169183807538,9093658463234520,10055927130601067,4200000000000000000⟩
def offer5a13p5_knots : List ℕ := ((((([21,53,85,101,117,133,149,165,181,197,213,229,237,245,253,261,269] ++ [277,285,293,301,309,317,325,333,341,349,357,365,369,373,377,381,385]) ++ ([389,393,397,401,405,409,413,417,421,425,429,433,437,441,445,449,453] ++ [457,461,465,469,473,477,481,485,489,493,497,500,504,508,512,516,520,524])) ++ (([528,532,536,540,544,548,552,556,560,564,568,572,576,580,584,588,592] ++ [596,600,604,608,612,616,620,624,628,632,636,640,644,648,650,652,654,656]) ++ ([658,660,662,664,666,668,670,672,674,676,680,684,692,696,700,704,708] ++ [712,716,720,724,728,732,736,740,744,748,752,756,760,764,768,772,776,780]))) ++ ((([784,788,792,796,802,806,810,817,829,850,886,942,1022,1119,1216,1296,1351] ++ [1384,1402,1412,1417,1420,1422,1423,1424,1425,1426,1427,1428,1429,1430,1431,1432,1433,1434]) ++ ([1435,1436,1437,1438,1439,1440,1441,1442,1443,1444,1445,1446,1447,1448,1449,1450,1451] ++ [1452,1453,1454,1455,1456,1457,1458,1459,1460,1461,1462,1463,1464,1465,1466,1467,1468,1469])) ++ (([1470,1471,1472,1473,1474,1475,1476,1477,1478,1479,1480,1481,1482,1483,1484,1485,1486] ++ [1487,1488,1490,1492,1494,1496,1498,1500,1502,1504,1506,1508,1510,1512,1514,1516,1518,1520]) ++ ([1522,1524,1526,1528,1530,1532,1534,1536,1538,1540,1542,1544,1546,1548,1550,1552,1554] ++ [1556,1558,1560,1562,1564,1566,1568,1570,1572,1574,1576,1578,1580,1582,1584,1586,1588,1590])))) ++ (((([1592,1594,1596,1598,1600,1602,1604,1606,1608,1610,1612,1614,1616,1618,1620,1622,1624] ++ [1626,1628,1630,1632,1634,1636,1638,1640,1642,1644,1646,1648,1650,1652,1654,1656,1658]) ++ ([1660,1662,1664,1666,1668,1670,1672,1674,1676,1678,1680,1682,1684,1686,1688,1690,1692] ++ [1694,1696,1698,1700,1702,1704,1706,1708,1710,1712,1714,1716,1718,1720,1722,1724,1726,1728])) ++ (([1730,1732,1734,1736,1738,1740,1742,1744,1746,1748,1750,1752,1754,1756,1758,1760,1762] ++ [1764,1766,1768,1770,1772,1774,1776,1778,1780,1782,1784,1786,1788,1790,1792,1794,1796,1798]) ++ ([1800,1802,1804,1806,1808,1810,1812,1814,1816,1818,1820,1822,1824,1826,1828,1830,1832] ++ [1834,1836,1838,1840,1842,1844,1846,1848,1850,1852,1854,1856,1858,1860,1862,1864,1866,1868]))) ++ ((([1870,1872,1874,1876,1878,1882,1886,1890,1894,1898,1902,1906,1910,1914,1918,1922,1926] ++ [1930,1934,1938,1942,1946,1950,1954,1958,1962,1966,1970,1974,1978,1982,1986,1990,1994,1998]) ++ ([2002,2006,2010,2014,2018,2022,2026,2030,2034,2038,2042,2046,2050,2054,2058,2062,2066] ++ [2070,2074,2078,2082,2086,2090,2094,2098,2102,2106,2110,2114,2118,2122,2126,2130,2134,2138])) ++ (([2142,2146,2150,2154,2158,2162,2166,2170,2174,2178,2182,2186,2190,2194,2198,2202,2206] ++ [2210,2214,2222,2230,2238,2246,2254,2262,2270,2278,2286,2294,2302,2310,2318,2326,2334,2342]) ++ ([2350,2358,2366,2374,2382,2390,2398,2406,2414,2422,2430,2438,2454,2470,2486,2502,2518] ++ [2534,2550,2566,2582,2598,2614,2646,2678,2710,2742,2774,2838,2902,2966,3094,3350,3862,5000])))))

theorem offer5a13p5_grid : offer5a13p5.grid 0 offer5a13p5_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer5a13p5_due : offer5a13p5.bill 0 offer5a13p5_knots ≤ 63109261237065209876080584221371586038000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer5a13p5_verified :
    coeff 913900626757776365 ≤ debit offer5a13p5.k.start (coeff offer5a13p5.w) (coeff offer5a13p5.W)
      (coeff offer5a13p5.X) (coeff offer5a13p5.Y) (coeff offer5a13p5.m₁) (coeff offer5a13p5.m₂)
      (coeff offer5a13p5.V) (coeff offer5a13p5.F) (coeff offer5a13p5.D) :=
  Offer.by_slabs (p:=offer5a13p5) (by decide +kernel) (by decide +kernel)
    offer5a13p5_grid (by decide +kernel) offer5a13p5_due (by decide +kernel)

theorem offer5a13p5_leaf : PriceTree .middle 0.275 0.26 0.9139 (coeff 160165412716248141) (coeff 23208169183807538) (coeff 9093658463234520) (coeff 10055927130601067) (((225:ℝ)/1000)) 0.26 := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 913900626757776365)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer5a13p5_verified
  norm_num [offer5a13p5,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem block5a13_test : BranchTest .middle 0.275 0.26 0.045 0.045 0.9139 := by
  refine ⟨_,_,_,_,?_,?_,?_,block5a13_source,(PriceTree.join (PriceTree.join offer5a13p0_leaf (PriceTree.join offer5a13p1_leaf offer5a13p2_leaf)) (PriceTree.join offer5a13p3_leaf (PriceTree.join offer5a13p4_leaf offer5a13p5_leaf)))⟩ <;> norm_num [coeff,Fees.Fixed.scale]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
end

/-! ### BWJ5A20 -/
section
-- V14StableCluster5At20.lean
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

def row5a20p0 : Trial :=
  ⟨275,260,45,45,275,
    260,4100,2000,190,310,
    112917897144498690,10795945849228460,6609364925969186,7222964197285490,70000000000000000,
    70000000000000000,2385504357931294,4223860568037892,2385504357931294,4610604640482836⟩

theorem row5a20p0_valid : row5a20p0.Valid := by decide +kernel

theorem row5a20p0_flux : row5a20p0.Flux := by decide +kernel

theorem row5a20p0_verified : row5a20p0.claim :=
  BW.Trial.claim_of row5a20p0_valid row5a20p0_flux (by decide +kernel)

theorem row5a20p0_promoted : PartitionTest .late 0.275 0.26 0.045 0.045 0.275 0.26 (coeff 247190865990641633) (coeff 10795945849228460) (coeff 7329932678792845) (coeff 8348578290939565) 0 21 0 6 := by
  apply PartitionTest.one
  have h := row5a20p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 247190865990641633)) (m₂:=(coeff 10795945849228460)) (R:=(coeff 7329932678792845)) (G:=(coeff 8348578290939565)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row5a20p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row5a20p1 : Trial :=
  ⟨275,260,45,45,275,
    260,4100,2000,310,430,
    166617499941483492,4384485734827469,7181104486155570,7872652438856740,120000000000000000,
    120000000000000000,2704268378649317,4476836107506253,2704268378649317,4920627309314713⟩

theorem row5a20p1_valid : row5a20p1.Valid := by decide +kernel

theorem row5a20p1_flux : row5a20p1.Flux := by decide +kernel

theorem row5a20p1_verified : row5a20p1.claim :=
  BW.Trial.claim_of row5a20p1_valid row5a20p1_flux (by decide +kernel)

theorem row5a20p1_promoted : PartitionTest .late 0.275 0.26 0.045 0.045 0.275 0.26 (coeff 247190865990641633) (coeff 10795945849228460) (coeff 7329932678792845) (coeff 8348578290939565) 0 21 6 12 := by
  apply PartitionTest.one
  have h := row5a20p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 247190865990641633)) (m₂:=(coeff 10795945849228460)) (R:=(coeff 7329932678792845)) (G:=(coeff 8348578290939565)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row5a20p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row5a20p2 : Trial :=
  ⟨275,260,45,45,275,
    260,4100,2000,430,530,
    211401971626169889,1880323245459752,6985186258356525,7816825475301964,170000000000000000,
    170000000000000000,2220159549588348,4765026708768177,2220159549588348,5336761947971901⟩

theorem row5a20p2_valid : row5a20p2.Valid := by decide +kernel

theorem row5a20p2_flux : row5a20p2.Flux := by decide +kernel

theorem row5a20p2_verified : row5a20p2.claim :=
  BW.Trial.claim_of row5a20p2_valid row5a20p2_flux (by decide +kernel)

theorem row5a20p2_promoted : PartitionTest .late 0.275 0.26 0.045 0.045 0.275 0.26 (coeff 247190865990641633) (coeff 10795945849228460) (coeff 7329932678792845) (coeff 8348578290939565) 0 21 12 17 := by
  apply PartitionTest.one
  have h := row5a20p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 247190865990641633)) (m₂:=(coeff 10795945849228460)) (R:=(coeff 7329932678792845)) (G:=(coeff 8348578290939565)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row5a20p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row5a20p3 : Trial :=
  ⟨275,260,45,45,275,
    260,4100,2000,530,610,
    247190865990641633,967647440331290,6781989718224867,7768285838592821,210000000000000000,
    210000000000000000,1873202932212910,4908786786011957,1873202932212910,5618579448656410⟩

theorem row5a20p3_valid : row5a20p3.Valid := by decide +kernel

theorem row5a20p3_flux : row5a20p3.Flux := by decide +kernel

theorem row5a20p3_verified : row5a20p3.claim :=
  BW.Trial.claim_of row5a20p3_valid row5a20p3_flux (by decide +kernel)

theorem row5a20p3_promoted : PartitionTest .late 0.275 0.26 0.045 0.045 0.275 0.26 (coeff 247190865990641633) (coeff 10795945849228460) (coeff 7329932678792845) (coeff 8348578290939565) 0 21 17 21 := by
  apply PartitionTest.one
  have h := row5a20p3_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 247190865990641633)) (m₂:=(coeff 10795945849228460)) (R:=(coeff 7329932678792845)) (G:=(coeff 8348578290939565)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row5a20p3,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem block5a20_source : WideSource .late 0.275 0.26 0.045 0.045 0.275 0.26 (coeff 247190865990641633) (coeff 10795945849228460) (coeff 7329932678792845) (coeff 8348578290939565) :=
  PartitionTest.sound (PartitionTest.horizontal (y:=6) (by decide) row5a20p0_promoted (PartitionTest.horizontal (y:=12) (by decide) row5a20p1_promoted (PartitionTest.horizontal (y:=17) (by decide) row5a20p2_promoted row5a20p3_promoted)))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableSlab5At20.lean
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

def offer5a20p0 : Offer := ⟨.late,275000000000000000,260000000000000000,-275000000000000000,-10000000000000000,247190865990641633,10795945849228460,7329932678792845,8348578290939565,4200000000000000000⟩
def offer5a20p0_knots : List ℕ := ((([64,128,192,224,256,288,320,352,368,384,400,416,432,448,464] ++ [480,488,500,516,532,548,564,580,596,604,612,620,628,636,644]) ++ ([652,660,668,676,684,692,700,708,716,724,732,740,749,756,762] ++ [775,803,859,962,1119,1299,1445,1531,1572,1590,1602,1609,1617,1622,1630])) ++ (([1638,1646,1654,1662,1670,1678,1686,1694,1702,1710,1718,1726,1734,1742,1750] ++ [1758,1766,1774,1782,1790,1798,1806,1814,1822,1830,1846,1862,1878,1894,1910]) ++ ([1926,1942,1958,1974,1990,2006,2022,2038,2054,2070,2086,2102,2118,2134,2150] ++ [2166,2198,2230,2262,2294,2326,2358,2390,2454,2518,2582,2710,2966,3350,5000])))

theorem offer5a20p0_grid : offer5a20p0.grid 0 offer5a20p0_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer5a20p0_due : offer5a20p0.bill 0 offer5a20p0_knots ≤ 66984387862586176348210336141646521824000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer5a20p0_verified :
    coeff 913928883733210516 ≤ debit offer5a20p0.k.start (coeff offer5a20p0.w) (coeff offer5a20p0.W)
      (coeff offer5a20p0.X) (coeff offer5a20p0.Y) (coeff offer5a20p0.m₁) (coeff offer5a20p0.m₂)
      (coeff offer5a20p0.V) (coeff offer5a20p0.F) (coeff offer5a20p0.D) :=
  Offer.by_slabs (p:=offer5a20p0) (by decide +kernel) (by decide +kernel)
    offer5a20p0_grid (by decide +kernel) offer5a20p0_due (by decide +kernel)

theorem offer5a20p0_leaf : PriceTree .late 0.275 0.26 0.9139 (coeff 247190865990641633) (coeff 10795945849228460) (coeff 7329932678792845) (coeff 8348578290939565) (-0.275) ((-10:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 913928883733210516)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer5a20p0_verified
  norm_num [offer5a20p0,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer5a20p1 : Offer := ⟨.late,275000000000000000,260000000000000000,-10000000000000000,125000000000000000,247190865990641633,10795945849228460,7329932678792845,8348578290939565,4200000000000000000⟩
def offer5a20p1_knots : List ℕ := (([64,128,192,256,288,320,352,384,400,416,432,448,464,480,500,516,532,548,564,580,596,612,628,644] ++ [660,676,692,700,708,716,731,747,771,834,891,985,1116,1259,1376,1450,1489,1508,1516,1524,1536,1544,1552,1560]) ++ ([1568,1584,1600,1616,1632,1648,1664,1680,1696,1712,1728,1744,1760,1776,1790,1798,1814,1830,1846,1862,1878,1894,1910,1926] ++ ([1942,1958,1974,1990,2006,2022,2038,2054,2070,2102,2134,2166] ++ [2198,2230,2262,2294,2326,2390,2454,2518,2582,2710,2966,3350,5000])))

theorem offer5a20p1_grid : offer5a20p1.grid 0 offer5a20p1_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer5a20p1_due : offer5a20p1.bill 0 offer5a20p1_knots ≤ 67613389407612676847759955070431001104000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer5a20p1_verified :
    coeff 913902858255247126 ≤ debit offer5a20p1.k.start (coeff offer5a20p1.w) (coeff offer5a20p1.W)
      (coeff offer5a20p1.X) (coeff offer5a20p1.Y) (coeff offer5a20p1.m₁) (coeff offer5a20p1.m₂)
      (coeff offer5a20p1.V) (coeff offer5a20p1.F) (coeff offer5a20p1.D) :=
  Offer.by_slabs (p:=offer5a20p1) (by decide +kernel) (by decide +kernel)
    offer5a20p1_grid (by decide +kernel) offer5a20p1_due (by decide +kernel)

theorem offer5a20p1_leaf : PriceTree .late 0.275 0.26 0.9139 (coeff 247190865990641633) (coeff 10795945849228460) (coeff 7329932678792845) (coeff 8348578290939565) (((-10:ℝ)/1000)) ((125:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 913902858255247126)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer5a20p1_verified
  norm_num [offer5a20p1,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer5a20p2 : Offer := ⟨.late,275000000000000000,260000000000000000,125000000000000000,193000000000000000,247190865990641633,10795945849228460,7329932678792845,8348578290939565,4200000000000000000⟩
def offer5a20p2_knots : List ℕ := (([128,192,256,320,352,384,416,448,480,500,532,564,596,628,644,660,676,690] ++ [706,722,754,837,880,950,1051,1171,1284,1368,1419,1447,1461,1479,1495,1511,1527,1543,1559]) ++ ([1575,1591,1607,1623,1639,1655,1671,1687,1703,1719,1735,1751,1767,1783,1799,1815,1847,1879,1911] ++ [1927,1958,1974,2006,2038,2070,2102,2134,2166,2198,2262,2326,2390,2454,2582,2710,2966,3350,5000]))

theorem offer5a20p2_grid : offer5a20p2.grid 0 offer5a20p2_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer5a20p2_due : offer5a20p2.bill 0 offer5a20p2_knots ≤ 67112721012014679012476962356828239764000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer5a20p2_verified :
    coeff 914099805372620742 ≤ debit offer5a20p2.k.start (coeff offer5a20p2.w) (coeff offer5a20p2.W)
      (coeff offer5a20p2.X) (coeff offer5a20p2.Y) (coeff offer5a20p2.m₁) (coeff offer5a20p2.m₂)
      (coeff offer5a20p2.V) (coeff offer5a20p2.F) (coeff offer5a20p2.D) :=
  Offer.by_slabs (p:=offer5a20p2) (by decide +kernel) (by decide +kernel)
    offer5a20p2_grid (by decide +kernel) offer5a20p2_due (by decide +kernel)

theorem offer5a20p2_leaf : PriceTree .late 0.275 0.26 0.9139 (coeff 247190865990641633) (coeff 10795945849228460) (coeff 7329932678792845) (coeff 8348578290939565) (((125:ℝ)/1000)) ((193:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 914099805372620742)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer5a20p2_verified
  norm_num [offer5a20p2,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer5a20p3 : Offer := ⟨.late,275000000000000000,260000000000000000,193000000000000000,260000000000000000,247190865990641633,10795945849228460,7329932678792845,8348578290939565,4200000000000000000⟩
def offer5a20p3_knots : List ℕ := ((([69,133,197,229,261,293,325,357,373,389,405,421,437,453,469,485,500,516,532,548] ++ [564,580,596,604,612,620,628,636,644,652,660,668,680,688,696,712,744,776,792,817,850]) ++ ([886,942,1022,1119,1216,1296,1351,1384,1402,1412,1417,1424,1428,1432,1436,1440,1444,1449,1453,1457] ++ [1461,1465,1469,1473,1477,1481,1485,1489,1493,1497,1501,1505,1509,1513,1517,1521,1525,1529,1533,1537,1545])) ++ (([1553,1561,1569,1577,1585,1593,1601,1609,1617,1625,1633,1641,1649,1657,1665,1673,1681,1689,1697,1705] ++ [1713,1721,1729,1737,1745,1753,1761,1769,1777,1785,1793,1801,1809,1817,1825,1833,1841,1849,1857,1865,1873]) ++ ([1881,1889,1897,1905,1913,1921,1937,1953,1969,1985,2001,2013,2022,2038,2054,2070,2086,2102,2118,2134,2150] ++ [2166,2182,2198,2214,2230,2246,2262,2294,2326,2358,2390,2422,2454,2518,2582,2646,2710,2838,2966,3350,5000])))

theorem offer5a20p3_grid : offer5a20p3.grid 0 offer5a20p3_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer5a20p3_due : offer5a20p3.bill 0 offer5a20p3_knots ≤ 67004308843021096345374803400757528284000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer5a20p3_verified :
    coeff 913908962752775596 ≤ debit offer5a20p3.k.start (coeff offer5a20p3.w) (coeff offer5a20p3.W)
      (coeff offer5a20p3.X) (coeff offer5a20p3.Y) (coeff offer5a20p3.m₁) (coeff offer5a20p3.m₂)
      (coeff offer5a20p3.V) (coeff offer5a20p3.F) (coeff offer5a20p3.D) :=
  Offer.by_slabs (p:=offer5a20p3) (by decide +kernel) (by decide +kernel)
    offer5a20p3_grid (by decide +kernel) offer5a20p3_due (by decide +kernel)

theorem offer5a20p3_leaf : PriceTree .late 0.275 0.26 0.9139 (coeff 247190865990641633) (coeff 10795945849228460) (coeff 7329932678792845) (coeff 8348578290939565) (((193:ℝ)/1000)) 0.26 := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 913908962752775596)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer5a20p3_verified
  norm_num [offer5a20p3,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem block5a20_test : BranchTest .late 0.275 0.26 0.045 0.045 0.9139 := by
  refine ⟨_,_,_,_,?_,?_,?_,block5a20_source,(PriceTree.join (PriceTree.join offer5a20p0_leaf offer5a20p1_leaf) (PriceTree.join offer5a20p2_leaf offer5a20p3_leaf))⟩ <;> norm_num [coeff,Fees.Fixed.scale]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
end

/-! ### BWJ6A13 -/
section
-- V14StableCluster6At13.lean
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

def row6a13p0 : Trial :=
  ⟨265,250,43,43,265,
    250,2000,1300,190,250,
    61773245228955513,22176694997860537,6202883267595705,6760882422699698,30000000000000000,
    30000000000000000,2088082042927717,4114801224667988,2088082042927717,4472359091390992⟩

theorem row6a13p0_valid : row6a13p0.Valid := by decide +kernel

theorem row6a13p0_flux : row6a13p0.Flux := by decide +kernel

theorem row6a13p0_verified : row6a13p0.claim :=
  BW.Trial.claim_of row6a13p0_valid row6a13p0_flux (by decide +kernel)

theorem row6a13p0_promoted : PartitionTest .middle 0.265 0.25 0.043 0.043 0.265 0.25 (coeff 153046949928859335) (coeff 22176694997860537) (coeff 8313426846437627) (coeff 9116518003940911) 0 7 0 3 := by
  apply PartitionTest.one
  have h := row6a13p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 153046949928859335)) (m₂:=(coeff 22176694997860537)) (R:=(coeff 8313426846437627)) (G:=(coeff 9116518003940911)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row6a13p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row6a13p1 : Trial :=
  ⟨265,250,43,43,265,
    250,2000,1300,250,350,
    98798015618826928,16367514056001448,8033848829797837,8766821429032548,60000000000000000,
    60000000000000000,3039008809168534,4994840020629303,3039008809168534,5442296423769055⟩

theorem row6a13p1_valid : row6a13p1.Valid := by decide +kernel

theorem row6a13p1_flux : row6a13p1.Flux := by decide +kernel

theorem row6a13p1_verified : row6a13p1.claim :=
  BW.Trial.claim_of row6a13p1_valid row6a13p1_flux (by decide +kernel)

theorem row6a13p1_promoted : PartitionTest .middle 0.265 0.25 0.043 0.043 0.265 0.25 (coeff 153046949928859335) (coeff 22176694997860537) (coeff 8313426846437627) (coeff 9116518003940911) 0 7 3 8 := by
  apply PartitionTest.one
  have h := row6a13p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 153046949928859335)) (m₂:=(coeff 22176694997860537)) (R:=(coeff 8313426846437627)) (G:=(coeff 9116518003940911)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row6a13p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row6a13p2 : Trial :=
  ⟨265,250,43,43,265,
    250,2000,1300,350,430,
    129611759610575186,10161263624514908,8240208803257443,9012727024942848,100000000000000000,
    100000000000000000,2471323354215358,5768885449042085,2471323354215358,6309967874439213⟩

theorem row6a13p2_valid : row6a13p2.Valid := by decide +kernel

theorem row6a13p2_flux : row6a13p2.Flux := by decide +kernel

theorem row6a13p2_verified : row6a13p2.claim :=
  BW.Trial.claim_of row6a13p2_valid row6a13p2_flux (by decide +kernel)

theorem row6a13p2_promoted : PartitionTest .middle 0.265 0.25 0.043 0.043 0.265 0.25 (coeff 153046949928859335) (coeff 22176694997860537) (coeff 8313426846437627) (coeff 9116518003940911) 0 7 8 12 := by
  apply PartitionTest.one
  have h := row6a13p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 153046949928859335)) (m₂:=(coeff 22176694997860537)) (R:=(coeff 8313426846437627)) (G:=(coeff 9116518003940911)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row6a13p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row6a13p3 : Trial :=
  ⟨265,250,43,43,265,
    250,2000,1300,430,490,
    153046949928859335,7121694272657436,8313426846437627,9116518003940911,120000000000000000,
    120000000000000000,2885149735989424,5428277110448203,2885149735989424,5971797014308687⟩

theorem row6a13p3_valid : row6a13p3.Valid := by decide +kernel

theorem row6a13p3_flux : row6a13p3.Flux := by decide +kernel

theorem row6a13p3_verified : row6a13p3.claim :=
  BW.Trial.claim_of row6a13p3_valid row6a13p3_flux (by decide +kernel)

theorem row6a13p3_promoted : PartitionTest .middle 0.265 0.25 0.043 0.043 0.265 0.25 (coeff 153046949928859335) (coeff 22176694997860537) (coeff 8313426846437627) (coeff 9116518003940911) 0 7 12 15 := by
  apply PartitionTest.one
  have h := row6a13p3_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 153046949928859335)) (m₂:=(coeff 22176694997860537)) (R:=(coeff 8313426846437627)) (G:=(coeff 9116518003940911)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row6a13p3,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem block6a13_source : WideSource .middle 0.265 0.25 0.043 0.043 0.265 0.25 (coeff 153046949928859335) (coeff 22176694997860537) (coeff 8313426846437627) (coeff 9116518003940911) :=
  PartitionTest.sound (PartitionTest.horizontal (y:=3) (by decide) row6a13p0_promoted (PartitionTest.horizontal (y:=8) (by decide) row6a13p1_promoted (PartitionTest.horizontal (y:=12) (by decide) row6a13p2_promoted row6a13p3_promoted)))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableSlab6At13.lean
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

def offer6a13p0 : Offer := ⟨.middle,265000000000000000,250000000000000000,-265000000000000000,-140000000000000000,153046949928859335,22176694997860537,8313426846437627,9116518003940911,4200000000000000000⟩
def offer6a13p0_knots : List ℕ := ((([64,128,160,192,224,256,272,288,304,320,336,352,368,384,400,416,432,440] ++ [448,456,464,472,480,488,500,508,516,524,532,540,548,556,564,572,580,588]) ++ ([596,604,612,620,628,636,644,652,660,668,676,684,692,700,708,716,724,729] ++ [735,743,751,756,762,775,803,859,962,1119,1299,1445,1531,1572,1590,1597,1606,1614,1622])) ++ (([1630,1638,1646,1654,1662,1670,1678,1686,1694,1702,1710,1718,1726,1734,1742,1750,1758,1766] ++ [1774,1782,1790,1798,1806,1814,1822,1830,1838,1846,1854,1862,1870,1878,1886,1894,1902,1910,1918]) ++ ([1926,1934,1942,1950,1958,1974,1990,2006,2022,2038,2054,2070,2086,2102,2118,2134,2150,2166] ++ [2182,2198,2214,2230,2262,2294,2326,2358,2390,2422,2454,2518,2582,2646,2710,2838,2966,3350,5000])))

theorem offer6a13p0_grid : offer6a13p0.grid 0 offer6a13p0_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer6a13p0_due : offer6a13p0.bill 0 offer6a13p0_knots ≤ 58664942304438040579624853139978465308000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer6a13p0_verified :
    coeff 920684093199084909 ≤ debit offer6a13p0.k.start (coeff offer6a13p0.w) (coeff offer6a13p0.W)
      (coeff offer6a13p0.X) (coeff offer6a13p0.Y) (coeff offer6a13p0.m₁) (coeff offer6a13p0.m₂)
      (coeff offer6a13p0.V) (coeff offer6a13p0.F) (coeff offer6a13p0.D) :=
  Offer.by_slabs (p:=offer6a13p0) (by decide +kernel) (by decide +kernel)
    offer6a13p0_grid (by decide +kernel) offer6a13p0_due (by decide +kernel)

theorem offer6a13p0_leaf : PriceTree .middle 0.265 0.25 0.92068 (coeff 153046949928859335) (coeff 22176694997860537) (coeff 8313426846437627) (coeff 9116518003940911) (-0.265) ((-140:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 920684093199084909)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer6a13p0_verified
  norm_num [offer6a13p0,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer6a13p1 : Offer := ⟨.middle,265000000000000000,250000000000000000,-140000000000000000,-10000000000000000,153046949928859335,22176694997860537,8313426846437627,9116518003940911,4200000000000000000⟩
def offer6a13p1_knots : List ℕ := ((([64,128,192,224,256,288,320,352,368,384,400,416,432] ++ [448,464,480,488,500,516,532,548,564,580,596,604,612]) ++ ([620,628,636,644,652,660,668,676,684,692,700,708,716] ++ [724,736,744,757,771,801,862,975,1146,1336,1481,1562,1599,1614])) ++ (([1630,1638,1654,1670,1678,1686,1694,1702,1710,1718,1726,1734,1742] ++ [1750,1758,1766,1782,1798,1814,1830,1846,1862,1878,1894,1910,1926]) ++ ([1942,1958,1974,1990,2006,2022,2038,2054,2070,2086,2102,2134,2166] ++ [2198,2230,2262,2294,2326,2358,2390,2454,2518,2582,2710,2966,3350,5000])))

theorem offer6a13p1_grid : offer6a13p1.grid 0 offer6a13p1_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer6a13p1_due : offer6a13p1.bill 0 offer6a13p1_knots ≤ 59197981121293001685791331484907788864000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer6a13p1_verified :
    coeff 920737930228733644 ≤ debit offer6a13p1.k.start (coeff offer6a13p1.w) (coeff offer6a13p1.W)
      (coeff offer6a13p1.X) (coeff offer6a13p1.Y) (coeff offer6a13p1.m₁) (coeff offer6a13p1.m₂)
      (coeff offer6a13p1.V) (coeff offer6a13p1.F) (coeff offer6a13p1.D) :=
  Offer.by_slabs (p:=offer6a13p1) (by decide +kernel) (by decide +kernel)
    offer6a13p1_grid (by decide +kernel) offer6a13p1_due (by decide +kernel)

theorem offer6a13p1_leaf : PriceTree .middle 0.265 0.25 0.92068 (coeff 153046949928859335) (coeff 22176694997860537) (coeff 8313426846437627) (coeff 9116518003940911) (((-140:ℝ)/1000)) ((-10:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 920737930228733644)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer6a13p1_verified
  norm_num [offer6a13p1,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer6a13p2 : Offer := ⟨.middle,265000000000000000,250000000000000000,-10000000000000000,55000000000000000,153046949928859335,22176694997860537,8313426846437627,9116518003940911,4200000000000000000⟩
def offer6a13p2_knots : List ℕ := (([64,128,192,224,256,288,320,352,368,384,400,416,432,448,464,480,488,500,516,532,548,564,580,596] ++ ([612,628,636,644,652,660,668,676,684,692,700,708] ++ [716,724,732,748,792,830,903,1025,1189,1351,1466,1529,1558])) ++ ([1571,1581,1597,1613,1629,1645,1661,1677,1693,1709,1725,1741,1757,1765,1782,1798,1814,1830,1846,1862,1878,1894,1910,1926] ++ ([1942,1958,1974,1990,2006,2022,2038,2054,2070,2102,2134,2166] ++ [2198,2230,2262,2294,2326,2390,2454,2518,2582,2710,2966,3350,5000])))

theorem offer6a13p2_grid : offer6a13p2.grid 0 offer6a13p2_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer6a13p2_due : offer6a13p2.bill 0 offer6a13p2_knots ≤ 59574938726279123142079884094600626566000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer6a13p2_verified :
    coeff 920689623097789592 ≤ debit offer6a13p2.k.start (coeff offer6a13p2.w) (coeff offer6a13p2.W)
      (coeff offer6a13p2.X) (coeff offer6a13p2.Y) (coeff offer6a13p2.m₁) (coeff offer6a13p2.m₂)
      (coeff offer6a13p2.V) (coeff offer6a13p2.F) (coeff offer6a13p2.D) :=
  Offer.by_slabs (p:=offer6a13p2) (by decide +kernel) (by decide +kernel)
    offer6a13p2_grid (by decide +kernel) offer6a13p2_due (by decide +kernel)

theorem offer6a13p2_leaf : PriceTree .middle 0.265 0.25 0.92068 (coeff 153046949928859335) (coeff 22176694997860537) (coeff 8313426846437627) (coeff 9116518003940911) (((-10:ℝ)/1000)) ((55:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 920689623097789592)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer6a13p2_verified
  norm_num [offer6a13p2,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer6a13p3 : Offer := ⟨.middle,265000000000000000,250000000000000000,55000000000000000,120000000000000000,153046949928859335,22176694997860537,8313426846437627,9116518003940911,4200000000000000000⟩
def offer6a13p3_knots : List ℕ := (([128,192,256,288,320,352,384,400,416,432,448,464,480,500,516,532,548,564,580,596,612,628,644] ++ [660,676,692,704,720,736,768,803,838,902,1006,1147,1292,1404,1472,1506,1522,1529,1540,1548,1556,1564,1572,1580]) ++ ([1596,1612,1628,1644,1660,1676,1692,1708,1724,1740,1756,1772,1788,1804,1820,1836,1844,1862,1878,1894,1910,1926,1942] ++ [1958,1974,1990,2006,2022,2038,2054,2070,2102,2134,2166,2198,2230,2262,2294,2326,2390,2454,2518,2582,2710,2966,3350,5000]))

theorem offer6a13p3_grid : offer6a13p3.grid 0 offer6a13p3_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer6a13p3_due : offer6a13p3.bill 0 offer6a13p3_knots ≤ 59251284926075067383797601312355453046000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer6a13p3_verified :
    coeff 920708101457811726 ≤ debit offer6a13p3.k.start (coeff offer6a13p3.w) (coeff offer6a13p3.W)
      (coeff offer6a13p3.X) (coeff offer6a13p3.Y) (coeff offer6a13p3.m₁) (coeff offer6a13p3.m₂)
      (coeff offer6a13p3.V) (coeff offer6a13p3.F) (coeff offer6a13p3.D) :=
  Offer.by_slabs (p:=offer6a13p3) (by decide +kernel) (by decide +kernel)
    offer6a13p3_grid (by decide +kernel) offer6a13p3_due (by decide +kernel)

theorem offer6a13p3_leaf : PriceTree .middle 0.265 0.25 0.92068 (coeff 153046949928859335) (coeff 22176694997860537) (coeff 8313426846437627) (coeff 9116518003940911) (((55:ℝ)/1000)) ((120:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 920708101457811726)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer6a13p3_verified
  norm_num [offer6a13p3,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer6a13p4 : Offer := ⟨.middle,265000000000000000,250000000000000000,120000000000000000,185000000000000000,153046949928859335,22176694997860537,8313426846437627,9116518003940911,4200000000000000000⟩
def offer6a13p4_knots : List ℕ := ((([64,128,192,224,256,288,320,352,368,384,400,416,432,448,464,480] ++ [488,500,516,532,548,564,580,596,604,612,620,628,636,644,652,660]) ++ ([668,676,684,692,700,708,724,756,781,812,840,890,971,1084,1212,1324] ++ [1401,1445,1467,1478,1486,1491,1499,1507,1515,1523,1531,1539,1547,1555,1563,1571,1579])) ++ (([1587,1595,1603,1611,1619,1627,1635,1643,1651,1659,1667,1675,1683,1691,1699,1707] ++ [1715,1723,1731,1739,1747,1755,1763,1771,1779,1787,1803,1819,1835,1851,1867,1883,1899]) ++ ([1915,1926,1942,1958,1974,1990,2006,2022,2038,2054,2070,2086,2102,2118,2134,2150] ++ [2166,2198,2230,2262,2294,2326,2358,2390,2422,2454,2518,2582,2710,2838,2966,3350,5000])))

theorem offer6a13p4_grid : offer6a13p4.grid 0 offer6a13p4_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer6a13p4_due : offer6a13p4.bill 0 offer6a13p4_knots ≤ 58931839439716452321637374967200303690000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer6a13p4_verified :
    coeff 920722371503988419 ≤ debit offer6a13p4.k.start (coeff offer6a13p4.w) (coeff offer6a13p4.W)
      (coeff offer6a13p4.X) (coeff offer6a13p4.Y) (coeff offer6a13p4.m₁) (coeff offer6a13p4.m₂)
      (coeff offer6a13p4.V) (coeff offer6a13p4.F) (coeff offer6a13p4.D) :=
  Offer.by_slabs (p:=offer6a13p4) (by decide +kernel) (by decide +kernel)
    offer6a13p4_grid (by decide +kernel) offer6a13p4_due (by decide +kernel)

theorem offer6a13p4_leaf : PriceTree .middle 0.265 0.25 0.92068 (coeff 153046949928859335) (coeff 22176694997860537) (coeff 8313426846437627) (coeff 9116518003940911) (((120:ℝ)/1000)) ((185:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 920722371503988419)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer6a13p4_verified
  norm_num [offer6a13p4,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer6a13p5 : Offer := ⟨.middle,265000000000000000,250000000000000000,185000000000000000,215000000000000000,153046949928859335,22176694997860537,8313426846437627,9116518003940911,4200000000000000000⟩
def offer6a13p5_knots : List ℕ := ((([64,128,192,224,256,288,320,352,368,384,400,416,432,448,464,480,488,500] ++ [516,532,548,564,580,588,596,604,612,620,628,636,644,652,660,668,676,682]) ++ ([690,698,714,730,746,762,788,804,819,846,893,968,1071,1189,1295,1371,1417,1441] ++ [1454,1460,1465,1472,1476,1480,1484,1492,1500,1508,1516,1524,1532,1540,1548,1556,1564,1572,1580])) ++ (([1588,1596,1604,1612,1620,1628,1636,1644,1652,1660,1668,1676,1684,1692,1700,1708,1716,1724] ++ [1732,1740,1748,1756,1764,1772,1780,1788,1796,1804,1812,1820,1828,1836,1844,1852,1860,1868,1876]) ++ ([1892,1908,1924,1940,1956,1972,1988,2006,2022,2038,2054,2070,2086,2102,2118,2134,2150,2166] ++ [2182,2198,2214,2230,2262,2294,2326,2358,2390,2422,2454,2518,2582,2646,2710,2838,2966,3350,5000])))

theorem offer6a13p5_grid : offer6a13p5.grid 0 offer6a13p5_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer6a13p5_due : offer6a13p5.bill 0 offer6a13p5_knots ≤ 58820410555063747010114044274550198360000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer6a13p5_verified :
    coeff 920692950185480237 ≤ debit offer6a13p5.k.start (coeff offer6a13p5.w) (coeff offer6a13p5.W)
      (coeff offer6a13p5.X) (coeff offer6a13p5.Y) (coeff offer6a13p5.m₁) (coeff offer6a13p5.m₂)
      (coeff offer6a13p5.V) (coeff offer6a13p5.F) (coeff offer6a13p5.D) :=
  Offer.by_slabs (p:=offer6a13p5) (by decide +kernel) (by decide +kernel)
    offer6a13p5_grid (by decide +kernel) offer6a13p5_due (by decide +kernel)

theorem offer6a13p5_leaf : PriceTree .middle 0.265 0.25 0.92068 (coeff 153046949928859335) (coeff 22176694997860537) (coeff 8313426846437627) (coeff 9116518003940911) (((185:ℝ)/1000)) ((215:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 920692950185480237)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer6a13p5_verified
  norm_num [offer6a13p5,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer6a13p6 : Offer := ⟨.middle,265000000000000000,250000000000000000,215000000000000000,233000000000000000,153046949928859335,22176694997860537,8313426846437627,9116518003940911,4200000000000000000⟩
def offer6a13p6_knots : List ℕ := (((([53,117,149,181,213,245,277,293,309,325,341,357] ++ [373,389,405,421,437,453,461,469,477,485,493,500,508]) ++ ([516,524,532,540,548,556,564,572,580,588,596,604] ++ [612,620,628,636,644,652,660,668,676,685,693,709,725])) ++ (([741,757,773,792,807,820,844,885,951,1044,1155,1261] ++ [1342,1393,1422,1437,1445,1448,1452,1457,1461,1465,1469,1473,1477]) ++ ([1481,1485,1489,1493,1497,1501,1505,1509,1513,1517,1521,1525,1529] ++ [1533,1537,1541,1545,1549,1553,1557,1561,1565,1569,1573,1577,1581]))) ++ ((([1585,1589,1593,1597,1601,1605,1609,1613,1617,1621,1625,1629] ++ [1633,1637,1641,1645,1649,1653,1657,1661,1665,1669,1677,1685,1693]) ++ ([1701,1709,1717,1725,1733,1741,1749,1757,1765,1773,1781,1789] ++ [1797,1805,1813,1821,1829,1837,1845,1853,1861,1869,1877,1885,1893])) ++ (([1901,1909,1917,1925,1933,1941,1949,1957,1965,1973,1981,1989] ++ [1997,2005,2013,2021,2029,2038,2046,2054,2062,2070,2086,2102,2118]) ++ ([2134,2150,2166,2182,2198,2214,2230,2246,2262,2278,2294,2310,2326] ++ [2358,2390,2422,2454,2486,2518,2582,2646,2710,2838,2966,3350,5000]))))

theorem offer6a13p6_grid : offer6a13p6.grid 0 offer6a13p6_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer6a13p6_due : offer6a13p6.bill 0 offer6a13p6_knots ≤ 58723117497066359871584200195491454814000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer6a13p6_verified :
    coeff 920705733121581092 ≤ debit offer6a13p6.k.start (coeff offer6a13p6.w) (coeff offer6a13p6.W)
      (coeff offer6a13p6.X) (coeff offer6a13p6.Y) (coeff offer6a13p6.m₁) (coeff offer6a13p6.m₂)
      (coeff offer6a13p6.V) (coeff offer6a13p6.F) (coeff offer6a13p6.D) :=
  Offer.by_slabs (p:=offer6a13p6) (by decide +kernel) (by decide +kernel)
    offer6a13p6_grid (by decide +kernel) offer6a13p6_due (by decide +kernel)

theorem offer6a13p6_leaf : PriceTree .middle 0.265 0.25 0.92068 (coeff 153046949928859335) (coeff 22176694997860537) (coeff 8313426846437627) (coeff 9116518003940911) (((215:ℝ)/1000)) ((233:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 920705733121581092)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer6a13p6_verified
  norm_num [offer6a13p6,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer6a13p7 : Offer := ⟨.middle,265000000000000000,250000000000000000,233000000000000000,250000000000000000,153046949928859335,22176694997860537,8313426846437627,9116518003940911,4200000000000000000⟩
def offer6a13p7_knots : List ℕ := ((((([32,64,96,128,144,160,176,192,208,224,240,256,264,272] ++ [280,288,296,304,312,320,328,336,344,352,360,368,376,384]) ++ ([392,400,408,412,416,420,424,428,432,436,440,444,448,452] ++ [456,460,464,468,472,476,480,484,488,492,496,500,504,508])) ++ (([512,516,520,524,528,532,536,540,544,548,552,556,560,564] ++ [568,572,576,580,584,588,592,596,600,604,608,612,616,620]) ++ ([624,628,632,636,640,644,648,652,656,660,664,668,672,675] ++ [679,683,691,699,707,715,723,731,739,747,755,763,771,779,787]))) ++ ((([791,796,803,809,820,840,874,929,1010,1112,1217,1304,1364,1399] ++ [1419,1429,1434,1436,1438,1440,1442,1444,1446,1448,1450,1452,1454,1456]) ++ ([1458,1460,1462,1464,1466,1468,1470,1472,1474,1476,1478,1480,1482,1484] ++ [1486,1488,1490,1492,1494,1496,1498,1500,1502,1504,1506,1508,1510,1512,1514])) ++ (([1516,1518,1520,1522,1524,1526,1528,1530,1532,1534,1536,1538,1540,1542] ++ [1544,1546,1548,1550,1552,1554,1556,1558,1560,1562,1564,1566,1568,1570]) ++ ([1572,1574,1576,1578,1580,1582,1584,1586,1588,1590,1592,1594,1596,1598] ++ [1600,1602,1604,1606,1608,1610,1612,1614,1616,1618,1620,1622,1624,1626,1628])))) ++ (((([1630,1632,1634,1636,1638,1640,1642,1644,1646,1648,1650,1652,1654,1656] ++ [1658,1660,1662,1664,1666,1668,1670,1672,1674,1676,1678,1680,1682,1684]) ++ ([1686,1688,1690,1692,1694,1696,1698,1700,1702,1704,1706,1708,1710,1712] ++ [1714,1716,1718,1720,1722,1724,1726,1728,1730,1732,1734,1736,1738,1740])) ++ (([1742,1744,1746,1748,1750,1752,1754,1756,1758,1760,1762,1764,1766,1768] ++ [1770,1772,1774,1776,1778,1780,1782,1784,1786,1788,1790,1792,1794,1798]) ++ ([1802,1806,1810,1814,1818,1822,1826,1830,1834,1838,1842,1846,1850,1854] ++ [1858,1862,1866,1870,1874,1878,1882,1886,1890,1894,1898,1902,1906,1910,1914]))) ++ ((([1918,1922,1926,1930,1934,1938,1942,1946,1950,1954,1958,1962,1966,1970] ++ [1974,1978,1982,1986,1990,1994,1998,2002,2006,2010,2014,2018,2022,2026]) ++ ([2030,2034,2038,2042,2046,2050,2054,2058,2062,2066,2070,2074,2078,2082] ++ [2086,2090,2094,2098,2102,2106,2110,2114,2118,2122,2126,2130,2134,2138,2142])) ++ (([2146,2150,2158,2166,2174,2182,2190,2198,2206,2214,2222,2230,2238,2246] ++ [2254,2262,2270,2278,2286,2294,2302,2310,2318,2326,2334,2342,2350,2358]) ++ ([2366,2374,2382,2390,2406,2422,2438,2454,2470,2486,2502,2518,2534,2550] ++ [2566,2582,2614,2646,2678,2710,2742,2774,2838,2902,2966,3094,3350,3862,5000])))))

theorem offer6a13p7_grid : offer6a13p7.grid 0 offer6a13p7_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer6a13p7_due : offer6a13p7.bill 0 offer6a13p7_knots ≤ 58665665380602782846809069471781487882000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer6a13p7_verified :
    coeff 920683370122920167 ≤ debit offer6a13p7.k.start (coeff offer6a13p7.w) (coeff offer6a13p7.W)
      (coeff offer6a13p7.X) (coeff offer6a13p7.Y) (coeff offer6a13p7.m₁) (coeff offer6a13p7.m₂)
      (coeff offer6a13p7.V) (coeff offer6a13p7.F) (coeff offer6a13p7.D) :=
  Offer.by_slabs (p:=offer6a13p7) (by decide +kernel) (by decide +kernel)
    offer6a13p7_grid (by decide +kernel) offer6a13p7_due (by decide +kernel)

theorem offer6a13p7_leaf : PriceTree .middle 0.265 0.25 0.92068 (coeff 153046949928859335) (coeff 22176694997860537) (coeff 8313426846437627) (coeff 9116518003940911) (((233:ℝ)/1000)) 0.25 := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 920683370122920167)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer6a13p7_verified
  norm_num [offer6a13p7,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem block6a13_test : BranchTest .middle 0.265 0.25 0.043 0.043 0.92068 := by
  refine ⟨_,_,_,_,?_,?_,?_,block6a13_source,(PriceTree.join (PriceTree.join (PriceTree.join offer6a13p0_leaf offer6a13p1_leaf) (PriceTree.join offer6a13p2_leaf offer6a13p3_leaf)) (PriceTree.join (PriceTree.join offer6a13p4_leaf offer6a13p5_leaf) (PriceTree.join offer6a13p6_leaf offer6a13p7_leaf)))⟩ <;> norm_num [coeff,Fees.Fixed.scale]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
end
