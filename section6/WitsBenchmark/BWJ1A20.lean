/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWTrial
public import WitsBenchmark.CP75Rapid
public import WitsBenchmark.BWNineteen
public import WitsBenchmark.BWJ2A20_M

@[expose] public section

-- V14StableCluster1At20.lean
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

def row1a20p0 : Trial :=
  ⟨460,450,74,200,460,
    450,4100,2000,190,290,
    171024981453648941,42670421918844580,31465228512015636,43503759521618130,90000000000000000,
    90000000000000000,8068719587568976,23396508924446660,8068719587568976,32436468537058030⟩

theorem row1a20p0_valid : row1a20p0.Valid := by decide +kernel

theorem row1a20p0_flux : row1a20p0.Flux := by decide +kernel

theorem row1a20p0_verified : row1a20p0.claim :=
  BW.Trial.claim_of row1a20p0_valid row1a20p0_flux (by decide +kernel)

theorem row1a20p0_promoted : PartitionTest .late 0.46 0.45 0.093 0.20 0.46 0.45 (coeff 406491646295721796) (coeff 42670421918844580) (coeff 36391031131848037) (coeff 51272243509349858) 0 21 0 5 := by
  apply PartitionTest.one
  have h := row1a20p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 406491646295721796)) (m₂:=(coeff 42670421918844580)) (R:=(coeff 36391031131848037)) (G:=(coeff 51272243509349858)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row1a20p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row1a20p1 : Trial :=
  ⟨460,450,74,200,460,
    450,4100,2000,290,450,
    288726409498649339,20061249484480331,33365301146640411,48174165073752707,200000000000000000,
    190000000000000000,9305282227642982,24060018918997429,11175633175468444,33305051919451846⟩

theorem row1a20p1_valid : row1a20p1.Valid := by decide +kernel

theorem row1a20p1_flux : row1a20p1.Flux := by decide +kernel

theorem row1a20p1_verified : row1a20p1.claim :=
  BW.Trial.claim_of row1a20p1_valid row1a20p1_flux (by decide +kernel)

theorem row1a20p1_promoted : PartitionTest .late 0.46 0.45 0.093 0.20 0.46 0.45 (coeff 406491646295721796) (coeff 42670421918844580) (coeff 36391031131848037) (coeff 51272243509349858) 0 21 5 13 := by
  apply PartitionTest.one
  have h := row1a20p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 406491646295721796)) (m₂:=(coeff 42670421918844580)) (R:=(coeff 36391031131848037)) (G:=(coeff 51272243509349858)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row1a20p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row1a20p2 : Trial :=
  ⟨460,450,74,200,460,
    450,4100,2000,450,610,
    406491646295721796,6487829056256618,30121527252473339,47071228563444995,320000000000000000,
    310000000000000000,8808299557493922,21313227694979417,10614186370018696,31333102746105078⟩

theorem row1a20p2_valid : row1a20p2.Valid := by decide +kernel

theorem row1a20p2_flux : row1a20p2.Flux := by decide +kernel

theorem row1a20p2_verified : row1a20p2.claim :=
  BW.Trial.claim_of row1a20p2_valid row1a20p2_flux (by decide +kernel)

theorem row1a20p2_promoted : PartitionTest .late 0.46 0.45 0.093 0.20 0.46 0.45 (coeff 406491646295721796) (coeff 42670421918844580) (coeff 36391031131848037) (coeff 51272243509349858) 0 21 13 21 := by
  apply PartitionTest.one
  have h := row1a20p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 406491646295721796)) (m₂:=(coeff 42670421918844580)) (R:=(coeff 36391031131848037)) (G:=(coeff 51272243509349858)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row1a20p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem block1a20_source : WideSource .late 0.46 0.45 0.093 0.20 0.46 0.45 (coeff 406491646295721796) (coeff 42670421918844580) (coeff 36391031131848037) (coeff 51272243509349858) :=
  PartitionTest.sound (PartitionTest.horizontal (y:=5) (by decide) row1a20p0_promoted (PartitionTest.horizontal (y:=13) (by decide) row1a20p1_promoted row1a20p2_promoted))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableSlab1At20.lean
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

def offer1a20p0 : Offer := ⟨.late,460000000000000000,450000000000000000,-460000000000000000,450000000000000000,406491646295721796,42670421918844580,36391031131848037,51272243509349858,4200000000000000000⟩
def offer1a20p0_knots : List ℕ := ((([128,192,256,320,352,384,416,448,480,500,532,564] ++ [596,612,628,644,660,676,692,708,724,740,756,772,788]) ++ ([806,822,838,854,886,918,950,982,1014,1046,1078,1110] ++ [1126,1142,1158,1174,1190,1206,1222,1238,1254,1270,1286,1294,1302])) ++ (([1319,1335,1351,1367,1383,1399,1415,1423,1438,1446,1462,1478] ++ [1494,1510,1526,1542,1558,1574,1590,1606,1622,1638,1654,1670,1686]) ++ ([1702,1718,1734,1750,1766,1782,1798,1814,1846,1878,1910,1942,1974] ++ [2006,2038,2070,2102,2134,2198,2262,2326,2454,2582,2710,3350,5000])))

theorem offer1a20p0_grid : offer1a20p0.grid 0 offer1a20p0_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer1a20p0_due : offer1a20p0.bill 0 offer1a20p0_knots ≤ 371493243275841243038250710993765307980000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer1a20p0_verified :
    coeff 483503724854366423 ≤ debit offer1a20p0.k.start (coeff offer1a20p0.w) (coeff offer1a20p0.W)
      (coeff offer1a20p0.X) (coeff offer1a20p0.Y) (coeff offer1a20p0.m₁) (coeff offer1a20p0.m₂)
      (coeff offer1a20p0.V) (coeff offer1a20p0.F) (coeff offer1a20p0.D) :=
  Offer.by_slabs (p:=offer1a20p0) (by decide +kernel) (by decide +kernel)
    offer1a20p0_grid (by decide +kernel) offer1a20p0_due (by decide +kernel)

theorem offer1a20p0_leaf : PriceTree .late 0.46 0.45 0.4830 (coeff 406491646295721796) (coeff 42670421918844580) (coeff 36391031131848037) (coeff 51272243509349858) (-0.46) 0.45 := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 483503724854366423)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer1a20p0_verified
  norm_num [offer1a20p0,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem block1a20_test : BranchTest .late 0.46 0.45 0.093 0.20 0.4830 := by
  refine ⟨_,_,_,_,?_,?_,?_,block1a20_source,offer1a20p0_leaf⟩ <;> norm_num [coeff,Fees.Fixed.scale]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end

namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
theorem late_checked : Adaptive .late :=
  ⟨block0a20_test,block1a20_test,block2a20_test,block3a20_test,block4a20_test,block5a20_test,block6a20_test⟩
end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
