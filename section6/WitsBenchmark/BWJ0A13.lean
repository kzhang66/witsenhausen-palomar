/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWTrial
public import WitsBenchmark.CP62NoiseJoint
public import WitsBenchmark.BWJ2A20_M
public import WitsBenchmark.CP85Dispatch
public import WitsBenchmark.CP85TallyOffer5A10B01_M
public import WitsBenchmark.CP85TallyTrialOffer0A13B00_M

@[expose] public section

-- V14StableCluster3At13.lean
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

def row3a13p0 : Trial :=
  ⟨380,360,62,62,380,
    360,2000,1300,190,250,
    89068400097563763,31975699764357053,12923268503047170,15433089293370906,40000000000000000,
    40000000000000000,4693617794086744,8229650708960426,4693617794086744,9771855252556472⟩

theorem row3a13p0_valid : row3a13p0.Valid := by decide +kernel

theorem row3a13p0_flux : row3a13p0.Flux := by decide +kernel

theorem row3a13p0_verified : row3a13p0.claim :=
  BW.Trial.claim_of row3a13p0_valid row3a13p0_flux (by decide +kernel)

theorem row3a13p0_promoted : PartitionTest .middle 0.38 0.36 0.062 0.062 0.38 0.36 (coeff 220672346409052994) (coeff 31975699764357053) (coeff 17267160460313408) (coeff 20930488533086806) 0 7 0 3 := by
  apply PartitionTest.one
  have h := row3a13p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 220672346409052994)) (m₂:=(coeff 31975699764357053)) (R:=(coeff 17267160460313408)) (G:=(coeff 20930488533086806)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row3a13p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row3a13p1 : Trial :=
  ⟨380,360,62,62,380,
    360,2000,1300,250,350,
    142452952752727198,23599671429583483,16667257330109365,19963447289541262,90000000000000000,
    90000000000000000,5871780945378789,10795476384730576,5871780945378789,12887210585894988⟩

theorem row3a13p1_valid : row3a13p1.Valid := by decide +kernel

theorem row3a13p1_flux : row3a13p1.Flux := by decide +kernel

theorem row3a13p1_verified : row3a13p1.claim :=
  BW.Trial.claim_of row3a13p1_valid row3a13p1_flux (by decide +kernel)

theorem row3a13p1_promoted : PartitionTest .middle 0.38 0.36 0.062 0.062 0.38 0.36 (coeff 220672346409052994) (coeff 31975699764357053) (coeff 17267160460313408) (coeff 20930488533086806) 0 7 3 8 := by
  apply PartitionTest.one
  have h := row3a13p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 220672346409052994)) (m₂:=(coeff 31975699764357053)) (R:=(coeff 17267160460313408)) (G:=(coeff 20930488533086806)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row3a13p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row3a13p2 : Trial :=
  ⟨380,360,62,62,380,
    360,2000,1300,350,430,
    186882071996643291,14651124295812193,17111769509198761,20590906300356270,140000000000000000,
    140000000000000000,5630060343128537,11481709166070224,5630060343128537,13836570479764798⟩

theorem row3a13p2_valid : row3a13p2.Valid := by decide +kernel

theorem row3a13p2_flux : row3a13p2.Flux := by decide +kernel

theorem row3a13p2_verified : row3a13p2.claim :=
  BW.Trial.claim_of row3a13p2_valid row3a13p2_flux (by decide +kernel)

theorem row3a13p2_promoted : PartitionTest .middle 0.38 0.36 0.062 0.062 0.38 0.36 (coeff 220672346409052994) (coeff 31975699764357053) (coeff 17267160460313408) (coeff 20930488533086806) 0 7 8 12 := by
  apply PartitionTest.one
  have h := row3a13p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 220672346409052994)) (m₂:=(coeff 31975699764357053)) (R:=(coeff 17267160460313408)) (G:=(coeff 20930488533086806)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row3a13p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row3a13p3 : Trial :=
  ⟨380,360,62,62,380,
    360,2000,1300,430,490,
    220672346409052994,10268489416389792,17267160460313408,20930488533086806,180000000000000000,
    180000000000000000,5165895676239282,12101264784074126,5165895676239282,14734769395582217⟩

theorem row3a13p3_valid : row3a13p3.Valid := by decide +kernel

theorem row3a13p3_flux : row3a13p3.Flux := by decide +kernel

theorem row3a13p3_verified : row3a13p3.claim :=
  BW.Trial.claim_of row3a13p3_valid row3a13p3_flux (by decide +kernel)

theorem row3a13p3_promoted : PartitionTest .middle 0.38 0.36 0.062 0.062 0.38 0.36 (coeff 220672346409052994) (coeff 31975699764357053) (coeff 17267160460313408) (coeff 20930488533086806) 0 7 12 15 := by
  apply PartitionTest.one
  have h := row3a13p3_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 220672346409052994)) (m₂:=(coeff 31975699764357053)) (R:=(coeff 17267160460313408)) (G:=(coeff 20930488533086806)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row3a13p3,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem block3a13_source : WideSource .middle 0.38 0.36 0.062 0.062 0.38 0.36 (coeff 220672346409052994) (coeff 31975699764357053) (coeff 17267160460313408) (coeff 20930488533086806) :=
  PartitionTest.sound (PartitionTest.horizontal (y:=3) (by decide) row3a13p0_promoted (PartitionTest.horizontal (y:=8) (by decide) row3a13p1_promoted (PartitionTest.horizontal (y:=12) (by decide) row3a13p2_promoted row3a13p3_promoted)))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableSlab3At13.lean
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

def offer3a13p0 : Offer := ⟨.middle,380000000000000000,360000000000000000,-380000000000000000,-10000000000000000,220672346409052994,31975699764357053,17267160460313408,20930488533086806,4200000000000000000⟩
def offer3a13p0_knots : List ℕ := (([128,256,320,384,416,448,480,500,532,564,596,628,660,692] ++ [724,740,756,772,789,801,824,867,940,1049,1182,1307,1398,1451]) ++ ([1479,1503,1518,1534,1558,1574,1590,1622,1654,1686,1718,1750,1782,1814] ++ [1846,1878,1910,1942,1974,2006,2070,2134,2198,2262,2326,2454,2710,3350,5000]))

theorem offer3a13p0_grid : offer3a13p0.grid 0 offer3a13p0_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer3a13p0_due : offer3a13p0.bill 0 offer3a13p0_knots ≤ 137278746487674054681801604159222174074000000000000000 := Offer.from_tally (p:=offer3a13p0) (a:=0) (xs:=offer3a13p0_knots) Tally.offer3a13p0_ready

theorem offer3a13p0_verified :
    coeff 809398740924433998 ≤ debit offer3a13p0.k.start (coeff offer3a13p0.w) (coeff offer3a13p0.W)
      (coeff offer3a13p0.X) (coeff offer3a13p0.Y) (coeff offer3a13p0.m₁) (coeff offer3a13p0.m₂)
      (coeff offer3a13p0.V) (coeff offer3a13p0.F) (coeff offer3a13p0.D) :=
  Offer.by_slabs (p:=offer3a13p0) (by decide +kernel) (by decide +kernel)
    offer3a13p0_grid (by decide +kernel) offer3a13p0_due (by decide +kernel)

theorem offer3a13p0_leaf : PriceTree .middle 0.38 0.36 0.8090 (coeff 220672346409052994) (coeff 31975699764357053) (coeff 17267160460313408) (coeff 20930488533086806) (-0.38) ((-10:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 809398740924433998)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer3a13p0_verified
  norm_num [offer3a13p0,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer3a13p1 : Offer := ⟨.middle,380000000000000000,360000000000000000,-10000000000000000,175000000000000000,220672346409052994,31975699764357053,17267160460313408,20930488533086806,4200000000000000000⟩
def offer3a13p1_knots : List ℕ := (([128,256,320,384,416,448,480,500,532,564,596,628,660,692] ++ [716,735,751,783,859,892,942,1012,1097,1184,1259,1314,1349,1369]) ++ ([1394,1417,1449,1481,1513,1545,1577,1609,1641,1673,1705,1737,1782,1814] ++ [1846,1878,1910,1942,2006,2070,2134,2198,2262,2326,2454,2710,3350,5000]))

theorem offer3a13p1_grid : offer3a13p1.grid 0 offer3a13p1_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer3a13p1_due : offer3a13p1.bill 0 offer3a13p1_knots ≤ 140449186340556323944945767236891893190000000000000000 := Offer.from_tally (p:=offer3a13p1) (a:=0) (xs:=offer3a13p1_knots) Tally.offer3a13p1_ready

theorem offer3a13p1_verified :
    coeff 809093684951731312 ≤ debit offer3a13p1.k.start (coeff offer3a13p1.w) (coeff offer3a13p1.W)
      (coeff offer3a13p1.X) (coeff offer3a13p1.Y) (coeff offer3a13p1.m₁) (coeff offer3a13p1.m₂)
      (coeff offer3a13p1.V) (coeff offer3a13p1.F) (coeff offer3a13p1.D) :=
  Offer.by_slabs (p:=offer3a13p1) (by decide +kernel) (by decide +kernel)
    offer3a13p1_grid (by decide +kernel) offer3a13p1_due (by decide +kernel)

theorem offer3a13p1_leaf : PriceTree .middle 0.38 0.36 0.8090 (coeff 220672346409052994) (coeff 31975699764357053) (coeff 17267160460313408) (coeff 20930488533086806) (((-10:ℝ)/1000)) ((175:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 809093684951731312)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer3a13p1_verified
  norm_num [offer3a13p1,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer3a13p2 : Offer := ⟨.middle,380000000000000000,360000000000000000,175000000000000000,265000000000000000,220672346409052994,31975699764357053,17267160460313408,20930488533086806,4200000000000000000⟩
def offer3a13p2_knots : List ℕ := (([128,256,320,384,448,500,532,564,596,628,660,684,717,749,813] ++ [849,892,956,1004,1061,1121,1176,1221,1255,1278,1293,1308,1324,1337,1353,1369]) ++ ([1385,1401,1417,1433,1449,1465,1497,1529,1561,1593,1625,1657,1689,1721,1753] ++ [1785,1817,1849,1881,1913,1969,2006,2070,2134,2198,2262,2326,2454,2710,3350,5000]))

theorem offer3a13p2_grid : offer3a13p2.grid 0 offer3a13p2_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer3a13p2_due : offer3a13p2.bill 0 offer3a13p2_knots ≤ 138523424624421676252355450334869016460000000000000000 := Offer.from_tally (p:=offer3a13p2) (a:=0) (xs:=offer3a13p2_knots) Tally.offer3a13p2_ready

theorem offer3a13p2_verified :
    coeff 809625476131562379 ≤ debit offer3a13p2.k.start (coeff offer3a13p2.w) (coeff offer3a13p2.W)
      (coeff offer3a13p2.X) (coeff offer3a13p2.Y) (coeff offer3a13p2.m₁) (coeff offer3a13p2.m₂)
      (coeff offer3a13p2.V) (coeff offer3a13p2.F) (coeff offer3a13p2.D) :=
  Offer.by_slabs (p:=offer3a13p2) (by decide +kernel) (by decide +kernel)
    offer3a13p2_grid (by decide +kernel) offer3a13p2_due (by decide +kernel)

theorem offer3a13p2_leaf : PriceTree .middle 0.38 0.36 0.8090 (coeff 220672346409052994) (coeff 31975699764357053) (coeff 17267160460313408) (coeff 20930488533086806) (((175:ℝ)/1000)) ((265:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 809625476131562379)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer3a13p2_verified
  norm_num [offer3a13p2,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer3a13p3 : Offer := ⟨.middle,380000000000000000,360000000000000000,265000000000000000,313000000000000000,220672346409052994,31975699764357053,17267160460313408,20930488533086806,4200000000000000000⟩
def offer3a13p3_knots : List ℕ := (([128,256,320,384,416,448,480,500,532,564,596,628,644,672,688,720,752,784,816,848,889,920] ++ [944,976,1014,1057,1101,1143,1179,1207,1228,1243,1253,1266,1282,1290,1298,1306,1320,1328,1336,1344,1360,1376,1392]) ++ ([1408,1424,1440,1456,1472,1488,1504,1520,1536,1552,1568,1584,1600,1616,1632,1648,1664,1680,1696,1712,1728,1744] ++ [1760,1776,1808,1840,1872,1904,1936,1968,2000,2032,2064,2102,2134,2198,2262,2326,2390,2454,2582,2710,2966,3350,5000]))

theorem offer3a13p3_grid : offer3a13p3.grid 0 offer3a13p3_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer3a13p3_due : offer3a13p3.bill 0 offer3a13p3_knots ≤ 138212907648894409178880867220591731678000000000000000 := Offer.from_tally (p:=offer3a13p3) (a:=0) (xs:=offer3a13p3_knots) Tally.offer3a13p3_ready

theorem offer3a13p3_verified :
    coeff 809192542154394402 ≤ debit offer3a13p3.k.start (coeff offer3a13p3.w) (coeff offer3a13p3.W)
      (coeff offer3a13p3.X) (coeff offer3a13p3.Y) (coeff offer3a13p3.m₁) (coeff offer3a13p3.m₂)
      (coeff offer3a13p3.V) (coeff offer3a13p3.F) (coeff offer3a13p3.D) :=
  Offer.by_slabs (p:=offer3a13p3) (by decide +kernel) (by decide +kernel)
    offer3a13p3_grid (by decide +kernel) offer3a13p3_due (by decide +kernel)

theorem offer3a13p3_leaf : PriceTree .middle 0.38 0.36 0.8090 (coeff 220672346409052994) (coeff 31975699764357053) (coeff 17267160460313408) (coeff 20930488533086806) (((265:ℝ)/1000)) ((313:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 809192542154394402)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer3a13p3_verified
  norm_num [offer3a13p3,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer3a13p4 : Offer := ⟨.middle,380000000000000000,360000000000000000,313000000000000000,360000000000000000,220672346409052994,31975699764357053,17267160460313408,20930488533086806,4200000000000000000⟩
def offer3a13p4_knots : List ℕ := (((([61,125,157,189,221,253,285,301,317,333,349,365,381,397,413,429,445,453,461,469] ++ [477,485,493,500,508,516,524,532,540,548,556,564,572,580,588,596,604,612,620,628]) ++ ([636,644,652,660,666,674,690,706,722,738,746,754,762,770,778,786,794,802,810,818] ++ [826,834,842,850,858,866,874,882,890,901,906,913,922,934,950,970,994,1021,1050,1080,1108])) ++ (([1133,1155,1172,1185,1195,1203,1208,1212,1215,1219,1223,1227,1231,1235,1239,1243,1247,1249,1251,1253] ++ [1255,1257,1259,1261,1263,1265,1267,1269,1271,1273,1275,1277,1279,1281,1283,1285,1287,1289,1291,1294,1296]) ++ ([1298,1300,1302,1304,1306,1308,1310,1312,1314,1316,1318,1320,1322,1324,1326,1328,1330,1332,1334,1336] ++ [1338,1340,1342,1344,1346,1348,1350,1352,1354,1356,1358,1362,1366,1370,1374,1378,1382,1386,1390,1394,1398]))) ++ ((([1402,1406,1410,1414,1418,1422,1426,1430,1434,1438,1442,1446,1450,1454,1458,1462,1466,1470,1474,1478] ++ [1482,1486,1490,1494,1498,1502,1506,1510,1514,1518,1522,1526,1530,1534,1538,1542,1546,1550,1554,1558,1562]) ++ ([1566,1570,1574,1578,1582,1586,1590,1594,1598,1602,1606,1610,1614,1618,1622,1626,1630,1634,1638,1642] ++ [1646,1650,1654,1658,1662,1666,1670,1674,1678,1682,1686,1690,1694,1698,1702,1706,1710,1714,1718,1722,1726])) ++ (([1730,1734,1738,1742,1746,1750,1754,1758,1762,1766,1770,1774,1778,1786,1794,1802,1810,1818,1826,1834] ++ [1842,1850,1858,1866,1874,1882,1890,1898,1906,1914,1922,1930,1938,1946,1954,1962,1970,1978,1986,1994,2002]) ++ ([2010,2018,2026,2034,2042,2050,2058,2066,2074,2090,2106,2122,2130,2142,2150,2166,2182,2198,2214,2230] ++ [2246,2262,2278,2294,2310,2326,2342,2358,2390,2422,2454,2486,2518,2550,2582,2646,2710,2838,2966,3350,5000]))))

theorem offer3a13p4_grid : offer3a13p4.grid 0 offer3a13p4_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer3a13p4_due : offer3a13p4.bill 0 offer3a13p4_knots ≤ 137666210645576317884574022772771321762000000000000000 := Offer.from_tally (p:=offer3a13p4) (a:=0) (xs:=offer3a13p4_knots) Tally.offer3a13p4_ready

theorem offer3a13p4_verified :
    coeff 809011276766531735 ≤ debit offer3a13p4.k.start (coeff offer3a13p4.w) (coeff offer3a13p4.W)
      (coeff offer3a13p4.X) (coeff offer3a13p4.Y) (coeff offer3a13p4.m₁) (coeff offer3a13p4.m₂)
      (coeff offer3a13p4.V) (coeff offer3a13p4.F) (coeff offer3a13p4.D) :=
  Offer.by_slabs (p:=offer3a13p4) (by decide +kernel) (by decide +kernel)
    offer3a13p4_grid (by decide +kernel) offer3a13p4_due (by decide +kernel)

theorem offer3a13p4_leaf : PriceTree .middle 0.38 0.36 0.8090 (coeff 220672346409052994) (coeff 31975699764357053) (coeff 17267160460313408) (coeff 20930488533086806) (((313:ℝ)/1000)) 0.36 := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 809011276766531735)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer3a13p4_verified
  norm_num [offer3a13p4,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem block3a13_test : BranchTest .middle 0.38 0.36 0.062 0.062 0.8090 := by
  refine ⟨_,_,_,_,?_,?_,?_,block3a13_source,(PriceTree.join (PriceTree.join offer3a13p0_leaf offer3a13p1_leaf) (PriceTree.join offer3a13p2_leaf (PriceTree.join offer3a13p3_leaf offer3a13p4_leaf)))⟩ <;> norm_num [coeff,Fees.Fixed.scale]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableCluster2At13.lean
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

def row2a13p0 : Trial :=
  ⟨460,450,80,80,460,
    450,2000,1300,190,270,
    128324677608831183,41255189355183760,23611575484337671,30945642611984932,70000000000000000,
    70000000000000000,7405843662219976,16205731822117695,7405843662219976,21061202988859888⟩

theorem row2a13p0_valid : row2a13p0.Valid := by decide +kernel

theorem row2a13p0_flux : row2a13p0.Flux := by decide +kernel

theorem row2a13p0_verified : row2a13p0.claim :=
  BW.Trial.claim_of row2a13p0_valid row2a13p0_flux (by decide +kernel)

theorem row2a13p0_promoted : PartitionTest .middle 0.46 0.45 0.080 0.080 0.46 0.45 (coeff 284738511495552250) (coeff 41255189355183760) (coeff 32335124470230371) (coeff 43923355471236476) 0 7 0 4 := by
  apply PartitionTest.one
  have h := row2a13p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 284738511495552250)) (m₂:=(coeff 41255189355183760)) (R:=(coeff 32335124470230371)) (G:=(coeff 43923355471236476)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row2a13p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row2a13p1 : Trial :=
  ⟨460,450,80,80,460,
    450,2000,1300,270,390,
    212318369383243443,27598589114818887,30916491218345331,41116819083201889,140000000000000000,
    140000000000000000,10958639121533146,19957852096812185,10958639121533146,26586228531571793⟩

theorem row2a13p1_valid : row2a13p1.Valid := by decide +kernel

theorem row2a13p1_flux : row2a13p1.Flux := by decide +kernel

theorem row2a13p1_verified : row2a13p1.claim :=
  BW.Trial.claim_of row2a13p1_valid row2a13p1_flux (by decide +kernel)

theorem row2a13p1_promoted : PartitionTest .middle 0.46 0.45 0.080 0.080 0.46 0.45 (coeff 284738511495552250) (coeff 41255189355183760) (coeff 32335124470230371) (coeff 43923355471236476) 0 7 4 10 := by
  apply PartitionTest.one
  have h := row2a13p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 284738511495552250)) (m₂:=(coeff 41255189355183760)) (R:=(coeff 32335124470230371)) (G:=(coeff 43923355471236476)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row2a13p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row2a13p2 : Trial :=
  ⟨460,450,80,80,460,
    450,2000,1300,390,490,
    284738511495552250,15780154100028732,32335124470230371,43923355471236476,220000000000000000,
    220000000000000000,10518535302165945,21816589168064426,10518535302165945,30028314830761208⟩

theorem row2a13p2_valid : row2a13p2.Valid := by decide +kernel

theorem row2a13p2_flux : row2a13p2.Flux := by decide +kernel

theorem row2a13p2_verified : row2a13p2.claim :=
  BW.Trial.claim_of row2a13p2_valid row2a13p2_flux (by decide +kernel)

theorem row2a13p2_promoted : PartitionTest .middle 0.46 0.45 0.080 0.080 0.46 0.45 (coeff 284738511495552250) (coeff 41255189355183760) (coeff 32335124470230371) (coeff 43923355471236476) 0 7 10 15 := by
  apply PartitionTest.one
  have h := row2a13p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 284738511495552250)) (m₂:=(coeff 41255189355183760)) (R:=(coeff 32335124470230371)) (G:=(coeff 43923355471236476)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row2a13p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem block2a13_source : WideSource .middle 0.46 0.45 0.080 0.080 0.46 0.45 (coeff 284738511495552250) (coeff 41255189355183760) (coeff 32335124470230371) (coeff 43923355471236476) :=
  PartitionTest.sound (PartitionTest.horizontal (y:=4) (by decide) row2a13p0_promoted (PartitionTest.horizontal (y:=10) (by decide) row2a13p1_promoted row2a13p2_promoted))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableSlab2At13.lean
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

def offer2a13p0 : Offer := ⟨.middle,460000000000000000,450000000000000000,-460000000000000000,-5000000000000000,284738511495552250,41255189355183760,32335124470230371,43923355471236476,4200000000000000000⟩
def offer2a13p0_knots : List ℕ := ([256,384,448,500,564,628,692,724,756,801,842,873,923,996,1090,1190,1277,1339,1378] ++ [1428,1462,1494,1526,1558,1590,1622,1686,1750,1814,1878,1942,2006,2070,2198,2326,2454,2710,3350,5000])

theorem offer2a13p0_grid : offer2a13p0.grid 0 offer2a13p0_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer2a13p0_due : offer2a13p0.bill 0 offer2a13p0_knots ≤ 256738462867974092088533937011575941506000000000000000 := Offer.from_tally (p:=offer2a13p0) (a:=0) (xs:=offer2a13p0_knots) Tally.offer2a13p0_ready

theorem offer2a13p0_verified :
    coeff 619041895522822030 ≤ debit offer2a13p0.k.start (coeff offer2a13p0.w) (coeff offer2a13p0.W)
      (coeff offer2a13p0.X) (coeff offer2a13p0.Y) (coeff offer2a13p0.m₁) (coeff offer2a13p0.m₂)
      (coeff offer2a13p0.V) (coeff offer2a13p0.F) (coeff offer2a13p0.D) :=
  Offer.by_slabs (p:=offer2a13p0) (by decide +kernel) (by decide +kernel)
    offer2a13p0_grid (by decide +kernel) offer2a13p0_due (by decide +kernel)

theorem offer2a13p0_leaf : PriceTree .middle 0.46 0.45 0.6157 (coeff 284738511495552250) (coeff 41255189355183760) (coeff 32335124470230371) (coeff 43923355471236476) (-0.46) ((-5:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 619041895522822030)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer2a13p0_verified
  norm_num [offer2a13p0,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer2a13p1 : Offer := ⟨.middle,460000000000000000,450000000000000000,-5000000000000000,220000000000000000,284738511495552250,41255189355183760,32335124470230371,43923355471236476,4200000000000000000⟩
def offer2a13p1_knots : List ℕ := ([256,384,448,500,564,628,660,692,722,754,786,850,946,1015,1057,1100,1141,1204,1239,1262,1294] ++ [1331,1363,1395,1427,1459,1491,1555,1619,1683,1750,1814,1878,1942,2006,2070,2198,2326,2454,2710,3350,5000])

theorem offer2a13p1_grid : offer2a13p1.grid 0 offer2a13p1_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer2a13p1_due : offer2a13p1.bill 0 offer2a13p1_knots ≤ 265446931001936303644717563177402886324000000000000000 := Offer.from_tally (p:=offer2a13p1) (a:=0) (xs:=offer2a13p1_knots) Tally.offer2a13p1_ready

theorem offer2a13p1_verified :
    coeff 619526585688989613 ≤ debit offer2a13p1.k.start (coeff offer2a13p1.w) (coeff offer2a13p1.W)
      (coeff offer2a13p1.X) (coeff offer2a13p1.Y) (coeff offer2a13p1.m₁) (coeff offer2a13p1.m₂)
      (coeff offer2a13p1.V) (coeff offer2a13p1.F) (coeff offer2a13p1.D) :=
  Offer.by_slabs (p:=offer2a13p1) (by decide +kernel) (by decide +kernel)
    offer2a13p1_grid (by decide +kernel) offer2a13p1_due (by decide +kernel)

theorem offer2a13p1_leaf : PriceTree .middle 0.46 0.45 0.6157 (coeff 284738511495552250) (coeff 41255189355183760) (coeff 32335124470230371) (coeff 43923355471236476) (((-5:ℝ)/1000)) ((220:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 619526585688989613)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer2a13p1_verified
  norm_num [offer2a13p1,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer2a13p2 : Offer := ⟨.middle,460000000000000000,450000000000000000,220000000000000000,335000000000000000,284738511495552250,41255189355183760,32335124470230371,43923355471236476,4200000000000000000⟩
def offer2a13p2_knots : List ℕ := (([256,384,448,500,564,628,680,712,744,808,872,936] ++ [971,1014,1056,1104,1136,1168,1200,1216,1232,1248,1268,1284,1316]) ++ ([1348,1380,1412,1444,1476,1508,1540,1572,1604,1636,1668,1700,1732] ++ [1764,1828,1892,1956,2004,2070,2134,2198,2326,2454,2710,3350,5000]))

theorem offer2a13p2_grid : offer2a13p2.grid 0 offer2a13p2_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer2a13p2_due : offer2a13p2.bill 0 offer2a13p2_knots ≤ 263500197218241796719847478625471739660000000000000000 := Offer.from_tally (p:=offer2a13p2) (a:=0) (xs:=offer2a13p2_knots) Tally.offer2a13p2_ready

theorem offer2a13p2_verified :
    coeff 616876740322619222 ≤ debit offer2a13p2.k.start (coeff offer2a13p2.w) (coeff offer2a13p2.W)
      (coeff offer2a13p2.X) (coeff offer2a13p2.Y) (coeff offer2a13p2.m₁) (coeff offer2a13p2.m₂)
      (coeff offer2a13p2.V) (coeff offer2a13p2.F) (coeff offer2a13p2.D) :=
  Offer.by_slabs (p:=offer2a13p2) (by decide +kernel) (by decide +kernel)
    offer2a13p2_grid (by decide +kernel) offer2a13p2_due (by decide +kernel)

theorem offer2a13p2_leaf : PriceTree .middle 0.46 0.45 0.6157 (coeff 284738511495552250) (coeff 41255189355183760) (coeff 32335124470230371) (coeff 43923355471236476) (((220:ℝ)/1000)) ((335:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 616876740322619222)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer2a13p2_verified
  norm_num [offer2a13p2,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer2a13p3 : Offer := ⟨.middle,460000000000000000,450000000000000000,335000000000000000,450000000000000000,284738511495552250,41255189355183760,32335124470230371,43923355471236476,4200000000000000000⟩
def offer2a13p3_knots : List ℕ := ((((([64,96,128,160,192,224,240,256,272,288,304,320,336,352,368] ++ [384,392,400,408,416,424,432,440,448,456,464,472,480,488,496,500]) ++ ([508,516,524,532,540,548,556,564,572,580,588,596,604,612,620,628] ++ [636,644,652,660,664,669,673,681,689,697,705,713,721,729,737,745])) ++ (([753,761,769,777,785,793,801,809,817,825,833,841,849,857,861] ++ [865,869,873,877,881,885,889,893,897,901,905,909,913,917,921,925]) ++ ([929,933,937,941,945,949,953,957,961,965,969,973,977,981,985,989] ++ [993,997,1001,1005,1009,1013,1017,1021,1025,1029,1033,1037,1041,1045,1049,1053]))) ++ ((([1057,1061,1065,1069,1073,1077,1081,1085,1087,1089,1091,1093,1095,1097,1099] ++ [1101,1103,1105,1107,1109,1111,1113,1115,1117,1119,1121,1123,1125,1127,1129,1131]) ++ ([1133,1135,1137,1139,1141,1143,1145,1147,1149,1151,1153,1155,1157,1159,1161,1163] ++ [1165,1167,1169,1171,1173,1175,1177,1179,1181,1183,1185,1187,1189,1191,1193,1195])) ++ (([1197,1199,1201,1203,1205,1207,1209,1211,1213,1215,1217,1219,1221,1223,1225] ++ [1227,1229,1231,1233,1235,1236,1238,1240,1242,1244,1246,1248,1250,1252,1254,1256]) ++ ([1258,1260,1262,1264,1266,1268,1270,1272,1274,1276,1278,1280,1282,1284,1286,1288] ++ [1290,1292,1294,1296,1298,1300,1302,1304,1306,1308,1310,1312,1314,1316,1318,1320])))) ++ (((([1322,1324,1326,1328,1330,1332,1334,1336,1338,1340,1342,1344,1346,1348,1350] ++ [1352,1354,1356,1358,1360,1362,1364,1366,1368,1370,1372,1374,1376,1378,1380,1382]) ++ ([1384,1386,1388,1390,1392,1394,1396,1398,1400,1402,1404,1406,1408,1410,1412,1414] ++ [1416,1418,1420,1422,1424,1426,1428,1430,1432,1434,1436,1438,1440,1442,1444,1446])) ++ (([1448,1450,1452,1454,1456,1458,1460,1462,1464,1466,1468,1470,1472,1474,1476] ++ [1478,1480,1482,1484,1486,1488,1490,1492,1494,1496,1498,1500,1502,1504,1508,1512]) ++ ([1516,1520,1524,1528,1532,1536,1540,1544,1548,1552,1556,1560,1564,1568,1572,1576] ++ [1580,1584,1588,1592,1596,1600,1604,1608,1612,1616,1620,1624,1628,1632,1636,1640]))) ++ ((([1644,1648,1652,1656,1660,1664,1668,1672,1676,1680,1684,1688,1692,1696,1700] ++ [1704,1708,1712,1716,1720,1724,1728,1732,1736,1740,1744,1748,1752,1756,1760,1764]) ++ ([1768,1772,1776,1780,1784,1788,1792,1796,1800,1804,1808,1812,1816,1820,1824,1828] ++ [1832,1836,1840,1844,1848,1852,1856,1860,1864,1868,1872,1876,1880,1884,1888,1892])) ++ (([1900,1908,1916,1924,1932,1940,1948,1956,1964,1972,1980,1988,1996,2004,2012] ++ [2020,2028,2036,2044,2052,2060,2068,2076,2084,2092,2100,2108,2116,2124,2132,2140]) ++ ([2150,2158,2166,2174,2182,2198,2214,2230,2246,2262,2278,2294,2310,2326,2342,2358] ++ [2374,2390,2406,2422,2454,2486,2518,2550,2582,2646,2710,2774,2838,2966,3350,5000])))))

theorem offer2a13p3_grid : offer2a13p3.grid 0 offer2a13p3_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer2a13p3_due : offer2a13p3.bill 0 offer2a13p3_knots ≤ 260071816059030107250496053951797535196000000000000000 := Offer.from_tally (p:=offer2a13p3) (a:=0) (xs:=offer2a13p3_knots) Tally.offer2a13p3_ready

theorem offer2a13p3_verified :
    coeff 615708542331766014 ≤ debit offer2a13p3.k.start (coeff offer2a13p3.w) (coeff offer2a13p3.W)
      (coeff offer2a13p3.X) (coeff offer2a13p3.Y) (coeff offer2a13p3.m₁) (coeff offer2a13p3.m₂)
      (coeff offer2a13p3.V) (coeff offer2a13p3.F) (coeff offer2a13p3.D) :=
  Offer.by_slabs (p:=offer2a13p3) (by decide +kernel) (by decide +kernel)
    offer2a13p3_grid (by decide +kernel) offer2a13p3_due (by decide +kernel)

theorem offer2a13p3_leaf : PriceTree .middle 0.46 0.45 0.6157 (coeff 284738511495552250) (coeff 41255189355183760) (coeff 32335124470230371) (coeff 43923355471236476) (((335:ℝ)/1000)) 0.45 := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 615708542331766014)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer2a13p3_verified
  norm_num [offer2a13p3,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem block2a13_test : BranchTest .middle 0.46 0.45 0.080 0.080 0.6157 := by
  refine ⟨_,_,_,_,?_,?_,?_,block2a13_source,(PriceTree.join (PriceTree.join offer2a13p0_leaf offer2a13p1_leaf) (PriceTree.join offer2a13p2_leaf offer2a13p3_leaf))⟩ <;> norm_num [coeff,Fees.Fixed.scale]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableCluster1At13.lean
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

def row1a13p0 : Trial :=
  ⟨460,450,93,200,460,
    450,2000,1300,190,270,
    149177437720266251,84894849745955362,54584574452453012,77605353106031828,50000000000000000,
    50000000000000000,15828913090444170,38755661362008842,15828913090444170,54215082330802854⟩

theorem row1a13p0_valid : row1a13p0.Valid := by decide +kernel

theorem row1a13p0_flux : row1a13p0.Flux := by decide +kernel

theorem row1a13p0_verified : row1a13p0.claim :=
  BW.Trial.claim_of row1a13p0_valid row1a13p0_flux (by decide +kernel)

theorem row1a13p0_promoted : PartitionTest .middle 0.46 0.45 0.093 0.20 0.46 0.45 (coeff 331008519613579491) (coeff 84894849745955362) (coeff 54584574452453012) (coeff 81413131137557322) 0 7 0 4 := by
  apply PartitionTest.one
  have h := row1a13p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 84894849745955362)) (R:=(coeff 54584574452453012)) (G:=(coeff 81413131137557322)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row1a13p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row1a13p1 : Trial :=
  ⟨460,450,93,200,460,
    450,2000,1300,270,350,
    213679429129090796,56792323892424718,53827160147484953,78617722116127815,130000000000000000,
    120000000000000000,14169904999830399,39657255147654554,16208263896944468,55359835622991378⟩

theorem row1a13p1_valid : row1a13p1.Valid := by decide +kernel

theorem row1a13p1_flux : row1a13p1.Flux := by decide +kernel

theorem row1a13p1_verified : row1a13p1.claim :=
  BW.Trial.claim_of row1a13p1_valid row1a13p1_flux (by decide +kernel)

theorem row1a13p1_promoted : PartitionTest .middle 0.46 0.45 0.093 0.20 0.46 0.45 (coeff 331008519613579491) (coeff 84894849745955362) (coeff 54584574452453012) (coeff 81413131137557322) 0 7 4 8 := by
  apply PartitionTest.one
  have h := row1a13p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 84894849745955362)) (R:=(coeff 54584574452453012)) (G:=(coeff 81413131137557322)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row1a13p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row1a13p2 : Trial :=
  ⟨460,450,93,200,460,
    450,2000,1300,350,430,
    280323107994964936,38898444908741213,53650562916785997,81413131137557322,200000000000000000,
    190000000000000000,14559030745454511,39091532171331486,16610126132287431,57953863767669609⟩

theorem row1a13p2_valid : row1a13p2.Valid := by decide +kernel

theorem row1a13p2_flux : row1a13p2.Flux := by decide +kernel

theorem row1a13p2_verified : row1a13p2.claim :=
  BW.Trial.claim_of row1a13p2_valid row1a13p2_flux (by decide +kernel)

theorem row1a13p2_promoted : PartitionTest .middle 0.46 0.45 0.093 0.20 0.46 0.45 (coeff 331008519613579491) (coeff 84894849745955362) (coeff 54584574452453012) (coeff 81413131137557322) 0 7 8 12 := by
  apply PartitionTest.one
  have h := row1a13p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 84894849745955362)) (R:=(coeff 54584574452453012)) (G:=(coeff 81413131137557322)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row1a13p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row1a13p3 : Trial :=
  ⟨460,450,93,200,460,
    450,2000,1300,430,490,
    331008519613579491,27262636081355284,50816853456068749,79799455953518286,260000000000000000,
    250000000000000000,13408942335281846,37407911120786903,15350394530087608,57918463859670049⟩

theorem row1a13p3_valid : row1a13p3.Valid := by decide +kernel

theorem row1a13p3_flux : row1a13p3.Flux := by decide +kernel

theorem row1a13p3_verified : row1a13p3.claim :=
  BW.Trial.claim_of row1a13p3_valid row1a13p3_flux (by decide +kernel)

theorem row1a13p3_promoted : PartitionTest .middle 0.46 0.45 0.093 0.20 0.46 0.45 (coeff 331008519613579491) (coeff 84894849745955362) (coeff 54584574452453012) (coeff 81413131137557322) 0 7 12 15 := by
  apply PartitionTest.one
  have h := row1a13p3_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 84894849745955362)) (R:=(coeff 54584574452453012)) (G:=(coeff 81413131137557322)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row1a13p3,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem block1a13_source : WideSource .middle 0.46 0.45 0.093 0.20 0.46 0.45 (coeff 331008519613579491) (coeff 84894849745955362) (coeff 54584574452453012) (coeff 81413131137557322) :=
  PartitionTest.sound (PartitionTest.horizontal (y:=4) (by decide) row1a13p0_promoted (PartitionTest.horizontal (y:=8) (by decide) row1a13p1_promoted (PartitionTest.horizontal (y:=12) (by decide) row1a13p2_promoted row1a13p3_promoted)))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableSlab1At13.lean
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

def offer1a13p0 : Offer := ⟨.middle,460000000000000000,450000000000000000,-460000000000000000,-5000000000000000,331008519613579491,84894849745955362,54584574452453012,81413131137557322,4200000000000000000⟩
def offer1a13p0_knots : List ℕ := ([256,384,448,500,564,628,660,692,724,756,798,841,861,893,942,1010,1093,1178,1252,1306] ++ [1341,1389,1412,1444,1494,1526,1558,1590,1622,1686,1750,1814,1878,1942,2006,2070,2198,2326,2710,3350,5000])

theorem offer1a13p0_grid : offer1a13p0.grid 0 offer1a13p0_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer1a13p0_due : offer1a13p0.bill 0 offer1a13p0_knots ≤ 281844134242996535390606421421457727566000000000000000 := Offer.from_tally (p:=offer1a13p0) (a:=0) (xs:=offer1a13p0_knots) Tally.offer1a13p0_ready

theorem offer1a13p0_verified :
    coeff 487911389585877602 ≤ debit offer1a13p0.k.start (coeff offer1a13p0.w) (coeff offer1a13p0.W)
      (coeff offer1a13p0.X) (coeff offer1a13p0.Y) (coeff offer1a13p0.m₁) (coeff offer1a13p0.m₂)
      (coeff offer1a13p0.V) (coeff offer1a13p0.F) (coeff offer1a13p0.D) :=
  Offer.by_slabs (p:=offer1a13p0) (by decide +kernel) (by decide +kernel)
    offer1a13p0_grid (by decide +kernel) offer1a13p0_due (by decide +kernel)

theorem offer1a13p0_leaf : PriceTree .middle 0.46 0.45 0.4830 (coeff 331008519613579491) (coeff 84894849745955362) (coeff 54584574452453012) (coeff 81413131137557322) (-0.46) ((-5:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 487911389585877602)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer1a13p0_verified
  norm_num [offer1a13p0,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer1a13p1 : Offer := ⟨.middle,460000000000000000,450000000000000000,-5000000000000000,220000000000000000,331008519613579491,84894849745955362,54584574452453012,81413131137557322,4200000000000000000⟩
def offer1a13p1_knots : List ℕ := ([256,384,448,500,564,628,692,724,759,791,855,904,977,1057,1100,1141,1204,1239,1278] ++ [1311,1343,1375,1407,1471,1535,1599,1663,1711,1750,1814,1878,1942,2070,2198,2454,2710,3350,5000])

theorem offer1a13p1_grid : offer1a13p1.grid 0 offer1a13p1_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer1a13p1_due : offer1a13p1.bill 0 offer1a13p1_knots ≤ 298459761636895503157872839479950151454000000000000000 := Offer.from_tally (p:=offer1a13p1) (a:=0) (xs:=offer1a13p1_knots) Tally.offer1a13p1_ready

theorem offer1a13p1_verified :
    coeff 488335530539069381 ≤ debit offer1a13p1.k.start (coeff offer1a13p1.w) (coeff offer1a13p1.W)
      (coeff offer1a13p1.X) (coeff offer1a13p1.Y) (coeff offer1a13p1.m₁) (coeff offer1a13p1.m₂)
      (coeff offer1a13p1.V) (coeff offer1a13p1.F) (coeff offer1a13p1.D) :=
  Offer.by_slabs (p:=offer1a13p1) (by decide +kernel) (by decide +kernel)
    offer1a13p1_grid (by decide +kernel) offer1a13p1_due (by decide +kernel)

theorem offer1a13p1_leaf : PriceTree .middle 0.46 0.45 0.4830 (coeff 331008519613579491) (coeff 84894849745955362) (coeff 54584574452453012) (coeff 81413131137557322) (((-5:ℝ)/1000)) ((220:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 488335530539069381)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer1a13p1_verified
  norm_num [offer1a13p1,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer1a13p2 : Offer := ⟨.middle,460000000000000000,450000000000000000,220000000000000000,450000000000000000,331008519613579491,84894849745955362,54584574452453012,81413131137557322,4200000000000000000⟩
def offer1a13p2_knots : List ℕ := (((([128,192,256,288,320,352,384,400,416,432,448,464] ++ [480,500,516,532,548,564,580,596,612,628,644,660,676]) ++ ([684,700,716,732,748,764,780,796,812,828,844,860,876] ++ [892,908,924,932,940,948,956,964,972,980,988,996,1004])) ++ (([1012,1020,1028,1036,1044,1052,1060,1068,1076,1084,1092,1100,1108] ++ [1116,1124,1132,1136,1140,1144,1148,1152,1156,1160,1164,1168,1172]) ++ ([1176,1180,1184,1188,1192,1196,1200,1204,1208,1212,1216,1221,1225] ++ [1229,1233,1237,1241,1245,1249,1253,1257,1261,1265,1269,1273,1277]))) ++ ((([1281,1285,1289,1293,1297,1301,1305,1309,1313,1317,1321,1325,1329] ++ [1333,1341,1349,1357,1365,1373,1381,1389,1397,1405,1413,1421,1429]) ++ ([1437,1445,1453,1461,1469,1477,1485,1493,1501,1509,1517,1525,1533] ++ [1541,1549,1557,1565,1573,1581,1589,1597,1605,1613,1621,1629,1637])) ++ (([1645,1653,1661,1669,1677,1685,1693,1701,1709,1717,1725,1733,1741] ++ [1749,1757,1765,1781,1797,1813,1829,1845,1861,1877,1893,1909,1925]) ++ ([1941,1957,1973,1990,2006,2022,2038,2054,2070,2086,2102,2134,2166] ++ [2198,2230,2262,2294,2326,2390,2454,2518,2582,2710,2966,3350,5000]))))

theorem offer1a13p2_grid : offer1a13p2.grid 0 offer1a13p2_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer1a13p2_due : offer1a13p2.bill 0 offer1a13p2_knots ≤ 286740805351541107526199492860498268832000000000000000 := Offer.from_tally (p:=offer1a13p2) (a:=0) (xs:=offer1a13p2_knots) Tally.offer1a13p2_ready

theorem offer1a13p2_verified :
    coeff 483014718477333030 ≤ debit offer1a13p2.k.start (coeff offer1a13p2.w) (coeff offer1a13p2.W)
      (coeff offer1a13p2.X) (coeff offer1a13p2.Y) (coeff offer1a13p2.m₁) (coeff offer1a13p2.m₂)
      (coeff offer1a13p2.V) (coeff offer1a13p2.F) (coeff offer1a13p2.D) :=
  Offer.by_slabs (p:=offer1a13p2) (by decide +kernel) (by decide +kernel)
    offer1a13p2_grid (by decide +kernel) offer1a13p2_due (by decide +kernel)

theorem offer1a13p2_leaf : PriceTree .middle 0.46 0.45 0.4830 (coeff 331008519613579491) (coeff 84894849745955362) (coeff 54584574452453012) (coeff 81413131137557322) (((220:ℝ)/1000)) 0.45 := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 483014718477333030)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer1a13p2_verified
  norm_num [offer1a13p2,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem block1a13_test : BranchTest .middle 0.46 0.45 0.093 0.20 0.4830 := by
  refine ⟨_,_,_,_,?_,?_,?_,block1a13_source,(PriceTree.join offer1a13p0_leaf (PriceTree.join offer1a13p1_leaf offer1a13p2_leaf))⟩ <;> norm_num [coeff,Fees.Fixed.scale]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableCluster0At13.lean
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

def row0a13p0 : Trial :=
  ⟨460,900,93,200,0,
    450,2000,1300,190,210,
    103426175425657378,101959498571090920,65094744645996296,94233249407332562,0,
    0,15063182087022374,50031562558973922,15063182087022374,75264115878461564⟩

theorem row0a13p0_valid : row0a13p0.Valid := by decide +kernel

theorem row0a13p0_flux : row0a13p0.Flux := by decide +kernel

theorem row0a13p0_verified : row0a13p0.claim :=
  BW.Trial.claim_of row0a13p0_valid row0a13p0_flux (by decide +kernel)

theorem row0a13p0_promoted : PartitionTest .middle 0.46 0.90 0.093 0.20 0 0.45 (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) 0 7 0 1 := by
  apply PartitionTest.one
  have h := row0a13p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 101959498571090920)) (R:=(coeff 68843645874351476)) (G:=(coeff 100501093089698277)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a13p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a13p1 : Trial :=
  ⟨460,900,93,200,0,
    450,2000,1300,210,250,
    133602600146345645,92003524968945288,67245966476404303,99330916219361005,30000000000000000,
    10000000000000000,16275152697764085,50970813778640218,20921796393971718,73428269247321717⟩

theorem row0a13p1_valid : row0a13p1.Valid := by decide +kernel

theorem row0a13p1_flux : row0a13p1.Flux := by decide +kernel

theorem row0a13p1_verified : row0a13p1.claim :=
  BW.Trial.claim_of row0a13p1_valid row0a13p1_flux (by decide +kernel)

theorem row0a13p1_promoted : PartitionTest .middle 0.46 0.90 0.093 0.20 0 0.45 (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) 0 7 1 3 := by
  apply PartitionTest.one
  have h := row0a13p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 101959498571090920)) (R:=(coeff 68843645874351476)) (G:=(coeff 100501093089698277)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a13p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a13p2 : Trial :=
  ⟨460,900,93,200,0,
    450,2000,1300,250,290,
    165009890183622364,75251227749048602,64337683255174248,97878302907135430,70000000000000000,
    50000000000000000,15396544882102340,48941138373071908,19875545354055844,72781308463054885⟩

theorem row0a13p2_valid : row0a13p2.Valid := by decide +kernel

theorem row0a13p2_flux : row0a13p2.Flux := by decide +kernel

theorem row0a13p2_verified : row0a13p2.claim :=
  BW.Trial.claim_of row0a13p2_valid row0a13p2_flux (by decide +kernel)

theorem row0a13p2_promoted : PartitionTest .middle 0.46 0.90 0.093 0.20 0 0.45 (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) 0 7 3 5 := by
  apply PartitionTest.one
  have h := row0a13p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 101959498571090920)) (R:=(coeff 68843645874351476)) (G:=(coeff 100501093089698277)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a13p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a13p3 : Trial :=
  ⟨460,900,93,200,0,
    450,2000,1300,290,330,
    197292482481583105,61915250326629856,61861444593257197,97003070462232302,110000000000000000,
    90000000000000000,14568079790993611,47293364802263586,18887298509172550,72588518157046598⟩

theorem row0a13p3_valid : row0a13p3.Valid := by decide +kernel

theorem row0a13p3_flux : row0a13p3.Flux := by decide +kernel

theorem row0a13p3_verified : row0a13p3.claim :=
  BW.Trial.claim_of row0a13p3_valid row0a13p3_flux (by decide +kernel)

theorem row0a13p3_promoted : PartitionTest .middle 0.46 0.90 0.093 0.20 0 0.45 (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) 0 7 5 7 := by
  apply PartitionTest.one
  have h := row0a13p3_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 101959498571090920)) (R:=(coeff 68843645874351476)) (G:=(coeff 100501093089698277)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a13p3,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a13p4 : Trial :=
  ⟨460,900,93,200,0,
    450,2000,1300,330,370,
    230195699629287732,51241594290012300,59848124625303896,96769142093475196,150000000000000000,
    130000000000000000,13781354796418717,46066769828885179,17946629630630782,72927691666264456⟩

theorem row0a13p4_valid : row0a13p4.Valid := by decide +kernel

theorem row0a13p4_flux : row0a13p4.Flux := by decide +kernel

theorem row0a13p4_verified : row0a13p4.claim :=
  BW.Trial.claim_of row0a13p4_valid row0a13p4_flux (by decide +kernel)

theorem row0a13p4_promoted : PartitionTest .middle 0.46 0.90 0.093 0.20 0 0.45 (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) 0 7 7 9 := by
  apply PartitionTest.one
  have h := row0a13p4_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 101959498571090920)) (R:=(coeff 68843645874351476)) (G:=(coeff 100501093089698277)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a13p4,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a13p5 : Trial :=
  ⟨460,900,93,200,0,
    450,2000,1300,370,410,
    263534458101605204,42653915767955482,58308066369502395,97231665639530661,190000000000000000,
    170000000000000000,13030700636260399,45277365733241996,17046524251072719,73864734527352233⟩

theorem row0a13p5_valid : row0a13p5.Valid := by decide +kernel

theorem row0a13p5_flux : row0a13p5.Flux := by decide +kernel

theorem row0a13p5_verified : row0a13p5.claim :=
  BW.Trial.claim_of row0a13p5_valid row0a13p5_flux (by decide +kernel)

theorem row0a13p5_promoted : PartitionTest .middle 0.46 0.90 0.093 0.20 0 0.45 (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) 0 7 9 11 := by
  apply PartitionTest.one
  have h := row0a13p5_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 101959498571090920)) (R:=(coeff 68843645874351476)) (G:=(coeff 100501093089698277)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a13p5,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a13p6 : Trial :=
  ⟨460,900,93,200,0,
    450,2000,1300,410,450,
    297172542547747383,35709172096461927,57210722115193265,98440588447789091,220000000000000000,
    200000000000000000,14168022708056710,43042699407136555,18358219545527878,72742108560686584⟩

theorem row0a13p6_valid : row0a13p6.Valid := by decide +kernel

theorem row0a13p6_flux : row0a13p6.Flux := by decide +kernel

theorem row0a13p6_verified : row0a13p6.claim :=
  BW.Trial.claim_of row0a13p6_valid row0a13p6_flux (by decide +kernel)

theorem row0a13p6_promoted : PartitionTest .middle 0.46 0.90 0.093 0.20 0 0.45 (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) 0 7 11 13 := by
  apply PartitionTest.one
  have h := row0a13p6_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 101959498571090920)) (R:=(coeff 68843645874351476)) (G:=(coeff 100501093089698277)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a13p6,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row0a13p7 : Trial :=
  ⟨460,900,93,200,0,
    450,2000,1300,450,490,
    331008519613579491,30064961014285932,56491116470867304,100346073506507661,260000000000000000,
    240000000000000000,13408942335281846,43082174135585458,17451160956306221,74951922420340577⟩

theorem row0a13p7_valid : row0a13p7.Valid := by decide +kernel

theorem row0a13p7_flux : row0a13p7.Flux := by decide +kernel

theorem row0a13p7_verified : row0a13p7.claim :=
  BW.Trial.claim_of row0a13p7_valid row0a13p7_flux (by decide +kernel)

theorem row0a13p7_promoted : PartitionTest .middle 0.46 0.90 0.093 0.20 0 0.45 (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) 0 7 13 15 := by
  apply PartitionTest.one
  have h := row0a13p7_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 331008519613579491)) (m₂:=(coeff 101959498571090920)) (R:=(coeff 68843645874351476)) (G:=(coeff 100501093089698277)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row0a13p7,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem block0a13_source : WideSource .middle 0.46 0.90 0.093 0.20 0 0.45 (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) :=
  PartitionTest.sound (PartitionTest.horizontal (y:=1) (by decide) row0a13p0_promoted (PartitionTest.horizontal (y:=3) (by decide) row0a13p1_promoted (PartitionTest.horizontal (y:=5) (by decide) row0a13p2_promoted (PartitionTest.horizontal (y:=7) (by decide) row0a13p3_promoted (PartitionTest.horizontal (y:=9) (by decide) row0a13p4_promoted (PartitionTest.horizontal (y:=11) (by decide) row0a13p5_promoted (PartitionTest.horizontal (y:=13) (by decide) row0a13p6_promoted row0a13p7_promoted)))))))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableSlab0At13.lean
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

def offer0a13p0 : Offer := ⟨.middle,460000000000000000,900000000000000000,0,150000000000000000,331008519613579491,101959498571090920,68843645874351476,100501093089698277,4500000000000000000⟩
def offer0a13p0_knots : List ℕ := ((([62,125,156,187,218,234,242,257,273,288,304,319,335,351,367,382,390,398,406,413,421] ++ [429,433,440,448,456,464,472,480,488,496,500,508,517,526,535,543,552,561,565,570,578,582]) ++ ([587,591,596,600,605,613,617,622,626,631,635,640,644,648,652,657,661,666,670,675,679] ++ [683,687,690,694,699,703,708,712,716,720,724,728,732,736,740,745,763,781,816,851,921,991])) ++ (([1062,1202,1272,1343,1413,1448,1484,1501,1514,1521,1525,1533,1538,1542,1547,1551,1560,1568,1577,1586,1593] ++ [1602,1611,1620,1629,1637,1646,1655,1664,1672,1677,1681,1686,1690,1695,1699,1707,1716,1725,1734,1742,1751,1760]) ++ ([1769,1777,1786,1795,1804,1812,1821,1830,1839,1847,1852,1861,1870,1879,1888,1897,1906,1923,1941,1958,1976,1993] ++ [2011,2028,2046,2063,2081,2098,2116,2133,2151,2169,2187,2222,2257,2292,2327,2362,2397,2468,2609,2750,3312,5000])))

theorem offer0a13p0_grid : offer0a13p0.grid 0 offer0a13p0_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer0a13p0_due : offer0a13p0.bill 0 offer0a13p0_knots ≤ 103308955986950911970209845367958063282000000000000000 := Offer.from_tally (p:=offer0a13p0) (a:=0) (xs:=offer0a13p0_knots) Tally.offer0a13p0_ready

theorem offer0a13p0_verified :
    coeff 572675519890861842 ≤ debit offer0a13p0.k.start (coeff offer0a13p0.w) (coeff offer0a13p0.W)
      (coeff offer0a13p0.X) (coeff offer0a13p0.Y) (coeff offer0a13p0.m₁) (coeff offer0a13p0.m₂)
      (coeff offer0a13p0.V) (coeff offer0a13p0.F) (coeff offer0a13p0.D) :=
  Offer.by_slabs (p:=offer0a13p0) (by decide +kernel) (by decide +kernel)
    offer0a13p0_grid (by decide +kernel) offer0a13p0_due (by decide +kernel)

theorem offer0a13p0_leaf : AverageTree .middle (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) 0 ((150:ℝ)/1000) ((coeff 572675519890861842)*(((150:ℝ)/1000)-(0))) := by
  refine AverageTree.leaf (m:=(coeff 572675519890861842)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := offer0a13p0_verified
  norm_num [offer0a13p0,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer0a13p1 : Offer := ⟨.middle,460000000000000000,900000000000000000,150000000000000000,300000000000000000,331008519613579491,101959498571090920,68843645874351476,100501093089698277,4350000000000000000⟩
def offer0a13p1_knots : List ℕ := (((([62,125,187,218,250,273,288,304,319,335,351,367,382,398,406] ++ [413,421,429,433,440,448,456,464,472,480,488,496,500,508,517,526]) ++ ([535,543,552,556,561,565,570,578,582,587,591,596,600,605,613] ++ [617,622,626,631,635,640,644,648,652,657,661,666,670,673,677,681])) ++ (([685,690,694,699,703,710,718,736,754,772,789,798,807,816,824] ++ [833,842,851,859,868,886,903,921,956,991,1026,1062,1097,1132,1167,1202]) ++ ([1219,1237,1254,1263,1269,1274,1276,1278,1280,1282,1284,1287,1289,1291,1293] ++ [1295,1297,1299,1301,1303,1305,1307,1311,1315,1319,1323,1327,1331,1334,1336,1340]))) ++ ((([1343,1345,1349,1353,1357,1360,1362,1366,1369,1371,1375,1378,1380,1384,1388] ++ [1392,1397,1401,1406,1410,1415,1419,1423,1427,1432,1436,1441,1445,1450,1454,1461]) ++ ([1466,1470,1475,1479,1484,1488,1496,1501,1505,1510,1514,1519,1523,1531,1540] ++ [1549,1558,1566,1575,1584,1593,1602,1611,1620,1629,1637,1646,1655,1664,1672,1681])) ++ (([1690,1699,1707,1716,1725,1734,1742,1751,1760,1769,1777,1786,1795,1804,1812] ++ [1817,1826,1835,1843,1852,1856,1865,1874,1883,1892,1901,1910,1918,1927,1936,1945]) ++ ([1953,1958,1967,1976,1984,1993,2002,2011,2028,2046,2063,2081,2098,2116,2133] ++ [2151,2169,2187,2204,2222,2257,2292,2327,2362,2397,2468,2538,2609,2750,3312,5000]))))

theorem offer0a13p1_grid : offer0a13p1.grid 0 offer0a13p1_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer0a13p1_due : offer0a13p1.bill 0 offer0a13p1_knots ≤ 138180198882655320615102871220455137602000000000000000 := Offer.from_tally (p:=offer0a13p1) (a:=0) (xs:=offer0a13p1_knots) Tally.offer0a13p1_ready

theorem offer0a13p1_verified :
    coeff 556939685119435986 ≤ debit offer0a13p1.k.start (coeff offer0a13p1.w) (coeff offer0a13p1.W)
      (coeff offer0a13p1.X) (coeff offer0a13p1.Y) (coeff offer0a13p1.m₁) (coeff offer0a13p1.m₂)
      (coeff offer0a13p1.V) (coeff offer0a13p1.F) (coeff offer0a13p1.D) :=
  Offer.by_slabs (p:=offer0a13p1) (by decide +kernel) (by decide +kernel)
    offer0a13p1_grid (by decide +kernel) offer0a13p1_due (by decide +kernel)

theorem offer0a13p1_leaf : AverageTree .middle (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) ((150:ℝ)/1000) ((300:ℝ)/1000) ((coeff 556939685119435986)*(((300:ℝ)/1000)-(((150:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 556939685119435986)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := offer0a13p1_verified
  norm_num [offer0a13p1,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer0a13p2 : Offer := ⟨.middle,460000000000000000,900000000000000000,300000000000000000,450000000000000000,331008519613579491,101959498571090920,68843645874351476,100501093089698277,4200000000000000000⟩
def offer0a13p2_knots : List ℕ := ((((([125,187,218,250,281,304,319,335,351,367,382,398,413] ++ [421,429,433,440,448,456,464,472,480,488,496,500,508,517]) ++ ([526,535,543,552,556,561,565,570,578,582,587,591,596] ++ [600,605,613,617,622,626,631,635,640,644,648,652,657,661])) ++ (([666,670,675,679,683,692,701,710,718,727,736,745,754] ++ [763,767,772,776,781,789,793,798,802,807,811,816,820,824]) ++ ([828,833,837,842,846,851,855,859,863,868,872,877,881] ++ [886,890,894,898,901,905,907,910,914,916,919,923,927,931]))) ++ ((([933,936,940,942,945,949,951,954,958,962,966,968,971] ++ [975,977,980,984,986,989,993,997,1001,1003,1006,1010,1012,1015]) ++ ([1019,1021,1024,1028,1030,1033,1037,1039,1042,1046,1048,1050,1052] ++ [1054,1056,1058,1060,1062,1064,1066,1068,1070,1072,1074,1076,1078,1080])) ++ (([1082,1084,1086,1088,1090,1092,1094,1096,1098,1100,1102,1104,1106] ++ [1108,1110,1112,1114,1116,1118,1120,1122,1124,1126,1128,1130,1132,1134]) ++ ([1136,1138,1140,1142,1144,1146,1148,1150,1152,1154,1156,1158,1160] ++ [1162,1164,1166,1168,1170,1172,1174,1176,1178,1180,1182,1184,1186,1188])))) ++ (((([1190,1192,1194,1196,1198,1200,1202,1204,1206,1208,1210,1212,1216] ++ [1219,1221,1225,1228,1230,1234,1237,1239,1243,1247,1251,1254,1256,1260]) ++ ([1263,1265,1269,1272,1274,1278,1282,1286,1289,1291,1295,1298,1300] ++ [1304,1307,1309,1313,1316,1318,1322,1325,1327,1331,1334,1336,1340,1343])) ++ (([1345,1349,1353,1357,1360,1362,1366,1369,1371,1375,1378,1380,1384] ++ [1388,1392,1397,1401,1406,1410,1415,1419,1423,1427,1432,1436,1441,1445]) ++ ([1450,1454,1459,1463,1468,1472,1477,1481,1486,1490,1494,1498,1503] ++ [1507,1512,1516,1521,1525,1529,1533,1538,1542,1547,1551,1556,1560,1564]))) ++ ((([1568,1573,1577,1582,1586,1591,1595,1600,1604,1609,1613,1618,1622] ++ [1625,1629,1633,1637,1642,1646,1651,1655,1660,1664,1672,1677,1681,1686]) ++ ([1690,1695,1699,1707,1712,1716,1721,1725,1730,1734,1742,1747,1751] ++ [1756,1760,1765,1769,1777,1782,1786,1791,1795,1800,1804,1812,1817,1821])) ++ (([1826,1830,1835,1839,1847,1856,1865,1874,1883,1892,1901,1910,1918] ++ [1927,1936,1945,1953,1962,1971,1980,1988,1997,2006,2015,2023,2032,2041]) ++ ([2050,2058,2063,2072,2081,2089,2098,2107,2116,2133,2151,2169,2187] ++ [2204,2222,2239,2257,2292,2327,2362,2397,2468,2538,2609,2750,3312,5000])))))

theorem offer0a13p2_grid : offer0a13p2.grid 0 offer0a13p2_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer0a13p2_due : offer0a13p2.bill 0 offer0a13p2_knots ≤ 323717051449798905172532964526491438612000000000000000 := Offer.from_tally (p:=offer0a13p2) (a:=0) (xs:=offer0a13p2_knots) Tally.offer0a13p2_ready

theorem offer0a13p2_verified :
    coeff 350900609561993953 ≤ debit offer0a13p2.k.start (coeff offer0a13p2.w) (coeff offer0a13p2.W)
      (coeff offer0a13p2.X) (coeff offer0a13p2.Y) (coeff offer0a13p2.m₁) (coeff offer0a13p2.m₂)
      (coeff offer0a13p2.V) (coeff offer0a13p2.F) (coeff offer0a13p2.D) :=
  Offer.by_slabs (p:=offer0a13p2) (by decide +kernel) (by decide +kernel)
    offer0a13p2_grid (by decide +kernel) offer0a13p2_due (by decide +kernel)

theorem offer0a13p2_leaf : AverageTree .middle (coeff 331008519613579491) (coeff 101959498571090920) (coeff 68843645874351476) (coeff 100501093089698277) ((300:ℝ)/1000) 0.45 ((coeff 350900609561993953)*(0.45-(((300:ℝ)/1000)))) := by
  refine AverageTree.leaf (m:=(coeff 350900609561993953)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := offer0a13p2_verified
  norm_num [offer0a13p2,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem block0a13_test :
    ∃ n₁ n₂ V F v, 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ n₂ ≤ 2 ∧ 0 ≤ F ∧
      WideSource .middle 0.46 0.90 0.093 0.20 0 0.45 n₁ n₂ V F ∧
      AverageTree .middle n₁ n₂ V F 0 0.45 v ∧ 0.4934*0.45 ≤ v := by
  refine ⟨_,_,_,_,(((coeff 572675519890861842)*(((150:ℝ)/1000)-(0)))+(((coeff 556939685119435986)*(((300:ℝ)/1000)-(((150:ℝ)/1000))))+((coeff 350900609561993953)*(0.45-(((300:ℝ)/1000)))))),?_,?_,?_,?_,block0a13_source,(AverageTree.join offer0a13p0_leaf (AverageTree.join offer0a13p1_leaf offer0a13p2_leaf)),?_⟩ <;> norm_num [coeff,Fees.Fixed.scale]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end

namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
theorem middle_checked : Adaptive .middle :=
  ⟨block0a13_test,block1a13_test,block2a13_test,block3a13_test,block4a13_test,block5a13_test,block6a13_test⟩
end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
