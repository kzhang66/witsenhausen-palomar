/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWTrial
public import WitsBenchmark.CP75Rapid
public import WitsBenchmark.CP62BandJoint

@[expose] public section

-- V14StableCluster6At20.lean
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

def row6a20p0 : Trial :=
  ⟨265,250,43,43,265,
    250,4100,2000,190,310,
    107899323938076526,10316126033707195,6037123966565575,6554395181285541,70000000000000000,
    70000000000000000,1924937924154530,4112186042411045,1924937924154530,4458121670879978⟩

theorem row6a20p0_valid : row6a20p0.Valid := by decide +kernel

theorem row6a20p0_flux : row6a20p0.Flux := by decide +kernel

theorem row6a20p0_verified : row6a20p0.claim :=
  BW.Trial.claim_of row6a20p0_valid row6a20p0_flux (by decide +kernel)

theorem row6a20p0_promoted : PartitionTest .late 0.265 0.25 0.043 0.043 0.265 0.25 (coeff 236204605279946449) (coeff 10316126033707195) (coeff 6679583992139678) (coeff 7524667787543458) 0 21 0 6 := by
  apply PartitionTest.one
  have h := row6a20p0_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 236204605279946449)) (m₂:=(coeff 10316126033707195)) (R:=(coeff 6679583992139678)) (G:=(coeff 7524667787543458)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row6a20p0,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row6a20p1 : Trial :=
  ⟨265,250,43,43,265,
    250,4100,2000,310,430,
    159212277721862003,4189619702168470,6550165129975672,7133359682105770,120000000000000000,
    120000000000000000,2015057946937527,4535107183038145,2015057946937527,4943539796005322⟩

theorem row6a20p1_valid : row6a20p1.Valid := by decide +kernel

theorem row6a20p1_flux : row6a20p1.Flux := by decide +kernel

theorem row6a20p1_verified : row6a20p1.claim :=
  BW.Trial.claim_of row6a20p1_valid row6a20p1_flux (by decide +kernel)

theorem row6a20p1_promoted : PartitionTest .late 0.265 0.25 0.043 0.043 0.265 0.25 (coeff 236204605279946449) (coeff 10316126033707195) (coeff 6679583992139678) (coeff 7524667787543458) 0 21 6 12 := by
  apply PartitionTest.one
  have h := row6a20p1_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 236204605279946449)) (m₂:=(coeff 10316126033707195)) (R:=(coeff 6679583992139678)) (G:=(coeff 7524667787543458)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row6a20p1,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row6a20p2 : Trial :=
  ⟨265,250,43,43,265,
    250,4100,2000,430,530,
    202006328442784560,1796753323439318,6386622264220339,7078616015079184,160000000000000000,
    160000000000000000,2228720999392750,4157901264827589,2228720999392750,4614246512132733⟩

theorem row6a20p2_valid : row6a20p2.Valid := by decide +kernel

theorem row6a20p2_flux : row6a20p2.Flux := by decide +kernel

theorem row6a20p2_verified : row6a20p2.claim :=
  BW.Trial.claim_of row6a20p2_valid row6a20p2_flux (by decide +kernel)

theorem row6a20p2_promoted : PartitionTest .late 0.265 0.25 0.043 0.043 0.265 0.25 (coeff 236204605279946449) (coeff 10316126033707195) (coeff 6679583992139678) (coeff 7524667787543458) 0 21 12 17 := by
  apply PartitionTest.one
  have h := row6a20p2_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 236204605279946449)) (m₂:=(coeff 10316126033707195)) (R:=(coeff 6679583992139678)) (G:=(coeff 7524667787543458)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row6a20p2,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

def row6a20p3 : Trial :=
  ⟨265,250,43,43,265,
    250,4100,2000,530,610,
    236204605279946449,924640887427677,6188411039761607,7007662139382379,200000000000000000,
    200000000000000000,1759119123768072,4429291915993535,1759119123768072,5012811785756716⟩

theorem row6a20p3_valid : row6a20p3.Valid := by decide +kernel

theorem row6a20p3_flux : row6a20p3.Flux := by decide +kernel

theorem row6a20p3_verified : row6a20p3.claim :=
  BW.Trial.claim_of row6a20p3_valid row6a20p3_flux (by decide +kernel)

theorem row6a20p3_promoted : PartitionTest .late 0.265 0.25 0.043 0.043 0.265 0.25 (coeff 236204605279946449) (coeff 10316126033707195) (coeff 6679583992139678) (coeff 7524667787543458) 0 21 17 21 := by
  apply PartitionTest.one
  have h := row6a20p3_verified
  unfold Trial.claim at h
  have q := fixedSource.raise (m₁:=(coeff 236204605279946449)) (m₂:=(coeff 10316126033707195)) (R:=(coeff 6679583992139678)) (G:=(coeff 7524667787543458)) h
    (co_le (by decide)) (co_le (by decide)) (co_le (by decide)) (co_le (by decide))
  norm_num [row6a20p3,axis,milli,coeff,Fees.Fixed.scale,CenterRange.start,CenterRange.col,
    rowLength,boundSlope] at q ⊢
  exact q

theorem block6a20_source : WideSource .late 0.265 0.25 0.043 0.043 0.265 0.25 (coeff 236204605279946449) (coeff 10316126033707195) (coeff 6679583992139678) (coeff 7524667787543458) :=
  PartitionTest.sound (PartitionTest.horizontal (y:=6) (by decide) row6a20p0_promoted (PartitionTest.horizontal (y:=12) (by decide) row6a20p1_promoted (PartitionTest.horizontal (y:=17) (by decide) row6a20p2_promoted row6a20p3_promoted)))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableSlab6At20.lean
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

def offer6a20p0 : Offer := ⟨.late,265000000000000000,250000000000000000,-265000000000000000,-10000000000000000,236204605279946449,10316126033707195,6679583992139678,7524667787543458,4200000000000000000⟩
def offer6a20p0_knots : List ℕ := ((([62,125,156,187,218,250,273,288,304,319,335,351,367,382,398,413,421,429,437,444] ++ [452,460,468,476,484,492,500,508,517,526,535,543,552,561,570,578,587,596,605,613,622]) ++ ([631,640,648,657,661,666,670,675,683,687,692,699,703,708,716,720,725,729,734,738,742] ++ [747,751,754,763,781,816,851,921,1062,1202,1343,1413,1484,1554,1589,1602,1607,1613,1618,1624,1627])) ++ (([1631,1635,1639,1644,1648,1653,1657,1662,1666,1670,1674,1679,1683,1688,1692,1697,1701,1709,1716,1721,1725] ++ [1730,1734,1742,1747,1751,1756,1760,1769,1777,1786,1795,1804,1812,1821,1830,1839,1847,1856,1865,1874,1883]) ++ ([1892,1901,1910,1918,1927,1936,1945,1958,1967,1976,1984,1993,2002,2011,2019,2028,2037,2046,2063,2081,2098] ++ [2116,2133,2151,2169,2187,2204,2222,2239,2257,2274,2292,2327,2362,2397,2432,2468,2538,2609,2750,3312,5000])))

theorem offer6a20p0_grid : offer6a20p0.grid 0 offer6a20p0_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer6a20p0_due : offer6a20p0.bill 0 offer6a20p0_knots ≤ 62211142122670160681658679785403912390000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer6a20p0_verified :
    coeff 920743792287291709 ≤ debit offer6a20p0.k.start (coeff offer6a20p0.w) (coeff offer6a20p0.W)
      (coeff offer6a20p0.X) (coeff offer6a20p0.Y) (coeff offer6a20p0.m₁) (coeff offer6a20p0.m₂)
      (coeff offer6a20p0.V) (coeff offer6a20p0.F) (coeff offer6a20p0.D) :=
  Offer.by_slabs (p:=offer6a20p0) (by decide +kernel) (by decide +kernel)
    offer6a20p0_grid (by decide +kernel) offer6a20p0_due (by decide +kernel)

theorem offer6a20p0_leaf : PriceTree .late 0.265 0.25 0.92068 (coeff 236204605279946449) (coeff 10316126033707195) (coeff 6679583992139678) (coeff 7524667787543458) (-0.265) ((-10:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 920743792287291709)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer6a20p0_verified
  norm_num [offer6a20p0,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer6a20p1 : Offer := ⟨.late,265000000000000000,250000000000000000,-10000000000000000,120000000000000000,236204605279946449,10316126033707195,6679583992139678,7524667787543458,4200000000000000000⟩
def offer6a20p1_knots : List ℕ := ((([125,187,218,250,281,312,327,343,359,367,382,398,413,429,444,460,476] ++ [492,500,508,517,526,535,543,552,561,570,578,587,596,605,613,622,631]) ++ ([640,648,652,657,661,666,670,675,683,687,692,699,703,708,712,716,722] ++ [745,781,851,921,991,1062,1202,1272,1343,1413,1448,1484,1519,1531,1538,1542,1547])) ++ (([1551,1556,1560,1564,1568,1573,1577,1584,1589,1593,1598,1602,1607,1611,1620,1629,1637] ++ [1646,1655,1664,1672,1677,1686,1695,1703,1712,1721,1730,1747,1765,1777,1786,1795,1804]) ++ ([1812,1817,1826,1835,1852,1870,1888,1906,1923,1941,1958,1976,1993,2011,2028,2046,2063] ++ [2081,2098,2116,2133,2151,2169,2187,2222,2257,2292,2327,2362,2397,2468,2609,2750,3312,5000])))

theorem offer6a20p1_grid : offer6a20p1.grid 0 offer6a20p1_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer6a20p1_due : offer6a20p1.bill 0 offer6a20p1_knots ≤ 62662499930024512700307838738228284912000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer6a20p1_verified :
    coeff 920796210988313392 ≤ debit offer6a20p1.k.start (coeff offer6a20p1.w) (coeff offer6a20p1.W)
      (coeff offer6a20p1.X) (coeff offer6a20p1.Y) (coeff offer6a20p1.m₁) (coeff offer6a20p1.m₂)
      (coeff offer6a20p1.V) (coeff offer6a20p1.F) (coeff offer6a20p1.D) :=
  Offer.by_slabs (p:=offer6a20p1) (by decide +kernel) (by decide +kernel)
    offer6a20p1_grid (by decide +kernel) offer6a20p1_due (by decide +kernel)

theorem offer6a20p1_leaf : PriceTree .late 0.265 0.25 0.92068 (coeff 236204605279946449) (coeff 10316126033707195) (coeff 6679583992139678) (coeff 7524667787543458) (((-10:ℝ)/1000)) ((120:ℝ)/1000) := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 920796210988313392)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer6a20p1_verified
  norm_num [offer6a20p1,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

def offer6a20p2 : Offer := ⟨.late,265000000000000000,250000000000000000,120000000000000000,250000000000000000,236204605279946449,10316126033707195,6679583992139678,7524667787543458,4200000000000000000⟩
def offer6a20p2_knots : List ℕ := ((((([31,62,77,93,117,132,148,163,179,194,202,210,218,226,234,242,246,253] ++ [261,269,277,284,292,300,304,308,312,315,319,323,327,331,335,339,343,347]) ++ ([351,355,359,363,367,371,373,376,380,384,388,392,396,400,404,407,411,415] ++ [419,423,427,431,435,438,442,446,450,454,458,462,466,470,474,478,482,486])) ++ (([490,494,498,500,504,508,512,515,519,521,524,526,528,530,532,534,536,538] ++ [540,542,544,546,548,550,552,554,556,558,560,562,564,566,568,570,572,574]) ++ ([576,578,580,582,584,586,588,590,592,594,596,598,600,602,604,606,608,610] ++ [612,614,616,618,620,622,624,626,628,630,632,634,636,638,640,642,644,646,648]))) ++ ((([650,652,654,656,658,660,662,664,666,668,670,672,674,676,678,680,682,684] ++ [686,688,690,692,693,696,701,710,718,722,727,731,736,740,745,749,754,758]) ++ ([763,767,772,776,781,789,793,798,807,816,833,851,886,921,991,1062,1132,1202] ++ [1272,1343,1378,1395,1413,1421,1430,1434,1436,1438,1440,1442,1444,1446,1448,1450,1452,1453,1454])) ++ (([1455,1457,1459,1461,1463,1465,1467,1469,1471,1473,1475,1477,1479,1481,1483,1485,1487,1489] ++ [1491,1493,1495,1497,1499,1501,1503,1505,1507,1509,1511,1513,1515,1517,1519,1521,1523,1525]) ++ ([1527,1529,1531,1533,1535,1537,1539,1541,1543,1545,1547,1549,1551,1553,1555,1557,1559,1561] ++ [1563,1565,1567,1569,1571,1573,1575,1577,1579,1581,1583,1585,1587,1589,1591,1593,1595,1597,1599])))) ++ (((([1601,1603,1605,1607,1609,1611,1613,1615,1617,1619,1621,1623,1625,1627,1629,1631,1633,1635] ++ [1637,1639,1641,1643,1645,1647,1649,1651,1653,1655,1657,1659,1661,1663,1665,1667,1669,1671]) ++ ([1673,1675,1677,1679,1681,1683,1685,1687,1689,1691,1693,1695,1697,1699,1701,1703,1705,1707] ++ [1709,1712,1714,1716,1718,1721,1723,1725,1727,1730,1732,1734,1736,1738,1740,1742,1744,1747])) ++ (([1749,1751,1753,1756,1758,1760,1762,1765,1767,1769,1771,1773,1775,1777,1779,1782,1784,1786] ++ [1788,1791,1793,1795,1797,1800,1802,1804,1806,1808,1810,1812,1814,1817,1819,1821,1823,1826]) ++ ([1828,1830,1832,1835,1837,1839,1841,1843,1845,1849,1852,1854,1858,1861,1863,1867,1870,1872] ++ [1876,1879,1881,1885,1888,1890,1894,1897,1899,1903,1906,1908,1912,1916,1920,1923,1927,1929,1932]))) ++ ((([1934,1938,1941,1943,1947,1951,1955,1958,1960,1964,1967,1969,1973,1976,1978,1982,1986,1990] ++ [1993,1995,1999,2002,2004,2008,2011,2013,2017,2021,2025,2028,2030,2034,2037,2039,2043,2046]) ++ ([2048,2052,2056,2060,2063,2065,2069,2072,2074,2078,2081,2083,2087,2091,2095,2098,2100,2104] ++ [2107,2109,2113,2116,2118,2122,2126,2130,2133,2135,2139,2142,2144,2148,2151,2153,2157,2160,2162])) ++ (([2166,2171,2175,2180,2184,2189,2193,2197,2201,2206,2210,2215,2219,2224,2228,2232,2236,2241] ++ [2245,2250,2254,2259,2263,2267,2271,2276,2280,2287,2292,2296,2304,2309,2313,2318,2322,2327]) ++ ([2331,2339,2344,2348,2357,2366,2374,2383,2392,2401,2409,2414,2423,2432,2441,2450,2459,2468] ++ [2485,2503,2520,2538,2555,2573,2591,2609,2626,2644,2679,2714,2750,2820,2890,3031,3312,3875,5000])))))

theorem offer6a20p2_grid : offer6a20p2.grid 0 offer6a20p2_knots = true := Offer.valid_nodes (by decide +kernel) (by decide +kernel)

theorem offer6a20p2_due : offer6a20p2.bill 0 offer6a20p2_knots ≤ 62264378392309977679488849355025669274000000000000000 := Offer.quick_le (by decide +kernel)

theorem offer6a20p2_verified :
    coeff 920690556017651892 ≤ debit offer6a20p2.k.start (coeff offer6a20p2.w) (coeff offer6a20p2.W)
      (coeff offer6a20p2.X) (coeff offer6a20p2.Y) (coeff offer6a20p2.m₁) (coeff offer6a20p2.m₂)
      (coeff offer6a20p2.V) (coeff offer6a20p2.F) (coeff offer6a20p2.D) :=
  Offer.by_slabs (p:=offer6a20p2) (by decide +kernel) (by decide +kernel)
    offer6a20p2_grid (by decide +kernel) offer6a20p2_due (by decide +kernel)

theorem offer6a20p2_leaf : PriceTree .late 0.265 0.25 0.92068 (coeff 236204605279946449) (coeff 10316126033707195) (coeff 6679583992139678) (coeff 7524667787543458) (((120:ℝ)/1000)) 0.25 := by
  refine PriceTree.leaf (by norm_num [coeff,Fees.Fixed.scale]) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  refine le_trans (b:=(coeff 920690556017651892)) (by norm_num [coeff,Fees.Fixed.scale]) ?_
  have h := offer6a20p2_verified
  norm_num [offer6a20p2,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem block6a20_test : BranchTest .late 0.265 0.25 0.043 0.043 0.92068 := by
  refine ⟨_,_,_,_,?_,?_,?_,block6a20_source,(PriceTree.join offer6a20p0_leaf (PriceTree.join offer6a20p1_leaf offer6a20p2_leaf))⟩ <;> norm_num [coeff,Fees.Fixed.scale]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end


noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
structure LateFive : Prop where
  one : BranchTest .late 0.46 0.45 0.093 0.20 0.4830
  two : BranchTest .late 0.46 0.45 0.080 0.080 0.6157
  three : BranchTest .late 0.38 0.36 0.062 0.062 0.8090
  four : BranchTest .late 0.305 0.29 0.050 0.050 0.8916
  five : BranchTest .late 0.275 0.26 0.045 0.045 0.9139

theorem late_iff : Adaptive .late ↔ LateFive :=
  ⟨fun h => ⟨h.one,h.two,h.three,h.four,h.five⟩,
   fun h => ⟨block0a20_test,h.one,h.two,h.three,h.four,h.five,block6a20_test⟩⟩

theorem nineteen_iff : (∀ k : CenterRange, Adaptive k) ↔
    Adaptive .early ∧ Adaptive .middle ∧ LateFive := by
  refine ⟨fun h => ⟨h .early,h .middle,late_iff.mp (h .late)⟩,?_⟩
  rintro ⟨a,b,c⟩ k
  cases k
  · exact a
  · exact b
  · exact late_iff.mpr c
end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
end
