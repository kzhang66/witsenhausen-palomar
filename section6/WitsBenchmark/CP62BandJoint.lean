/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP62NoiseJoint

@[expose] public section

-- V14StableSlab0At20.lean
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

def offer0a20p0 : Offer := ⟨.late,460000000000000000,900000000000000000,0,450000000000000000,406491646295721796,47741459996269543,38393622023152004,55525187980701355,4200000000000000000⟩
def offer0a20p0_knots : List ℕ := (((([62,125,156,187,218,250,281,304,319,335,351,367,382,398,413,421] ++ [429,437,444,452,460,468,476,484,492,500,508,517,526,535,543,552]) ++ ([561,570,578,582,587,591,596,600,605,613,617,622,626,631,635,640] ++ [644,648,652,657,661,666,670,675,679,683,687,692,696,699,703,705])) ++ (([708,712,716,720,722,725,729,733,736,745,763,781,807,824,842,859] ++ [877,894,912,929,938,947,956,964,973,982,991,999,1008,1017,1026,1035]) ++ ([1044,1048,1053,1057,1062,1070,1074,1079,1083,1088,1092,1097,1105,1109,1114,1118] ++ [1123,1127,1132,1136,1140,1144,1149,1153,1158,1162,1167,1171,1175,1179,1184,1188,1193]))) ++ ((([1197,1202,1206,1210,1214,1219,1223,1228,1232,1237,1241,1245,1249,1254,1258,1263] ++ [1267,1272,1276,1280,1284,1289,1293,1298,1302,1307,1311,1316,1320,1325,1329,1334]) ++ ([1338,1343,1347,1355,1360,1364,1369,1373,1378,1382,1390,1395,1399,1408,1417,1425] ++ [1434,1443,1452,1461,1470,1479,1488,1496,1505,1514,1523,1531,1540,1549,1558,1566,1575])) ++ (([1584,1593,1602,1611,1620,1629,1637,1646,1655,1664,1672,1681,1690,1699,1707,1716] ++ [1725,1734,1742,1751,1760,1769,1777,1786,1795,1804,1812,1821,1830,1839,1847,1852]) ++ ([1861,1870,1879,1888,1897,1906,1923,1941,1958,1976,1993,2011,2028,2046,2063,2081] ++ [2098,2116,2133,2151,2169,2187,2222,2257,2292,2327,2362,2397,2468,2609,2750,3875,5000]))))

theorem offer0a20p0_grid : offer0a20p0.grid 0 offer0a20p0_knots = true := by decide +kernel

theorem offer0a20p0_due : offer0a20p0.bill 0 offer0a20p0_knots ≤ 326599702812928183010128887375695369886000000000000000 := by decide +kernel

theorem offer0a20p0_verified :
    coeff 493631948579753110 ≤ debit offer0a20p0.k.start (coeff offer0a20p0.w) (coeff offer0a20p0.W)
      (coeff offer0a20p0.X) (coeff offer0a20p0.Y) (coeff offer0a20p0.m₁) (coeff offer0a20p0.m₂)
      (coeff offer0a20p0.V) (coeff offer0a20p0.F) (coeff offer0a20p0.D) :=
  Offer.by_slabs (p:=offer0a20p0) (by decide +kernel) (by decide +kernel)
    offer0a20p0_grid (by decide +kernel) offer0a20p0_due (by decide +kernel)

theorem offer0a20p0_leaf : AverageTree .late (coeff 406491646295721796) (coeff 47741459996269543) (coeff 38393622023152004) (coeff 55525187980701355) 0 0.45 ((coeff 493631948579753110)*(0.45-(0))) := by
  refine AverageTree.leaf (m:=(coeff 493631948579753110)) (by norm_num) (by norm_num) (by norm_num) ?_
  have h := offer0a20p0_verified
  norm_num [offer0a20p0,CenterRange.start,coeff,Fees.Fixed.scale] at h ⊢
  exact h

theorem block0a20_test :
    ∃ n₁ n₂ V F v, 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ n₂ ≤ 2 ∧ 0 ≤ F ∧
      WideSource .late 0.46 0.90 0.093 0.20 0 0.45 n₁ n₂ V F ∧
      AverageTree .late n₁ n₂ V F 0 0.45 v ∧ 0.4934*0.45 ≤ v := by
  refine ⟨_,_,_,_,((coeff 493631948579753110)*(0.45-(0))),?_,?_,?_,?_,block0a20_source,offer0a20p0_leaf,?_⟩ <;> norm_num [coeff,Fees.Fixed.scale]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
