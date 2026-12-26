/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice0_100_F
public import WitsBenchmark.PracSlice0_101_F
public import WitsBenchmark.PracSlice0_102_F
public import WitsBenchmark.PracSlice0_103_F
public import WitsBenchmark.PracSlice0_104_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series0_100 :
    Segment basis0 83200 entry0_100 87360 cut0_1365
      27615877253050062861777874840695692833242276472339534686641281706097205
      74442243885468275285471651584809021813951979629828734834790371597408431637671800764913051368557890454733069120597802533669706146123150022300766001882951176013499355312375801694284089254239456716652921552172
      58140494781384241759078874841237956989906346340602010548768229243730878792612632349561966725225375244686649808315902786223789853788163547018901017735615130262708504136329956970071733511271962422868600016020 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_1300) (Segment.single tile0_1301)) (Segment.append (Segment.single tile0_1302) (Segment.single tile0_1303))) (Segment.append (Segment.append (Segment.single tile0_1304) (Segment.single tile0_1305)) (Segment.append (Segment.single tile0_1306) (Segment.single tile0_1307)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_1308) (Segment.single tile0_1309)) (Segment.append (Segment.single tile0_1310) (Segment.single tile0_1311))) (Segment.append (Segment.append (Segment.single tile0_1312) (Segment.single tile0_1313)) (Segment.append (Segment.single tile0_1314) (Segment.single tile0_1315))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_1316) (Segment.single tile0_1317)) (Segment.append (Segment.single tile0_1318) (Segment.single tile0_1319))) (Segment.append (Segment.append (Segment.single tile0_1320) (Segment.single tile0_1321)) (Segment.append (Segment.single tile0_1322) (Segment.single tile0_1323)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_1324) (Segment.single tile0_1325)) (Segment.append (Segment.single tile0_1326) (Segment.single tile0_1327))) (Segment.append (Segment.append (Segment.single tile0_1328) (Segment.single tile0_1329)) (Segment.append (Segment.single tile0_1330) (Segment.single tile0_1331)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_1332) (Segment.single tile0_1333)) (Segment.append (Segment.single tile0_1334) (Segment.single tile0_1335))) (Segment.append (Segment.append (Segment.single tile0_1336) (Segment.single tile0_1337)) (Segment.append (Segment.single tile0_1338) (Segment.single tile0_1339)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_1340) (Segment.single tile0_1341)) (Segment.append (Segment.single tile0_1342) (Segment.single tile0_1343))) (Segment.append (Segment.append (Segment.single tile0_1344) (Segment.single tile0_1345)) (Segment.append (Segment.single tile0_1346) (Segment.single tile0_1347))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_1348) (Segment.single tile0_1349)) (Segment.append (Segment.single tile0_1350) (Segment.single tile0_1351))) (Segment.append (Segment.append (Segment.single tile0_1352) (Segment.single tile0_1353)) (Segment.append (Segment.single tile0_1354) (Segment.single tile0_1355)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_1356) (Segment.single tile0_1357)) (Segment.append (Segment.single tile0_1358) (Segment.single tile0_1359))) (Segment.append (Segment.append (Segment.single tile0_1360) (Segment.single tile0_1361)) (Segment.append (Segment.single tile0_1362) (Segment.append (Segment.single tile0_1363) (Segment.single tile0_1364))))))))

end Wits.Gaussian.Reference.Rule.Block
