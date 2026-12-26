/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_100_F
public import WitsBenchmark.PracSlice1_101_F
public import WitsBenchmark.PracSlice1_102_F
public import WitsBenchmark.PracSlice1_103_F
public import WitsBenchmark.PracSlice1_104_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_100 :
    Segment basis1 83200 entry1_100 87360 cut1_1365
      27615877253049516052151180441297781328526762301273350187864264143128478
      74442243885475523259291758198743718440049368041026686864566402564313624258267499368793732784072737096528935164769331756129673864933604665037360598222146901831686226489266700081606017085182473858346213130931
      58140494781391057027802093815590664467339024459751163334274274962197311102318460625779873482426694664601256727064178808048443814322800123797996955256945472951242832231863796452463836871006717998523726122932 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1300) (Segment.single tile1_1301)) (Segment.append (Segment.single tile1_1302) (Segment.single tile1_1303))) (Segment.append (Segment.append (Segment.single tile1_1304) (Segment.single tile1_1305)) (Segment.append (Segment.single tile1_1306) (Segment.single tile1_1307)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1308) (Segment.single tile1_1309)) (Segment.append (Segment.single tile1_1310) (Segment.single tile1_1311))) (Segment.append (Segment.append (Segment.single tile1_1312) (Segment.single tile1_1313)) (Segment.append (Segment.single tile1_1314) (Segment.single tile1_1315))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1316) (Segment.single tile1_1317)) (Segment.append (Segment.single tile1_1318) (Segment.single tile1_1319))) (Segment.append (Segment.append (Segment.single tile1_1320) (Segment.single tile1_1321)) (Segment.append (Segment.single tile1_1322) (Segment.single tile1_1323)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1324) (Segment.single tile1_1325)) (Segment.append (Segment.single tile1_1326) (Segment.single tile1_1327))) (Segment.append (Segment.append (Segment.single tile1_1328) (Segment.single tile1_1329)) (Segment.append (Segment.single tile1_1330) (Segment.single tile1_1331)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1332) (Segment.single tile1_1333)) (Segment.append (Segment.single tile1_1334) (Segment.single tile1_1335))) (Segment.append (Segment.append (Segment.single tile1_1336) (Segment.single tile1_1337)) (Segment.append (Segment.single tile1_1338) (Segment.single tile1_1339)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1340) (Segment.single tile1_1341)) (Segment.append (Segment.single tile1_1342) (Segment.single tile1_1343))) (Segment.append (Segment.append (Segment.single tile1_1344) (Segment.single tile1_1345)) (Segment.append (Segment.single tile1_1346) (Segment.single tile1_1347))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1348) (Segment.single tile1_1349)) (Segment.append (Segment.single tile1_1350) (Segment.single tile1_1351))) (Segment.append (Segment.append (Segment.single tile1_1352) (Segment.single tile1_1353)) (Segment.append (Segment.single tile1_1354) (Segment.single tile1_1355)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1356) (Segment.single tile1_1357)) (Segment.append (Segment.single tile1_1358) (Segment.single tile1_1359))) (Segment.append (Segment.append (Segment.single tile1_1360) (Segment.single tile1_1361)) (Segment.append (Segment.single tile1_1362) (Segment.append (Segment.single tile1_1363) (Segment.single tile1_1364))))))))

end Wits.Gaussian.Reference.Rule.Block
