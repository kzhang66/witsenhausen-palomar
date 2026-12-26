/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_110_F
public import WitsBenchmark.PracSlice1_111_F
public import WitsBenchmark.PracSlice1_112_F
public import WitsBenchmark.PracSlice1_113_F
public import WitsBenchmark.PracSlice1_114_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_110 :
    Segment basis1 91520 entry1_110 95680 cut1_1495
      23978155032967137357918665428497006288953038576436392803371044477560356
      11914318515109687430458826276372305878959407255221284294523022151553092366662497789117136091395669975567241466351502995570135832326545863251750038706669972039529598777215109308740767620045436286601782237779319
      11912396618414538998987518649209449901442379144486583478068459378451258147916139160462632585529657895148235100990044652587354899006684396169429361648861302762981155469750142938141040111464014471290120505585467 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1430) (Segment.single tile1_1431)) (Segment.append (Segment.single tile1_1432) (Segment.single tile1_1433))) (Segment.append (Segment.append (Segment.single tile1_1434) (Segment.single tile1_1435)) (Segment.append (Segment.single tile1_1436) (Segment.single tile1_1437)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1438) (Segment.single tile1_1439)) (Segment.append (Segment.single tile1_1440) (Segment.single tile1_1441))) (Segment.append (Segment.append (Segment.single tile1_1442) (Segment.single tile1_1443)) (Segment.append (Segment.single tile1_1444) (Segment.single tile1_1445))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1446) (Segment.single tile1_1447)) (Segment.append (Segment.single tile1_1448) (Segment.single tile1_1449))) (Segment.append (Segment.append (Segment.single tile1_1450) (Segment.single tile1_1451)) (Segment.append (Segment.single tile1_1452) (Segment.single tile1_1453)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1454) (Segment.single tile1_1455)) (Segment.append (Segment.single tile1_1456) (Segment.single tile1_1457))) (Segment.append (Segment.append (Segment.single tile1_1458) (Segment.single tile1_1459)) (Segment.append (Segment.single tile1_1460) (Segment.single tile1_1461)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1462) (Segment.single tile1_1463)) (Segment.append (Segment.single tile1_1464) (Segment.single tile1_1465))) (Segment.append (Segment.append (Segment.single tile1_1466) (Segment.single tile1_1467)) (Segment.append (Segment.single tile1_1468) (Segment.single tile1_1469)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1470) (Segment.single tile1_1471)) (Segment.append (Segment.single tile1_1472) (Segment.single tile1_1473))) (Segment.append (Segment.append (Segment.single tile1_1474) (Segment.single tile1_1475)) (Segment.append (Segment.single tile1_1476) (Segment.single tile1_1477))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1478) (Segment.single tile1_1479)) (Segment.append (Segment.single tile1_1480) (Segment.single tile1_1481))) (Segment.append (Segment.append (Segment.single tile1_1482) (Segment.single tile1_1483)) (Segment.append (Segment.single tile1_1484) (Segment.single tile1_1485)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1486) (Segment.single tile1_1487)) (Segment.append (Segment.single tile1_1488) (Segment.single tile1_1489))) (Segment.append (Segment.append (Segment.single tile1_1490) (Segment.single tile1_1491)) (Segment.append (Segment.single tile1_1492) (Segment.append (Segment.single tile1_1493) (Segment.single tile1_1494))))))))

end Wits.Gaussian.Reference.Rule.Block
