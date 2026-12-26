/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_115_F
public import WitsBenchmark.PracSlice1_116_F
public import WitsBenchmark.PracSlice1_117_F
public import WitsBenchmark.PracSlice1_118_F
public import WitsBenchmark.PracSlice1_119_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_115 :
    Segment basis1 95680 entry1_115 99840 cut1_1560
      2144792273487973506275101370651615924639670155061317159022067076977991
      1482293177145347301499873037286292433883596008311434825438599265547377723147059301234113648180746667729077591622483776381345167607414179297329158268480860311526752822140321467408498336363563577251967143758720
      1479711639464501859747955869113102632370179655490509859264609310145901031941817406453839119591726233034448980382269623814746774365050723333641432420037837543334227872876472341481810133678950563950651530362428 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1495) (Segment.single tile1_1496)) (Segment.append (Segment.single tile1_1497) (Segment.single tile1_1498))) (Segment.append (Segment.append (Segment.single tile1_1499) (Segment.single tile1_1500)) (Segment.append (Segment.single tile1_1501) (Segment.single tile1_1502)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1503) (Segment.single tile1_1504)) (Segment.append (Segment.single tile1_1505) (Segment.single tile1_1506))) (Segment.append (Segment.append (Segment.single tile1_1507) (Segment.single tile1_1508)) (Segment.append (Segment.single tile1_1509) (Segment.single tile1_1510))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1511) (Segment.single tile1_1512)) (Segment.append (Segment.single tile1_1513) (Segment.single tile1_1514))) (Segment.append (Segment.append (Segment.single tile1_1515) (Segment.single tile1_1516)) (Segment.append (Segment.single tile1_1517) (Segment.single tile1_1518)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1519) (Segment.single tile1_1520)) (Segment.append (Segment.single tile1_1521) (Segment.single tile1_1522))) (Segment.append (Segment.append (Segment.single tile1_1523) (Segment.single tile1_1524)) (Segment.append (Segment.single tile1_1525) (Segment.single tile1_1526)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1527) (Segment.single tile1_1528)) (Segment.append (Segment.single tile1_1529) (Segment.single tile1_1530))) (Segment.append (Segment.append (Segment.single tile1_1531) (Segment.single tile1_1532)) (Segment.append (Segment.single tile1_1533) (Segment.single tile1_1534)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1535) (Segment.single tile1_1536)) (Segment.append (Segment.single tile1_1537) (Segment.single tile1_1538))) (Segment.append (Segment.append (Segment.single tile1_1539) (Segment.single tile1_1540)) (Segment.append (Segment.single tile1_1541) (Segment.single tile1_1542))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1543) (Segment.single tile1_1544)) (Segment.append (Segment.single tile1_1545) (Segment.single tile1_1546))) (Segment.append (Segment.append (Segment.single tile1_1547) (Segment.single tile1_1548)) (Segment.append (Segment.single tile1_1549) (Segment.single tile1_1550)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1551) (Segment.single tile1_1552)) (Segment.append (Segment.single tile1_1553) (Segment.single tile1_1554))) (Segment.append (Segment.append (Segment.single tile1_1555) (Segment.single tile1_1556)) (Segment.append (Segment.single tile1_1557) (Segment.append (Segment.single tile1_1558) (Segment.single tile1_1559))))))))

end Wits.Gaussian.Reference.Rule.Block
