/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_120_F
public import WitsBenchmark.PracSlice1_121_F
public import WitsBenchmark.PracSlice1_122_F
public import WitsBenchmark.PracSlice1_123_F
public import WitsBenchmark.PracSlice1_124_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_120 :
    Segment basis1 99840 entry1_120 104000 cut1_1625
      2278459807506660845229565876343311623032244215157717165251781977790185
      4655701017985741009910929818558631832736137549697752996185603035513036339869696411814751432514491999457675314994039486627637439732308996143485177753832548140130881252976071465817064893080205929090016488181583
      4655632253872678631022897940349705968819188299807218783075959364282051399776007847764752532062376764337760663948398392991407259477969858760158928840157811833115722245026210309045178411048058083329001538239538 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1560) (Segment.single tile1_1561)) (Segment.append (Segment.single tile1_1562) (Segment.single tile1_1563))) (Segment.append (Segment.append (Segment.single tile1_1564) (Segment.single tile1_1565)) (Segment.append (Segment.single tile1_1566) (Segment.single tile1_1567)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1568) (Segment.single tile1_1569)) (Segment.append (Segment.single tile1_1570) (Segment.single tile1_1571))) (Segment.append (Segment.append (Segment.single tile1_1572) (Segment.single tile1_1573)) (Segment.append (Segment.single tile1_1574) (Segment.single tile1_1575))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1576) (Segment.single tile1_1577)) (Segment.append (Segment.single tile1_1578) (Segment.single tile1_1579))) (Segment.append (Segment.append (Segment.single tile1_1580) (Segment.single tile1_1581)) (Segment.append (Segment.single tile1_1582) (Segment.single tile1_1583)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1584) (Segment.single tile1_1585)) (Segment.append (Segment.single tile1_1586) (Segment.single tile1_1587))) (Segment.append (Segment.append (Segment.single tile1_1588) (Segment.single tile1_1589)) (Segment.append (Segment.single tile1_1590) (Segment.single tile1_1591)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1592) (Segment.single tile1_1593)) (Segment.append (Segment.single tile1_1594) (Segment.single tile1_1595))) (Segment.append (Segment.append (Segment.single tile1_1596) (Segment.single tile1_1597)) (Segment.append (Segment.single tile1_1598) (Segment.single tile1_1599)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1600) (Segment.single tile1_1601)) (Segment.append (Segment.single tile1_1602) (Segment.single tile1_1603))) (Segment.append (Segment.append (Segment.single tile1_1604) (Segment.single tile1_1605)) (Segment.append (Segment.single tile1_1606) (Segment.single tile1_1607))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1608) (Segment.single tile1_1609)) (Segment.append (Segment.single tile1_1610) (Segment.single tile1_1611))) (Segment.append (Segment.append (Segment.single tile1_1612) (Segment.single tile1_1613)) (Segment.append (Segment.single tile1_1614) (Segment.single tile1_1615)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1616) (Segment.single tile1_1617)) (Segment.append (Segment.single tile1_1618) (Segment.single tile1_1619))) (Segment.append (Segment.append (Segment.single tile1_1620) (Segment.single tile1_1621)) (Segment.append (Segment.single tile1_1622) (Segment.append (Segment.single tile1_1623) (Segment.single tile1_1624))))))))

end Wits.Gaussian.Reference.Rule.Block
