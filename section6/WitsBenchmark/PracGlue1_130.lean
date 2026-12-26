/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_130_F
public import WitsBenchmark.PracSlice1_131_F
public import WitsBenchmark.PracSlice1_132_F
public import WitsBenchmark.PracSlice1_133_F
public import WitsBenchmark.PracSlice1_134_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_130 :
    Segment basis1 108160 entry1_130 112320 cut1_1755
      25730516408044660971155440025683340825413097051503207679225240074794
      123437509402305618464472254768719376296518613223967047127400280456672427675776195851660127703910123594407411096945797167343610502654815688071882481815059736834116883823229241739014654392388603402160730481209
      123437045849048391078159246685382000363816626821510135633541892353937070041289755704601565376050901677300189794081927108406956741882010173784798179603191180741154078491913294597003232286062358872229590887712 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1690) (Segment.single tile1_1691)) (Segment.append (Segment.single tile1_1692) (Segment.single tile1_1693))) (Segment.append (Segment.append (Segment.single tile1_1694) (Segment.single tile1_1695)) (Segment.append (Segment.single tile1_1696) (Segment.single tile1_1697)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1698) (Segment.single tile1_1699)) (Segment.append (Segment.single tile1_1700) (Segment.single tile1_1701))) (Segment.append (Segment.append (Segment.single tile1_1702) (Segment.single tile1_1703)) (Segment.append (Segment.single tile1_1704) (Segment.single tile1_1705))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1706) (Segment.single tile1_1707)) (Segment.append (Segment.single tile1_1708) (Segment.single tile1_1709))) (Segment.append (Segment.append (Segment.single tile1_1710) (Segment.single tile1_1711)) (Segment.append (Segment.single tile1_1712) (Segment.single tile1_1713)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1714) (Segment.single tile1_1715)) (Segment.append (Segment.single tile1_1716) (Segment.single tile1_1717))) (Segment.append (Segment.append (Segment.single tile1_1718) (Segment.single tile1_1719)) (Segment.append (Segment.single tile1_1720) (Segment.single tile1_1721)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1722) (Segment.single tile1_1723)) (Segment.append (Segment.single tile1_1724) (Segment.single tile1_1725))) (Segment.append (Segment.append (Segment.single tile1_1726) (Segment.single tile1_1727)) (Segment.append (Segment.single tile1_1728) (Segment.single tile1_1729)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1730) (Segment.single tile1_1731)) (Segment.append (Segment.single tile1_1732) (Segment.single tile1_1733))) (Segment.append (Segment.append (Segment.single tile1_1734) (Segment.single tile1_1735)) (Segment.append (Segment.single tile1_1736) (Segment.single tile1_1737))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1738) (Segment.single tile1_1739)) (Segment.append (Segment.single tile1_1740) (Segment.single tile1_1741))) (Segment.append (Segment.append (Segment.single tile1_1742) (Segment.single tile1_1743)) (Segment.append (Segment.single tile1_1744) (Segment.single tile1_1745)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1746) (Segment.single tile1_1747)) (Segment.append (Segment.single tile1_1748) (Segment.single tile1_1749))) (Segment.append (Segment.append (Segment.single tile1_1750) (Segment.single tile1_1751)) (Segment.append (Segment.single tile1_1752) (Segment.append (Segment.single tile1_1753) (Segment.single tile1_1754))))))))

end Wits.Gaussian.Reference.Rule.Block
