/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_125_F
public import WitsBenchmark.PracSlice1_126_F
public import WitsBenchmark.PracSlice1_127_F
public import WitsBenchmark.PracSlice1_128_F
public import WitsBenchmark.PracSlice1_129_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_125 :
    Segment basis1 104000 entry1_125 108160 cut1_1690
      23485956392689563490661973073000802670807071477146843992828004509061
      91128345166475333907126064886387265563778167211281869491095744817160475992877671860557699938501973101870835438536709577445831273283932741866228475261693276373909389672824900480245590479787190833802781573739
      91074711246835604359861460957939013141344350104812672103275123896390501345767390693223140655179665379523844665896339890158920289206171537513646328747603730249524402188544779729641921057045463856205793088448 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1625) (Segment.single tile1_1626)) (Segment.append (Segment.single tile1_1627) (Segment.single tile1_1628))) (Segment.append (Segment.append (Segment.single tile1_1629) (Segment.single tile1_1630)) (Segment.append (Segment.single tile1_1631) (Segment.single tile1_1632)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1633) (Segment.single tile1_1634)) (Segment.append (Segment.single tile1_1635) (Segment.single tile1_1636))) (Segment.append (Segment.append (Segment.single tile1_1637) (Segment.single tile1_1638)) (Segment.append (Segment.single tile1_1639) (Segment.single tile1_1640))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1641) (Segment.single tile1_1642)) (Segment.append (Segment.single tile1_1643) (Segment.single tile1_1644))) (Segment.append (Segment.append (Segment.single tile1_1645) (Segment.single tile1_1646)) (Segment.append (Segment.single tile1_1647) (Segment.single tile1_1648)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1649) (Segment.single tile1_1650)) (Segment.append (Segment.single tile1_1651) (Segment.single tile1_1652))) (Segment.append (Segment.append (Segment.single tile1_1653) (Segment.single tile1_1654)) (Segment.append (Segment.single tile1_1655) (Segment.single tile1_1656)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1657) (Segment.single tile1_1658)) (Segment.append (Segment.single tile1_1659) (Segment.single tile1_1660))) (Segment.append (Segment.append (Segment.single tile1_1661) (Segment.single tile1_1662)) (Segment.append (Segment.single tile1_1663) (Segment.single tile1_1664)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1665) (Segment.single tile1_1666)) (Segment.append (Segment.single tile1_1667) (Segment.single tile1_1668))) (Segment.append (Segment.append (Segment.single tile1_1669) (Segment.single tile1_1670)) (Segment.append (Segment.single tile1_1671) (Segment.single tile1_1672))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1673) (Segment.single tile1_1674)) (Segment.append (Segment.single tile1_1675) (Segment.single tile1_1676))) (Segment.append (Segment.append (Segment.single tile1_1677) (Segment.single tile1_1678)) (Segment.append (Segment.single tile1_1679) (Segment.single tile1_1680)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1681) (Segment.single tile1_1682)) (Segment.append (Segment.single tile1_1683) (Segment.single tile1_1684))) (Segment.append (Segment.append (Segment.single tile1_1685) (Segment.single tile1_1686)) (Segment.append (Segment.single tile1_1687) (Segment.append (Segment.single tile1_1688) (Segment.single tile1_1689))))))))

end Wits.Gaussian.Reference.Rule.Block
