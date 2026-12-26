/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_135_F
public import WitsBenchmark.PracSlice1_136_F
public import WitsBenchmark.PracSlice1_137_F
public import WitsBenchmark.PracSlice1_138_F
public import WitsBenchmark.PracSlice1_139_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_135 :
    Segment basis1 112320 entry1_135 116480 cut1_1820
      47430393479867112875281881880188275506991019330588270940100046981
      407318405115649464800761569808990424736185255749741337186459234093724675996212045705555191572425129758198189884984520657946394149474951498002272155143613242632526293952630327938749480610714377135854766890
      407207191191280160101786400746931882989033096778145050023003036923574679936812833637571688924381114406383738897584144252181296861433765374876142406816697797948068033797831070865310228442456382982602803950 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1755) (Segment.single tile1_1756)) (Segment.append (Segment.single tile1_1757) (Segment.single tile1_1758))) (Segment.append (Segment.append (Segment.single tile1_1759) (Segment.single tile1_1760)) (Segment.append (Segment.single tile1_1761) (Segment.single tile1_1762)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1763) (Segment.single tile1_1764)) (Segment.append (Segment.single tile1_1765) (Segment.single tile1_1766))) (Segment.append (Segment.append (Segment.single tile1_1767) (Segment.single tile1_1768)) (Segment.append (Segment.single tile1_1769) (Segment.single tile1_1770))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1771) (Segment.single tile1_1772)) (Segment.append (Segment.single tile1_1773) (Segment.single tile1_1774))) (Segment.append (Segment.append (Segment.single tile1_1775) (Segment.single tile1_1776)) (Segment.append (Segment.single tile1_1777) (Segment.single tile1_1778)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1779) (Segment.single tile1_1780)) (Segment.append (Segment.single tile1_1781) (Segment.single tile1_1782))) (Segment.append (Segment.append (Segment.single tile1_1783) (Segment.single tile1_1784)) (Segment.append (Segment.single tile1_1785) (Segment.single tile1_1786)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1787) (Segment.single tile1_1788)) (Segment.append (Segment.single tile1_1789) (Segment.single tile1_1790))) (Segment.append (Segment.append (Segment.single tile1_1791) (Segment.single tile1_1792)) (Segment.append (Segment.single tile1_1793) (Segment.single tile1_1794)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1795) (Segment.single tile1_1796)) (Segment.append (Segment.single tile1_1797) (Segment.single tile1_1798))) (Segment.append (Segment.append (Segment.single tile1_1799) (Segment.single tile1_1800)) (Segment.append (Segment.single tile1_1801) (Segment.single tile1_1802))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1803) (Segment.single tile1_1804)) (Segment.append (Segment.single tile1_1805) (Segment.single tile1_1806))) (Segment.append (Segment.append (Segment.single tile1_1807) (Segment.single tile1_1808)) (Segment.append (Segment.single tile1_1809) (Segment.single tile1_1810)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1811) (Segment.single tile1_1812)) (Segment.append (Segment.single tile1_1813) (Segment.single tile1_1814))) (Segment.append (Segment.append (Segment.single tile1_1815) (Segment.single tile1_1816)) (Segment.append (Segment.single tile1_1817) (Segment.append (Segment.single tile1_1818) (Segment.single tile1_1819))))))))

end Wits.Gaussian.Reference.Rule.Block
