/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_140_F
public import WitsBenchmark.PracSlice1_141_F
public import WitsBenchmark.PracSlice1_142_F
public import WitsBenchmark.PracSlice1_143_F
public import WitsBenchmark.PracSlice1_144_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_140 :
    Segment basis1 116480 entry1_140 120640 cut1_1885
      32378256403980214173815433008080819808935614775239581088505088354
      291560745927772995393868583760138034783719751553649949990725137020374657766709867921497758883822057913372777832496635374028450379141462632038797992147875967637225814104994101486990597869801183736074780158
      291560419637478557398425783122995230185699166073309854821857943694477373118469198487400011980594115440956809341897573172082821788384470499984479945291896377389302988052104047656480401689666042232138076122 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1820) (Segment.single tile1_1821)) (Segment.append (Segment.single tile1_1822) (Segment.single tile1_1823))) (Segment.append (Segment.append (Segment.single tile1_1824) (Segment.single tile1_1825)) (Segment.append (Segment.single tile1_1826) (Segment.single tile1_1827)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1828) (Segment.single tile1_1829)) (Segment.append (Segment.single tile1_1830) (Segment.single tile1_1831))) (Segment.append (Segment.append (Segment.single tile1_1832) (Segment.single tile1_1833)) (Segment.append (Segment.single tile1_1834) (Segment.single tile1_1835))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1836) (Segment.single tile1_1837)) (Segment.append (Segment.single tile1_1838) (Segment.single tile1_1839))) (Segment.append (Segment.append (Segment.single tile1_1840) (Segment.single tile1_1841)) (Segment.append (Segment.single tile1_1842) (Segment.single tile1_1843)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1844) (Segment.single tile1_1845)) (Segment.append (Segment.single tile1_1846) (Segment.single tile1_1847))) (Segment.append (Segment.append (Segment.single tile1_1848) (Segment.single tile1_1849)) (Segment.append (Segment.single tile1_1850) (Segment.single tile1_1851)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1852) (Segment.single tile1_1853)) (Segment.append (Segment.single tile1_1854) (Segment.single tile1_1855))) (Segment.append (Segment.append (Segment.single tile1_1856) (Segment.single tile1_1857)) (Segment.append (Segment.single tile1_1858) (Segment.single tile1_1859)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1860) (Segment.single tile1_1861)) (Segment.append (Segment.single tile1_1862) (Segment.single tile1_1863))) (Segment.append (Segment.append (Segment.single tile1_1864) (Segment.single tile1_1865)) (Segment.append (Segment.single tile1_1866) (Segment.single tile1_1867))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1868) (Segment.single tile1_1869)) (Segment.append (Segment.single tile1_1870) (Segment.single tile1_1871))) (Segment.append (Segment.append (Segment.single tile1_1872) (Segment.single tile1_1873)) (Segment.append (Segment.single tile1_1874) (Segment.single tile1_1875)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1876) (Segment.single tile1_1877)) (Segment.append (Segment.single tile1_1878) (Segment.single tile1_1879))) (Segment.append (Segment.append (Segment.single tile1_1880) (Segment.single tile1_1881)) (Segment.append (Segment.single tile1_1882) (Segment.append (Segment.single tile1_1883) (Segment.single tile1_1884))))))))

end Wits.Gaussian.Reference.Rule.Block
