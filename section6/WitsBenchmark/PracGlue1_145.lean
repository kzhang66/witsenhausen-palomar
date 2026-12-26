/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_145_F
public import WitsBenchmark.PracSlice1_146_F
public import WitsBenchmark.PracSlice1_147_F
public import WitsBenchmark.PracSlice1_148_F
public import WitsBenchmark.PracSlice1_149_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_145 :
    Segment basis1 120640 entry1_145 124800 cut1_1950
      6011597301288478224843875975383355819478840945280868514147251
      83315016328829132898199854167112935707439645843988073832939850665409226056156814190792605620475579524600485535916528166887010647453709935355850904154168513012860241531693616242034069375242623953949653
      83300096410020047706049213479006727279999210330041454218383536864529842679748660837778000366580235392647626874332890759721123377677664348742406114748719280688580734388585230530521678007310682032776593 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1885) (Segment.single tile1_1886)) (Segment.append (Segment.single tile1_1887) (Segment.single tile1_1888))) (Segment.append (Segment.append (Segment.single tile1_1889) (Segment.single tile1_1890)) (Segment.append (Segment.single tile1_1891) (Segment.single tile1_1892)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1893) (Segment.single tile1_1894)) (Segment.append (Segment.single tile1_1895) (Segment.single tile1_1896))) (Segment.append (Segment.append (Segment.single tile1_1897) (Segment.single tile1_1898)) (Segment.append (Segment.single tile1_1899) (Segment.single tile1_1900))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1901) (Segment.single tile1_1902)) (Segment.append (Segment.single tile1_1903) (Segment.single tile1_1904))) (Segment.append (Segment.append (Segment.single tile1_1905) (Segment.single tile1_1906)) (Segment.append (Segment.single tile1_1907) (Segment.single tile1_1908)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1909) (Segment.single tile1_1910)) (Segment.append (Segment.single tile1_1911) (Segment.single tile1_1912))) (Segment.append (Segment.append (Segment.single tile1_1913) (Segment.single tile1_1914)) (Segment.append (Segment.single tile1_1915) (Segment.single tile1_1916)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1917) (Segment.single tile1_1918)) (Segment.append (Segment.single tile1_1919) (Segment.single tile1_1920))) (Segment.append (Segment.append (Segment.single tile1_1921) (Segment.single tile1_1922)) (Segment.append (Segment.single tile1_1923) (Segment.single tile1_1924)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1925) (Segment.single tile1_1926)) (Segment.append (Segment.single tile1_1927) (Segment.single tile1_1928))) (Segment.append (Segment.append (Segment.single tile1_1929) (Segment.single tile1_1930)) (Segment.append (Segment.single tile1_1931) (Segment.single tile1_1932))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1933) (Segment.single tile1_1934)) (Segment.append (Segment.single tile1_1935) (Segment.single tile1_1936))) (Segment.append (Segment.append (Segment.single tile1_1937) (Segment.single tile1_1938)) (Segment.append (Segment.single tile1_1939) (Segment.single tile1_1940)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1941) (Segment.single tile1_1942)) (Segment.append (Segment.single tile1_1943) (Segment.single tile1_1944))) (Segment.append (Segment.append (Segment.single tile1_1945) (Segment.single tile1_1946)) (Segment.append (Segment.single tile1_1947) (Segment.append (Segment.single tile1_1948) (Segment.single tile1_1949))))))))

end Wits.Gaussian.Reference.Rule.Block
