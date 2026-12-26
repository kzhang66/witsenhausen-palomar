/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_160_F_M
public import WitsBenchmark.PracSlice1_162_F_M
public import WitsBenchmark.PracSlice1_164_F_M

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_160 :
    Segment basis1 133120 entry1_160 137280 cut1_2145
      27712994750020875678093640695155750686066469529314803779
      641331119754071692586443401894250475113188468488736118704570949781744132276981267675624189806879641675788652556011293945499813880911977080537562265562743091676422181803309910305142664145379333249
      641331025762672969442851375225443579905247271705924794843203479795842669602232674870585746140766840580465088176737158991030931649748514134293830061125077707702148654145142148472394123557712543484 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_2080) (Segment.single tile1_2081)) (Segment.append (Segment.single tile1_2082) (Segment.single tile1_2083))) (Segment.append (Segment.append (Segment.single tile1_2084) (Segment.single tile1_2085)) (Segment.append (Segment.single tile1_2086) (Segment.single tile1_2087)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_2088) (Segment.single tile1_2089)) (Segment.append (Segment.single tile1_2090) (Segment.single tile1_2091))) (Segment.append (Segment.append (Segment.single tile1_2092) (Segment.single tile1_2093)) (Segment.append (Segment.single tile1_2094) (Segment.single tile1_2095))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_2096) (Segment.single tile1_2097)) (Segment.append (Segment.single tile1_2098) (Segment.single tile1_2099))) (Segment.append (Segment.append (Segment.single tile1_2100) (Segment.single tile1_2101)) (Segment.append (Segment.single tile1_2102) (Segment.single tile1_2103)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_2104) (Segment.single tile1_2105)) (Segment.append (Segment.single tile1_2106) (Segment.single tile1_2107))) (Segment.append (Segment.append (Segment.single tile1_2108) (Segment.single tile1_2109)) (Segment.append (Segment.single tile1_2110) (Segment.single tile1_2111)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_2112) (Segment.single tile1_2113)) (Segment.append (Segment.single tile1_2114) (Segment.single tile1_2115))) (Segment.append (Segment.append (Segment.single tile1_2116) (Segment.single tile1_2117)) (Segment.append (Segment.single tile1_2118) (Segment.single tile1_2119)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_2120) (Segment.single tile1_2121)) (Segment.append (Segment.single tile1_2122) (Segment.single tile1_2123))) (Segment.append (Segment.append (Segment.single tile1_2124) (Segment.single tile1_2125)) (Segment.append (Segment.single tile1_2126) (Segment.single tile1_2127))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_2128) (Segment.single tile1_2129)) (Segment.append (Segment.single tile1_2130) (Segment.single tile1_2131))) (Segment.append (Segment.append (Segment.single tile1_2132) (Segment.single tile1_2133)) (Segment.append (Segment.single tile1_2134) (Segment.single tile1_2135)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_2136) (Segment.single tile1_2137)) (Segment.append (Segment.single tile1_2138) (Segment.single tile1_2139))) (Segment.append (Segment.append (Segment.single tile1_2140) (Segment.single tile1_2141)) (Segment.append (Segment.single tile1_2142) (Segment.append (Segment.single tile1_2143) (Segment.single tile1_2144))))))))

end Wits.Gaussian.Reference.Rule.Block
