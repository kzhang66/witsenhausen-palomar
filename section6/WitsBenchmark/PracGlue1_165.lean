/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_164_F_M
public import WitsBenchmark.PracSlice1_166_F_M
public import WitsBenchmark.PracSlice1_168_F_M

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_165 :
    Segment basis1 137280 entry1_165 141440 cut1_2210
      13278258454424165805215282491492502577176037840278233
      307297554971561477663941663015792099966905728748873311001774678148650339715992859062219171108133583527190467187764541151520078432528083732113979473094129543908626150265360877268166660810251005
      307297504693278770405514367453907335241299816607535028438037860398432453183449177551069169250580576084941609171627555591139501853378051438470830165048015302278366127037783564421172747307445120 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_2145) (Segment.single tile1_2146)) (Segment.append (Segment.single tile1_2147) (Segment.single tile1_2148))) (Segment.append (Segment.append (Segment.single tile1_2149) (Segment.single tile1_2150)) (Segment.append (Segment.single tile1_2151) (Segment.single tile1_2152)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_2153) (Segment.single tile1_2154)) (Segment.append (Segment.single tile1_2155) (Segment.single tile1_2156))) (Segment.append (Segment.append (Segment.single tile1_2157) (Segment.single tile1_2158)) (Segment.append (Segment.single tile1_2159) (Segment.single tile1_2160))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_2161) (Segment.single tile1_2162)) (Segment.append (Segment.single tile1_2163) (Segment.single tile1_2164))) (Segment.append (Segment.append (Segment.single tile1_2165) (Segment.single tile1_2166)) (Segment.append (Segment.single tile1_2167) (Segment.single tile1_2168)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_2169) (Segment.single tile1_2170)) (Segment.append (Segment.single tile1_2171) (Segment.single tile1_2172))) (Segment.append (Segment.append (Segment.single tile1_2173) (Segment.single tile1_2174)) (Segment.append (Segment.single tile1_2175) (Segment.single tile1_2176)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_2177) (Segment.single tile1_2178)) (Segment.append (Segment.single tile1_2179) (Segment.single tile1_2180))) (Segment.append (Segment.append (Segment.single tile1_2181) (Segment.single tile1_2182)) (Segment.append (Segment.single tile1_2183) (Segment.single tile1_2184)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_2185) (Segment.single tile1_2186)) (Segment.append (Segment.single tile1_2187) (Segment.single tile1_2188))) (Segment.append (Segment.append (Segment.single tile1_2189) (Segment.single tile1_2190)) (Segment.append (Segment.single tile1_2191) (Segment.single tile1_2192))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_2193) (Segment.single tile1_2194)) (Segment.append (Segment.single tile1_2195) (Segment.single tile1_2196))) (Segment.append (Segment.append (Segment.single tile1_2197) (Segment.single tile1_2198)) (Segment.append (Segment.single tile1_2199) (Segment.single tile1_2200)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_2201) (Segment.single tile1_2202)) (Segment.append (Segment.single tile1_2203) (Segment.single tile1_2204))) (Segment.append (Segment.append (Segment.single tile1_2205) (Segment.single tile1_2206)) (Segment.append (Segment.single tile1_2207) (Segment.append (Segment.single tile1_2208) (Segment.single tile1_2209))))))))

end Wits.Gaussian.Reference.Rule.Block
