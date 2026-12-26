/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_168_F_M
public import WitsBenchmark.PracSlice1_171_F_M

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_170 :
    Segment basis1 141440 entry1_170 145600 cut1_2275
      2799254903760355251000561251888338147231784
      64786841224409866841947952972475666752789131746671379015785529286739484718468844354302622070948913199693883457357268585342512918043655190955010358906529850488724620058923830626011932
      64786829002898047947937563762867263149469765355846814163328779554642322628262325443929445360347684472508399756618987358063903472189696682502153959813988200395930804268693521403217705 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_2210) (Segment.single tile1_2211)) (Segment.append (Segment.single tile1_2212) (Segment.single tile1_2213))) (Segment.append (Segment.append (Segment.single tile1_2214) (Segment.single tile1_2215)) (Segment.append (Segment.single tile1_2216) (Segment.single tile1_2217)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_2218) (Segment.single tile1_2219)) (Segment.append (Segment.single tile1_2220) (Segment.single tile1_2221))) (Segment.append (Segment.append (Segment.single tile1_2222) (Segment.single tile1_2223)) (Segment.append (Segment.single tile1_2224) (Segment.single tile1_2225))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_2226) (Segment.single tile1_2227)) (Segment.append (Segment.single tile1_2228) (Segment.single tile1_2229))) (Segment.append (Segment.append (Segment.single tile1_2230) (Segment.single tile1_2231)) (Segment.append (Segment.single tile1_2232) (Segment.single tile1_2233)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_2234) (Segment.single tile1_2235)) (Segment.append (Segment.single tile1_2236) (Segment.single tile1_2237))) (Segment.append (Segment.append (Segment.single tile1_2238) (Segment.single tile1_2239)) (Segment.append (Segment.single tile1_2240) (Segment.single tile1_2241)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_2242) (Segment.single tile1_2243)) (Segment.append (Segment.single tile1_2244) (Segment.single tile1_2245))) (Segment.append (Segment.append (Segment.single tile1_2246) (Segment.single tile1_2247)) (Segment.append (Segment.single tile1_2248) (Segment.single tile1_2249)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_2250) (Segment.single tile1_2251)) (Segment.append (Segment.single tile1_2252) (Segment.single tile1_2253))) (Segment.append (Segment.append (Segment.single tile1_2254) (Segment.single tile1_2255)) (Segment.append (Segment.single tile1_2256) (Segment.single tile1_2257))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_2258) (Segment.single tile1_2259)) (Segment.append (Segment.single tile1_2260) (Segment.single tile1_2261))) (Segment.append (Segment.append (Segment.single tile1_2262) (Segment.single tile1_2263)) (Segment.append (Segment.single tile1_2264) (Segment.single tile1_2265)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_2266) (Segment.single tile1_2267)) (Segment.append (Segment.single tile1_2268) (Segment.single tile1_2269))) (Segment.append (Segment.append (Segment.single tile1_2270) (Segment.single tile1_2271)) (Segment.append (Segment.single tile1_2272) (Segment.append (Segment.single tile1_2273) (Segment.single tile1_2274))))))))

end Wits.Gaussian.Reference.Rule.Block
