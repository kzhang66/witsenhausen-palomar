/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_175_F_M

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_175 :
    Segment basis1 145600 entry1_175 149760 cut1_2340
      90257711559534987884705356
      2089103489344913193611946678802977048554406090033697991996637258945786406440282706710392461738012362943834757796573468383185228446409528336364650697457545247541456971
      2089103028619365349113349313311099264280265300769562944322098207779911498074916421103545689628059460547246229477971391626248484108649504205797782191063131842726675057 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_2275) (Segment.single tile1_2276)) (Segment.append (Segment.single tile1_2277) (Segment.single tile1_2278))) (Segment.append (Segment.append (Segment.single tile1_2279) (Segment.single tile1_2280)) (Segment.append (Segment.single tile1_2281) (Segment.single tile1_2282)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_2283) (Segment.single tile1_2284)) (Segment.append (Segment.single tile1_2285) (Segment.single tile1_2286))) (Segment.append (Segment.append (Segment.single tile1_2287) (Segment.single tile1_2288)) (Segment.append (Segment.single tile1_2289) (Segment.single tile1_2290))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_2291) (Segment.single tile1_2292)) (Segment.append (Segment.single tile1_2293) (Segment.single tile1_2294))) (Segment.append (Segment.append (Segment.single tile1_2295) (Segment.single tile1_2296)) (Segment.append (Segment.single tile1_2297) (Segment.single tile1_2298)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_2299) (Segment.single tile1_2300)) (Segment.append (Segment.single tile1_2301) (Segment.single tile1_2302))) (Segment.append (Segment.append (Segment.single tile1_2303) (Segment.single tile1_2304)) (Segment.append (Segment.single tile1_2305) (Segment.single tile1_2306)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_2307) (Segment.single tile1_2308)) (Segment.append (Segment.single tile1_2309) (Segment.single tile1_2310))) (Segment.append (Segment.append (Segment.single tile1_2311) (Segment.single tile1_2312)) (Segment.append (Segment.single tile1_2313) (Segment.single tile1_2314)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_2315) (Segment.single tile1_2316)) (Segment.append (Segment.single tile1_2317) (Segment.single tile1_2318))) (Segment.append (Segment.append (Segment.single tile1_2319) (Segment.single tile1_2320)) (Segment.append (Segment.single tile1_2321) (Segment.single tile1_2322))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_2323) (Segment.single tile1_2324)) (Segment.append (Segment.single tile1_2325) (Segment.single tile1_2326))) (Segment.append (Segment.append (Segment.single tile1_2327) (Segment.single tile1_2328)) (Segment.append (Segment.single tile1_2329) (Segment.single tile1_2330)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_2331) (Segment.single tile1_2332)) (Segment.append (Segment.single tile1_2333) (Segment.single tile1_2334))) (Segment.append (Segment.append (Segment.single tile1_2335) (Segment.single tile1_2336)) (Segment.append (Segment.single tile1_2337) (Segment.append (Segment.single tile1_2338) (Segment.single tile1_2339))))))))

end Wits.Gaussian.Reference.Rule.Block
