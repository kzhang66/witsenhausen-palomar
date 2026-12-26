/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice0_025_F_M
public import WitsBenchmark.PracSlice0_027_F_M
public import WitsBenchmark.PracSlice0_029_F_M

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series0_025 :
    Segment basis0 20800 entry0_025 24960 cut0_0390
      3453475348896397556316479954900235412315
      124437554277742948132406916373876619955916370935281050029415062942276030054050116147228583192171763232882343003370741886047530960525309950387441166122265116647291058336974431594792
      124435067163292153288740098677384038067179539943146854917727694103593840698351632390359242509532976995600693019255223838917337154109375037340222107245893599844203647078315890065808 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0325) (Segment.single tile0_0326)) (Segment.append (Segment.single tile0_0327) (Segment.single tile0_0328))) (Segment.append (Segment.append (Segment.single tile0_0329) (Segment.single tile0_0330)) (Segment.append (Segment.single tile0_0331) (Segment.single tile0_0332)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0333) (Segment.single tile0_0334)) (Segment.append (Segment.single tile0_0335) (Segment.single tile0_0336))) (Segment.append (Segment.append (Segment.single tile0_0337) (Segment.single tile0_0338)) (Segment.append (Segment.single tile0_0339) (Segment.single tile0_0340))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0341) (Segment.single tile0_0342)) (Segment.append (Segment.single tile0_0343) (Segment.single tile0_0344))) (Segment.append (Segment.append (Segment.single tile0_0345) (Segment.single tile0_0346)) (Segment.append (Segment.single tile0_0347) (Segment.single tile0_0348)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0349) (Segment.single tile0_0350)) (Segment.append (Segment.single tile0_0351) (Segment.single tile0_0352))) (Segment.append (Segment.append (Segment.single tile0_0353) (Segment.single tile0_0354)) (Segment.append (Segment.single tile0_0355) (Segment.single tile0_0356)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0357) (Segment.single tile0_0358)) (Segment.append (Segment.single tile0_0359) (Segment.single tile0_0360))) (Segment.append (Segment.append (Segment.single tile0_0361) (Segment.single tile0_0362)) (Segment.append (Segment.single tile0_0363) (Segment.single tile0_0364)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0365) (Segment.single tile0_0366)) (Segment.append (Segment.single tile0_0367) (Segment.single tile0_0368))) (Segment.append (Segment.append (Segment.single tile0_0369) (Segment.single tile0_0370)) (Segment.append (Segment.single tile0_0371) (Segment.single tile0_0372))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0373) (Segment.single tile0_0374)) (Segment.append (Segment.single tile0_0375) (Segment.single tile0_0376))) (Segment.append (Segment.append (Segment.single tile0_0377) (Segment.single tile0_0378)) (Segment.append (Segment.single tile0_0379) (Segment.single tile0_0380)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0381) (Segment.single tile0_0382)) (Segment.append (Segment.single tile0_0383) (Segment.single tile0_0384))) (Segment.append (Segment.append (Segment.single tile0_0385) (Segment.single tile0_0386)) (Segment.append (Segment.single tile0_0387) (Segment.append (Segment.single tile0_0388) (Segment.single tile0_0389))))))))

end Wits.Gaussian.Reference.Rule.Block
