/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice0_065_F
public import WitsBenchmark.PracSlice0_066_F
public import WitsBenchmark.PracSlice0_067_F
public import WitsBenchmark.PracSlice0_068_F
public import WitsBenchmark.PracSlice0_069_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series0_065 :
    Segment basis0 54080 entry0_065 58240 cut0_0910
      32349891579375017340665240848105489181126193574318980472148762577
      291305337123906665750603426507405399200480683383533421919914075342939442702071027481791387270576293154324498881916635851600783837610949992044744681031855794922595372537546690353413813158432259349425763304
      291305011106701254369925510729595934996573885464103980118339301500235063457038655050483422240563371192769610741859954635413299738118561508949476770229146921472205439483259559656392231529789274060346632979 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0845) (Segment.single tile0_0846)) (Segment.append (Segment.single tile0_0847) (Segment.single tile0_0848))) (Segment.append (Segment.append (Segment.single tile0_0849) (Segment.single tile0_0850)) (Segment.append (Segment.single tile0_0851) (Segment.single tile0_0852)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0853) (Segment.single tile0_0854)) (Segment.append (Segment.single tile0_0855) (Segment.single tile0_0856))) (Segment.append (Segment.append (Segment.single tile0_0857) (Segment.single tile0_0858)) (Segment.append (Segment.single tile0_0859) (Segment.single tile0_0860))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0861) (Segment.single tile0_0862)) (Segment.append (Segment.single tile0_0863) (Segment.single tile0_0864))) (Segment.append (Segment.append (Segment.single tile0_0865) (Segment.single tile0_0866)) (Segment.append (Segment.single tile0_0867) (Segment.single tile0_0868)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0869) (Segment.single tile0_0870)) (Segment.append (Segment.single tile0_0871) (Segment.single tile0_0872))) (Segment.append (Segment.append (Segment.single tile0_0873) (Segment.single tile0_0874)) (Segment.append (Segment.single tile0_0875) (Segment.single tile0_0876)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0877) (Segment.single tile0_0878)) (Segment.append (Segment.single tile0_0879) (Segment.single tile0_0880))) (Segment.append (Segment.append (Segment.single tile0_0881) (Segment.single tile0_0882)) (Segment.append (Segment.single tile0_0883) (Segment.single tile0_0884)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0885) (Segment.single tile0_0886)) (Segment.append (Segment.single tile0_0887) (Segment.single tile0_0888))) (Segment.append (Segment.append (Segment.single tile0_0889) (Segment.single tile0_0890)) (Segment.append (Segment.single tile0_0891) (Segment.single tile0_0892))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0893) (Segment.single tile0_0894)) (Segment.append (Segment.single tile0_0895) (Segment.single tile0_0896))) (Segment.append (Segment.append (Segment.single tile0_0897) (Segment.single tile0_0898)) (Segment.append (Segment.single tile0_0899) (Segment.single tile0_0900)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0901) (Segment.single tile0_0902)) (Segment.append (Segment.single tile0_0903) (Segment.single tile0_0904))) (Segment.append (Segment.append (Segment.single tile0_0905) (Segment.single tile0_0906)) (Segment.append (Segment.single tile0_0907) (Segment.append (Segment.single tile0_0908) (Segment.single tile0_0909))))))))

end Wits.Gaussian.Reference.Rule.Block
