/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_065_F
public import WitsBenchmark.PracSlice1_066_F
public import WitsBenchmark.PracSlice1_067_F
public import WitsBenchmark.PracSlice1_068_F
public import WitsBenchmark.PracSlice1_069_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_065 :
    Segment basis1 54080 entry1_065 58240 cut1_0910
      32349891579374658851639228978998916744965627185273790152963332225
      291305337123900531223251983681891949348727732222649499320515149237800878832504030209260716932005492392290334131732848310304555950111970980594222274003341234439844858660665883400378450388271234579261875263
      291305011106695119825101257878204891386909275237798450638350631233684761867911640057597476054798798434856333437823333435435464484681362758129285894023726029955299428526787960488504941988750380241385916755 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0845) (Segment.single tile1_0846)) (Segment.append (Segment.single tile1_0847) (Segment.single tile1_0848))) (Segment.append (Segment.append (Segment.single tile1_0849) (Segment.single tile1_0850)) (Segment.append (Segment.single tile1_0851) (Segment.single tile1_0852)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0853) (Segment.single tile1_0854)) (Segment.append (Segment.single tile1_0855) (Segment.single tile1_0856))) (Segment.append (Segment.append (Segment.single tile1_0857) (Segment.single tile1_0858)) (Segment.append (Segment.single tile1_0859) (Segment.single tile1_0860))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0861) (Segment.single tile1_0862)) (Segment.append (Segment.single tile1_0863) (Segment.single tile1_0864))) (Segment.append (Segment.append (Segment.single tile1_0865) (Segment.single tile1_0866)) (Segment.append (Segment.single tile1_0867) (Segment.single tile1_0868)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0869) (Segment.single tile1_0870)) (Segment.append (Segment.single tile1_0871) (Segment.single tile1_0872))) (Segment.append (Segment.append (Segment.single tile1_0873) (Segment.single tile1_0874)) (Segment.append (Segment.single tile1_0875) (Segment.single tile1_0876)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0877) (Segment.single tile1_0878)) (Segment.append (Segment.single tile1_0879) (Segment.single tile1_0880))) (Segment.append (Segment.append (Segment.single tile1_0881) (Segment.single tile1_0882)) (Segment.append (Segment.single tile1_0883) (Segment.single tile1_0884)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0885) (Segment.single tile1_0886)) (Segment.append (Segment.single tile1_0887) (Segment.single tile1_0888))) (Segment.append (Segment.append (Segment.single tile1_0889) (Segment.single tile1_0890)) (Segment.append (Segment.single tile1_0891) (Segment.single tile1_0892))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0893) (Segment.single tile1_0894)) (Segment.append (Segment.single tile1_0895) (Segment.single tile1_0896))) (Segment.append (Segment.append (Segment.single tile1_0897) (Segment.single tile1_0898)) (Segment.append (Segment.single tile1_0899) (Segment.single tile1_0900)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0901) (Segment.single tile1_0902)) (Segment.append (Segment.single tile1_0903) (Segment.single tile1_0904))) (Segment.append (Segment.append (Segment.single tile1_0905) (Segment.single tile1_0906)) (Segment.append (Segment.single tile1_0907) (Segment.append (Segment.single tile1_0908) (Segment.single tile1_0909))))))))

end Wits.Gaussian.Reference.Rule.Block
