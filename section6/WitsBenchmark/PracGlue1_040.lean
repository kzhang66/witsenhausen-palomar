/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_039_F_M
public import WitsBenchmark.PracSlice1_042_F_M
public import WitsBenchmark.PracSlice1_044_F_M

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_040 :
    Segment basis1 33280 entry1_040 37440 cut1_0585
      13231763695011453413778853015887487628091812007737854
      306221534929694795327659809247138191542895472285948664012763280240832187170860755038122176152994349601893998469951553850468129091555679198475632408648906731533386880634431196865474510321575984
      306221484825855913097795008881947599207834570547871305675887016587973953115393996033633523997681541836601291255488377472738490642663109125101656753494832852438639141637246396818727969573492116 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0520) (Segment.single tile1_0521)) (Segment.append (Segment.single tile1_0522) (Segment.single tile1_0523))) (Segment.append (Segment.append (Segment.single tile1_0524) (Segment.single tile1_0525)) (Segment.append (Segment.single tile1_0526) (Segment.single tile1_0527)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0528) (Segment.single tile1_0529)) (Segment.append (Segment.single tile1_0530) (Segment.single tile1_0531))) (Segment.append (Segment.append (Segment.single tile1_0532) (Segment.single tile1_0533)) (Segment.append (Segment.single tile1_0534) (Segment.single tile1_0535))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0536) (Segment.single tile1_0537)) (Segment.append (Segment.single tile1_0538) (Segment.single tile1_0539))) (Segment.append (Segment.append (Segment.single tile1_0540) (Segment.single tile1_0541)) (Segment.append (Segment.single tile1_0542) (Segment.single tile1_0543)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0544) (Segment.single tile1_0545)) (Segment.append (Segment.single tile1_0546) (Segment.single tile1_0547))) (Segment.append (Segment.append (Segment.single tile1_0548) (Segment.single tile1_0549)) (Segment.append (Segment.single tile1_0550) (Segment.single tile1_0551)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0552) (Segment.single tile1_0553)) (Segment.append (Segment.single tile1_0554) (Segment.single tile1_0555))) (Segment.append (Segment.append (Segment.single tile1_0556) (Segment.single tile1_0557)) (Segment.append (Segment.single tile1_0558) (Segment.single tile1_0559)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0560) (Segment.single tile1_0561)) (Segment.append (Segment.single tile1_0562) (Segment.single tile1_0563))) (Segment.append (Segment.append (Segment.single tile1_0564) (Segment.single tile1_0565)) (Segment.append (Segment.single tile1_0566) (Segment.single tile1_0567))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0568) (Segment.single tile1_0569)) (Segment.append (Segment.single tile1_0570) (Segment.single tile1_0571))) (Segment.append (Segment.append (Segment.single tile1_0572) (Segment.single tile1_0573)) (Segment.append (Segment.single tile1_0574) (Segment.single tile1_0575)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0576) (Segment.single tile1_0577)) (Segment.append (Segment.single tile1_0578) (Segment.single tile1_0579))) (Segment.append (Segment.append (Segment.single tile1_0580) (Segment.single tile1_0581)) (Segment.append (Segment.single tile1_0582) (Segment.append (Segment.single tile1_0583) (Segment.single tile1_0584))))))))

end Wits.Gaussian.Reference.Rule.Block
