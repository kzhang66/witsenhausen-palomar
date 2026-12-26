/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice0_040_F
public import WitsBenchmark.PracSlice0_041_F
public import WitsBenchmark.PracSlice0_042_F
public import WitsBenchmark.PracSlice0_043_F
public import WitsBenchmark.PracSlice0_044_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series0_040 :
    Segment basis0 33280 entry0_040 37440 cut0_0585
      13231819372302746639102851066831682463727972457868750
      306223440100764944074337981989116645460697074873653876057152560924047746328729633661954860445815720905204030807035026129545115833079763855706401278470521835611633288254236984764216015812638867
      306223384922556636152606725627028369588762809314003359587858276361328228536862990795307306928520197225291346220406304190459744615441145821749578774339838317545708322376028128555084351855086033 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0520) (Segment.single tile0_0521)) (Segment.append (Segment.single tile0_0522) (Segment.single tile0_0523))) (Segment.append (Segment.append (Segment.single tile0_0524) (Segment.single tile0_0525)) (Segment.append (Segment.single tile0_0526) (Segment.single tile0_0527)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0528) (Segment.single tile0_0529)) (Segment.append (Segment.single tile0_0530) (Segment.single tile0_0531))) (Segment.append (Segment.append (Segment.single tile0_0532) (Segment.single tile0_0533)) (Segment.append (Segment.single tile0_0534) (Segment.single tile0_0535))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0536) (Segment.single tile0_0537)) (Segment.append (Segment.single tile0_0538) (Segment.single tile0_0539))) (Segment.append (Segment.append (Segment.single tile0_0540) (Segment.single tile0_0541)) (Segment.append (Segment.single tile0_0542) (Segment.single tile0_0543)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0544) (Segment.single tile0_0545)) (Segment.append (Segment.single tile0_0546) (Segment.single tile0_0547))) (Segment.append (Segment.append (Segment.single tile0_0548) (Segment.single tile0_0549)) (Segment.append (Segment.single tile0_0550) (Segment.single tile0_0551)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0552) (Segment.single tile0_0553)) (Segment.append (Segment.single tile0_0554) (Segment.single tile0_0555))) (Segment.append (Segment.append (Segment.single tile0_0556) (Segment.single tile0_0557)) (Segment.append (Segment.single tile0_0558) (Segment.single tile0_0559)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0560) (Segment.single tile0_0561)) (Segment.append (Segment.single tile0_0562) (Segment.single tile0_0563))) (Segment.append (Segment.append (Segment.single tile0_0564) (Segment.single tile0_0565)) (Segment.append (Segment.single tile0_0566) (Segment.single tile0_0567))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0568) (Segment.single tile0_0569)) (Segment.append (Segment.single tile0_0570) (Segment.single tile0_0571))) (Segment.append (Segment.append (Segment.single tile0_0572) (Segment.single tile0_0573)) (Segment.append (Segment.single tile0_0574) (Segment.single tile0_0575)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0576) (Segment.single tile0_0577)) (Segment.append (Segment.single tile0_0578) (Segment.single tile0_0579))) (Segment.append (Segment.append (Segment.single tile0_0580) (Segment.single tile0_0581)) (Segment.append (Segment.single tile0_0582) (Segment.append (Segment.single tile0_0583) (Segment.single tile0_0584))))))))

end Wits.Gaussian.Reference.Rule.Block
