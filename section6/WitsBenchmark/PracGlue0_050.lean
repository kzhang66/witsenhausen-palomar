/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice0_050_F
public import WitsBenchmark.PracSlice0_051_F
public import WitsBenchmark.PracSlice0_052_F
public import WitsBenchmark.PracSlice0_053_F
public import WitsBenchmark.PracSlice0_054_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series0_050 :
    Segment basis0 41600 entry0_050 45760 cut0_0715
      197261224054388694033957859152967873848696641341479452660
      3041125719905908733784605610066926987513193681294668279124519079057090326724929380928189075993048930176514541420862089682974846127586202419958647426115565356258772880737109929641675086541371772921
      3041055472377699538515884820348842172273622687351818586149198253937532930928233709974150925560179896733340281019671218641430998184976918601848190394882134419872774473836119100070814792580138934508 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0650) (Segment.single tile0_0651)) (Segment.append (Segment.single tile0_0652) (Segment.single tile0_0653))) (Segment.append (Segment.append (Segment.single tile0_0654) (Segment.single tile0_0655)) (Segment.append (Segment.single tile0_0656) (Segment.single tile0_0657)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0658) (Segment.single tile0_0659)) (Segment.append (Segment.single tile0_0660) (Segment.single tile0_0661))) (Segment.append (Segment.append (Segment.single tile0_0662) (Segment.single tile0_0663)) (Segment.append (Segment.single tile0_0664) (Segment.single tile0_0665))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0666) (Segment.single tile0_0667)) (Segment.append (Segment.single tile0_0668) (Segment.single tile0_0669))) (Segment.append (Segment.append (Segment.single tile0_0670) (Segment.single tile0_0671)) (Segment.append (Segment.single tile0_0672) (Segment.single tile0_0673)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0674) (Segment.single tile0_0675)) (Segment.append (Segment.single tile0_0676) (Segment.single tile0_0677))) (Segment.append (Segment.append (Segment.single tile0_0678) (Segment.single tile0_0679)) (Segment.append (Segment.single tile0_0680) (Segment.single tile0_0681)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0682) (Segment.single tile0_0683)) (Segment.append (Segment.single tile0_0684) (Segment.single tile0_0685))) (Segment.append (Segment.append (Segment.single tile0_0686) (Segment.single tile0_0687)) (Segment.append (Segment.single tile0_0688) (Segment.single tile0_0689)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0690) (Segment.single tile0_0691)) (Segment.append (Segment.single tile0_0692) (Segment.single tile0_0693))) (Segment.append (Segment.append (Segment.single tile0_0694) (Segment.single tile0_0695)) (Segment.append (Segment.single tile0_0696) (Segment.single tile0_0697))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0698) (Segment.single tile0_0699)) (Segment.append (Segment.single tile0_0700) (Segment.single tile0_0701))) (Segment.append (Segment.append (Segment.single tile0_0702) (Segment.single tile0_0703)) (Segment.append (Segment.single tile0_0704) (Segment.single tile0_0705)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0706) (Segment.single tile0_0707)) (Segment.append (Segment.single tile0_0708) (Segment.single tile0_0709))) (Segment.append (Segment.append (Segment.single tile0_0710) (Segment.single tile0_0711)) (Segment.append (Segment.single tile0_0712) (Segment.append (Segment.single tile0_0713) (Segment.single tile0_0714))))))))

end Wits.Gaussian.Reference.Rule.Block
