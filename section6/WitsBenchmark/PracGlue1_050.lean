/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_050_F
public import WitsBenchmark.PracSlice1_051_F
public import WitsBenchmark.PracSlice1_052_F
public import WitsBenchmark.PracSlice1_053_F
public import WitsBenchmark.PracSlice1_054_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_050 :
    Segment basis1 41600 entry1_050 45760 cut1_0715
      197261223515349664367519744349946759941618379389502822430
      3041125707805141966697659390126110885492785428756405520812253465023150521396739523202757830848237659321012104765699876285948912797264107925087085218545551448251581853415518003686525884668356669983
      3041055460281877734106432554702231955029577007698916602853790784470674126119305802551697962269845158456350239141999876408042007128844965751247744210848617811742781929428126974456665659311183196181 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0650) (Segment.single tile1_0651)) (Segment.append (Segment.single tile1_0652) (Segment.single tile1_0653))) (Segment.append (Segment.append (Segment.single tile1_0654) (Segment.single tile1_0655)) (Segment.append (Segment.single tile1_0656) (Segment.single tile1_0657)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0658) (Segment.single tile1_0659)) (Segment.append (Segment.single tile1_0660) (Segment.single tile1_0661))) (Segment.append (Segment.append (Segment.single tile1_0662) (Segment.single tile1_0663)) (Segment.append (Segment.single tile1_0664) (Segment.single tile1_0665))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0666) (Segment.single tile1_0667)) (Segment.append (Segment.single tile1_0668) (Segment.single tile1_0669))) (Segment.append (Segment.append (Segment.single tile1_0670) (Segment.single tile1_0671)) (Segment.append (Segment.single tile1_0672) (Segment.single tile1_0673)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0674) (Segment.single tile1_0675)) (Segment.append (Segment.single tile1_0676) (Segment.single tile1_0677))) (Segment.append (Segment.append (Segment.single tile1_0678) (Segment.single tile1_0679)) (Segment.append (Segment.single tile1_0680) (Segment.single tile1_0681)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0682) (Segment.single tile1_0683)) (Segment.append (Segment.single tile1_0684) (Segment.single tile1_0685))) (Segment.append (Segment.append (Segment.single tile1_0686) (Segment.single tile1_0687)) (Segment.append (Segment.single tile1_0688) (Segment.single tile1_0689)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0690) (Segment.single tile1_0691)) (Segment.append (Segment.single tile1_0692) (Segment.single tile1_0693))) (Segment.append (Segment.append (Segment.single tile1_0694) (Segment.single tile1_0695)) (Segment.append (Segment.single tile1_0696) (Segment.single tile1_0697))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0698) (Segment.single tile1_0699)) (Segment.append (Segment.single tile1_0700) (Segment.single tile1_0701))) (Segment.append (Segment.append (Segment.single tile1_0702) (Segment.single tile1_0703)) (Segment.append (Segment.single tile1_0704) (Segment.single tile1_0705)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0706) (Segment.single tile1_0707)) (Segment.append (Segment.single tile1_0708) (Segment.single tile1_0709))) (Segment.append (Segment.append (Segment.single tile1_0710) (Segment.single tile1_0711)) (Segment.append (Segment.single tile1_0712) (Segment.append (Segment.single tile1_0713) (Segment.single tile1_0714))))))))

end Wits.Gaussian.Reference.Rule.Block
