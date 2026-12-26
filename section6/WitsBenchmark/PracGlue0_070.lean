/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice0_070_F
public import WitsBenchmark.PracSlice0_071_F
public import WitsBenchmark.PracSlice0_072_F
public import WitsBenchmark.PracSlice0_073_F
public import WitsBenchmark.PracSlice0_074_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series0_070 :
    Segment basis0 58240 entry0_070 62400 cut0_0975
      47441051902171592549526432609880778532860101952178372788126536760
      407488766568633692056760567662408210886815792253955093041403374431168757870403148326373333903219424564791338989020590961654313685052025413459394338398442243162279655078865188605053499623943687540663983513
      407377565333638011637549152929041384951119909392402754505543285374152392882419552532414919981495606929084794348316665786945846740370389254833328110203232950879816211230165145739455508976409415915246144189 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0910) (Segment.single tile0_0911)) (Segment.append (Segment.single tile0_0912) (Segment.single tile0_0913))) (Segment.append (Segment.append (Segment.single tile0_0914) (Segment.single tile0_0915)) (Segment.append (Segment.single tile0_0916) (Segment.single tile0_0917)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0918) (Segment.single tile0_0919)) (Segment.append (Segment.single tile0_0920) (Segment.single tile0_0921))) (Segment.append (Segment.append (Segment.single tile0_0922) (Segment.single tile0_0923)) (Segment.append (Segment.single tile0_0924) (Segment.single tile0_0925))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0926) (Segment.single tile0_0927)) (Segment.append (Segment.single tile0_0928) (Segment.single tile0_0929))) (Segment.append (Segment.append (Segment.single tile0_0930) (Segment.single tile0_0931)) (Segment.append (Segment.single tile0_0932) (Segment.single tile0_0933)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0934) (Segment.single tile0_0935)) (Segment.append (Segment.single tile0_0936) (Segment.single tile0_0937))) (Segment.append (Segment.append (Segment.single tile0_0938) (Segment.single tile0_0939)) (Segment.append (Segment.single tile0_0940) (Segment.single tile0_0941)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0942) (Segment.single tile0_0943)) (Segment.append (Segment.single tile0_0944) (Segment.single tile0_0945))) (Segment.append (Segment.append (Segment.single tile0_0946) (Segment.single tile0_0947)) (Segment.append (Segment.single tile0_0948) (Segment.single tile0_0949)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0950) (Segment.single tile0_0951)) (Segment.append (Segment.single tile0_0952) (Segment.single tile0_0953))) (Segment.append (Segment.append (Segment.single tile0_0954) (Segment.single tile0_0955)) (Segment.append (Segment.single tile0_0956) (Segment.single tile0_0957))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0958) (Segment.single tile0_0959)) (Segment.append (Segment.single tile0_0960) (Segment.single tile0_0961))) (Segment.append (Segment.append (Segment.single tile0_0962) (Segment.single tile0_0963)) (Segment.append (Segment.single tile0_0964) (Segment.single tile0_0965)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0966) (Segment.single tile0_0967)) (Segment.append (Segment.single tile0_0968) (Segment.single tile0_0969))) (Segment.append (Segment.append (Segment.single tile0_0970) (Segment.single tile0_0971)) (Segment.append (Segment.single tile0_0972) (Segment.append (Segment.single tile0_0973) (Segment.single tile0_0974))))))))

end Wits.Gaussian.Reference.Rule.Block
