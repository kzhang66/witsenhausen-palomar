/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_070_F
public import WitsBenchmark.PracSlice1_071_F
public import WitsBenchmark.PracSlice1_072_F
public import WitsBenchmark.PracSlice1_073_F
public import WitsBenchmark.PracSlice1_074_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_070 :
    Segment basis1 58240 entry1_070 62400 cut1_0975
      47441051902179174629963367738427456715656369185032580985092668336
      407488766568704036836644336225035362356461810743099060664019801615106660431334008971025653897344563532235661610751970871172950900312346574911191490187371663738714258908730461302272364383094802083329562325
      407377565333708339504037998558160205881353035063399893208987360618156054542536072870980318583789514057715565851171295375830958825904181886745130023348384388311752980380574310480884713784296503662177655880 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0910) (Segment.single tile1_0911)) (Segment.append (Segment.single tile1_0912) (Segment.single tile1_0913))) (Segment.append (Segment.append (Segment.single tile1_0914) (Segment.single tile1_0915)) (Segment.append (Segment.single tile1_0916) (Segment.single tile1_0917)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0918) (Segment.single tile1_0919)) (Segment.append (Segment.single tile1_0920) (Segment.single tile1_0921))) (Segment.append (Segment.append (Segment.single tile1_0922) (Segment.single tile1_0923)) (Segment.append (Segment.single tile1_0924) (Segment.single tile1_0925))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0926) (Segment.single tile1_0927)) (Segment.append (Segment.single tile1_0928) (Segment.single tile1_0929))) (Segment.append (Segment.append (Segment.single tile1_0930) (Segment.single tile1_0931)) (Segment.append (Segment.single tile1_0932) (Segment.single tile1_0933)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0934) (Segment.single tile1_0935)) (Segment.append (Segment.single tile1_0936) (Segment.single tile1_0937))) (Segment.append (Segment.append (Segment.single tile1_0938) (Segment.single tile1_0939)) (Segment.append (Segment.single tile1_0940) (Segment.single tile1_0941)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0942) (Segment.single tile1_0943)) (Segment.append (Segment.single tile1_0944) (Segment.single tile1_0945))) (Segment.append (Segment.append (Segment.single tile1_0946) (Segment.single tile1_0947)) (Segment.append (Segment.single tile1_0948) (Segment.single tile1_0949)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0950) (Segment.single tile1_0951)) (Segment.append (Segment.single tile1_0952) (Segment.single tile1_0953))) (Segment.append (Segment.append (Segment.single tile1_0954) (Segment.single tile1_0955)) (Segment.append (Segment.single tile1_0956) (Segment.single tile1_0957))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0958) (Segment.single tile1_0959)) (Segment.append (Segment.single tile1_0960) (Segment.single tile1_0961))) (Segment.append (Segment.append (Segment.single tile1_0962) (Segment.single tile1_0963)) (Segment.append (Segment.single tile1_0964) (Segment.single tile1_0965)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0966) (Segment.single tile1_0967)) (Segment.append (Segment.single tile1_0968) (Segment.single tile1_0969))) (Segment.append (Segment.append (Segment.single tile1_0970) (Segment.single tile1_0971)) (Segment.append (Segment.single tile1_0972) (Segment.append (Segment.single tile1_0973) (Segment.single tile1_0974))))))))

end Wits.Gaussian.Reference.Rule.Block
