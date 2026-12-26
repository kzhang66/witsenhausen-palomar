/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice0_060_F
public import WitsBenchmark.PracSlice0_061_F
public import WitsBenchmark.PracSlice0_062_F
public import WitsBenchmark.PracSlice0_063_F
public import WitsBenchmark.PracSlice0_064_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series0_060 :
    Segment basis0 49920 entry0_060 54080 cut0_0845
      6010267642904766169693987192364290408529943660658211558238999
      83323655629981001300587919153735614834237367980608519442389537606731750181682614745784054813472598937751786317514958357809296001706963675590851346114988231060453141746138194890965066265299622603505165
      83308737061503414881221608668793399924680105023240743319988301012586283167186706311002401185886249568430645304055790592834105341540494609502005359976106757750879459198610630214068920438186556572285607 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0780) (Segment.single tile0_0781)) (Segment.append (Segment.single tile0_0782) (Segment.single tile0_0783))) (Segment.append (Segment.append (Segment.single tile0_0784) (Segment.single tile0_0785)) (Segment.append (Segment.single tile0_0786) (Segment.single tile0_0787)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0788) (Segment.single tile0_0789)) (Segment.append (Segment.single tile0_0790) (Segment.single tile0_0791))) (Segment.append (Segment.append (Segment.single tile0_0792) (Segment.single tile0_0793)) (Segment.append (Segment.single tile0_0794) (Segment.single tile0_0795))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0796) (Segment.single tile0_0797)) (Segment.append (Segment.single tile0_0798) (Segment.single tile0_0799))) (Segment.append (Segment.append (Segment.single tile0_0800) (Segment.single tile0_0801)) (Segment.append (Segment.single tile0_0802) (Segment.single tile0_0803)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0804) (Segment.single tile0_0805)) (Segment.append (Segment.single tile0_0806) (Segment.single tile0_0807))) (Segment.append (Segment.append (Segment.single tile0_0808) (Segment.single tile0_0809)) (Segment.append (Segment.single tile0_0810) (Segment.single tile0_0811)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0812) (Segment.single tile0_0813)) (Segment.append (Segment.single tile0_0814) (Segment.single tile0_0815))) (Segment.append (Segment.append (Segment.single tile0_0816) (Segment.single tile0_0817)) (Segment.append (Segment.single tile0_0818) (Segment.single tile0_0819)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0820) (Segment.single tile0_0821)) (Segment.append (Segment.single tile0_0822) (Segment.single tile0_0823))) (Segment.append (Segment.append (Segment.single tile0_0824) (Segment.single tile0_0825)) (Segment.append (Segment.single tile0_0826) (Segment.single tile0_0827))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0828) (Segment.single tile0_0829)) (Segment.append (Segment.single tile0_0830) (Segment.single tile0_0831))) (Segment.append (Segment.append (Segment.single tile0_0832) (Segment.single tile0_0833)) (Segment.append (Segment.single tile0_0834) (Segment.single tile0_0835)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0836) (Segment.single tile0_0837)) (Segment.append (Segment.single tile0_0838) (Segment.single tile0_0839))) (Segment.append (Segment.append (Segment.single tile0_0840) (Segment.single tile0_0841)) (Segment.append (Segment.single tile0_0842) (Segment.append (Segment.single tile0_0843) (Segment.single tile0_0844))))))))

end Wits.Gaussian.Reference.Rule.Block
