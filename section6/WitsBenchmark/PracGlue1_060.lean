/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_060_F
public import WitsBenchmark.PracSlice1_061_F
public import WitsBenchmark.PracSlice1_062_F
public import WitsBenchmark.PracSlice1_063_F
public import WitsBenchmark.PracSlice1_064_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_060 :
    Segment basis1 49920 entry1_060 54080 cut1_0845
      6010267642905199049948451371972357875850825928166625169843952
      83323655629990725993845199743742809261605070770179340665147662745074669103891922766746550774336402361715569174004242912270614125559041469902175425295692719918002242731792214109766714963787902661966339
      83308737061513140715709800211652421729405162213262294011444415128757584965221919138561145531925616368984591217327892403156702232578549562346436180657019810658655003188572872430878012000110573466484608 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0780) (Segment.single tile1_0781)) (Segment.append (Segment.single tile1_0782) (Segment.single tile1_0783))) (Segment.append (Segment.append (Segment.single tile1_0784) (Segment.single tile1_0785)) (Segment.append (Segment.single tile1_0786) (Segment.single tile1_0787)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0788) (Segment.single tile1_0789)) (Segment.append (Segment.single tile1_0790) (Segment.single tile1_0791))) (Segment.append (Segment.append (Segment.single tile1_0792) (Segment.single tile1_0793)) (Segment.append (Segment.single tile1_0794) (Segment.single tile1_0795))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0796) (Segment.single tile1_0797)) (Segment.append (Segment.single tile1_0798) (Segment.single tile1_0799))) (Segment.append (Segment.append (Segment.single tile1_0800) (Segment.single tile1_0801)) (Segment.append (Segment.single tile1_0802) (Segment.single tile1_0803)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0804) (Segment.single tile1_0805)) (Segment.append (Segment.single tile1_0806) (Segment.single tile1_0807))) (Segment.append (Segment.append (Segment.single tile1_0808) (Segment.single tile1_0809)) (Segment.append (Segment.single tile1_0810) (Segment.single tile1_0811)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0812) (Segment.single tile1_0813)) (Segment.append (Segment.single tile1_0814) (Segment.single tile1_0815))) (Segment.append (Segment.append (Segment.single tile1_0816) (Segment.single tile1_0817)) (Segment.append (Segment.single tile1_0818) (Segment.single tile1_0819)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0820) (Segment.single tile1_0821)) (Segment.append (Segment.single tile1_0822) (Segment.single tile1_0823))) (Segment.append (Segment.append (Segment.single tile1_0824) (Segment.single tile1_0825)) (Segment.append (Segment.single tile1_0826) (Segment.single tile1_0827))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0828) (Segment.single tile1_0829)) (Segment.append (Segment.single tile1_0830) (Segment.single tile1_0831))) (Segment.append (Segment.append (Segment.single tile1_0832) (Segment.single tile1_0833)) (Segment.append (Segment.single tile1_0834) (Segment.single tile1_0835)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0836) (Segment.single tile1_0837)) (Segment.append (Segment.single tile1_0838) (Segment.single tile1_0839))) (Segment.append (Segment.append (Segment.single tile1_0840) (Segment.single tile1_0841)) (Segment.append (Segment.single tile1_0842) (Segment.append (Segment.single tile1_0843) (Segment.single tile1_0844))))))))

end Wits.Gaussian.Reference.Rule.Block
