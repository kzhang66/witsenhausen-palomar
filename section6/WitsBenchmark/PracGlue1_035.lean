/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_035_F_M
public import WitsBenchmark.PracSlice1_039_F_M

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_035 :
    Segment basis1 29120 entry1_035 33280 cut1_0520
      2779088037168426105848920336514386202257744
      64320093906942982999879900783540077016367863058028907259065295111181073365563811662811986945974966619846202009279813482110976844087519581978826460297398978369798961863891198262315877
      64320081773042691314969653356170043252439290640183823059100625308427950513744834928022857014169097524674042634585690900471011693926705963461123210688435316159346814030816933582116359 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0455) (Segment.single tile1_0456)) (Segment.append (Segment.single tile1_0457) (Segment.single tile1_0458))) (Segment.append (Segment.append (Segment.single tile1_0459) (Segment.single tile1_0460)) (Segment.append (Segment.single tile1_0461) (Segment.single tile1_0462)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0463) (Segment.single tile1_0464)) (Segment.append (Segment.single tile1_0465) (Segment.single tile1_0466))) (Segment.append (Segment.append (Segment.single tile1_0467) (Segment.single tile1_0468)) (Segment.append (Segment.single tile1_0469) (Segment.single tile1_0470))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0471) (Segment.single tile1_0472)) (Segment.append (Segment.single tile1_0473) (Segment.single tile1_0474))) (Segment.append (Segment.append (Segment.single tile1_0475) (Segment.single tile1_0476)) (Segment.append (Segment.single tile1_0477) (Segment.single tile1_0478)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0479) (Segment.single tile1_0480)) (Segment.append (Segment.single tile1_0481) (Segment.single tile1_0482))) (Segment.append (Segment.append (Segment.single tile1_0483) (Segment.single tile1_0484)) (Segment.append (Segment.single tile1_0485) (Segment.single tile1_0486)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0487) (Segment.single tile1_0488)) (Segment.append (Segment.single tile1_0489) (Segment.single tile1_0490))) (Segment.append (Segment.append (Segment.single tile1_0491) (Segment.single tile1_0492)) (Segment.append (Segment.single tile1_0493) (Segment.single tile1_0494)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0495) (Segment.single tile1_0496)) (Segment.append (Segment.single tile1_0497) (Segment.single tile1_0498))) (Segment.append (Segment.append (Segment.single tile1_0499) (Segment.single tile1_0500)) (Segment.append (Segment.single tile1_0501) (Segment.single tile1_0502))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_0503) (Segment.single tile1_0504)) (Segment.append (Segment.single tile1_0505) (Segment.single tile1_0506))) (Segment.append (Segment.append (Segment.single tile1_0507) (Segment.single tile1_0508)) (Segment.append (Segment.single tile1_0509) (Segment.single tile1_0510)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_0511) (Segment.single tile1_0512)) (Segment.append (Segment.single tile1_0513) (Segment.single tile1_0514))) (Segment.append (Segment.append (Segment.single tile1_0515) (Segment.single tile1_0516)) (Segment.append (Segment.single tile1_0517) (Segment.append (Segment.single tile1_0518) (Segment.single tile1_0519))))))))

end Wits.Gaussian.Reference.Rule.Block
