/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice0_035_F
public import WitsBenchmark.PracSlice0_036_F
public import WitsBenchmark.PracSlice0_037_F
public import WitsBenchmark.PracSlice0_038_F
public import WitsBenchmark.PracSlice0_039_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series0_035 :
    Segment basis0 29120 entry0_035 33280 cut0_0520
      2511412023153728032696967657302937010075808644547
      85228379124069301697595026510089491461970926723864817068360225127082885409361689566070098280395772688913750245377116970713967787832619836913249755174653474240033635893122343107472313472075
      85228370960760153249878416269060338682756536902972033384804722941402490304608853468724180440774095609175753567978916054090612120244348079276912733758623256601902042350197210446394875663261 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0455) (Segment.single tile0_0456)) (Segment.append (Segment.single tile0_0457) (Segment.single tile0_0458))) (Segment.append (Segment.append (Segment.single tile0_0459) (Segment.single tile0_0460)) (Segment.append (Segment.single tile0_0461) (Segment.single tile0_0462)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0463) (Segment.single tile0_0464)) (Segment.append (Segment.single tile0_0465) (Segment.single tile0_0466))) (Segment.append (Segment.append (Segment.single tile0_0467) (Segment.single tile0_0468)) (Segment.append (Segment.single tile0_0469) (Segment.single tile0_0470))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0471) (Segment.single tile0_0472)) (Segment.append (Segment.single tile0_0473) (Segment.single tile0_0474))) (Segment.append (Segment.append (Segment.single tile0_0475) (Segment.single tile0_0476)) (Segment.append (Segment.single tile0_0477) (Segment.single tile0_0478)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0479) (Segment.single tile0_0480)) (Segment.append (Segment.single tile0_0481) (Segment.single tile0_0482))) (Segment.append (Segment.append (Segment.single tile0_0483) (Segment.single tile0_0484)) (Segment.append (Segment.single tile0_0485) (Segment.single tile0_0486)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0487) (Segment.single tile0_0488)) (Segment.append (Segment.single tile0_0489) (Segment.single tile0_0490))) (Segment.append (Segment.append (Segment.single tile0_0491) (Segment.single tile0_0492)) (Segment.append (Segment.single tile0_0493) (Segment.single tile0_0494)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0495) (Segment.single tile0_0496)) (Segment.append (Segment.single tile0_0497) (Segment.single tile0_0498))) (Segment.append (Segment.append (Segment.single tile0_0499) (Segment.single tile0_0500)) (Segment.append (Segment.single tile0_0501) (Segment.single tile0_0502))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_0503) (Segment.single tile0_0504)) (Segment.append (Segment.single tile0_0505) (Segment.single tile0_0506))) (Segment.append (Segment.append (Segment.single tile0_0507) (Segment.single tile0_0508)) (Segment.append (Segment.single tile0_0509) (Segment.single tile0_0510)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_0511) (Segment.single tile0_0512)) (Segment.append (Segment.single tile0_0513) (Segment.single tile0_0514))) (Segment.append (Segment.append (Segment.single tile0_0515) (Segment.single tile0_0516)) (Segment.append (Segment.single tile0_0517) (Segment.append (Segment.single tile0_0518) (Segment.single tile0_0519))))))))

end Wits.Gaussian.Reference.Rule.Block
