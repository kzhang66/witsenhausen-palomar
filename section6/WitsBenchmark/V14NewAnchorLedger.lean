/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracGlue1_030
public import WitsBenchmark.PracGlue1_035
public import WitsBenchmark.PracGlue1_040
public import WitsBenchmark.PracGlue1_045
public import WitsBenchmark.PracGlue1_050
public import WitsBenchmark.PracGlue1_055
public import WitsBenchmark.PracGlue1_060
public import WitsBenchmark.PracGlue1_065
public import WitsBenchmark.PracGlue1_070
public import WitsBenchmark.PracGlue1_075
public import WitsBenchmark.PracGlue1_080
public import WitsBenchmark.PracGlue1_085
public import WitsBenchmark.PracGlue1_090
public import WitsBenchmark.PracGlue1_095
public import WitsBenchmark.PracGlue1_100
public import WitsBenchmark.PracGlue1_105
public import WitsBenchmark.PracGlue1_110
public import WitsBenchmark.PracGlue1_115
public import WitsBenchmark.PracGlue1_120
public import WitsBenchmark.PracGlue1_125
public import WitsBenchmark.PracGlue1_130
public import WitsBenchmark.PracGlue1_135
public import WitsBenchmark.PracGlue1_140
public import WitsBenchmark.PracGlue1_145
public import WitsBenchmark.PracGlue1_150
public import WitsBenchmark.PracGlue1_155
public import WitsBenchmark.PracGlue1_160
public import WitsBenchmark.PracGlue1_165
public import WitsBenchmark.PracGlue1_170
public import WitsBenchmark.PracGlue1_175

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 64000
set_option Elab.async false

theorem interior_realized :
    Segment basis1 24960 (List.replicate 624 0) 149760 (List.replicate 624 0)
      112153378135346661545809081679447247719581754899552170744375027404393326
      36683641051343959529858292977907228926531053567701378661738613040890306711285193122741039100608512715133733458394675150416317111328335019075716407249733144344509947635670838408404479417659680235158818206366155
      36641790791693020998054190370433208033375003312746318696977750529573279946625667940055263352990500148195445039432709445489627807171342107737171602570120801096244227263029902373820127498389226059463183303078463 :=
  (Segment.append (Segment.append (Segment.append (Segment.append series1_030 (Segment.append series1_035 series1_040)) (Segment.append (Segment.append series1_045 series1_050) (Segment.append series1_055 series1_060))) (Segment.append (Segment.append (Segment.append series1_065 series1_070) (Segment.append series1_075 series1_080)) (Segment.append (Segment.append series1_085 series1_090) (Segment.append series1_095 series1_100)))) (Segment.append (Segment.append (Segment.append series1_105 (Segment.append series1_110 series1_115)) (Segment.append (Segment.append series1_120 series1_125) (Segment.append series1_130 series1_135))) (Segment.append (Segment.append (Segment.append series1_140 series1_145) (Segment.append series1_150 series1_155)) (Segment.append (Segment.append series1_160 series1_165) (Segment.append series1_170 series1_175)))))

end Wits.Gaussian.Reference.Rule.Block
