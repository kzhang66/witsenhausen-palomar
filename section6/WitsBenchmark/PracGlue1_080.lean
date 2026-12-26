/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_080_F
public import WitsBenchmark.PracSlice1_081_F
public import WitsBenchmark.PracSlice1_082_F
public import WitsBenchmark.PracSlice1_083_F
public import WitsBenchmark.PracSlice1_084_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_080 :
    Segment basis1 66560 entry1_080 70720 cut1_1105
      23478252878407336467308973163255973892024548239014371369273308680094
      91154201997624097797860591564687494650963608806880872235319622882132832405920214703649504024283426183813904136677872431339629557086932639090499787915892746430779238779368979417584006362519950813158744181945
      91100569465465389594267886032846814254989070944631626969624171223953903061082438265732560433620379658041609006534011275550565702278448702403604207243470991911888746023351409389271207910267440285516255581123 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1040) (Segment.single tile1_1041)) (Segment.append (Segment.single tile1_1042) (Segment.single tile1_1043))) (Segment.append (Segment.append (Segment.single tile1_1044) (Segment.single tile1_1045)) (Segment.append (Segment.single tile1_1046) (Segment.single tile1_1047)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1048) (Segment.single tile1_1049)) (Segment.append (Segment.single tile1_1050) (Segment.single tile1_1051))) (Segment.append (Segment.append (Segment.single tile1_1052) (Segment.single tile1_1053)) (Segment.append (Segment.single tile1_1054) (Segment.single tile1_1055))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1056) (Segment.single tile1_1057)) (Segment.append (Segment.single tile1_1058) (Segment.single tile1_1059))) (Segment.append (Segment.append (Segment.single tile1_1060) (Segment.single tile1_1061)) (Segment.append (Segment.single tile1_1062) (Segment.single tile1_1063)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1064) (Segment.single tile1_1065)) (Segment.append (Segment.single tile1_1066) (Segment.single tile1_1067))) (Segment.append (Segment.append (Segment.single tile1_1068) (Segment.single tile1_1069)) (Segment.append (Segment.single tile1_1070) (Segment.single tile1_1071)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1072) (Segment.single tile1_1073)) (Segment.append (Segment.single tile1_1074) (Segment.single tile1_1075))) (Segment.append (Segment.append (Segment.single tile1_1076) (Segment.single tile1_1077)) (Segment.append (Segment.single tile1_1078) (Segment.single tile1_1079)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1080) (Segment.single tile1_1081)) (Segment.append (Segment.single tile1_1082) (Segment.single tile1_1083))) (Segment.append (Segment.append (Segment.single tile1_1084) (Segment.single tile1_1085)) (Segment.append (Segment.single tile1_1086) (Segment.single tile1_1087))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1088) (Segment.single tile1_1089)) (Segment.append (Segment.single tile1_1090) (Segment.single tile1_1091))) (Segment.append (Segment.append (Segment.single tile1_1092) (Segment.single tile1_1093)) (Segment.append (Segment.single tile1_1094) (Segment.single tile1_1095)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1096) (Segment.single tile1_1097)) (Segment.append (Segment.single tile1_1098) (Segment.single tile1_1099))) (Segment.append (Segment.append (Segment.single tile1_1100) (Segment.single tile1_1101)) (Segment.append (Segment.single tile1_1102) (Segment.append (Segment.single tile1_1103) (Segment.single tile1_1104))))))))

end Wits.Gaussian.Reference.Rule.Block
