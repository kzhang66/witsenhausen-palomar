/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice0_080_F
public import WitsBenchmark.PracSlice0_081_F
public import WitsBenchmark.PracSlice0_082_F
public import WitsBenchmark.PracSlice0_083_F
public import WitsBenchmark.PracSlice0_084_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series0_080 :
    Segment basis0 66560 entry0_080 70720 cut0_1105
      23478252878406189954768626037819819116570181220412642145673271322879
      91154201997616014139948530546291582526356550476444484498994834579047599004203280856218165152700638498451496476066944789066965590425326764224140609409372388993201433971326188930422395666065005026287050944819
      91100569465457311025478344252645334069685055797996173368805394354784765278212798658244565695017804613429577961957709876932080197005423293910413803661854667682893901167175819430138857487944314586849901026142 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_1040) (Segment.single tile0_1041)) (Segment.append (Segment.single tile0_1042) (Segment.single tile0_1043))) (Segment.append (Segment.append (Segment.single tile0_1044) (Segment.single tile0_1045)) (Segment.append (Segment.single tile0_1046) (Segment.single tile0_1047)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_1048) (Segment.single tile0_1049)) (Segment.append (Segment.single tile0_1050) (Segment.single tile0_1051))) (Segment.append (Segment.append (Segment.single tile0_1052) (Segment.single tile0_1053)) (Segment.append (Segment.single tile0_1054) (Segment.single tile0_1055))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_1056) (Segment.single tile0_1057)) (Segment.append (Segment.single tile0_1058) (Segment.single tile0_1059))) (Segment.append (Segment.append (Segment.single tile0_1060) (Segment.single tile0_1061)) (Segment.append (Segment.single tile0_1062) (Segment.single tile0_1063)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_1064) (Segment.single tile0_1065)) (Segment.append (Segment.single tile0_1066) (Segment.single tile0_1067))) (Segment.append (Segment.append (Segment.single tile0_1068) (Segment.single tile0_1069)) (Segment.append (Segment.single tile0_1070) (Segment.single tile0_1071)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_1072) (Segment.single tile0_1073)) (Segment.append (Segment.single tile0_1074) (Segment.single tile0_1075))) (Segment.append (Segment.append (Segment.single tile0_1076) (Segment.single tile0_1077)) (Segment.append (Segment.single tile0_1078) (Segment.single tile0_1079)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_1080) (Segment.single tile0_1081)) (Segment.append (Segment.single tile0_1082) (Segment.single tile0_1083))) (Segment.append (Segment.append (Segment.single tile0_1084) (Segment.single tile0_1085)) (Segment.append (Segment.single tile0_1086) (Segment.single tile0_1087))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile0_1088) (Segment.single tile0_1089)) (Segment.append (Segment.single tile0_1090) (Segment.single tile0_1091))) (Segment.append (Segment.append (Segment.single tile0_1092) (Segment.single tile0_1093)) (Segment.append (Segment.single tile0_1094) (Segment.single tile0_1095)))) (Segment.append (Segment.append (Segment.append (Segment.single tile0_1096) (Segment.single tile0_1097)) (Segment.append (Segment.single tile0_1098) (Segment.single tile0_1099))) (Segment.append (Segment.append (Segment.single tile0_1100) (Segment.single tile0_1101)) (Segment.append (Segment.single tile0_1102) (Segment.append (Segment.single tile0_1103) (Segment.single tile0_1104))))))))

end Wits.Gaussian.Reference.Rule.Block
