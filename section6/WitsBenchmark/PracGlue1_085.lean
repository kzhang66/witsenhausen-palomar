/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_085_F
public import WitsBenchmark.PracSlice1_086_F
public import WitsBenchmark.PracSlice1_087_F
public import WitsBenchmark.PracSlice1_088_F
public import WitsBenchmark.PracSlice1_089_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_085 :
    Segment basis1 70720 entry1_085 74880 cut1_1170
      2278036378044809302550574836032917573401571893499551472237564543314424
      4654836360488291098188068907936341974962346598304855265491293663006839603405729010731574315960119571478177299651379654007976868547722659591250734993896505428170730065583651025382562416455112229514237700074800
      4654767608848235592256760248096914569315579201953935371224607221072977754539879056585984232721017474094796443489885978785451317538186602165869189154536158676185863187292444227078467788143492121051007837715291 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1105) (Segment.single tile1_1106)) (Segment.append (Segment.single tile1_1107) (Segment.single tile1_1108))) (Segment.append (Segment.append (Segment.single tile1_1109) (Segment.single tile1_1110)) (Segment.append (Segment.single tile1_1111) (Segment.single tile1_1112)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1113) (Segment.single tile1_1114)) (Segment.append (Segment.single tile1_1115) (Segment.single tile1_1116))) (Segment.append (Segment.append (Segment.single tile1_1117) (Segment.single tile1_1118)) (Segment.append (Segment.single tile1_1119) (Segment.single tile1_1120))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1121) (Segment.single tile1_1122)) (Segment.append (Segment.single tile1_1123) (Segment.single tile1_1124))) (Segment.append (Segment.append (Segment.single tile1_1125) (Segment.single tile1_1126)) (Segment.append (Segment.single tile1_1127) (Segment.single tile1_1128)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1129) (Segment.single tile1_1130)) (Segment.append (Segment.single tile1_1131) (Segment.single tile1_1132))) (Segment.append (Segment.append (Segment.single tile1_1133) (Segment.single tile1_1134)) (Segment.append (Segment.single tile1_1135) (Segment.single tile1_1136)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1137) (Segment.single tile1_1138)) (Segment.append (Segment.single tile1_1139) (Segment.single tile1_1140))) (Segment.append (Segment.append (Segment.single tile1_1141) (Segment.single tile1_1142)) (Segment.append (Segment.single tile1_1143) (Segment.single tile1_1144)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1145) (Segment.single tile1_1146)) (Segment.append (Segment.single tile1_1147) (Segment.single tile1_1148))) (Segment.append (Segment.append (Segment.single tile1_1149) (Segment.single tile1_1150)) (Segment.append (Segment.single tile1_1151) (Segment.single tile1_1152))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1153) (Segment.single tile1_1154)) (Segment.append (Segment.single tile1_1155) (Segment.single tile1_1156))) (Segment.append (Segment.append (Segment.single tile1_1157) (Segment.single tile1_1158)) (Segment.append (Segment.single tile1_1159) (Segment.single tile1_1160)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1161) (Segment.single tile1_1162)) (Segment.append (Segment.single tile1_1163) (Segment.single tile1_1164))) (Segment.append (Segment.append (Segment.single tile1_1165) (Segment.single tile1_1166)) (Segment.append (Segment.single tile1_1167) (Segment.append (Segment.single tile1_1168) (Segment.single tile1_1169))))))))

end Wits.Gaussian.Reference.Rule.Block
