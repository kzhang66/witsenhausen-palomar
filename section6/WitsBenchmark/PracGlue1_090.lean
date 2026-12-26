/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_090_F
public import WitsBenchmark.PracSlice1_091_F
public import WitsBenchmark.PracSlice1_092_F
public import WitsBenchmark.PracSlice1_093_F
public import WitsBenchmark.PracSlice1_094_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_090 :
    Segment basis1 74880 entry1_090 79040 cut1_1235
      2141810914481829578053767207527366020549867091763022944155146783468186
      1481498127366230213968620178661978782063189333362727895374830481176013091256720658446462353796785564966541642593279884591346545245930230347020668424137534594763031642654562678507276740516128875103991504858224
      1478916732219957673540948247511097313285089462120455557616400035003224933696087552639601281314735739877878954606201548309390485141752766174598997452744708526154741689766473268038264480704937425053582359506257 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1170) (Segment.single tile1_1171)) (Segment.append (Segment.single tile1_1172) (Segment.single tile1_1173))) (Segment.append (Segment.append (Segment.single tile1_1174) (Segment.single tile1_1175)) (Segment.append (Segment.single tile1_1176) (Segment.single tile1_1177)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1178) (Segment.single tile1_1179)) (Segment.append (Segment.single tile1_1180) (Segment.single tile1_1181))) (Segment.append (Segment.append (Segment.single tile1_1182) (Segment.single tile1_1183)) (Segment.append (Segment.single tile1_1184) (Segment.single tile1_1185))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1186) (Segment.single tile1_1187)) (Segment.append (Segment.single tile1_1188) (Segment.single tile1_1189))) (Segment.append (Segment.append (Segment.single tile1_1190) (Segment.single tile1_1191)) (Segment.append (Segment.single tile1_1192) (Segment.single tile1_1193)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1194) (Segment.single tile1_1195)) (Segment.append (Segment.single tile1_1196) (Segment.single tile1_1197))) (Segment.append (Segment.append (Segment.single tile1_1198) (Segment.single tile1_1199)) (Segment.append (Segment.single tile1_1200) (Segment.single tile1_1201)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1202) (Segment.single tile1_1203)) (Segment.append (Segment.single tile1_1204) (Segment.single tile1_1205))) (Segment.append (Segment.append (Segment.single tile1_1206) (Segment.single tile1_1207)) (Segment.append (Segment.single tile1_1208) (Segment.single tile1_1209)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1210) (Segment.single tile1_1211)) (Segment.append (Segment.single tile1_1212) (Segment.single tile1_1213))) (Segment.append (Segment.append (Segment.single tile1_1214) (Segment.single tile1_1215)) (Segment.append (Segment.single tile1_1216) (Segment.single tile1_1217))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1218) (Segment.single tile1_1219)) (Segment.append (Segment.single tile1_1220) (Segment.single tile1_1221))) (Segment.append (Segment.append (Segment.single tile1_1222) (Segment.single tile1_1223)) (Segment.append (Segment.single tile1_1224) (Segment.single tile1_1225)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1226) (Segment.single tile1_1227)) (Segment.append (Segment.single tile1_1228) (Segment.single tile1_1229))) (Segment.append (Segment.append (Segment.single tile1_1230) (Segment.single tile1_1231)) (Segment.append (Segment.single tile1_1232) (Segment.append (Segment.single tile1_1233) (Segment.single tile1_1234))))))))

end Wits.Gaussian.Reference.Rule.Block
