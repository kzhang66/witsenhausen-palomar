/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_095_F
public import WitsBenchmark.PracSlice1_096_F
public import WitsBenchmark.PracSlice1_097_F
public import WitsBenchmark.PracSlice1_098_F
public import WitsBenchmark.PracSlice1_099_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_095 :
    Segment basis1 79040 entry1_095 83200 cut1_1300
      23981172143134743785882767264370030075316762860394683993783285186743033
      11915825094871554102208689358191022944679514576361936888050389264477145374494494380798512975731486835103729811948778764821032822453173137685547489215453410518883544437070530361248973522577946117655471671483915
      11913906593846974240154740744293781488511979757583339413655320976457765646134986708577385021201857329879551703057956272768479797960616223051358390945199960581427056823069142320619115765105121101343081947822165 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1235) (Segment.single tile1_1236)) (Segment.append (Segment.single tile1_1237) (Segment.single tile1_1238))) (Segment.append (Segment.append (Segment.single tile1_1239) (Segment.single tile1_1240)) (Segment.append (Segment.single tile1_1241) (Segment.single tile1_1242)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1243) (Segment.single tile1_1244)) (Segment.append (Segment.single tile1_1245) (Segment.single tile1_1246))) (Segment.append (Segment.append (Segment.single tile1_1247) (Segment.single tile1_1248)) (Segment.append (Segment.single tile1_1249) (Segment.single tile1_1250))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1251) (Segment.single tile1_1252)) (Segment.append (Segment.single tile1_1253) (Segment.single tile1_1254))) (Segment.append (Segment.append (Segment.single tile1_1255) (Segment.single tile1_1256)) (Segment.append (Segment.single tile1_1257) (Segment.single tile1_1258)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1259) (Segment.single tile1_1260)) (Segment.append (Segment.single tile1_1261) (Segment.single tile1_1262))) (Segment.append (Segment.append (Segment.single tile1_1263) (Segment.single tile1_1264)) (Segment.append (Segment.single tile1_1265) (Segment.single tile1_1266)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1267) (Segment.single tile1_1268)) (Segment.append (Segment.single tile1_1269) (Segment.single tile1_1270))) (Segment.append (Segment.append (Segment.single tile1_1271) (Segment.single tile1_1272)) (Segment.append (Segment.single tile1_1273) (Segment.single tile1_1274)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1275) (Segment.single tile1_1276)) (Segment.append (Segment.single tile1_1277) (Segment.single tile1_1278))) (Segment.append (Segment.append (Segment.single tile1_1279) (Segment.single tile1_1280)) (Segment.append (Segment.single tile1_1281) (Segment.single tile1_1282))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1283) (Segment.single tile1_1284)) (Segment.append (Segment.single tile1_1285) (Segment.single tile1_1286))) (Segment.append (Segment.append (Segment.single tile1_1287) (Segment.single tile1_1288)) (Segment.append (Segment.single tile1_1289) (Segment.single tile1_1290)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1291) (Segment.single tile1_1292)) (Segment.append (Segment.single tile1_1293) (Segment.single tile1_1294))) (Segment.append (Segment.append (Segment.single tile1_1295) (Segment.single tile1_1296)) (Segment.append (Segment.single tile1_1297) (Segment.append (Segment.single tile1_1298) (Segment.single tile1_1299))))))))

end Wits.Gaussian.Reference.Rule.Block
