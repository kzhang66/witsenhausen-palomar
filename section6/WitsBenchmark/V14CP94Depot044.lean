/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP94Depot040
public import WitsBenchmark.V14CP94Depot033_T

@[expose] public section

/- V14NewAtlasHitGreyT0Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planGreyT0V0 : Plan := ⟨97,24⟩
def hatGreyT0V0 : Strip := [(0,248081),
   (10,295595),
   (20,22407),
   (30,33917),
   (50,391616),
   (60,446835),
   (70,383386),
   (80,5388644),
   (90,3285344),
   (100,8465680),
   (110,638495),
   (120,504859),
   (130,671046),
   (140,839035),
   (150,1071441),
   (160,2005000),
   (180,3648619),
   (200,3560049),
   (220,4399951),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayGreyT0V0 : Gain.Fare.After.Paid planGreyT0V0 (98+1) hatGreyT0V0 := by decide +kernel
theorem checkTailGreyT0V0 : Tail planGreyT0V0 hatGreyT0V0 := by decide +kernel
def tipGreyT0V0 : Strip := [(0,17401),
   (2,34800),
   (4,34800),
   (6,34800),
   (8,34800),
   (10,34801),
   (12,34800),
   (14,34800),
   (16,34801),
   (18,34801),
   (20,34800),
   (22,34801),
   (24,34801),
   (26,34800),
   (28,34801),
   (30,34800),
   (32,34800),
   (34,34801),
   (36,48026),
   (38,469261),
   (66,312165),
   (70,383387),
   (80,5388644),
   (90,3285345),
   (100,8465681),
   (110,638495),
   (120,504860),
   (130,671046),
   (140,839035),
   (150,1071442),
   (160,2005000),
   (180,3648619),
   (200,3560049),
   (220,4399952),
   (240,4000000),
   (260,4000001),
   (280,4000001),
   (300,4000000)]
theorem checkDiscountGreyT0V0 : Gain.Fare.After.Discount planGreyT0V0 hatGreyT0V0 tipGreyT0V0 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasCheckGrey -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_787_HitGreyT0quotemint4523 : Quote := ⟨45,23,18,2144433998568735488,178045841273329889,655,372,62,146566112156880683008⟩
private theorem p94_787_localGreyT0V0_14275 (h : Good p94_787_HitGreyT0quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 14275 16950 97 98 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGreyT0V0 checkTailGreyT0V0 checkDiscountGreyT0V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_787_localGreyT0V0_16975 (h : Good p94_787_HitGreyT0quotemint4523) :
    Gain.Rapid.FareGrid.After.Clear 16975 20675 97 98 23 23 9000 :=
  Gain.Rapid.FareGrid.After.cover_discount checkPayGreyT0V0 checkTailGreyT0V0 checkDiscountGreyT0V0 h (by decide +kernel) (by decide +kernel)
theorem removeGreyT0V0 (hmint4523 : Good p94_787_HitGreyT0quotemint4523) : Block 7 21 97 98 23 23 := by
  refine Fence.use_block_bound (J:=101) (M:=9000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 16950 (by decide) (p94_787_localGreyT0V0_14275 hmint4523) ?_
  exact p94_787_localGreyT0V0_16975 hmint4523
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitLimeT0Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planLimeT0V0 : Plan := ⟨76,25⟩
def hatLimeT0V0 : Strip := [(0,265046),
   (10,253240),
   (20,1714),
   (30,26428),
   (40,390216),
   (50,448307),
   (60,1289919),
   (70,5885130),
   (80,2451825),
   (90,7985680),
   (100,602495),
   (110,542859),
   (120,663046),
   (130,869035),
   (140,1081913),
   (150,1327036),
   (160,2356111),
   (180,3975800),
   (200,3608400),
   (220,4375800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT0V0 : Gain.Fare.After.Paid planLimeT0V0 (82+1) hatLimeT0V0 := by decide +kernel
theorem checkTailLimeT0V0 : Tail planLimeT0V0 hatLimeT0V0 := by decide +kernel
def planLimeT0V1 : Plan := ⟨83,25⟩
def hatLimeT0V1 : Strip := [(0,264235),
   (10,253810),
   (20,1955),
   (30,8680),
   (40,232215),
   (50,503565),
   (60,421291),
   (70,5196408),
   (80,1677841),
   (90,9165209),
   (100,1734912),
   (110,435439),
   (120,681644),
   (130,730369),
   (140,1003682),
   (150,1445999),
   (160,2004746),
   (180,3978000),
   (200,3560050),
   (220,4399950),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT0V1 : Gain.Fare.After.Paid planLimeT0V1 (86+1) hatLimeT0V1 := by decide +kernel
theorem checkTailLimeT0V1 : Tail planLimeT0V1 hatLimeT0V1 := by decide +kernel
def planLimeT0V2 : Plan := ⟨87,25⟩
def hatLimeT0V2 : Strip := [(0,263772),
   (10,254134),
   (20,2094),
   (40,146740),
   (50,544165),
   (60,417293),
   (70,3764506),
   (80,3167296),
   (90,7095825),
   (100,3665680),
   (110,438055),
   (120,681644),
   (130,744119),
   (140,885091),
   (150,1409931),
   (160,1943655),
   (180,3916000),
   (200,3560050),
   (220,4399950),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT0V2 : Gain.Fare.After.Paid planLimeT0V2 (88+1) hatLimeT0V2 := by decide +kernel
theorem checkTailLimeT0V2 : Tail planLimeT0V2 hatLimeT0V2 := by decide +kernel
def planLimeT0V3 : Plan := ⟨89,25⟩
def hatLimeT0V3 : Strip := [(0,263540),
   (10,254298),
   (20,30544),
   (30,11618),
   (40,77628),
   (50,562146),
   (60,411218),
   (70,2919079),
   (80,4029929),
   (90,6063825),
   (100,4625680),
   (110,442055),
   (120,681644),
   (130,752119),
   (140,830579),
   (150,1378955),
   (160,1935143),
   (180,3870000),
   (200,3560050),
   (220,4399950),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT0V3 : Gain.Fare.After.Paid planLimeT0V3 (91+1) hatLimeT0V3 := by decide +kernel
theorem checkTailLimeT0V3 : Tail planLimeT0V3 hatLimeT0V3 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitLimeT1Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planLimeT1V0 : Plan := ⟨92,25⟩
def hatLimeT1V0 : Strip := [(0,263193),
   (10,318154),
   (20,18653),
   (40,20420),
   (50,541922),
   (60,407604),
   (70,1623031),
   (80,5367023),
   (90,4515825),
   (100,6065680),
   (110,458495),
   (120,694859),
   (130,706369),
   (140,838389),
   (150,1240167),
   (160,1968695),
   (180,3791521),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT1V0 : Gain.Fare.After.Paid planLimeT1V0 (97+1) hatLimeT1V0 := by decide +kernel
theorem checkTailLimeT1V0 : Tail planLimeT1V0 hatLimeT1V0 := by decide +kernel
def planLimeT1V1 : Plan := ⟨98,25⟩
def hatLimeT1V1 : Strip := [(0,262498),
   (10,343587),
   (20,33915),
   (40,19017),
   (50,358320),
   (60,485295),
   (70,401084),
   (80,5459224),
   (90,2689074),
   (100,8802319),
   (110,744650),
   (120,467876),
   (130,679046),
   (140,809035),
   (150,1064200),
   (160,2002661),
   (180,3618199),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT1V1 : Gain.Fare.After.Paid planLimeT1V1 (104+1) hatLimeT1V1 := by decide +kernel
theorem checkTailLimeT1V1 : Tail planLimeT1V1 hatLimeT1V1 := by decide +kernel
def planLimeT1V2 : Plan := ⟨76,25⟩
def hatLimeT1V2 : Strip := [(0,265046),
   (10,253240),
   (20,28222),
   (30,13492),
   (40,401509),
   (50,453101),
   (60,1165656),
   (70,5979734),
   (80,2451825),
   (90,7985680),
   (100,602495),
   (110,542859),
   (120,663046),
   (130,869035),
   (140,1081913),
   (150,1327036),
   (160,2356111),
   (180,3975800),
   (200,3608400),
   (220,4375800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT1V2 : Gain.Fare.After.Paid planLimeT1V2 (83+1) hatLimeT1V2 := by decide +kernel
theorem checkTailLimeT1V2 : Tail planLimeT1V2 hatLimeT1V2 := by decide +kernel
def planLimeT1V3 : Plan := ⟨84,25⟩
def hatLimeT1V3 : Strip := [(0,264119),
   (10,318210),
   (20,17671),
   (30,24192),
   (40,173152),
   (50,502494),
   (60,412163),
   (70,4406401),
   (80,2441598),
   (90,8643825),
   (100,2225680),
   (110,432055),
   (120,681644),
   (130,732119),
   (140,975091),
   (150,1439931),
   (160,1983455),
   (180,3966200),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT1V3 : Gain.Fare.After.Paid planLimeT1V3 (93+1) hatLimeT1V3 := by decide +kernel
theorem checkTailLimeT1V3 : Tail planLimeT1V3 hatLimeT1V3 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitLimeT2Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planLimeT2V0 : Plan := ⟨94,25⟩
def hatLimeT2V0 : Strip := [(0,262961),
   (10,318141),
   (20,18898),
   (30,5937),
   (40,34063),
   (50,460807),
   (60,425307),
   (70,895190),
   (80,6138696),
   (90,3483825),
   (100,7025680),
   (110,530495),
   (120,618859),
   (130,663729),
   (140,895669),
   (150,1132655),
   (160,1993003),
   (180,3736085),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT2V0 : Gain.Fare.After.Paid planLimeT2V0 (99+1) hatLimeT2V0 := by decide +kernel
theorem checkTailLimeT2V0 : Tail planLimeT2V0 hatLimeT2V0 := by decide +kernel
def planLimeT2V1 : Plan := ⟨100,25⟩
def hatLimeT2V1 : Strip := [(0,262266),
   (10,318100),
   (20,53002),
   (30,6632),
   (50,304296),
   (60,518887),
   (70,399760),
   (80,4852860),
   (90,2558841),
   (100,9301921),
   (110,973556),
   (120,447439),
   (130,681644),
   (140,756953),
   (150,1059368),
   (160,1988475),
   (180,3556000),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT2V1 : Gain.Fare.After.Paid planLimeT2V1 (104+1) hatLimeT2V1 := by decide +kernel
theorem checkTailLimeT2V1 : Tail planLimeT2V1 hatLimeT2V1 := by decide +kernel
def planLimeT2V2 : Plan := ⟨105,25⟩
def hatLimeT2V2 : Strip := [(0,261687),
   (10,364094),
   (20,54219),
   (50,169890),
   (60,540775),
   (70,387430),
   (80,2888012),
   (90,3893893),
   (100,8127825),
   (110,2705680),
   (120,434055),
   (130,681644),
   (140,736119),
   (150,945091),
   (160,1937759),
   (180,3411827),
   (200,3703600),
   (220,4112849),
   (240,4143551),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT2V2 : Gain.Fare.After.Paid planLimeT2V2 (111+1) hatLimeT2V2 := by decide +kernel
theorem checkTailLimeT2V2 : Tail planLimeT2V2 hatLimeT2V2 := by decide +kernel
def planLimeT2V3 : Plan := ⟨112,25⟩
def hatLimeT2V3 : Strip := [(0,260877),
   (10,391417),
   (20,107706),
   (50,18989),
   (60,538571),
   (70,403775),
   (80,379612),
   (90,5977276),
   (100,4997602),
   (110,6065680),
   (120,458495),
   (130,694859),
   (140,706369),
   (150,838389),
   (160,1828754),
   (180,3171629),
   (200,3911800),
   (220,3696400),
   (240,4351800),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT2V3 : Gain.Fare.After.Paid planLimeT2V3 (121+1) hatLimeT2V3 := by decide +kernel
theorem checkTailLimeT2V3 : Tail planLimeT2V3 hatLimeT2V3 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitLimeT3Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planLimeT3V0 : Plan := ⟨122,25⟩
def hatLimeT3V0 : Strip := [(0,259719),
   (10,395387),
   (20,155429),
   (30,29465),
   (60,194153),
   (70,555369),
   (80,358817),
   (90,2164512),
   (100,4533793),
   (110,9513921),
   (120,1329556),
   (130,439439),
   (140,681644),
   (150,734369),
   (160,1749682),
   (180,2757545),
   (200,3987200),
   (220,3519999),
   (240,4440001),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT3V0 : Gain.Fare.After.Paid planLimeT3V0 (132+1) hatLimeT3V0 := by decide +kernel
theorem checkTailLimeT3V0 : Tail planLimeT3V0 hatLimeT3V0 := by decide +kernel
def planLimeT3V1 : Plan := ⟨133,25⟩
def hatLimeT3V1 : Strip := [(0,258445),
   (10,392536),
   (20,284375),
   (30,24644),
   (60,29058),
   (70,436877),
   (80,431481),
   (90,340430),
   (100,3411342),
   (110,6950637),
   (120,6545680),
   (130,494495),
   (140,656859),
   (150,684369),
   (160,1460304),
   (180,2574316),
   (200,3764152),
   (220,3520049),
   (240,4439951),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT3V1 : Gain.Fare.After.Paid planLimeT3V1 (148+1) hatLimeT3V1 := by decide +kernel
theorem checkTailLimeT3V1 : Tail planLimeT3V1 hatLimeT3V1 := by decide +kernel
def planLimeT3V2 : Plan := ⟨149,25⟩
def hatLimeT3V2 : Strip := [(0,256598),
   (10,385566),
   (20,264834),
   (30,53002),
   (70,8000),
   (80,648006),
   (90,360022),
   (100,330017),
   (110,3730341),
   (120,8587439),
   (130,4625680),
   (140,442055),
   (150,681644),
   (160,1167409),
   (180,2326815),
   (200,3272572),
   (220,3837600),
   (240,3804850),
   (260,4317550),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT3V2 : Gain.Fare.After.Paid planLimeT3V2 (157+1) hatLimeT3V2 := by decide +kernel
theorem checkTailLimeT3V2 : Tail planLimeT3V2 hatLimeT3V2 := by decide +kernel
def planLimeT3V3 : Plan := ⟨158,25⟩
def hatLimeT3V3 : Strip := [(0,255815),
   (10,381778),
   (20,331052),
   (30,151355),
   (70,6347),
   (80,267782),
   (90,553561),
   (100,304364),
   (110,309786),
   (120,6580286),
   (130,9712207),
   (140,744650),
   (150,467876),
   (160,1083564),
   (180,2160948),
   (200,2928629),
   (220,3992800),
   (240,3494399),
   (260,4472801),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT3V3 : Gain.Fare.After.Paid planLimeT3V3 (174+1) hatLimeT3V3 := by decide +kernel
theorem checkTailLimeT3V3 : Tail planLimeT3V3 hatLimeT3V3 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitLimeT4Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planLimeT4V0 : Plan := ⟨175,25⟩
def hatLimeT4V0 : Strip := [(0,254335),
   (10,374624),
   (20,315468),
   (30,95573),
   (50,24519),
   (60,15481),
   (90,415790),
   (100,559430),
   (110,295360),
   (120,304228),
   (130,8136604),
   (140,8242093),
   (150,566495),
   (160,908915),
   (180,1773994),
   (200,2549690),
   (220,3707401),
   (240,3480050),
   (260,4479950),
   (280,4000000),
   (300,4000000)]
theorem checkPayLimeT4V0 : Gain.Fare.After.Paid planLimeT4V0 (180+1) hatLimeT4V0 := by decide +kernel
theorem checkTailLimeT4V0 : Tail planLimeT4V0 hatLimeT4V0 := by decide +kernel
def planLimeT4V1 : Plan := ⟨181,25⟩
def hatLimeT4V1 : Strip := [(0,253813),
   (10,372098),
   (20,318449),
   (30,135640),
   (40,32876),
   (50,7124),
   (90,167200),
   (100,743342),
   (110,285971),
   (120,292157),
   (130,3088314),
   (140,12671581),
   (150,1151556),
   (160,784261),
   (180,1603646),
   (200,2507985),
   (220,3523987),
   (240,3529600),
   (260,4380850),
   (280,4049550),
   (300,4000000)]
theorem checkPayLimeT4V1 : Gain.Fare.After.Paid planLimeT4V1 (187+1) hatLimeT4V1 := by decide +kernel
theorem checkTailLimeT4V1 : Tail planLimeT4V1 hatLimeT4V1 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasCheckLime -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_793_HitLimeT0quotefare24 : Quote := ⟨42,24,37,991512493961888384,242057117918589581,713,335,73,58118068441884729344⟩
private theorem p94_793_localLimeT0V0_12325 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 12325 12725 76 82 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V0 checkTailLimeT0V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V0_12750 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 12750 13400 76 82 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V0 checkTailLimeT0V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V0_13425 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13425 14450 76 82 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V0 checkTailLimeT0V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V0_14475 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14475 16025 76 82 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V0 checkTailLimeT0V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V0_16050 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16050 16925 76 82 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V0 checkTailLimeT0V0 h (by decide +kernel) (by decide +kernel)
theorem removeLimeT0V0 (hfare24 : Good p94_793_HitLimeT0quotefare24) : Block 0 6 76 82 24 24 := by
  refine Fence.use_block_bound (J:=93) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12725 (by decide) (p94_793_localLimeT0V0_12325 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 13400 (by decide) (p94_793_localLimeT0V0_12750 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 14450 (by decide) (p94_793_localLimeT0V0_13425 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16025 (by decide) (p94_793_localLimeT0V0_14475 hfare24) ?_
  exact p94_793_localLimeT0V0_16050 hfare24
private theorem p94_793_localLimeT0V1_12450 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 12450 12700 83 86 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V1 checkTailLimeT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V1_12725 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 12725 13100 83 86 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V1 checkTailLimeT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V1_13125 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13125 13650 83 86 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V1 checkTailLimeT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V1_13675 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13675 14400 83 86 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V1 checkTailLimeT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V1_14425 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14425 15350 83 86 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V1 checkTailLimeT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V1_15375 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15375 16500 83 86 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V1 checkTailLimeT0V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V1_16525 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16525 16925 83 86 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V1 checkTailLimeT0V1 h (by decide +kernel) (by decide +kernel)
theorem removeLimeT0V1 (hfare24 : Good p94_793_HitLimeT0quotefare24) : Block 0 6 83 86 24 24 := by
  refine Fence.use_block_bound (J:=98) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12700 (by decide) (p94_793_localLimeT0V1_12450 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 13100 (by decide) (p94_793_localLimeT0V1_12725 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 13650 (by decide) (p94_793_localLimeT0V1_13125 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 14400 (by decide) (p94_793_localLimeT0V1_13675 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15350 (by decide) (p94_793_localLimeT0V1_14425 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16500 (by decide) (p94_793_localLimeT0V1_15375 hfare24) ?_
  exact p94_793_localLimeT0V1_16525 hfare24
private theorem p94_793_localLimeT0V2_12525 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 12525 12700 87 88 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V2 checkTailLimeT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V2_12725 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 12725 12950 87 88 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V2 checkTailLimeT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V2_12975 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 12975 13275 87 88 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V2 checkTailLimeT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V2_13300 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13300 13700 87 88 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V2 checkTailLimeT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V2_13725 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 13725 14225 87 88 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V2 checkTailLimeT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V2_14250 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14250 14850 87 88 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V2 checkTailLimeT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V2_14875 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14875 15575 87 88 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V2 checkTailLimeT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V2_15600 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15600 16375 87 88 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V2 checkTailLimeT0V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V2_16400 (h : Good p94_793_HitLimeT0quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16400 16925 87 88 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V2 checkTailLimeT0V2 h (by decide +kernel) (by decide +kernel)
theorem removeLimeT0V2 (hfare24 : Good p94_793_HitLimeT0quotefare24) : Block 0 6 87 88 24 24 := by
  refine Fence.use_block_bound (J:=101) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12700 (by decide) (p94_793_localLimeT0V2_12525 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 12950 (by decide) (p94_793_localLimeT0V2_12725 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 13275 (by decide) (p94_793_localLimeT0V2_12975 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 13700 (by decide) (p94_793_localLimeT0V2_13300 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 14225 (by decide) (p94_793_localLimeT0V2_13725 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 14850 (by decide) (p94_793_localLimeT0V2_14250 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 15575 (by decide) (p94_793_localLimeT0V2_14875 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16375 (by decide) (p94_793_localLimeT0V2_15600 hfare24) ?_
  exact p94_793_localLimeT0V2_16400 hfare24
def p94_793_HitLimeT0quoteafterQ4324 : Quote := ⟨43,24,36,991512493961888384,231034883523668304,702,339,71,64230399056680034304⟩
private theorem p94_793_localLimeT0V3_12575 (h : Good p94_793_HitLimeT0quoteafterQ4324) :
    Gain.Rapid.FareGrid.After.Clear 12575 12975 89 91 24 24 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V3 checkTailLimeT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V3_13000 (h : Good p94_793_HitLimeT0quoteafterQ4324) :
    Gain.Rapid.FareGrid.After.Clear 13000 13550 89 91 24 24 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V3 checkTailLimeT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V3_13575 (h : Good p94_793_HitLimeT0quoteafterQ4324) :
    Gain.Rapid.FareGrid.After.Clear 13575 14300 89 91 24 24 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V3 checkTailLimeT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V3_14325 (h : Good p94_793_HitLimeT0quoteafterQ4324) :
    Gain.Rapid.FareGrid.After.Clear 14325 15225 89 91 24 24 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V3 checkTailLimeT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V3_15250 (h : Good p94_793_HitLimeT0quoteafterQ4324) :
    Gain.Rapid.FareGrid.After.Clear 15250 16275 89 91 24 24 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V3 checkTailLimeT0V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT0V3_16300 (h : Good p94_793_HitLimeT0quoteafterQ4324) :
    Gain.Rapid.FareGrid.After.Clear 16300 16925 89 91 24 24 8600 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT0V3 checkTailLimeT0V3 h (by decide +kernel) (by decide +kernel)
theorem removeLimeT0V3 (hafterQ4324 : Good p94_793_HitLimeT0quoteafterQ4324) : Block 0 6 89 91 24 24 := by
  refine Fence.use_block_bound (J:=103) (M:=8600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12975 (by decide) (p94_793_localLimeT0V3_12575 hafterQ4324) ?_
  refine Gain.Rapid.FareGrid.After.partition 13550 (by decide) (p94_793_localLimeT0V3_13000 hafterQ4324) ?_
  refine Gain.Rapid.FareGrid.After.partition 14300 (by decide) (p94_793_localLimeT0V3_13575 hafterQ4324) ?_
  refine Gain.Rapid.FareGrid.After.partition 15225 (by decide) (p94_793_localLimeT0V3_14325 hafterQ4324) ?_
  refine Gain.Rapid.FareGrid.After.partition 16275 (by decide) (p94_793_localLimeT0V3_15250 hafterQ4324) ?_
  exact p94_793_localLimeT0V3_16300 hafterQ4324
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_793_HitLimeT1quoteafterQ4424 : Quote := ⟨44,24,29,1337388945343942400,219754534217085934,686,349,68,82473464912770514944⟩
private theorem p94_793_localLimeT1V0_12650 (h : Good p94_793_HitLimeT1quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 12650 12900 92 97 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V0 checkTailLimeT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT1V0_12925 (h : Good p94_793_HitLimeT1quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 12925 13325 92 97 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V0 checkTailLimeT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT1V0_13350 (h : Good p94_793_HitLimeT1quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 13350 14000 92 97 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V0 checkTailLimeT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT1V0_14025 (h : Good p94_793_HitLimeT1quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 14025 15025 92 97 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V0 checkTailLimeT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT1V0_15050 (h : Good p94_793_HitLimeT1quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 15050 16500 92 97 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V0 checkTailLimeT1V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT1V0_16525 (h : Good p94_793_HitLimeT1quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 16525 16925 92 97 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V0 checkTailLimeT1V0 h (by decide +kernel) (by decide +kernel)
theorem removeLimeT1V0 (hafterQ4424 : Good p94_793_HitLimeT1quoteafterQ4424) : Block 0 6 92 97 24 24 := by
  refine Fence.use_block_bound (J:=106) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 12900 (by decide) (p94_793_localLimeT1V0_12650 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 13325 (by decide) (p94_793_localLimeT1V0_12925 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 14000 (by decide) (p94_793_localLimeT1V0_13350 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 15025 (by decide) (p94_793_localLimeT1V0_14025 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 16500 (by decide) (p94_793_localLimeT1V0_15050 hafterQ4424) ?_
  exact p94_793_localLimeT1V0_16525 hafterQ4424
def p94_793_HitLimeT1quotemint4726 : Quote := ⟨47,26,21,1798557547186681344,198736280154418085,653,372,62,146566112156880683008⟩
private theorem p94_793_localLimeT1V1_12775 (h : Good p94_793_HitLimeT1quotemint4726) :
    Gain.Rapid.FareGrid.After.Clear 12775 13400 98 104 24 24 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V1 checkTailLimeT1V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT1V1_13425 (h : Good p94_793_HitLimeT1quotemint4726) :
    Gain.Rapid.FareGrid.After.Clear 13425 14750 98 104 24 24 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V1 checkTailLimeT1V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT1V1_14775 (h : Good p94_793_HitLimeT1quotemint4726) :
    Gain.Rapid.FareGrid.After.Clear 14775 16925 98 104 24 24 9400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V1 checkTailLimeT1V1 h (by decide +kernel) (by decide +kernel)
theorem removeLimeT1V1 (hmint4726 : Good p94_793_HitLimeT1quotemint4726) : Block 0 6 98 104 24 24 := by
  refine Fence.use_block_bound (J:=111) (M:=9400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13400 (by decide) (p94_793_localLimeT1V1_12775 hmint4726) ?_
  refine Gain.Rapid.FareGrid.After.partition 14750 (by decide) (p94_793_localLimeT1V1_13425 hmint4726) ?_
  exact p94_793_localLimeT1V1_14775 hmint4726
def p94_793_HitLimeT1quotefare24 : Quote := ⟨42,24,37,991512493961888384,242057117918589581,713,335,73,58118068441884729344⟩
private theorem p94_793_localLimeT1V2_14275 (h : Good p94_793_HitLimeT1quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 14275 15325 76 83 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V2 checkTailLimeT1V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT1V2_15350 (h : Good p94_793_HitLimeT1quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 15350 16800 76 83 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V2 checkTailLimeT1V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT1V2_16825 (h : Good p94_793_HitLimeT1quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 16825 18650 76 83 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V2 checkTailLimeT1V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT1V2_18675 (h : Good p94_793_HitLimeT1quotefare24) :
    Gain.Rapid.FareGrid.After.Clear 18675 20675 76 83 24 24 8400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V2 checkTailLimeT1V2 h (by decide +kernel) (by decide +kernel)
theorem removeLimeT1V2 (hfare24 : Good p94_793_HitLimeT1quotefare24) : Block 7 21 76 83 24 24 := by
  refine Fence.use_block_bound (J:=101) (M:=8400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15325 (by decide) (p94_793_localLimeT1V2_14275 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 16800 (by decide) (p94_793_localLimeT1V2_15350 hfare24) ?_
  refine Gain.Rapid.FareGrid.After.partition 18650 (by decide) (p94_793_localLimeT1V2_16825 hfare24) ?_
  exact p94_793_localLimeT1V2_18675 hfare24
private theorem p94_793_localLimeT1V3_14275 (h : Good p94_793_HitLimeT1quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 14275 15725 84 93 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V3 checkTailLimeT1V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT1V3_15750 (h : Good p94_793_HitLimeT1quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 15750 18150 84 93 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V3 checkTailLimeT1V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT1V3_18175 (h : Good p94_793_HitLimeT1quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 18175 20675 84 93 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT1V3 checkTailLimeT1V3 h (by decide +kernel) (by decide +kernel)
theorem removeLimeT1V3 (hafterQ4424 : Good p94_793_HitLimeT1quoteafterQ4424) : Block 7 21 84 93 24 24 := by
  refine Fence.use_block_bound (J:=101) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15725 (by decide) (p94_793_localLimeT1V3_14275 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 18150 (by decide) (p94_793_localLimeT1V3_15750 hafterQ4424) ?_
  exact p94_793_localLimeT1V3_18175 hafterQ4424
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_793_HitLimeT2quoteafterQ4424 : Quote := ⟨44,24,29,1337388945343942400,219754534217085934,686,349,68,82473464912770514944⟩
private theorem p94_793_localLimeT2V0_14275 (h : Good p94_793_HitLimeT2quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 14275 14925 94 99 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V0 checkTailLimeT2V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT2V0_14950 (h : Good p94_793_HitLimeT2quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 14950 15825 94 99 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V0 checkTailLimeT2V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT2V0_15850 (h : Good p94_793_HitLimeT2quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 15850 16950 94 99 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V0 checkTailLimeT2V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT2V0_16975 (h : Good p94_793_HitLimeT2quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 16975 18250 94 99 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V0 checkTailLimeT2V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT2V0_18275 (h : Good p94_793_HitLimeT2quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 18275 19600 94 99 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V0 checkTailLimeT2V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT2V0_19625 (h : Good p94_793_HitLimeT2quoteafterQ4424) :
    Gain.Rapid.FareGrid.After.Clear 19625 20675 94 99 24 24 8800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V0 checkTailLimeT2V0 h (by decide +kernel) (by decide +kernel)
theorem removeLimeT2V0 (hafterQ4424 : Good p94_793_HitLimeT2quoteafterQ4424) : Block 7 21 94 99 24 24 := by
  refine Fence.use_block_bound (J:=101) (M:=8800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14925 (by decide) (p94_793_localLimeT2V0_14275 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 15825 (by decide) (p94_793_localLimeT2V0_14950 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 16950 (by decide) (p94_793_localLimeT2V0_15850 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 18250 (by decide) (p94_793_localLimeT2V0_16975 hafterQ4424) ?_
  refine Gain.Rapid.FareGrid.After.partition 19600 (by decide) (p94_793_localLimeT2V0_18275 hafterQ4424) ?_
  exact p94_793_localLimeT2V0_19625 hafterQ4424
def p94_793_HitLimeT2quotemint4626 : Quote := ⟨46,26,19,2029141848108050688,195363546575583991,664,366,64,126150621807055863808⟩
private theorem p94_793_localLimeT2V1_14325 (h : Good p94_793_HitLimeT2quotemint4626) :
    Gain.Rapid.FareGrid.After.Clear 14325 15425 100 104 24 24 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V1 checkTailLimeT2V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT2V1_15450 (h : Good p94_793_HitLimeT2quotemint4626) :
    Gain.Rapid.FareGrid.After.Clear 15450 17625 100 104 24 24 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V1 checkTailLimeT2V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT2V1_17650 (h : Good p94_793_HitLimeT2quotemint4626) :
    Gain.Rapid.FareGrid.After.Clear 17650 20675 100 104 24 24 9200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V1 checkTailLimeT2V1 h (by decide +kernel) (by decide +kernel)
theorem removeLimeT2V1 (hmint4626 : Good p94_793_HitLimeT2quotemint4626) : Block 7 21 100 104 24 24 := by
  refine Fence.use_block_bound (J:=103) (M:=9200) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15425 (by decide) (p94_793_localLimeT2V1_14325 hmint4626) ?_
  refine Gain.Rapid.FareGrid.After.partition 17625 (by decide) (p94_793_localLimeT2V1_15450 hmint4626) ?_
  exact p94_793_localLimeT2V1_17650 hmint4626
def p94_793_HitLimeT2quotemint4826 : Quote := ⟨48,26,21,1798557547186681344,180971997999440324,652,367,62,129344140002308390912⟩
private theorem p94_793_localLimeT2V2_12700 (h : Good p94_793_HitLimeT2quotemint4826) :
    Gain.Rapid.FareGrid.After.Clear 12700 13150 105 111 24 24 9600 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V2 checkTailLimeT2V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT2V2_13175 (h : Good p94_793_HitLimeT2quotemint4826) :
    Gain.Rapid.FareGrid.After.Clear 13175 14050 105 111 24 24 9600 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V2 checkTailLimeT2V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT2V2_14075 (h : Good p94_793_HitLimeT2quotemint4826) :
    Gain.Rapid.FareGrid.After.Clear 14075 15725 105 111 24 24 9600 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V2 checkTailLimeT2V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT2V2_15750 (h : Good p94_793_HitLimeT2quotemint4826) :
    Gain.Rapid.FareGrid.After.Clear 15750 18675 105 111 24 24 9600 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V2 checkTailLimeT2V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT2V2_18700 (h : Good p94_793_HitLimeT2quotemint4826) :
    Gain.Rapid.FareGrid.After.Clear 18700 20675 105 111 24 24 9600 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V2 checkTailLimeT2V2 h (by decide +kernel) (by decide +kernel)
theorem removeLimeT2V2 (hmint4826 : Good p94_793_HitLimeT2quotemint4826) : Block 0 21 105 111 24 24 := by
  refine Fence.use_block_bound (J:=108) (M:=9600) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13150 (by decide) (p94_793_localLimeT2V2_12700 hmint4826) ?_
  refine Gain.Rapid.FareGrid.After.partition 14050 (by decide) (p94_793_localLimeT2V2_13175 hmint4826) ?_
  refine Gain.Rapid.FareGrid.After.partition 15725 (by decide) (p94_793_localLimeT2V2_14075 hmint4826) ?_
  refine Gain.Rapid.FareGrid.After.partition 18675 (by decide) (p94_793_localLimeT2V2_15750 hmint4826) ?_
  exact p94_793_localLimeT2V2_18700 hmint4826
def p94_793_HitLimeT2quotemint5126 : Quote := ⟨51,26,16,2144433998568735488,157020086026341645,630,377,58,166081163262603788288⟩
private theorem p94_793_localLimeT2V3_12875 (h : Good p94_793_HitLimeT2quotemint5126) :
    Gain.Rapid.FareGrid.After.Clear 12875 13100 112 121 24 24 10200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V3 checkTailLimeT2V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT2V3_13125 (h : Good p94_793_HitLimeT2quotemint5126) :
    Gain.Rapid.FareGrid.After.Clear 13125 13675 112 121 24 24 10200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V3 checkTailLimeT2V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT2V3_13700 (h : Good p94_793_HitLimeT2quotemint5126) :
    Gain.Rapid.FareGrid.After.Clear 13700 14925 112 121 24 24 10200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V3 checkTailLimeT2V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT2V3_14950 (h : Good p94_793_HitLimeT2quotemint5126) :
    Gain.Rapid.FareGrid.After.Clear 14950 17675 112 121 24 24 10200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V3 checkTailLimeT2V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT2V3_17700 (h : Good p94_793_HitLimeT2quotemint5126) :
    Gain.Rapid.FareGrid.After.Clear 17700 20675 112 121 24 24 10200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT2V3 checkTailLimeT2V3 h (by decide +kernel) (by decide +kernel)
theorem removeLimeT2V3 (hmint5126 : Good p94_793_HitLimeT2quotemint5126) : Block 0 21 112 121 24 24 := by
  refine Fence.use_block_bound (J:=115) (M:=10200) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13100 (by decide) (p94_793_localLimeT2V3_12875 hmint5126) ?_
  refine Gain.Rapid.FareGrid.After.partition 13675 (by decide) (p94_793_localLimeT2V3_13125 hmint5126) ?_
  refine Gain.Rapid.FareGrid.After.partition 14925 (by decide) (p94_793_localLimeT2V3_13700 hmint5126) ?_
  refine Gain.Rapid.FareGrid.After.partition 17675 (by decide) (p94_793_localLimeT2V3_14950 hmint5126) ?_
  exact p94_793_localLimeT2V3_17700 hmint5126
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_793_HitLimeT3quotemint5326 : Quote := ⟨53,26,17,2029141848108050688,138316102296023400,628,367,58,129344140002308390912⟩
private theorem p94_793_localLimeT3V0_13125 (h : Good p94_793_HitLimeT3quotemint5326) :
    Gain.Rapid.FareGrid.After.Clear 13125 13525 122 132 24 24 11000 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V0 checkTailLimeT3V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT3V0_13550 (h : Good p94_793_HitLimeT3quotemint5326) :
    Gain.Rapid.FareGrid.After.Clear 13550 14300 122 132 24 24 11000 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V0 checkTailLimeT3V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT3V0_14325 (h : Good p94_793_HitLimeT3quotemint5326) :
    Gain.Rapid.FareGrid.After.Clear 14325 15650 122 132 24 24 11000 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V0 checkTailLimeT3V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT3V0_15675 (h : Good p94_793_HitLimeT3quotemint5326) :
    Gain.Rapid.FareGrid.After.Clear 15675 17925 122 132 24 24 11000 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V0 checkTailLimeT3V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT3V0_17950 (h : Good p94_793_HitLimeT3quotemint5326) :
    Gain.Rapid.FareGrid.After.Clear 17950 20675 122 132 24 24 11000 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V0 checkTailLimeT3V0 h (by decide +kernel) (by decide +kernel)
theorem removeLimeT3V0 (hmint5326 : Good p94_793_HitLimeT3quotemint5326) : Block 0 21 122 132 24 24 := by
  refine Fence.use_block_bound (J:=125) (M:=11000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 13525 (by decide) (p94_793_localLimeT3V0_13125 hmint5326) ?_
  refine Gain.Rapid.FareGrid.After.partition 14300 (by decide) (p94_793_localLimeT3V0_13550 hmint5326) ?_
  refine Gain.Rapid.FareGrid.After.partition 15650 (by decide) (p94_793_localLimeT3V0_14325 hmint5326) ?_
  refine Gain.Rapid.FareGrid.After.partition 17925 (by decide) (p94_793_localLimeT3V0_15675 hmint5326) ?_
  exact p94_793_localLimeT3V0_17950 hmint5326
def p94_793_HitLimeT3quotemint6026 : Quote := ⟨60,26,12,2490310449950789632,87952550974216437,594,376,52,161980604731240054784⟩
private theorem p94_793_localLimeT3V1_13375 (h : Good p94_793_HitLimeT3quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 13375 14525 133 148 24 24 12000 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V1 checkTailLimeT3V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT3V1_14550 (h : Good p94_793_HitLimeT3quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 14550 17400 133 148 24 24 12000 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V1 checkTailLimeT3V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT3V1_17425 (h : Good p94_793_HitLimeT3quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 17425 20675 133 148 24 24 12000 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V1 checkTailLimeT3V1 h (by decide +kernel) (by decide +kernel)
theorem removeLimeT3V1 (hmint6026 : Good p94_793_HitLimeT3quotemint6026) : Block 0 21 133 148 24 24 := by
  refine Fence.use_block_bound (J:=135) (M:=12000) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14525 (by decide) (p94_793_localLimeT3V1_13375 hmint6026) ?_
  refine Gain.Rapid.FareGrid.After.partition 17400 (by decide) (p94_793_localLimeT3V1_14550 hmint6026) ?_
  exact p94_793_localLimeT3V1_17425 hmint6026
private theorem p94_793_localLimeT3V2_13775 (h : Good p94_793_HitLimeT3quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 13775 14225 149 157 24 24 13400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V2 checkTailLimeT3V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT3V2_14250 (h : Good p94_793_HitLimeT3quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 14250 15075 149 157 24 24 13400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V2 checkTailLimeT3V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT3V2_15100 (h : Good p94_793_HitLimeT3quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 15100 16550 149 157 24 24 13400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V2 checkTailLimeT3V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT3V2_16575 (h : Good p94_793_HitLimeT3quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 16575 19075 149 157 24 24 13400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V2 checkTailLimeT3V2 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT3V2_19100 (h : Good p94_793_HitLimeT3quotemint6026) :
    Gain.Rapid.FareGrid.After.Clear 19100 20675 149 157 24 24 13400 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V2 checkTailLimeT3V2 h (by decide +kernel) (by decide +kernel)
theorem removeLimeT3V2 (hmint6026 : Good p94_793_HitLimeT3quotemint6026) : Block 0 21 149 157 24 24 := by
  refine Fence.use_block_bound (J:=151) (M:=13400) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 14225 (by decide) (p94_793_localLimeT3V2_13775 hmint6026) ?_
  refine Gain.Rapid.FareGrid.After.partition 15075 (by decide) (p94_793_localLimeT3V2_14250 hmint6026) ?_
  refine Gain.Rapid.FareGrid.After.partition 16550 (by decide) (p94_793_localLimeT3V2_15100 hmint6026) ?_
  refine Gain.Rapid.FareGrid.After.partition 19075 (by decide) (p94_793_localLimeT3V2_16575 hmint6026) ?_
  exact p94_793_localLimeT3V2_19100 hmint6026
def p94_793_HitLimeT3quotemint6926 : Quote := ⟨69,26,11,2490310449950789632,65294647719735961,559,385,46,202851990887364493312⟩
private theorem p94_793_localLimeT3V3_14000 (h : Good p94_793_HitLimeT3quotemint6926) :
    Gain.Rapid.FareGrid.After.Clear 14000 15150 158 174 24 24 14200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V3 checkTailLimeT3V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT3V3_15175 (h : Good p94_793_HitLimeT3quotemint6926) :
    Gain.Rapid.FareGrid.After.Clear 15175 17450 158 174 24 24 14200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V3 checkTailLimeT3V3 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT3V3_17475 (h : Good p94_793_HitLimeT3quotemint6926) :
    Gain.Rapid.FareGrid.After.Clear 17475 20675 158 174 24 24 14200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT3V3 checkTailLimeT3V3 h (by decide +kernel) (by decide +kernel)
theorem removeLimeT3V3 (hmint6926 : Good p94_793_HitLimeT3quotemint6926) : Block 0 21 158 174 24 24 := by
  refine Fence.use_block_bound (J:=160) (M:=14200) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15150 (by decide) (p94_793_localLimeT3V3_14000 hmint6926) ?_
  refine Gain.Rapid.FareGrid.After.partition 17450 (by decide) (p94_793_localLimeT3V3_15175 hmint6926) ?_
  exact p94_793_localLimeT3V3_17475 hmint6926
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def p94_793_HitLimeT4quotemint6926 : Quote := ⟨69,26,11,2490310449950789632,65294647719735961,559,385,46,202851990887364493312⟩
private theorem p94_793_localLimeT4V0_14425 (h : Good p94_793_HitLimeT4quotemint6926) :
    Gain.Rapid.FareGrid.After.Clear 14425 15250 175 180 24 24 15800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT4V0 checkTailLimeT4V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT4V0_15275 (h : Good p94_793_HitLimeT4quotemint6926) :
    Gain.Rapid.FareGrid.After.Clear 15275 16550 175 180 24 24 15800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT4V0 checkTailLimeT4V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT4V0_16575 (h : Good p94_793_HitLimeT4quotemint6926) :
    Gain.Rapid.FareGrid.After.Clear 16575 18500 175 180 24 24 15800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT4V0 checkTailLimeT4V0 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT4V0_18525 (h : Good p94_793_HitLimeT4quotemint6926) :
    Gain.Rapid.FareGrid.After.Clear 18525 20675 175 180 24 24 15800 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT4V0 checkTailLimeT4V0 h (by decide +kernel) (by decide +kernel)
theorem removeLimeT4V0 (hmint6926 : Good p94_793_HitLimeT4quotemint6926) : Block 0 21 175 180 24 24 := by
  refine Fence.use_block_bound (J:=177) (M:=15800) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 15250 (by decide) (p94_793_localLimeT4V0_14425 hmint6926) ?_
  refine Gain.Rapid.FareGrid.After.partition 16550 (by decide) (p94_793_localLimeT4V0_15275 hmint6926) ?_
  refine Gain.Rapid.FareGrid.After.partition 18500 (by decide) (p94_793_localLimeT4V0_16575 hmint6926) ?_
  exact p94_793_localLimeT4V0_18525 hmint6926
def p94_793_HitLimeT4quotemint8026 : Quote := ⟨80,26,11,2375018299490104832,49602786216580681,526,396,40,267060868461203783680⟩
private theorem p94_793_localLimeT4V1_14575 (h : Good p94_793_HitLimeT4quotemint8026) :
    Gain.Rapid.FareGrid.After.Clear 14575 20075 181 187 24 24 16200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT4V1 checkTailLimeT4V1 h (by decide +kernel) (by decide +kernel)
private theorem p94_793_localLimeT4V1_20100 (h : Good p94_793_HitLimeT4quotemint8026) :
    Gain.Rapid.FareGrid.After.Clear 20100 20675 181 187 24 24 16200 :=
  Gain.Rapid.FareGrid.After.cover checkPayLimeT4V1 checkTailLimeT4V1 h (by decide +kernel) (by decide +kernel)
theorem removeLimeT4V1 (hmint8026 : Good p94_793_HitLimeT4quotemint8026) : Block 0 21 181 187 24 24 := by
  refine Fence.use_block_bound (J:=183) (M:=16200) ?_ (by decide +kernel) (by decide +kernel)
  refine Gain.Rapid.FareGrid.After.partition 20075 (by decide) (p94_793_localLimeT4V1_14575 hmint8026) ?_
  exact p94_793_localLimeT4V1_20100 hmint8026
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitSageT0Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planSageT0V0 : Plan := ⟨76,26⟩
def hatSageT0V0 : Strip := [(0,282096),
   (10,246208),
   (20,31696),
   (40,410147),
   (50,482526),
   (60,2040332),
   (70,5066995),
   (80,2451825),
   (90,7985680),
   (100,602495),
   (110,542859),
   (120,663046),
   (130,869035),
   (140,1081913),
   (150,1327036),
   (160,2356111),
   (180,3975800),
   (200,3608400),
   (220,4375800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT0V0 : Gain.Fare.After.Paid planSageT0V0 (84+1) hatSageT0V0 := by decide +kernel
theorem checkTailSageT0V0 : Tail planSageT0V0 hatSageT0V0 := by decide +kernel
def planSageT0V1 : Plan := ⟨85,26⟩
def hatSageT0V1 : Strip := [(0,280744),
   (10,239256),
   (20,25656),
   (30,14344),
   (40,164728),
   (50,550544),
   (60,447810),
   (70,5219661),
   (80,1617257),
   (90,8127825),
   (100,2705680),
   (110,434055),
   (120,681644),
   (130,736119),
   (140,945091),
   (150,1429931),
   (160,1967655),
   (180,3952000),
   (200,3560050),
   (220,4399950),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT0V1 : Gain.Fare.After.Paid planSageT0V1 (89+1) hatSageT0V1 := by decide +kernel
theorem checkTailSageT0V1 : Tail planSageT0V1 hatSageT0V1 := by decide +kernel
def planSageT0V2 : Plan := ⟨90,26⟩
def hatSageT0V2 : Strip := [(0,279992),
   (10,310545),
   (20,21174),
   (30,28289),
   (40,39600),
   (50,541715),
   (60,430679),
   (70,3115082),
   (80,3792924),
   (90,5547825),
   (100,5105680),
   (110,444055),
   (120,681738),
   (130,755931),
   (140,810972),
   (150,1350202),
   (160,1939475),
   (180,3844122),
   (200,3559999),
   (220,4400001),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT0V2 : Gain.Fare.After.Paid planSageT0V2 (98+1) hatSageT0V2 := by decide +kernel
theorem checkTailSageT0V2 : Tail planSageT0V2 hatSageT0V2 := by decide +kernel
def planSageT0V3 : Plan := ⟨99,26⟩
def hatSageT0V3 : Strip := [(0,278639),
   (10,311104),
   (20,47875),
   (30,2382),
   (50,339639),
   (60,531569),
   (70,428065),
   (80,6012832),
   (90,1694160),
   (100,9080679),
   (110,853177),
   (120,451439),
   (130,681644),
   (140,781736),
   (150,1061183),
   (160,1996387),
   (180,3587490),
   (200,3560049),
   (220,4399951),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT0V3 : Gain.Fare.After.Paid planSageT0V3 (104+1) hatSageT0V3 := by decide +kernel
theorem checkTailSageT0V3 : Tail planSageT0V3 hatSageT0V3 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitSageT1Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planSageT1V0 : Plan := ⟨76,26⟩
def hatSageT1V0 : Strip := [(0,282096),
   (10,275597),
   (20,12678),
   (30,29629),
   (40,372074),
   (50,477192),
   (60,1965459),
   (70,5145275),
   (80,2451825),
   (90,7985680),
   (100,602495),
   (110,542859),
   (120,663046),
   (130,869035),
   (140,1081913),
   (150,1327036),
   (160,2356111),
   (180,3975800),
   (200,3608400),
   (220,4375800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT1V0 : Gain.Fare.After.Paid planSageT1V0 (86+1) hatSageT1V0 := by decide +kernel
theorem checkTailSageT1V0 : Tail planSageT1V0 hatSageT1V0 := by decide +kernel
def planSageT1V1 : Plan := ⟨87,26⟩
def hatSageT1V1 : Strip := [(0,280443),
   (10,310358),
   (20,16115),
   (30,33084),
   (40,99714),
   (50,547177),
   (60,435815),
   (70,4130048),
   (80,2707246),
   (90,7095825),
   (100,3665680),
   (110,438055),
   (120,681644),
   (130,744119),
   (140,885091),
   (150,1409931),
   (160,1943655),
   (180,3916000),
   (200,3560050),
   (220,4399950),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT1V1 : Gain.Fare.After.Paid planSageT1V1 (96+1) hatSageT1V1 := by decide +kernel
theorem checkTailSageT1V1 : Tail planSageT1V1 hatSageT1V1 := by decide +kernel
def planSageT1V2 : Plan := ⟨97,26⟩
def hatSageT1V2 : Strip := [(0,278940),
   (10,340264),
   (20,20796),
   (40,21456),
   (50,392829),
   (60,499034),
   (70,459702),
   (80,6546979),
   (90,1935825),
   (100,8465680),
   (110,638495),
   (120,504859),
   (130,671046),
   (140,839035),
   (150,1071441),
   (160,2005000),
   (180,3648619),
   (200,3560049),
   (220,4399951),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT1V2 : Gain.Fare.After.Paid planSageT1V2 (104+1) hatSageT1V2 := by decide +kernel
theorem checkTailSageT1V2 : Tail planSageT1V2 hatSageT1V2 := by decide +kernel
def planSageT1V3 : Plan := ⟨105,26⟩
def hatSageT1V3 : Strip := [(0,277738),
   (10,386274),
   (20,55988),
   (40,18090),
   (50,145117),
   (60,553707),
   (70,406958),
   (80,3484520),
   (90,3231608),
   (100,8127825),
   (110,2705680),
   (120,434055),
   (130,681644),
   (140,736119),
   (150,945091),
   (160,1937759),
   (180,3411827),
   (200,3703600),
   (220,4112849),
   (240,4143551),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT1V3 : Gain.Fare.After.Paid planSageT1V3 (115+1) hatSageT1V3 := by decide +kernel
theorem checkTailSageT1V3 : Tail planSageT1V3 hatSageT1V3 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitSageT2Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planSageT2V0 : Plan := ⟨116,26⟩
def hatSageT2V0 : Strip := [(0,276189),
   (10,420671),
   (20,167051),
   (30,16089),
   (60,353539),
   (70,486059),
   (80,384583),
   (90,4847766),
   (100,4059878),
   (110,7985680),
   (120,602495),
   (130,542859),
   (140,663046),
   (150,869035),
   (160,1745431),
   (180,3019629),
   (200,3975800),
   (220,3568400),
   (240,4415800),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT2V0 : Gain.Fare.After.Paid planSageT2V0 (132+1) hatSageT2V0 := by decide +kernel
theorem checkTailSageT2V0 : Tail planSageT2V0 hatSageT2V0 := by decide +kernel
def planSageT2V1 : Plan := ⟨133,26⟩
def hatSageT2V1 : Strip := [(0,274220),
   (10,414581),
   (20,313216),
   (30,37983),
   (60,14562),
   (70,426010),
   (80,454951),
   (90,351023),
   (100,3675438),
   (110,6597841),
   (120,6545680),
   (130,494495),
   (140,656859),
   (150,684369),
   (160,1460304),
   (180,2574316),
   (200,3764152),
   (220,3520049),
   (240,4439951),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT2V1 : Gain.Fare.After.Paid planSageT2V1 (154+1) hatSageT2V1 := by decide +kernel
theorem checkTailSageT2V1 : Tail planSageT2V1 hatSageT2V1 := by decide +kernel
def planSageT2V2 : Plan := ⟨155,26⟩
def hatSageT2V2 : Strip := [(0,271672),
   (10,402658),
   (20,345867),
   (30,139803),
   (50,31561),
   (60,8439),
   (80,320470),
   (90,517124),
   (100,315743),
   (110,849727),
   (120,8324761),
   (130,7505680),
   (140,566495),
   (150,580859),
   (160,1104564),
   (180,2193148),
   (200,3061429),
   (220,3963600),
   (240,3552849),
   (260,4443551),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT2V2 : Gain.Fare.After.Paid planSageT2V2 (177+1) hatSageT2V2 := by decide +kernel
theorem checkTailSageT2V2 : Tail planSageT2V2 hatSageT2V2 := by decide +kernel
def planSageT2V3 : Plan := ⟨178,26⟩
def hatSageT2V3 : Strip := [(0,269009),
   (10,392032),
   (20,330772),
   (30,128187),
   (90,302812),
   (100,660290),
   (110,300300),
   (120,308082),
   (130,5892092),
   (140,10270757),
   (150,744650),
   (160,807399),
   (180,1680658),
   (200,2534761),
   (220,3618199),
   (240,3480000),
   (260,4480000),
   (280,4000000),
   (300,4000000)]
theorem checkPaySageT2V3 : Gain.Fare.After.Paid planSageT2V3 (187+1) hatSageT2V3 := by decide +kernel
theorem checkTailSageT2V3 : Tail planSageT2V3 hatSageT2V3 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end
