/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP94Depot033_T
public import WitsBenchmark.BP_V14CP94Depot033_M

@[expose] public section

/- V14NewAtlasAfterQ4423Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4423
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_775_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4423
end

/- V14NewAtlasAfterQ4423 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_776_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def afterQ4423 : Quote := ⟨44,23,33,1106804644422573056,208716762969777440,691,340,69,65856399350145826816⟩
theorem afterQ4423_ok : Good afterQ4423 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_776_use_entries (q:=afterQ4423) (h:=645) (by decide +kernel) Acc.AfterQ4423.trialOK_here Acc.AfterQ4423.pricing⟩



end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewAtlasHitAshT0Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planAshT0V0 : Plan := ⟨76,24⟩
def hatAshT0V0 : Strip := [(0,249908),
   (10,229454),
   (20,5768),
   (30,34870),
   (40,407270),
   (50,426261),
   (60,477493),
   (70,6728976),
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
theorem checkPayAshT0V0 : Gain.Fare.After.Paid planAshT0V0 (79+1) hatAshT0V0 := by decide +kernel
theorem checkTailAshT0V0 : Tail planAshT0V0 hatAshT0V0 := by decide +kernel
def planAshT0V1 : Plan := ⟨80,24⟩
def hatAshT0V1 : Strip := [(0,249560),
   (10,264846),
   (20,29068),
   (30,16526),
   (40,275930),
   (50,463442),
   (60,396975),
   (70,5306789),
   (80,2271508),
   (90,9301921),
   (100,973556),
   (110,447439),
   (120,681644),
   (130,756953),
   (140,1059368),
   (150,1428875),
   (160,2117400),
   (180,3998000),
   (200,3560400),
   (220,4399800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT0V1 : Gain.Fare.After.Paid planAshT0V1 (85+1) hatAshT0V1 := by decide +kernel
theorem checkTailAshT0V1 : Tail planAshT0V1 hatAshT0V1 := by decide +kernel
def planAshT0V2 : Plan := ⟨86,24⟩
def hatAshT0V2 : Strip := [(0,249038),
   (10,264988),
   (20,5974),
   (30,34376),
   (40,144079),
   (50,514208),
   (60,389767),
   (70,3192807),
   (80,3764763),
   (90,7611825),
   (100,3185680),
   (110,436055),
   (120,681644),
   (130,740119),
   (140,915091),
   (150,1419931),
   (160,1954455),
   (180,3935200),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT0V2 : Gain.Fare.After.Paid planAshT0V2 (88+1) hatAshT0V2 := by decide +kernel
theorem checkTailAshT0V2 : Tail planAshT0V2 hatAshT0V2 := by decide +kernel
def planAshT0V3 : Plan := ⟨89,24⟩
def hatAshT0V3 : Strip := [(0,248777),
   (10,265059),
   (20,6164),
   (40,114096),
   (50,519399),
   (60,387769),
   (70,2195493),
   (80,4823243),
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
theorem checkPayAshT0V3 : Gain.Fare.After.Paid planAshT0V3 (89+1) hatAshT0V3 := by decide +kernel
theorem checkTailAshT0V3 : Tail planAshT0V3 hatAshT0V3 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitAshT1Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planAshT1V0 : Plan := ⟨90,24⟩
def hatAshT1V0 : Strip := [(0,248690),
   (10,265083),
   (20,6227),
   (30,17377),
   (40,76926),
   (50,519994),
   (60,385919),
   (70,1833353),
   (80,5206431),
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
theorem checkPayAshT1V0 : Gain.Fare.After.Paid planAshT1V0 (90+1) hatAshT1V0 := by decide +kernel
theorem checkTailAshT1V0 : Tail planAshT1V0 hatAshT1V0 := by decide +kernel
def planAshT1V1 : Plan := ⟨91,24⟩
def hatAshT1V1 : Strip := [(0,248603),
   (10,295697),
   (20,15700),
   (40,50137),
   (50,535184),
   (60,383056),
   (70,1291110),
   (80,5740513),
   (90,5031825),
   (100,5585680),
   (110,446055),
   (120,685739),
   (130,751929),
   (140,808389),
   (150,1299906),
   (160,1952287),
   (180,3818190),
   (200,3560049),
   (220,4399951),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT1V1 : Gain.Fare.After.Paid planAshT1V1 (93+1) hatAshT1V1 := by decide +kernel
theorem checkTailAshT1V1 : Tail planAshT1V1 hatAshT1V1 := by decide +kernel
def planAshT1V2 : Plan := ⟨94,24⟩
def hatAshT1V2 : Strip := [(0,248342),
   (10,295646),
   (20,16012),
   (40,29510),
   (50,504514),
   (60,405573),
   (70,389241),
   (80,6425088),
   (90,3729899),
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
theorem checkPayAshT1V2 : Gain.Fare.After.Paid planAshT1V2 (95+1) hatAshT1V2 := by decide +kernel
theorem checkTailAshT1V2 : Tail planAshT1V2 hatAshT1V2 := by decide +kernel
def planAshT1V3 : Plan := ⟨96,24⟩
def hatAshT1V3 : Strip := [(0,248168),
   (10,295612),
   (20,16220),
   (40,19812),
   (50,445358),
   (60,434858),
   (70,386757),
   (80,5775697),
   (90,3389343),
   (100,7985680),
   (110,602495),
   (120,542859),
   (130,663046),
   (140,869035),
   (150,1081913),
   (160,2005092),
   (180,3678055),
   (200,3559999),
   (220,4400001),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT1V3 : Gain.Fare.After.Paid planAshT1V3 (96+1) hatAshT1V3 := by decide +kernel
theorem checkTailAshT1V3 : Tail planAshT1V3 hatAshT1V3 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitAshT2Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planAshT2V0 : Plan := ⟨97,24⟩
def hatAshT2V0 : Strip := [(0,248081),
   (10,295595),
   (20,16324),
   (40,38803),
   (50,393035),
   (60,447964),
   (70,384466),
   (80,5429489),
   (90,3242068),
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
theorem checkPayAshT2V0 : Gain.Fare.After.Paid planAshT2V0 (97+1) hatAshT2V0 := by decide +kernel
theorem checkTailAshT2V0 : Tail planAshT2V0 hatAshT2V0 := by decide +kernel
def planAshT2V1 : Plan := ⟨98,24⟩
def hatAshT2V1 : Strip := [(0,247993),
   (10,343329),
   (20,48678),
   (30,8285),
   (40,31715),
   (50,333430),
   (60,463751),
   (70,375974),
   (80,4589704),
   (90,3609155),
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
theorem checkPayAshT2V1 : Gain.Fare.After.Paid planAshT2V1 (104+1) hatAshT2V1 := by decide +kernel
theorem checkTailAshT2V1 : Tail planAshT2V1 hatAshT2V1 := by decide +kernel
def planAshT2V2 : Plan := ⟨76,24⟩
def hatAshT2V2 : Strip := [(0,249908),
   (10,233224),
   (20,36868),
   (40,406947),
   (50,425282),
   (60,441780),
   (70,6765991),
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
theorem checkPayAshT2V2 : Gain.Fare.After.Paid planAshT2V2 (80+1) hatAshT2V2 := by decide +kernel
theorem checkTailAshT2V2 : Tail planAshT2V2 hatAshT2V2 := by decide +kernel
def planAshT2V3 : Plan := ⟨81,24⟩
def hatAshT2V3 : Strip := [(0,249473),
   (10,322706),
   (20,27821),
   (30,5788),
   (40,246193),
   (50,454324),
   (60,391342),
   (70,4695205),
   (80,2567792),
   (90,9407921),
   (100,1151556),
   (110,443439),
   (120,681644),
   (130,738369),
   (140,1048910),
   (150,1447543),
   (160,2065974),
   (180,3994000),
   (200,3560050),
   (220,4399950),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT2V3 : Gain.Fare.After.Paid planAshT2V3 (90+1) hatAshT2V3 := by decide +kernel
theorem checkTailAshT2V3 : Tail planAshT2V3 hatAshT2V3 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitAshT3Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planAshT3V0 : Plan := ⟨91,24⟩
def hatAshT3V0 : Strip := [(0,248603),
   (10,295697),
   (20,15700),
   (30,26697),
   (40,42103),
   (50,516042),
   (60,381890),
   (70,1249519),
   (80,5783749),
   (90,5031825),
   (100,5585680),
   (110,446055),
   (120,685739),
   (130,751929),
   (140,808389),
   (150,1299906),
   (160,1952287),
   (180,3818190),
   (200,3560049),
   (220,4399951),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT3V0 : Gain.Fare.After.Paid planAshT3V0 (94+1) hatAshT3V0 := by decide +kernel
theorem checkTailAshT3V0 : Tail planAshT3V0 hatAshT3V0 := by decide +kernel
def planAshT3V1 : Plan := ⟨95,24⟩
def hatAshT3V1 : Strip := [(0,248255),
   (10,321803),
   (20,29942),
   (30,1687),
   (40,38313),
   (50,419862),
   (60,414834),
   (70,383979),
   (80,5960317),
   (90,3708833),
   (100,7505680),
   (110,566495),
   (120,580859),
   (130,656111),
   (140,896905),
   (150,1098069),
   (160,2000655),
   (180,3707401),
   (200,3560050),
   (220,4399950),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT3V1 : Gain.Fare.After.Paid planAshT3V1 (99+1) hatAshT3V1 := by decide +kernel
theorem checkTailAshT3V1 : Tail planAshT3V1 hatAshT3V1 := by decide +kernel
def planAshT3V2 : Plan := ⟨100,24⟩
def hatAshT3V2 : Strip := [(0,247819),
   (10,340362),
   (20,51819),
   (50,301470),
   (60,498928),
   (70,374534),
   (80,3974493),
   (90,3485219),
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
theorem checkPayAshT3V2 : Gain.Fare.After.Paid planAshT3V2 (104+1) hatAshT3V2 := by decide +kernel
theorem checkTailAshT3V2 : Tail planAshT3V2 hatAshT3V2 := by decide +kernel
def planAshT3V3 : Plan := ⟨76,24⟩
def hatAshT3V3 : Strip := [(0,146489),
   (5,206838),
   (10,155991),
   (15,10682),
   (35,11186),
   (40,271141),
   (45,252587),
   (50,196581),
   (55,198831),
   (60,202134),
   (65,208147),
   (70,6699393),
   (85,4903650),
   (90,5416350),
   (95,235011),
   (100,484989),
   (110,387119),
   (115,311480),
   (120,353210),
   (125,308191),
   (130,510647),
   (135,408586),
   (140,502361),
   (145,750518),
   (150,836466),
   (155,230622),
   (160,2240800),
   (180,3975800),
   (200,3608400),
   (220,4375800),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT3V3 : Gain.Fare.After.Paid planAshT3V3 (81+1) hatAshT3V3 := by decide +kernel
theorem checkTailAshT3V3 : Tail planAshT3V3 hatAshT3V3 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitAshT4Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planAshT4V0 : Plan := ⟨82,24⟩
def hatAshT4V0 : Strip := [(0,146358),
   (5,206056),
   (10,178058),
   (15,66364),
   (20,3164),
   (40,28800),
   (45,368093),
   (50,194871),
   (55,192116),
   (60,194651),
   (65,198266),
   (70,1780907),
   (75,5002296),
   (85,173289),
   (90,8685072),
   (95,1484407),
   (100,477475),
   (105,219757),
   (115,659119),
   (120,71480),
   (125,561210),
   (130,218838),
   (135,469853),
   (140,518233),
   (145,543931),
   (150,874240),
   (155,605812),
   (160,1730084),
   (180,3987200),
   (200,3560000),
   (220,4400000),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT4V0 : Gain.Fare.After.Paid planAshT4V0 (90+1) hatAshT4V0 := by decide +kernel
theorem checkTailAshT4V0 : Tail planAshT4V0 hatAshT4V0 := by decide +kernel
def planAshT4V1 : Plan := ⟨91,24⟩
def hatAshT4V1 : Strip := [(0,146162),
   (5,204881),
   (10,177557),
   (15,31400),
   (30,13395),
   (35,26605),
   (45,57600),
   (50,392395),
   (55,189693),
   (60,190856),
   (65,192377),
   (70,196042),
   (75,1914575),
   (80,4826462),
   (90,801289),
   (95,8461072),
   (100,1092407),
   (105,525475),
   (110,159757),
   (115,47119),
   (120,632881),
   (125,58599),
   (130,613210),
   (135,218838),
   (140,425853),
   (145,546233),
   (150,579499),
   (155,894583),
   (160,1504995),
   (180,3818190),
   (200,3560049),
   (220,4399951),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT4V1 : Gain.Fare.After.Paid planAshT4V1 (94+1) hatAshT4V1 := by decide +kernel
theorem checkTailAshT4V1 : Tail planAshT4V1 hatAshT4V1 := by decide +kernel
def planAshT4V2 : Plan := ⟨95,24⟩
def hatAshT4V2 : Strip := [(0,146075),
   (5,204359),
   (10,177334),
   (15,32232),
   (35,15243),
   (40,24757),
   (50,322411),
   (55,273517),
   (60,188167),
   (65,190035),
   (70,193288),
   (75,197629),
   (80,5370853),
   (85,1224100),
   (95,5935650),
   (100,4384350),
   (105,307011),
   (110,412989),
   (120,455119),
   (125,251480),
   (130,405210),
   (135,250321),
   (140,566387),
   (145,410716),
   (150,502361),
   (155,780701),
   (160,1610304),
   (180,3707401),
   (200,3560050),
   (220,4399950),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT4V2 : Gain.Fare.After.Paid planAshT4V2 (96+1) hatAshT4V2 := by decide +kernel
theorem checkTailAshT4V2 : Tail planAshT4V2 hatAshT4V2 := by decide +kernel
def planAshT4V3 : Plan := ⟨99,24⟩
def hatAshT4V3 : Strip := [(0,145988),
   (5,203836),
   (10,189081),
   (15,61095),
   (30,17603),
   (35,22397),
   (50,120000),
   (55,391512),
   (60,183599),
   (65,186295),
   (70,189315),
   (75,191308),
   (80,2121321),
   (85,4536650),
   (95,2172530),
   (100,7782590),
   (105,423648),
   (110,621475),
   (115,39757),
   (120,183119),
   (125,496881),
   (130,186408),
   (135,493592),
   (140,330647),
   (145,408586),
   (150,513338),
   (155,687105),
   (160,1652834),
   (180,3587490),
   (200,3560049),
   (220,4399951),
   (240,4000000),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT4V3 : Gain.Fare.After.Paid planAshT4V3 (102+1) hatAshT4V3 := by decide +kernel
theorem checkTailAshT4V3 : Tail planAshT4V3 hatAshT4V3 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitAshT5Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planAshT5V0 : Plan := ⟨103,24⟩
def hatAshT5V0 : Strip := [(0,145901),
   (5,203314),
   (10,188478),
   (15,62307),
   (35,19191),
   (40,20809),
   (50,4800),
   (55,417499),
   (60,229795),
   (65,185391),
   (70,186082),
   (75,188410),
   (80,192879),
   (85,5514515),
   (90,1000629),
   (100,7999650),
   (105,2331118),
   (110,429475),
   (115,279757),
   (125,591119),
   (130,131480),
   (135,509210),
   (140,218838),
   (145,513853),
   (150,490233),
   (155,513043),
   (160,1702851),
   (180,3469373),
   (200,3621600),
   (220,4276850),
   (240,4061550),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT5V0 : Gain.Fare.After.Paid planAshT5V0 (104+1) hatAshT5V0 := by decide +kernel
theorem checkTailAshT5V0 : Tail planAshT5V0 hatAshT5V0 := by decide +kernel
def planAshT5V1 : Plan := ⟨105,24⟩
def hatAshT5V1 : Strip := [(0,247384),
   (10,342494),
   (20,50122),
   (40,31778),
   (50,156981),
   (60,548771),
   (70,367013),
   (80,2127810),
   (90,4687647),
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
theorem checkPayAshT5V1 : Gain.Fare.After.Paid planAshT5V1 (108+1) hatAshT5V1 := by decide +kernel
theorem checkTailAshT5V1 : Tail planAshT5V1 hatAshT5V1 := by decide +kernel
def planAshT5V2 : Plan := ⟨109,24⟩
def hatAshT5V2 : Strip := [(0,247036),
   (10,358695),
   (20,74269),
   (30,19633),
   (40,20367),
   (50,44000),
   (60,570188),
   (70,358739),
   (80,471783),
   (90,6395290),
   (100,6063825),
   (110,4625680),
   (120,442055),
   (130,681644),
   (140,752119),
   (150,830579),
   (160,1911527),
   (180,3272571),
   (200,3837600),
   (220,3844849),
   (240,4277551),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT5V2 : Gain.Fare.After.Paid planAshT5V2 (114+1) hatAshT5V2 := by decide +kernel
theorem checkTailAshT5V2 : Tail planAshT5V2 hatAshT5V2 := by decide +kernel
def planAshT5V3 : Plan := ⟨115,24⟩
def hatAshT5V3 : Strip := [(0,246514),
   (10,369375),
   (20,104268),
   (30,39843),
   (60,442679),
   (70,438082),
   (80,355690),
   (90,4213323),
   (100,5318051),
   (110,7505680),
   (120,566495),
   (130,580859),
   (140,656111),
   (150,896905),
   (160,1744696),
   (180,3061429),
   (200,3963600),
   (220,3592850),
   (240,4403550),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT5V3 : Gain.Fare.After.Paid planAshT5V3 (121+1) hatAshT5V3 := by decide +kernel
theorem checkTailAshT5V3 : Tail planAshT5V3 hatAshT5V3 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitAshT6Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planAshT6V0 : Plan := ⟨122,24⟩
def hatAshT6V0 : Strip := [(0,245905),
   (10,376195),
   (20,177900),
   (40,10635),
   (50,29365),
   (60,193696),
   (70,542507),
   (80,341650),
   (90,1365980),
   (100,5362811),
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
theorem checkPayAshT6V0 : Gain.Fare.After.Paid planAshT6V0 (130+1) hatAshT6V0 := by decide +kernel
theorem checkTailAshT6V0 : Tail planAshT6V0 hatAshT6V0 := by decide +kernel
def planAshT6V1 : Plan := ⟨131,24⟩
def hatAshT6V1 : Strip := [(0,245121),
   (10,372409),
   (20,250254),
   (30,12216),
   (50,31325),
   (60,8675),
   (70,548721),
   (80,377670),
   (90,331766),
   (100,3663039),
   (110,7750629),
   (120,5585680),
   (130,446055),
   (140,685739),
   (150,751929),
   (160,1458342),
   (180,2602240),
   (200,3818190),
   (220,3520049),
   (240,4439951),
   (260,4000000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT6V1 : Gain.Fare.After.Paid planAshT6V1 (141+1) hatAshT6V1 := by decide +kernel
theorem checkTailAshT6V1 : Tail planAshT6V1 hatAshT6V1 := by decide +kernel
def planAshT6V2 : Plan := ⟨142,24⟩
def hatAshT6V2 : Strip := [(0,244164),
   (10,367779),
   (20,278775),
   (30,29282),
   (40,14535),
   (50,25465),
   (70,171838),
   (80,594651),
   (90,315278),
   (100,322733),
   (110,5466415),
   (120,10329650),
   (130,1329556),
   (140,439439),
   (150,681644),
   (160,1246932),
   (180,2484569),
   (200,3497295),
   (220,3576800),
   (240,4326400),
   (260,4056800),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT6V2 : Gain.Fare.After.Paid planAshT6V2 (151+1) hatAshT6V2 := by decide +kernel
theorem checkTailAshT6V2 : Tail planAshT6V2 hatAshT6V2 := by decide +kernel
def planAshT6V3 : Plan := ⟨152,24⟩
def hatAshT6V3 : Strip := [(0,243294),
   (10,364284),
   (20,260590),
   (30,51832),
   (80,574996),
   (90,416541),
   (100,313609),
   (110,2094360),
   (120,8756319),
   (130,6065680),
   (140,458495),
   (150,694859),
   (160,1125564),
   (180,2247948),
   (200,3171629),
   (220,3911800),
   (240,3656399),
   (260,4391801),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT6V3 : Gain.Fare.After.Paid planAshT6V3 (155+1) hatAshT6V3 := by decide +kernel
theorem checkTailAshT6V3 : Tail planAshT6V3 hatAshT6V3 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewAtlasHitAshT7Cost -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
def planAshT7V0 : Plan := ⟨156,24⟩
def hatAshT7V0 : Strip := [(0,242946),
   (10,362956),
   (20,320217),
   (30,163474),
   (40,30407),
   (80,324310),
   (90,525292),
   (100,292197),
   (110,299746),
   (120,7434689),
   (130,9001271),
   (140,602495),
   (150,542859),
   (160,1097564),
   (180,2179948),
   (200,3019629),
   (220,3975800),
   (240,3528399),
   (260,4455801),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT7V0 : Gain.Fare.After.Paid planAshT7V0 (171+1) hatAshT7V0 := by decide +kernel
theorem checkTailAshT7V0 : Tail planAshT7V0 hatAshT7V0 := by decide +kernel
def planAshT7V1 : Plan := ⟨172,24⟩
def hatAshT7V1 : Strip := [(0,241553),
   (10,357644),
   (20,311233),
   (30,129570),
   (60,38580),
   (70,1420),
   (90,523903),
   (100,450708),
   (110,286481),
   (120,293397),
   (130,10007706),
   (140,6499310),
   (150,458495),
   (160,1048044),
   (180,1811656),
   (200,2588779),
   (220,3791521),
   (240,3480000),
   (260,4480000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT7V1 : Gain.Fare.After.Paid planAshT7V1 (177+1) hatAshT7V1 := by decide +kernel
theorem checkTailAshT7V1 : Tail planAshT7V1 hatAshT7V1 := by decide +kernel
def planAshT7V2 : Plan := ⟨178,24⟩
def hatAshT7V2 : Strip := [(0,241031),
   (10,355652),
   (20,308679),
   (30,205844),
   (40,35472),
   (50,13322),
   (90,263454),
   (100,641528),
   (110,273569),
   (120,278783),
   (130,4103624),
   (140,12133375),
   (150,744650),
   (160,807399),
   (180,1680658),
   (200,2534761),
   (220,3618199),
   (240,3480000),
   (260,4480000),
   (280,4000000),
   (300,4000000)]
theorem checkPayAshT7V2 : Gain.Fare.After.Paid planAshT7V2 (187+1) hatAshT7V2 := by decide +kernel
theorem checkTailAshT7V2 : Tail planAshT7V2 hatAshT7V2 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end
