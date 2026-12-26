/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M

@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower50_33
private theorem trial0 : blockTotal (blockTerm 50 95820495652119838720 630) 126 = 2929225055300708703371561216317 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 50 95820495652119838720 630) (126+x)) 126 = 42468177154292544440123789030641 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 50 95820495652119838720 630) (252+x)) 126 = 416056637282194471678217581530919 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 50 95820495652119838720 630) (378+x)) 126 = 2513147648780245922117492554071502 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 50 95820495652119838720 630) (504+x)) 126 = 3849375578408699684084001023727218 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 50 1268213655067532032 28 670 (fun _ => (630,95820495652119838720))) (0+x)) 100 = 104574055984928870595992483870468429931533540732871513421852 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 50 1268213655067532032 28 670 (fun _ => (630,95820495652119838720))) (0+x)) (100+x)) 100 = 1411961053054580794717494713630611202256342141311804656163805 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 50 1268213655067532032 28 670 (fun _ => (630,95820495652119838720))) (0+x)) (200+x)) 100 = 15310053165558016779215366688024170483987329753732652027720749 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 50 1268213655067532032 28 670 (fun _ => (630,95820495652119838720))) (0+x)) (300+x)) 100 = 135778510938362487223716618610822185247308323795484616158844985 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 50 1268213655067532032 28 670 (fun _ => (630,95820495652119838720))) (0+x)) (400+x)) 100 = 1023971709348758957901009453916933456035062854787636473279186866 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 50 1268213655067532032 28 670 (fun _ => (630,95820495652119838720))) (500+x)) 100 = 7340067923346385652825894322193434039316182226311326297456966441 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 50 1268213655067532032 28 670 (fun _ => (630,95820495652119838720))) (500+x)) (100+x)) 100 = 55660851703845497250634611838981237444238445620688365864365189728 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 50 1268213655067532032 28 670 (fun _ => (630,95820495652119838720))) (500+x)) (200+x)) 100 = 26216566222991200699228179475918109602308895423011143863567084426 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 50 1268213655067532032 28 670 (fun _ => (630,95820495652119838720))) (500+x)) (300+x)) 100 = 3634292262047344962162039911762543006440628676919875584791687734 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 50 1268213655067532032 28 670 (fun _ => (630,95820495652119838720))) (500+x)) (400+x)) 100 = 395962279009867049487381510774966554764495968728688039719444455 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 50 1268213655067532032 28 670 (fun _ => (630,95820495652119838720))) (1000+x)) 100 = 34010763812624633979837171852356663641901773343244595998500390 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 50 1268213655067532032 28 670 (fun _ => (630,95820495652119838720))) (1000+x)) (100+x)) 100 = 2290082574477842020019650894144188036379990934027863522153274 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 50 1268213655067532032 28 670 (fun _ => (630,95820495652119838720))) (1000+x)) (200+x)) 100 = 120537336081046102680800985532715584172947415195865321032130 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 50 1268213655067532032 28 670 (fun _ => (630,95820495652119838720))) (1000+x)) (300+x)) 100 = 4957868172168128296680729286909147284515960335696405663783 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 50 1268213655067532032 28 670 (fun _ => (630,95820495652119838720))) (1000+x)) (400+x)) 100 = 159323795466361206379695883645920549436043338486470009664 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 50 1268213655067532032 28 670 (fun _ => (630,95820495652119838720))) (1500+x)) 100 = 3999394970541341287514785005972467902370428085734084983 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 50 1268213655067532032 28 670 (fun _ => (630,95820495652119838720))) (1500+x)) (100+x)) 100 = 78407031423210470040534278844351338838372424895701676 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 50 1268213655067532032 28 670 (fun _ => (630,95820495652119838720))) (1500+x)) (200+x)) 100 = 1200287819133114932626229540631964178046975309533225 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 50 1268213655067532032 28 670 (fun _ => (630,95820495652119838720))) (1500+x)) (300+x)) 100 = 14345375033652678159281566703576350317874538036091 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 50 1268213655067532032 28 670 (fun _ => (630,95820495652119838720))) (1500+x)) (400+x)) 100 = 133833560466589290765077908022968331022265485809 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower50_33
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower52_33
private theorem trial0 : blockTotal (blockTerm 52 100733317519483305984 620) 124 = 3019364145833775295385213902350 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 52 100733317519483305984 620) (124+x)) 124 = 42306983929507941813947682224390 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 52 100733317519483305984 620) (248+x)) 124 = 405755229953332314071040517175924 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 52 100733317519483305984 620) (372+x)) 124 = 2455812205464780567520628575989145 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 52 100733317519483305984 620) (496+x)) 124 = 3930586261606896516323978878103747 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 52 1291272085159668992 27 659 (fun _ => (620,100733317519483305984))) (0+x)) 100 = 112817111781271275516278592534399827802685336385891327753445 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 52 1291272085159668992 27 659 (fun _ => (620,100733317519483305984))) (0+x)) (100+x)) 100 = 1512079652325462599515286702143123344411837177244687831814083 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 52 1291272085159668992 27 659 (fun _ => (620,100733317519483305984))) (0+x)) (200+x)) 100 = 16307518414146815645329039246808951426094643842440670301996322 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 52 1291272085159668992 27 659 (fun _ => (620,100733317519483305984))) (0+x)) (300+x)) 100 = 144341909454460610378196237359766257538127304436314949349853799 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 52 1291272085159668992 27 659 (fun _ => (620,100733317519483305984))) (0+x)) (400+x)) 100 = 1094522165339014016388710895317967587216402199026342600334552225 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 52 1291272085159668992 27 659 (fun _ => (620,100733317519483305984))) (500+x)) 100 = 8090307153814722557189191614141307586462873426110512159574710597 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 52 1291272085159668992 27 659 (fun _ => (620,100733317519483305984))) (500+x)) (100+x)) 100 = 53749918638510497860701094247233510081305890121584616946350541727 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 52 1291272085159668992 27 659 (fun _ => (620,100733317519483305984))) (500+x)) (200+x)) 100 = 19165207866067904194914731380199300095036882131566947206660300598 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 52 1291272085159668992 27 659 (fun _ => (620,100733317519483305984))) (500+x)) (300+x)) 100 = 2394630661878917834461161003235119535009440320244017093016597778 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 52 1291272085159668992 27 659 (fun _ => (620,100733317519483305984))) (500+x)) (400+x)) 100 = 236935939298576426724916492980578485975242964977642623753791313 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 52 1291272085159668992 27 659 (fun _ => (620,100733317519483305984))) (1000+x)) 100 = 18450096989267330171433196824018883292310682316658728843853342 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 52 1291272085159668992 27 659 (fun _ => (620,100733317519483305984))) (1000+x)) (100+x)) 100 = 1125798349611841614003280083687359829952446658897197846709363 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 52 1291272085159668992 27 659 (fun _ => (620,100733317519483305984))) (1000+x)) (200+x)) 100 = 53691214338194506129111478121906459544262025917141613686971 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 52 1291272085159668992 27 659 (fun _ => (620,100733317519483305984))) (1000+x)) (300+x)) 100 = 2000837568167420939666606844488113966528831102894617009097 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 52 1291272085159668992 27 659 (fun _ => (620,100733317519483305984))) (1000+x)) (400+x)) 100 = 58250360228527113618434905032103698227381757540735435360 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 52 1291272085159668992 27 659 (fun _ => (620,100733317519483305984))) (1500+x)) 100 = 1324587381106461843102837634695511823587557075568347580 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 52 1291272085159668992 27 659 (fun _ => (620,100733317519483305984))) (1500+x)) (100+x)) 100 = 23522218254748741644244645588339735926290121451779083 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 52 1291272085159668992 27 659 (fun _ => (620,100733317519483305984))) (1500+x)) (200+x)) 100 = 326148746803659639394984568945737539322429717312545 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 52 1291272085159668992 27 659 (fun _ => (620,100733317519483305984))) (1500+x)) (300+x)) 100 = 3530376135724065008469121702334350841697809244485 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 52 1291272085159668992 27 659 (fun _ => (620,100733317519483305984))) (1500+x)) (400+x)) 100 = 29828144957321540109410535325343718678652203608 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower52_33
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower48_31
private theorem trial0 : blockTotal (blockTerm 48 123035951856966811648 625) 125 = 2635432251386072398935788978522 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 48 123035951856966811648 625) (125+x)) 125 = 37560823096630829854064123146574 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 48 123035951856966811648 625) (250+x)) 125 = 363809386782141078258432067926158 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 48 123035951856966811648 625) (375+x)) 125 = 2202025448878654841600124670389767 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 48 123035951856966811648 625) (500+x)) 125 = 3802920502166191667174639305736031 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 48 1406564235620353792 26 667 (fun _ => (625,123035951856966811648))) (0+x)) 100 = 120280366694866028876866251889381945079707312163071138281126 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 48 1406564235620353792 26 667 (fun _ => (625,123035951856966811648))) (0+x)) (100+x)) 100 = 1593259586083077311876700283297374637410465044699996566651459 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 48 1406564235620353792 26 667 (fun _ => (625,123035951856966811648))) (0+x)) (200+x)) 100 = 16968913928242448802962498254389358556745985041823024091656951 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 48 1406564235620353792 26 667 (fun _ => (625,123035951856966811648))) (0+x)) (300+x)) 100 = 148035160100894976066591810588864156410667181692630325826350957 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 48 1406564235620353792 26 667 (fun _ => (625,123035951856966811648))) (0+x)) (400+x)) 100 = 1100463916557261712752667820321456811726930711620452294983384243 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 48 1406564235620353792 26 667 (fun _ => (625,123035951856966811648))) (500+x)) 100 = 7809268613862787147812805196793343965813020697608542494056693686 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 48 1406564235620353792 26 667 (fun _ => (625,123035951856966811648))) (500+x)) (100+x)) 100 = 58887530680184365103715046569558565928553683839594953080122619932 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 48 1406564235620353792 26 667 (fun _ => (625,123035951856966811648))) (500+x)) (200+x)) 100 = 29632410577383524168771589701809050565301241825218519238250017490 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 48 1406564235620353792 26 667 (fun _ => (625,123035951856966811648))) (500+x)) (300+x)) 100 = 4521845438943100311669587447599919378506630910007635523769474624 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 48 1406564235620353792 26 667 (fun _ => (625,123035951856966811648))) (500+x)) (400+x)) 100 = 542667013715260622373999058837444658754884573031890089615589807 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 48 1406564235620353792 26 667 (fun _ => (625,123035951856966811648))) (1000+x)) 100 = 51413893030643101378069169166686989862995582648339965707440688 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 48 1406564235620353792 26 667 (fun _ => (625,123035951856966811648))) (1000+x)) (100+x)) 100 = 3820057190563921071341628875975694869284582039271101546261571 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 48 1406564235620353792 26 667 (fun _ => (625,123035951856966811648))) (1000+x)) (200+x)) 100 = 221897862682025182692710254390266301505849770743033609397842 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 48 1406564235620353792 26 667 (fun _ => (625,123035951856966811648))) (1000+x)) (300+x)) 100 = 10073428818249322337856785161209539411073335898908765113280 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 48 1406564235620353792 26 667 (fun _ => (625,123035951856966811648))) (1000+x)) (400+x)) 100 = 357312678910850455394768766884841229615471778243747433729 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 48 1406564235620353792 26 667 (fun _ => (625,123035951856966811648))) (1500+x)) 100 = 9901039301161589391749809602208556722104041930646632188 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 48 1406564235620353792 26 667 (fun _ => (625,123035951856966811648))) (1500+x)) (100+x)) 100 = 214285195084183828234394246103413519238452234193301722 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 48 1406564235620353792 26 667 (fun _ => (625,123035951856966811648))) (1500+x)) (200+x)) 100 = 3621627109424825956538790280586872012949447747432610 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 48 1406564235620353792 26 667 (fun _ => (625,123035951856966811648))) (1500+x)) (300+x)) 100 = 47790366672568121350342366797515625849342565756930 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 48 1406564235620353792 26 667 (fun _ => (625,123035951856966811648))) (1500+x)) (400+x)) 100 = 492301223873672074781659803098348553009167968224 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower48_31
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower50_33 : Quote := ⟨50,33,28,1268213655067532032,217814873697043627,670,355,66,95820495652119838720⟩
theorem lower50_33_ok : Good lower50_33 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower50_33) (h:=630) (by decide +kernel) Acc.Rows40Orders.lower50_33.trialOK_here Acc.Rows40Orders.lower50_33.pricing⟩

def lower52_33 : Quote := ⟨52,33,27,1291272085159668992,195800148144573161,659,357,64,100733317519483305984⟩
theorem lower52_33_ok : Good lower52_33 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower52_33) (h:=620) (by decide +kernel) Acc.Rows40Orders.lower52_33.trialOK_here Acc.Rows40Orders.lower52_33.pricing⟩

def lower48_31 : Quote := ⟨48,31,26,1406564235620353792,236850821623275040,667,365,65,123035951856966811648⟩
theorem lower48_31_ok : Good lower48_31 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower48_31) (h:=625) (by decide +kernel) Acc.Rows40Orders.lower48_31.trialOK_here Acc.Rows40Orders.lower48_31.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
