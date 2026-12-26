/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.BP_V14CP94Depot033_M

@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower40_86
private theorem trial0 : blockTotal (blockTerm 40 119998183381895413760 760) 152 = 3446033931054138942324520725570 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 40 119998183381895413760 760) (152+x)) 152 = 75921978073778772743069779799882 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 40 119998183381895413760 760) (304+x)) 152 = 952005750037936336782642151060970 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 40 119998183381895413760 760) (456+x)) 152 = 6269096751593088417546071865494490 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 40 119998183381895413760 760) (608+x)) 152 = 10102100327093906445334564696484967 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 40 1268213655067532032 40 810 (fun _ => (760,119998183381895413760))) (0+x)) 100 = 37315138042799022129403350047868114924690419466107189280111 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 40 1268213655067532032 40 810 (fun _ => (760,119998183381895413760))) (0+x)) (100+x)) 100 = 561946307651433611041444869315016670092210757372229565496489 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 40 1268213655067532032 40 810 (fun _ => (760,119998183381895413760))) (0+x)) (200+x)) 100 = 6678061369782036841107146564970800233920354344753613974910297 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 40 1268213655067532032 40 810 (fun _ => (760,119998183381895413760))) (0+x)) (300+x)) 100 = 63063343749833669406598015688410656969023758536115115817797272 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 40 1268213655067532032 40 810 (fun _ => (760,119998183381895413760))) (0+x)) (400+x)) 100 = 479367661647219094276617656689525824269392013124387414771890726 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 40 1268213655067532032 40 810 (fun _ => (760,119998183381895413760))) (500+x)) 100 = 3011812448308541756035118567271536985623234585534123411065979833 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 40 1268213655067532032 40 810 (fun _ => (760,119998183381895413760))) (500+x)) (100+x)) 100 = 16717446491289319774775819012399493367078231131960767712328425895 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 40 1268213655067532032 40 810 (fun _ => (760,119998183381895413760))) (500+x)) (200+x)) 100 = 108846130795076882432294732779891876522823212565645683583491482885 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 40 1268213655067532032 40 810 (fun _ => (760,119998183381895413760))) (500+x)) (300+x)) 100 = 202685687764577591427589013444300042891065123882736175582953174718 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 40 1268213655067532032 40 810 (fun _ => (760,119998183381895413760))) (500+x)) (400+x)) 100 = 37569909969295835704156339900773793824575944322043180887992548176 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 40 1268213655067532032 40 810 (fun _ => (760,119998183381895413760))) (1000+x)) 100 = 5167389732645004181027574236895294697461998119066122635197591693 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 40 1268213655067532032 40 810 (fun _ => (760,119998183381895413760))) (1000+x)) (100+x)) 100 = 565810127323840806119871869845841697802194335693997831153162815 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 40 1268213655067532032 40 810 (fun _ => (760,119998183381895413760))) (1000+x)) (200+x)) 100 = 48686284819167722170360535006235572631917802146212875553584130 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 40 1268213655067532032 40 810 (fun _ => (760,119998183381895413760))) (1000+x)) (300+x)) 100 = 3278088520518563459537284593213726462722666214668989631923710 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 40 1268213655067532032 40 810 (fun _ => (760,119998183381895413760))) (1000+x)) (400+x)) 100 = 172538164483365079937365317431730606380416583602283549422114 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 40 1268213655067532032 40 810 (fun _ => (760,119998183381895413760))) (1500+x)) 100 = 7096715926761113945986531379198822620761624269433444784269 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 40 1268213655067532032 40 810 (fun _ => (760,119998183381895413760))) (1500+x)) (100+x)) 100 = 228056735417071366146795382083687519730155547636515416691 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 40 1268213655067532032 40 810 (fun _ => (760,119998183381895413760))) (1500+x)) (200+x)) 100 = 5724750016814109785153073594233939150097624098490111819 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 40 1268213655067532032 40 810 (fun _ => (760,119998183381895413760))) (1500+x)) (300+x)) 100 = 112232138474498099075529825762477100177676199641505001 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 40 1268213655067532032 40 810 (fun _ => (760,119998183381895413760))) (1500+x)) (400+x)) 100 = 1718096783882915625252679074113983726831232919470348 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower40_86
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower40_74
private theorem trial0 : blockTotal (blockTerm 40 119998183381895413760 745) 149 = 3216942579597937127932654358908 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 40 119998183381895413760 745) (149+x)) 149 = 67694690209347614865507505478637 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 40 119998183381895413760 745) (298+x)) 149 = 827685872259623727005181321659958 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 40 119998183381895413760 745) (447+x)) 149 = 5396528999475960478197837550704252 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 40 119998183381895413760 745) (596+x)) 149 = 8717223083569180778802223613009866 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,119998183381895413760))) (0+x)) 100 = 37362302374677670357150826198651177500622065127853300753264 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,119998183381895413760))) (0+x)) (100+x)) 100 = 563127168217989989531732671363239990517100738836455760601006 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,119998183381895413760))) (0+x)) (200+x)) 100 = 6701624925940833392493642316224526219235030455623293749142910 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,119998183381895413760))) (0+x)) (300+x)) 100 = 63443589508827062239494126354810359017202253545219945166450578 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,119998183381895413760))) (0+x)) (400+x)) 100 = 484467664065022190860128970062103035687034737079251533125395412 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,119998183381895413760))) (500+x)) 100 = 3072041010435240608458081359000643483696947395949077626554615059 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,119998183381895413760))) (500+x)) (100+x)) 100 = 17446134853026285410383771603118286318683731074200360096847765783 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,119998183381895413760))) (500+x)) (200+x)) 100 = 125933366690061450163684258085163303612235408479199976828381105494 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,119998183381895413760))) (500+x)) (300+x)) 100 = 152808253848500609069314687386451370534228300831857285390002671843 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,119998183381895413760))) (500+x)) (400+x)) 100 = 27725434546011259140958794466867381238723052389109246427692531231 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,119998183381895413760))) (1000+x)) 100 = 3822794195023273421058468889722190297552584438771551403394529618 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,119998183381895413760))) (1000+x)) (100+x)) 100 = 419051334437858773341469294690601466016223219883391596974261765 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,119998183381895413760))) (1000+x)) (200+x)) 100 = 36066140624151099093852502662688079093003798366139063843813528 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,119998183381895413760))) (1000+x)) (300+x)) 100 = 2428452038303325281961120031481878081962381529818750620664271 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,119998183381895413760))) (1000+x)) (400+x)) 100 = 127819296431004518302875601853052664191189124071787311934568 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,119998183381895413760))) (1500+x)) 100 = 5257375767008608016390516602206799834469380520347402106097 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,119998183381895413760))) (1500+x)) (100+x)) 100 = 168948581797660551873695084593047796003237142406455636736 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,119998183381895413760))) (1500+x)) (200+x)) 100 = 4240999110305034841222905096911440029807128422349025063 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,119998183381895413760))) (1500+x)) (300+x)) 100 = 83143613098136606320463636375800314020565095589334135 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,119998183381895413760))) (1500+x)) (400+x)) 100 = 1272797402333252724253127159068791513989060978809072 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower40_74
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower40_86 : Quote := ⟨40,86,40,1268213655067532032,865078602081156130,810,364,92,119998183381895413760⟩
theorem lower40_86_ok : Good lower40_86 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower40_86) (h:=760) (by decide +kernel) Acc.Rows40Orders.lower40_86.trialOK_here Acc.Rows40Orders.lower40_86.pricing⟩

def lower40_74 : Quote := ⟨40,74,40,1199038364791121152,765131555047938754,795,364,89,119998183381895413760⟩
theorem lower40_74_ok : Good lower40_74 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower40_74) (h:=745) (by decide +kernel) Acc.Rows40Orders.lower40_74.trialOK_here Acc.Rows40Orders.lower40_74.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
