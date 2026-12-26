/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.BP_V14CP94Depot033_M

@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief48_27_24
private theorem trial0 : blockTotal (blockTerm 48 105898025150340399104 620) 124 = 2572680843054226655543314814270 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 48 105898025150340399104 620) (124+x)) 124 = 36041616076514561381695032747522 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 48 105898025150340399104 620) (248+x)) 124 = 344816288000444446503954366203177 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 48 105898025150340399104 620) (372+x)) 124 = 2040675347359781660979374037123589 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 48 105898025150340399104 620) (496+x)) 124 = 3213655555837505129316338325310929 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 48 1567973246265312512 24 662 (fun _ => (620,105898025150340399104))) (0+x)) 100 = 136808288222731570768250871621311169293711131760796148446744 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 662 (fun _ => (620,105898025150340399104))) (0+x)) (100+x)) 100 = 1777712428765767086599650469476953298150833854900309926962053 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 662 (fun _ => (620,105898025150340399104))) (0+x)) (200+x)) 100 = 18589214007581999840315404834472025159056241617070885637283505 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 662 (fun _ => (620,105898025150340399104))) (0+x)) (300+x)) 100 = 159356473030676457361079863754934254800501838080641181019610724 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 662 (fun _ => (620,105898025150340399104))) (0+x)) (400+x)) 100 = 1164794094240549947198746094513698988489699230326561409231458087 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 48 1567973246265312512 24 662 (fun _ => (620,105898025150340399104))) (500+x)) 100 = 8122682441795603852466659875964211785498282707417886375662442827 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 662 (fun _ => (620,105898025150340399104))) (500+x)) (100+x)) 100 = 50030087412284484399485026033666629952869161927784034225640669025 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 662 (fun _ => (620,105898025150340399104))) (500+x)) (200+x)) 100 = 20589556939130480976677132195745011957703274067774446325288166577 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 662 (fun _ => (620,105898025150340399104))) (500+x)) (300+x)) 100 = 3159165687724404142407298158262481863246090405108719386286210249 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 662 (fun _ => (620,105898025150340399104))) (500+x)) (400+x)) 100 = 380328315403768235654989274126825511153190896410187055503322439 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 48 1567973246265312512 24 662 (fun _ => (620,105898025150340399104))) (1000+x)) 100 = 36050288007709469436282057982650434509045592027615315420499489 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 662 (fun _ => (620,105898025150340399104))) (1000+x)) (100+x)) 100 = 2678685802029758368631743631155946205559360510323062992217151 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 662 (fun _ => (620,105898025150340399104))) (1000+x)) (200+x)) 100 = 155599261330114878117450958231636980497116954782467826936147 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 662 (fun _ => (620,105898025150340399104))) (1000+x)) (300+x)) 100 = 7063695749858963920662344493616262289663207866815788825363 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 662 (fun _ => (620,105898025150340399104))) (1000+x)) (400+x)) 100 = 250555023431523876398334797471964046209523969382248637559 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 48 1567973246265312512 24 662 (fun _ => (620,105898025150340399104))) (1500+x)) 100 = 6942813098663688865651558763999859165033193972263255607 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 662 (fun _ => (620,105898025150340399104))) (1500+x)) (100+x)) 100 = 150261201353198111792570479441519217843542607581361167 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 662 (fun _ => (620,105898025150340399104))) (1500+x)) (200+x)) 100 = 2539559674813358756719263776190093475748744423710160 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 662 (fun _ => (620,105898025150340399104))) (1500+x)) (300+x)) 100 = 33511591444687691207056122064228223619779756454476 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 662 (fun _ => (620,105898025150340399104))) (1500+x)) (400+x)) 100 = 345211778950283383403495531082979004368399116284 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief48_27_24
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief50_28_28
private theorem trial0 : blockTotal (blockTerm 50 88896840698030030848 620) 124 = 2791553324010720216032122035840 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 50 88896840698030030848 620) (124+x)) 124 = 39110491388495477455797440308721 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 50 88896840698030030848 620) (248+x)) 124 = 374383642285866307281958435597820 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 50 88896840698030030848 620) (372+x)) 124 = 2208282497664870352980163073765816 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 50 88896840698030030848 620) (496+x)) 124 = 3198664614169135903454090551535167 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 50 1245155224975395072 28 660 (fun _ => (620,88896840698030030848))) (0+x)) 100 = 104815533629636669962698543332902424780139162879689994251550 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 50 1245155224975395072 28 660 (fun _ => (620,88896840698030030848))) (0+x)) (100+x)) 100 = 1416823627723863942500392109699965957454148697700498167328811 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 50 1245155224975395072 28 660 (fun _ => (620,88896840698030030848))) (0+x)) (200+x)) 100 = 15390923096962217747559323646809495766920733447043665292988170 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 50 1245155224975395072 28 660 (fun _ => (620,88896840698030030848))) (0+x)) (300+x)) 100 = 136932422367905190735880368140777924821677771157130579175904809 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 50 1245155224975395072 28 660 (fun _ => (620,88896840698030030848))) (0+x)) (400+x)) 100 = 1039316720393518384632794513073025621501480318645579254591637383 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 50 1245155224975395072 28 660 (fun _ => (620,88896840698030030848))) (500+x)) 100 = 7583796594841107537857647565736893263903577348630930634511887294 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 50 1245155224975395072 28 660 (fun _ => (620,88896840698030030848))) (500+x)) (100+x)) 100 = 48931276634969693918128095409891063430408460040539373398392664594 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 50 1245155224975395072 28 660 (fun _ => (620,88896840698030030848))) (500+x)) (200+x)) 100 = 18905290460610615698045336797683896944081541968139356254276411222 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 50 1245155224975395072 28 660 (fun _ => (620,88896840698030030848))) (500+x)) (300+x)) 100 = 2619669225436552237232718459622825254616899342267808978987780278 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 50 1245155224975395072 28 660 (fun _ => (620,88896840698030030848))) (500+x)) (400+x)) 100 = 285997852239727196339584583328576228133039973176513749959813258 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 50 1245155224975395072 28 660 (fun _ => (620,88896840698030030848))) (1000+x)) 100 = 24572816446668032538239233561607244015055585149931585908272295 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 50 1245155224975395072 28 660 (fun _ => (620,88896840698030030848))) (1000+x)) (100+x)) 100 = 1654641457220414215955245970073930445583210299741937243453805 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 50 1245155224975395072 28 660 (fun _ => (620,88896840698030030848))) (1000+x)) (200+x)) 100 = 87091494083717665524905808013596632107668059656672717164079 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 50 1245155224975395072 28 660 (fun _ => (620,88896840698030030848))) (1000+x)) (300+x)) 100 = 3582195266009163794626957817318078976660249361381671267078 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 50 1245155224975395072 28 660 (fun _ => (620,88896840698030030848))) (1000+x)) (400+x)) 100 = 115115800018100742648343661424050635614568470883967355300 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 50 1245155224975395072 28 660 (fun _ => (620,88896840698030030848))) (1500+x)) 100 = 2889672263603231486637554770976710703009199365246688632 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 50 1245155224975395072 28 660 (fun _ => (620,88896840698030030848))) (1500+x)) (100+x)) 100 = 56651224920311484729576731980319876863675109491140452 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 50 1245155224975395072 28 660 (fun _ => (620,88896840698030030848))) (1500+x)) (200+x)) 100 = 867240781606197307809334323202912285562644576974093 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 50 1245155224975395072 28 660 (fun _ => (620,88896840698030030848))) (1500+x)) (300+x)) 100 = 10364925865769575779206177528669526816787352300663 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 50 1245155224975395072 28 660 (fun _ => (620,88896840698030030848))) (1500+x)) (400+x)) 100 = 96698408900659908952170529576256162290137843567 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief50_28_28
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief69_28_20
private theorem trial0 : blockTotal (blockTerm 69 41991894190096736256 575) 115 = 4269210543478251166334490139465 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 69 41991894190096736256 575) (115+x)) 115 = 51123069254815991823938877008991 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 69 41991894190096736256 575) (230+x)) 115 = 442077206661350800720929462017569 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 69 41991894190096736256 575) (345+x)) 115 = 2532950310329880495677714019079640 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 69 41991894190096736256 575) (460+x)) 115 = 2788733300287002978959309785666025 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 69 1614090106449586432 20 604 (fun _ => (575,41991894190096736256))) (0+x)) 100 = 180111251455748146743546594494205058455206247814128442776701 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 69 1614090106449586432 20 604 (fun _ => (575,41991894190096736256))) (0+x)) (100+x)) 100 = 2302648058800292708080849176392494332489270581089525736218846 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 69 1614090106449586432 20 604 (fun _ => (575,41991894190096736256))) (0+x)) (200+x)) 100 = 24017270051405756864036606491251458963007906994684693394707288 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 69 1614090106449586432 20 604 (fun _ => (575,41991894190096736256))) (0+x)) (300+x)) 100 = 210837553536990172292682175663663349011266244157875653863529031 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 69 1614090106449586432 20 604 (fun _ => (575,41991894190096736256))) (0+x)) (400+x)) 100 = 1686294986165290136657319728855396372749514602066875834959167753 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 69 1614090106449586432 20 604 (fun _ => (575,41991894190096736256))) (500+x)) 100 = 18114883726927274924129656157188421754611808677146911910107446347 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 69 1614090106449586432 20 604 (fun _ => (575,41991894190096736256))) (500+x)) (100+x)) 100 = 10510479521930893033164370967167385045602015553397465434868556169 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 69 1614090106449586432 20 604 (fun _ => (575,41991894190096736256))) (500+x)) (200+x)) 100 = 613434879489083759355882212450466461692483962387322966369927914 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 69 1614090106449586432 20 604 (fun _ => (575,41991894190096736256))) (500+x)) (300+x)) 100 = 33729104997302919273099172694233094837017771097533320805046219 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 69 1614090106449586432 20 604 (fun _ => (575,41991894190096736256))) (500+x)) (400+x)) 100 = 1453604471349071380873171252293866722809038074327733912519954 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 69 1614090106449586432 20 604 (fun _ => (575,41991894190096736256))) (1000+x)) 100 = 48986261060530044273536059816376132050509447865292913060819 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 69 1614090106449586432 20 604 (fun _ => (575,41991894190096736256))) (1000+x)) (100+x)) 100 = 1291959133310952532389990139300828865677069441151621628846 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 69 1614090106449586432 20 604 (fun _ => (575,41991894190096736256))) (1000+x)) (200+x)) 100 = 26612543410579328058347103057494763713427451016635550016 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 69 1614090106449586432 20 604 (fun _ => (575,41991894190096736256))) (1000+x)) (300+x)) 100 = 428064138980560843053380090082722425171832110971066057 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 69 1614090106449586432 20 604 (fun _ => (575,41991894190096736256))) (1000+x)) (400+x)) 100 = 5375784146750935812480894870845697352813615344264200 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 69 1614090106449586432 20 604 (fun _ => (575,41991894190096736256))) (1500+x)) 100 = 52700531509627117847958669301086430609713711664711 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 69 1614090106449586432 20 604 (fun _ => (575,41991894190096736256))) (1500+x)) (100+x)) 100 = 403239074116411748882722820071123315401607462528 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 69 1614090106449586432 20 604 (fun _ => (575,41991894190096736256))) (1500+x)) (200+x)) 100 = 2407886780364051756413706245868779404387314025 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 69 1614090106449586432 20 604 (fun _ => (575,41991894190096736256))) (1500+x)) (300+x)) 100 = 11230109851404205377158058840953490193492888 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 69 1614090106449586432 20 604 (fun _ => (575,41991894190096736256))) (1500+x)) (400+x)) 100 = 42060690403738731002407254198720648993416 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief69_28_20
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def brief48_27_24 : Quote := ⟨48,27,24,1567973246265312512,192921968605146459,662,359,64,105898025150340399104⟩
theorem brief48_27_24_ok : Good brief48_27_24 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=brief48_27_24) (h:=620) (by decide +kernel) Acc.Rows34Orders.brief48_27_24.trialOK_here Acc.Rows34Orders.brief48_27_24.pricing⟩

def brief50_28_28 : Quote := ⟨50,28,28,1245155224975395072,183422687994653510,660,352,64,88896840698030030848⟩
theorem brief50_28_28_ok : Good brief50_28_28 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=brief50_28_28) (h:=620) (by decide +kernel) Acc.Rows34Orders.brief50_28_28.trialOK_here Acc.Rows34Orders.brief50_28_28.pricing⟩

def brief69_28_20 : Quote := ⟨69,28,20,1614090106449586432,71939220617460984,604,322,55,41991894190096736256⟩
theorem brief69_28_20_ok : Good brief69_28_20 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=brief69_28_20) (h:=575) (by decide +kernel) Acc.Rows34Orders.brief69_28_20.trialOK_here Acc.Rows34Orders.brief69_28_20.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Pack
