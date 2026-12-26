/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.BP_V14CP94Depot033_M

@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief43_47_40
private theorem trial0 : blockTotal (blockTerm 43 82473464912770514944 700) 140 = 3017854952243033936568520466787 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 43 82473464912770514944 700) (140+x)) 140 = 55127660847213360347024926361515 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 43 82473464912770514944 700) (280+x)) 140 = 621045345179010144989305861703052 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 43 82473464912770514944 700) (420+x)) 140 = 3827435331687317601907051326473085 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 43 82473464912770514944 700) (560+x)) 140 = 5101919025834346412289643424387117 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 43 945395633777614592 40 747 (fun _ => (700,82473464912770514944))) (0+x)) 100 = 37596059477460305663982192060011510248133262957874909269272 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 43 945395633777614592 40 747 (fun _ => (700,82473464912770514944))) (0+x)) (100+x)) 100 = 569009545277470721931625729913078615062880427765835565074593 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 43 945395633777614592 40 747 (fun _ => (700,82473464912770514944))) (0+x)) (200+x)) 100 = 6820031306587655211705571688934040603403628679292754445172162 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 43 945395633777614592 40 747 (fun _ => (700,82473464912770514944))) (0+x)) (300+x)) 100 = 65384028099957380390112424134984809194796518277302200498359465 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 43 945395633777614592 40 747 (fun _ => (700,82473464912770514944))) (0+x)) (400+x)) 100 = 511260569684726451801673977844666346337318057605326908160407605 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 43 945395633777614592 40 747 (fun _ => (700,82473464912770514944))) (500+x)) 100 = 3408568238062550585433878152301313371097023027062404194597216867 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 43 945395633777614592 40 747 (fun _ => (700,82473464912770514944))) (500+x)) (100+x)) 100 = 22301112765478042636501657177753890026081670987877502708337016996 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 43 945395633777614592 40 747 (fun _ => (700,82473464912770514944))) (500+x)) (200+x)) 100 = 111635208906496495434653457104847997796400721874831353602269554356 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 43 945395633777614592 40 747 (fun _ => (700,82473464912770514944))) (500+x)) (300+x)) 100 = 37641413440096733602996090518122106730711343516418766970992719060 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 43 945395633777614592 40 747 (fun _ => (700,82473464912770514944))) (500+x)) (400+x)) 100 = 5722664647078549091617829314538838979893551226677375551908705642 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 43 945395633777614592 40 747 (fun _ => (700,82473464912770514944))) (1000+x)) 100 = 688793923205931419177111382673811662210970593327819436540614135 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 43 945395633777614592 40 747 (fun _ => (700,82473464912770514944))) (1000+x)) (100+x)) 100 = 65378736459131467306927996987320162653099853089618759023139423 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 43 945395633777614592 40 747 (fun _ => (700,82473464912770514944))) (1000+x)) (200+x)) 100 = 4857583769662170150749068692242069787609439104278524554732717 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 43 945395633777614592 40 747 (fun _ => (700,82473464912770514944))) (1000+x)) (300+x)) 100 = 282163577634955255629547157170296879238221474594396358256315 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 43 945395633777614592 40 747 (fun _ => (700,82473464912770514944))) (1000+x)) (400+x)) 100 = 12809277198235100415790482821525622748288976067738817175575 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 43 945395633777614592 40 747 (fun _ => (700,82473464912770514944))) (1500+x)) 100 = 454355346056722748708403286514102245402337563433947211207 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 43 945395633777614592 40 747 (fun _ => (700,82473464912770514944))) (1500+x)) (100+x)) 100 = 12590065431150717275100207921300962425134519526713973470 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 43 945395633777614592 40 747 (fun _ => (700,82473464912770514944))) (1500+x)) (200+x)) 100 = 272482972160912586881332443345663124755061179174143802 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 43 945395633777614592 40 747 (fun _ => (700,82473464912770514944))) (1500+x)) (300+x)) 100 = 4605225843438817011576338406430655948916828876384590 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 43 945395633777614592 40 747 (fun _ => (700,82473464912770514944))) (1500+x)) (400+x)) 100 = 60769765876440828392403888632631199871398388882146 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief43_47_40
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief44_43_40
private theorem trial0 : blockTotal (blockTerm 44 67523562036997439488 695) 139 = 3086837881802979973771504410064 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 44 67523562036997439488 695) (139+x)) 139 = 55488205153158467433973971255618 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 44 67523562036997439488 695) (278+x)) 139 = 618741912217839606475251656208749 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 44 67523562036997439488 695) (417+x)) 139 = 3729495475141478493139897257895660 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 44 67523562036997439488 695) (556+x)) 139 = 4416909855036152427436693674010671 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,67523562036997439488))) (0+x)) 100 = 37623881343670202318548928185624666146639337380383550658742 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,67523562036997439488))) (0+x)) (100+x)) 100 = 569712986359207945487481262293714675787591837065734862302451 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,67523562036997439488))) (0+x)) (200+x)) 100 = 6834306454242496272096391107740068268653442485076743094079452 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,67523562036997439488))) (0+x)) (300+x)) 100 = 65621377536658201988810385896768934912966185750889097388204516 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,67523562036997439488))) (0+x)) (400+x)) 100 = 514628944662085007690901536186830583570856935777717332922538600 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,67523562036997439488))) (500+x)) 100 = 3453454012083402072548603524226559536272637005299247249835000727 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,67523562036997439488))) (500+x)) (100+x)) 100 = 23074634570293075840994200955622019498794247704020119949340108520 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,67523562036997439488))) (500+x)) (200+x)) 100 = 94952963837206534555687540546030265483828956101388591811908193298 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,67523562036997439488))) (500+x)) (300+x)) 100 = 26189015601871302979798011841144399436572465768742019005880452061 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,67523562036997439488))) (500+x)) (400+x)) 100 = 3801510833551603134030386681572197104619212134459984037009143737 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,67523562036997439488))) (1000+x)) 100 = 436604621733798353326371190546704992418305023030636366411301578 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,67523562036997439488))) (1000+x)) (100+x)) 100 = 39469838702492904459105466790880890998581752354158381094263324 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,67523562036997439488))) (1000+x)) (200+x)) 100 = 2791850165937373492125713315982112179686029755273912095063327 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,67523562036997439488))) (1000+x)) (300+x)) 100 = 154372846894881305324693411684947352178972346855816252340089 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,67523562036997439488))) (1000+x)) (400+x)) 100 = 6670698567502088034090390717129806140765600898457100305290 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,67523562036997439488))) (1500+x)) 100 = 225217100799047142197337005280524128924388480635356461894 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,67523562036997439488))) (1500+x)) (100+x)) 100 = 5939857073973055234380895175125950596758618289435350500 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,67523562036997439488))) (1500+x)) (200+x)) 100 = 122352713675273930135589877807444847434138822870629309 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,67523562036997439488))) (1500+x)) (300+x)) 100 = 1968049736164074948957456059837828198916486127598919 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,67523562036997439488))) (1500+x)) (400+x)) 100 = 24715479752317660666101945006896845486111797426469 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief44_43_40
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief44_44_40
private theorem trial0 : blockTotal (blockTerm 44 70985569093854257152 695) 139 = 3086841315735034222108871194828 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 44 70985569093854257152 695) (139+x)) 139 = 55489445298828250026468406312763 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 44 70985569093854257152 695) (278+x)) 139 = 619015455569170995523259466029889 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 44 70985569093854257152 695) (417+x)) 139 = 3757179511132046485725177187485133 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 44 70985569093854257152 695) (556+x)) 139 = 4600331981470268212072506107557945 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,70985569093854257152))) (0+x)) 100 = 37623881343670202318548928185624666146639337380383550658742 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,70985569093854257152))) (0+x)) (100+x)) 100 = 569712986359207945487481262293714675787591837065734862302451 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,70985569093854257152))) (0+x)) (200+x)) 100 = 6834306454242496272096391107740068268653442485076743094079452 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,70985569093854257152))) (0+x)) (300+x)) 100 = 65621377536658201988810385896768934912966185750889097388204516 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,70985569093854257152))) (0+x)) (400+x)) 100 = 514628944662085007690901536186830583570856935777717332922538600 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,70985569093854257152))) (500+x)) 100 = 3453454012083402072548603524226559536272637005299247249835000727 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,70985569093854257152))) (500+x)) (100+x)) 100 = 23074634570293075840994200955622019498794247704020119949340108520 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,70985569093854257152))) (500+x)) (200+x)) 100 = 97766644645300402775404405875929940660573342507534733808551801403 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,70985569093854257152))) (500+x)) (300+x)) 100 = 27564787156979045753228262991637950098301667499189175153092089142 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,70985569093854257152))) (500+x)) (400+x)) 100 = 3997847465984923173681988961108959196499762362114807318568725578 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,70985569093854257152))) (1000+x)) 100 = 459015644229465237596638534871917493257382706152094484068577694 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,70985569093854257152))) (1000+x)) (100+x)) 100 = 41493810616433378807877852157139909431568121995835178958765862 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,70985569093854257152))) (1000+x)) (200+x)) 100 = 2934994092963735623353223333790032674866546217124975494890361 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,70985569093854257152))) (1000+x)) (300+x)) 100 = 162287729822517069932633392334883280604722044290514676275283 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,70985569093854257152))) (1000+x)) (400+x)) 100 = 7012712686344266536242246708719024131994814632835650787710 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,70985569093854257152))) (1500+x)) 100 = 236764228828009501255062562502975505608585482914544185255 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,70985569093854257152))) (1500+x)) (100+x)) 100 = 6244400059521507521483411366092001940771246875087159028 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,70985569093854257152))) (1500+x)) (200+x)) 100 = 128625871452448897375540876064980372761895383992247362 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,70985569093854257152))) (1500+x)) (300+x)) 100 = 2068953803864373583657574264411884307815507551425221 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 44 922337203685477632 40 741 (fun _ => (695,70985569093854257152))) (1500+x)) (400+x)) 100 = 25982669496686740332817095925182182025489961713513 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief44_44_40
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def brief43_47_40 : Quote := ⟨43,47,40,945395633777614592,419788784637061191,747,349,80,82473464912770514944⟩
theorem brief43_47_40_ok : Good brief43_47_40 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=brief43_47_40) (h:=700) (by decide +kernel) Acc.Rows34Orders.brief43_47_40.trialOK_here Acc.Rows34Orders.brief43_47_40.pricing⟩

def brief44_43_40 : Quote := ⟨44,43,40,922337203685477632,351733980702743507,741,341,79,67523562036997439488⟩
theorem brief44_43_40_ok : Good brief44_43_40 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=brief44_43_40) (h:=695) (by decide +kernel) Acc.Rows34Orders.brief44_43_40.trialOK_here Acc.Rows34Orders.brief44_43_40.pricing⟩

def brief44_44_40 : Quote := ⟨44,44,40,922337203685477632,361903613993128801,741,343,79,70985569093854257152⟩
theorem brief44_44_40_ok : Good brief44_44_40 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=brief44_44_40) (h:=695) (by decide +kernel) Acc.Rows34Orders.brief44_44_40.trialOK_here Acc.Rows34Orders.brief44_44_40.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Pack
