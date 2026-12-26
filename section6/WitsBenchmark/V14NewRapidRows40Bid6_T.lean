/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M

@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower43_55
private theorem trial0 : blockTotal (blockTerm 43 80437187808765722624 715) 143 = 3236294784464409705784164639648 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 43 80437187808765722624 715) (143+x)) 143 = 62013980173622140120198982670215 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 43 80437187808765722624 715) (286+x)) 143 = 718783203533356291786308939733672 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 43 80437187808765722624 715) (429+x)) 143 = 4491888290539240338631125904641741 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 43 80437187808765722624 715) (572+x)) 143 = 5927846216821048894862157350780280 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,80437187808765722624))) (0+x)) 100 = 37520393181670078145384583181753814931807348636621152758033 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,80437187808765722624))) (0+x)) (100+x)) 100 = 567099998672958236050382182637778900438432641177155861820937 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,80437187808765722624))) (0+x)) (200+x)) 100 = 6781405417985647487684733372825973811506664293217961829670743 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,80437187808765722624))) (0+x)) (300+x)) 100 = 64745516597659440078259620431092864860860803214720494705179727 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,80437187808765722624))) (0+x)) (400+x)) 100 = 502299401082872877776323870245947964771151298061460105382716005 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,80437187808765722624))) (500+x)) 100 = 3292066348711795484544189769082518901026289224381520096039184940 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,80437187808765722624))) (500+x)) (100+x)) 100 = 20447962510300329045984093683240124966659738584066190316041165821 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,80437187808765722624))) (500+x)) (200+x)) 100 = 119552871064857066288812594923021660720744161084047566286526569014 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,80437187808765722624))) (500+x)) (300+x)) 100 = 50448869551432012833548530569221266345780998997642143931300189410 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,80437187808765722624))) (500+x)) (400+x)) 100 = 7717822943720609064463349785723062270360407897133965070928764497 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,80437187808765722624))) (1000+x)) 100 = 927780228429391282679402648515671886983353839123773348983096804 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,80437187808765722624))) (1000+x)) (100+x)) 100 = 88036456988067837945396339025623566017165875961191304924398137 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,80437187808765722624))) (1000+x)) (200+x)) 100 = 6540727790229726011944474048363623406396440479196123377038493 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,80437187808765722624))) (1000+x)) (300+x)) 100 = 379930331287978565181154744587928973489495488101049824805751 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,80437187808765722624))) (1000+x)) (400+x)) 100 = 17247544835755835360453050667985919970583977460855268020301 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,80437187808765722624))) (1500+x)) 100 = 611784200345934365854579329515422473084172486827295705416 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,80437187808765722624))) (1500+x)) (100+x)) 100 = 16952376776685834925133978111238870275447945773750422897 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,80437187808765722624))) (1500+x)) (200+x)) 100 = 366895154570577922352285949041151190316523330489483099 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,80437187808765722624))) (1500+x)) (300+x)) 100 = 6200883064204292697735663765424154945585772844160504 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,80437187808765722624))) (1500+x)) (400+x)) 100 = 81825783324538241794829418915418646330048828314420 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower43_55
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower43_53
private theorem trial0 : blockTotal (blockTerm 43 74625077048150999040 715) 143 = 3236290238536972887775108990691 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 43 74625077048150999040 715) (143+x)) 143 = 62012205276863638429070115364638 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 43 74625077048150999040 715) (286+x)) 143 = 718370574100852705331396026258621 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 43 74625077048150999040 715) (429+x)) 143 = 4447612824354004587988202451618840 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 43 74625077048150999040 715) (572+x)) 143 = 5593612735210702172379925463706677 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,74625077048150999040))) (0+x)) 100 = 37520393181670078145384583181753814931807348636621152758033 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,74625077048150999040))) (0+x)) (100+x)) 100 = 567099998672958236050382182637778900438432641177155861820937 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,74625077048150999040))) (0+x)) (200+x)) 100 = 6781405417985647487684733372825973811506664293217961829670743 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,74625077048150999040))) (0+x)) (300+x)) 100 = 64745516597659440078259620431092864860860803214720494705179727 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,74625077048150999040))) (0+x)) (400+x)) 100 = 502299401082872877776323870245947964771151298061460105382716005 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,74625077048150999040))) (500+x)) 100 = 3292066348711795484544189769082518901026289224381520096039184940 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,74625077048150999040))) (500+x)) (100+x)) 100 = 20447962510300329045984093683240124966659738584066190316041165821 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,74625077048150999040))) (500+x)) (200+x)) 100 = 115638181749487096538905088990388257352270490985777986575470973464 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,74625077048150999040))) (500+x)) (300+x)) 100 = 46720962193054776653434009003510928312892988815908595357067121742 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,74625077048150999040))) (500+x)) (400+x)) 100 = 7154273087850141691105671489283607691007557851088695645597225816 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,74625077048150999040))) (1000+x)) 100 = 860617894417633003962305868693276093912050559952276568339762637 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,74625077048150999040))) (1000+x)) (100+x)) 100 = 81673569795252522255312482499679721762623927460550866269204151 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,74625077048150999040))) (1000+x)) (200+x)) 100 = 6068101242975427275865101382337111768617042450271682937836940 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,74625077048150999040))) (1000+x)) (300+x)) 100 = 352477770639395792575267900777157264805376546860459219574180 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,74625077048150999040))) (1000+x)) (400+x)) 100 = 16001296710408642818972185299768022206595632273354090657456 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,74625077048150999040))) (1500+x)) 100 = 567578804047544589561230533344693127929433057901738744734 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,74625077048150999040))) (1500+x)) (100+x)) 100 = 15727457122830483842264255701156817649052227119904644889 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,74625077048150999040))) (1500+x)) (200+x)) 100 = 340384589793666402097726643274479007388458615856652483 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,74625077048150999040))) (1500+x)) (300+x)) 100 = 5752828872249703766514421532556790607490329128584760 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 43 1014570924054025472 40 762 (fun _ => (715,74625077048150999040))) (1500+x)) (400+x)) 100 = 75913337492976202187143162487706835196306834982766 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower43_53
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower44_52
private theorem trial0 : blockTotal (blockTerm 44 80437187808765722624 705) 141 = 3234476979627441766054624180598 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 44 80437187808765722624 705) (141+x)) 141 = 60042833070992558721920296045028 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 44 80437187808765722624 705) (282+x)) 141 = 683590898185324430707864207174103 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 44 80437187808765722624 705) (423+x)) 141 = 4266649637751376357569846627598887 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 44 80437187808765722624 705) (564+x)) 141 = 5693310283987845397439436671263389 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,80437187808765722624))) (0+x)) 100 = 37569601205002329728640841824516342881375926461116746012934 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,80437187808765722624))) (0+x)) (100+x)) 100 = 568341238349867748595486577709095548346873012992523820530762 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,80437187808765722624))) (0+x)) (200+x)) 100 = 6806492175241721531350163577110831458800433908280974934002588 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,80437187808765722624))) (0+x)) (300+x)) 100 = 65159602310765499153613485515833212862576756829718072342619813 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,80437187808765722624))) (0+x)) (400+x)) 100 = 508094303577742699762674929145341547123524840305499392180554640 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,80437187808765722624))) (500+x)) 100 = 3366927844724077621946439337500376291989821026307811893437710849 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,80437187808765722624))) (500+x)) (100+x)) 100 = 21614376939289862307374249594371871132289310476386638610712443954 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,80437187808765722624))) (500+x)) (200+x)) 100 = 112442463673115268149189866645128087983983433437367643609282668646 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,80437187808765722624))) (500+x)) (300+x)) 100 = 38993026624181731489444249332747015644348997285849693995317454021 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,80437187808765722624))) (500+x)) (400+x)) 100 = 5656533594312001463011385953334010206484844037103391476466405690 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,80437187808765722624))) (1000+x)) 100 = 648361961230991217952322782419948000131315668564418128991420071 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,80437187808765722624))) (1000+x)) (100+x)) 100 = 58591803152592526732928361732863259619631547816478066392268228 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,80437187808765722624))) (1000+x)) (200+x)) 100 = 4144208450249397857727089294456499621370218775597674966961709 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,80437187808765722624))) (1000+x)) (300+x)) 100 = 229148813930151566043924309766004204390583619186521318671820 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,80437187808765722624))) (1000+x)) (400+x)) 100 = 9901880510434171282666204052196916640120803496039996092159 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,80437187808765722624))) (1500+x)) 100 = 334308707902641813393592505500710827156117475383512712386 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,80437187808765722624))) (1500+x)) (100+x)) 100 = 8817029948849604150965994647592104168954332238001602659 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,80437187808765722624))) (1500+x)) (200+x)) 100 = 181618433923693979624935442466508037438298625042487151 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,80437187808765722624))) (1500+x)) (300+x)) 100 = 2921341915351400621032368010010023585833454040693737 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,80437187808765722624))) (1500+x)) (400+x)) 100 = 36687267414612078304248790097932709587881458168690 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower44_52
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower43_55 : Quote := ⟨43,55,40,1014570924054025472,468221665054403422,762,348,83,80437187808765722624⟩
theorem lower43_55_ok : Good lower43_55 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower43_55) (h:=715) (by decide +kernel) Acc.Rows40Orders.lower43_55.trialOK_here Acc.Rows40Orders.lower43_55.pricing⟩

def lower43_53 : Quote := ⟨43,53,40,1014570924054025472,449128885746800946,762,345,83,74625077048150999040⟩
theorem lower43_53_ok : Good lower43_53 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower43_53) (h:=715) (by decide +kernel) Acc.Rows40Orders.lower43_53.trialOK_here Acc.Rows40Orders.lower43_53.pricing⟩

def lower44_52 : Quote := ⟨44,52,40,968454063869751552,422816281420558624,751,348,81,80437187808765722624⟩
theorem lower44_52_ok : Good lower44_52 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower44_52) (h:=705) (by decide +kernel) Acc.Rows40Orders.lower44_52.trialOK_here Acc.Rows40Orders.lower44_52.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
