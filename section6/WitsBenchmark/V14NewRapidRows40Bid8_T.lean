/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M

@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower45_50
private theorem trial0 : blockTotal (blockTerm 45 72782577330947227648 700) 140 = 3305141952194756211203359231481 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 45 72782577330947227648 700) (140+x)) 140 = 60382279135436799322855936090065 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 45 72782577330947227648 700) (280+x)) 140 = 681088706901993143283655268956090 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 45 72782577330947227648 700) (420+x)) 140 = 4217016371769597583194590007939726 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 45 72782577330947227648 700) (560+x)) 140 = 5346586966224831046188289721610393 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,72782577330947227648))) (0+x)) 100 = 37623881343670202318548928185624666146639337380383550658742 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,72782577330947227648))) (0+x)) (100+x)) 100 = 569712986359207945487481262293714675787591837065734862302451 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,72782577330947227648))) (0+x)) (200+x)) 100 = 6834306454242496272096391107740068268653442485076743094079452 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,72782577330947227648))) (0+x)) (300+x)) 100 = 65621377536658201988810385896768934912966185750889097388204516 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,72782577330947227648))) (0+x)) (400+x)) 100 = 514628944662085007690901536186830583570856935777717332922538600 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,72782577330947227648))) (500+x)) 100 = 3453454012083402072548603524226559536272637005299247249835000727 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,72782577330947227648))) (500+x)) (100+x)) 100 = 23074634570293075840994200955622019498794247704020119949340108520 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,72782577330947227648))) (500+x)) (200+x)) 100 = 106074139857106923970598728957724188645654719537761358395579555639 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,72782577330947227648))) (500+x)) (300+x)) 100 = 30166584628822527853577824774436034792813312100146495731307826168 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,72782577330947227648))) (500+x)) (400+x)) 100 = 4156694975879050639772428258161233010931164953469412889024192864 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,72782577330947227648))) (1000+x)) 100 = 454168283452118379723142377071911193667425475097515548596927329 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,72782577330947227648))) (1000+x)) (100+x)) 100 = 39083447523714272924724531178784341119854197509435826574504540 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,72782577330947227648))) (1000+x)) (200+x)) 100 = 2631641494613608744766795117736614984414747340323594193939248 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,72782577330947227648))) (1000+x)) (300+x)) 100 = 138514712210066878393690456756268477798642645062867050602981 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,72782577330947227648))) (1000+x)) (400+x)) 100 = 5697299239245189677029195028223512922513020281109388001796 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,72782577330947227648))) (1500+x)) 100 = 183085799074493405165316441009498668043107479994859038291 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,72782577330947227648))) (1500+x)) (100+x)) 100 = 4595876045370984408688414085841483424443777752007370657 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,72782577330947227648))) (1500+x)) (200+x)) 100 = 90100877659390761698063032616246031626636821636218004 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,72782577330947227648))) (1500+x)) (300+x)) 100 = 1379302135927362321740660358911966734506550966253872 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,72782577330947227648))) (1500+x)) (400+x)) 100 = 16484884772649599524485952750775354151569422252741 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower45_50
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower47_50
private theorem trial0 : blockTotal (blockTerm 47 70985569093854257152 690) 138 = 3440628678244240692972223638137 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 47 70985569093854257152 690) (138+x)) 138 = 60870508965899077521919448417299 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 47 70985569093854257152 690) (276+x)) 138 = 674390808113294513178990176128999 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 47 70985569093854257152 690) (414+x)) 138 = 4191492705669509424457127645639144 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 47 70985569093854257152 690) (552+x)) 138 = 5363118934297648927394572944293382 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 47 876220343501203712 40 733 (fun _ => (690,70985569093854257152))) (0+x)) 100 = 37684060432013289690762638777163787355880737677892867105081 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 47 876220343501203712 40 733 (fun _ => (690,70985569093854257152))) (0+x)) (100+x)) 100 = 571236968756698872507477480271892003800561636702825468099901 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 47 876220343501203712 40 733 (fun _ => (690,70985569093854257152))) (0+x)) (200+x)) 100 = 6865318694741915291636514170522771228023847915247934357874776 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 47 876220343501203712 40 733 (fun _ => (690,70985569093854257152))) (0+x)) (300+x)) 100 = 66139587059147038428317608172898080937296296933206291171759728 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 47 876220343501203712 40 733 (fun _ => (690,70985569093854257152))) (0+x)) (400+x)) 100 = 522054799336345440956157519848012755089468824922837922302254150 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 47 876220343501203712 40 733 (fun _ => (690,70985569093854257152))) (500+x)) 100 = 3554615204895685187302960935962510353244952159335061183703083475 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 47 876220343501203712 40 733 (fun _ => (690,70985569093854257152))) (500+x)) (100+x)) 100 = 24959594404248410483184578649972005275673853360528368158038882766 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 47 876220343501203712 40 733 (fun _ => (690,70985569093854257152))) (500+x)) (200+x)) 100 = 93970673350508903724790814001597490099870377060487458025499489589 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 47 876220343501203712 40 733 (fun _ => (690,70985569093854257152))) (500+x)) (300+x)) 100 = 21093284507234785620350488884684968714551118654059442136845302712 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 47 876220343501203712 40 733 (fun _ => (690,70985569093854257152))) (500+x)) (400+x)) 100 = 2635338462888291386048299263147884337551295831880435179222651664 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 47 876220343501203712 40 733 (fun _ => (690,70985569093854257152))) (1000+x)) 100 = 261412074392433156593564045062957682658986756952850112261182227 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 47 876220343501203712 40 733 (fun _ => (690,70985569093854257152))) (1000+x)) (100+x)) 100 = 20393747101739605236872196804619547305465807798064918571856903 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 47 876220343501203712 40 733 (fun _ => (690,70985569093854257152))) (1000+x)) (200+x)) 100 = 1244398316426968467973877759765149879830192356352660155918340 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 47 876220343501203712 40 733 (fun _ => (690,70985569093854257152))) (1000+x)) (300+x)) 100 = 59347367563742884467593643672056729289154085649657836642571 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 47 876220343501203712 40 733 (fun _ => (690,70985569093854257152))) (1000+x)) (400+x)) 100 = 2211617166990644377679449652019754434114723040385640344916 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 47 876220343501203712 40 733 (fun _ => (690,70985569093854257152))) (1500+x)) 100 = 64386781774506044540038700679685614912092444795320495187 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 47 876220343501203712 40 733 (fun _ => (690,70985569093854257152))) (1500+x)) (100+x)) 100 = 1464126881333780456339845703031678985411295403558653533 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 47 876220343501203712 40 733 (fun _ => (690,70985569093854257152))) (1500+x)) (200+x)) 100 = 26000181284646428118401435354442542728028006170061822 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 47 876220343501203712 40 733 (fun _ => (690,70985569093854257152))) (1500+x)) (300+x)) 100 = 360507093590242753159302255651377093170024912398920 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 47 876220343501203712 40 733 (fun _ => (690,70985569093854257152))) (1500+x)) (400+x)) 100 = 3902285824055260362713251305330731311972639669343 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower47_50
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower50_50
private theorem trial0 : blockTotal (blockTerm 50 61097845530141564928 680) 136 = 3715200742879904063816712139690 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 50 61097845530141564928 680) (136+x)) 136 = 63632181558798877066600431579289 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 50 61097845530141564928 680) (272+x)) 136 = 692060205204836186987823312890818 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 50 61097845530141564928 680) (408+x)) 136 = 4288821067643036490313985496196007 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 50 61097845530141564928 680) (544+x)) 136 = 5188575015705343127538119491739130 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 50 807045053224792832 40 720 (fun _ => (680,61097845530141564928))) (0+x)) 100 = 37787679819111619909125760640314845524229360575204986238841 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 50 807045053224792832 40 720 (fun _ => (680,61097845530141564928))) (0+x)) (100+x)) 100 = 573868853211914208106103374253074838474454035641748404632496 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 50 807045053224792832 40 720 (fun _ => (680,61097845530141564928))) (0+x)) (200+x)) 100 = 6919153728053431458641865075066155430493080144910565035147331 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 50 807045053224792832 40 720 (fun _ => (680,61097845530141564928))) (0+x)) (300+x)) 100 = 67047639831626196317024773453653801091321584588674223655426695 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 50 807045053224792832 40 720 (fun _ => (680,61097845530141564928))) (0+x)) (400+x)) 100 = 535309499297159897013664768997659117934237833598512155863311076 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 50 807045053224792832 40 720 (fun _ => (680,61097845530141564928))) (500+x)) 100 = 3743155747461706916398862714012055830446453864818395847446491696 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 50 807045053224792832 40 720 (fun _ => (680,61097845530141564928))) (500+x)) (100+x)) 100 = 29126154856554985112059316115714726138807926657793989263692313942 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 50 807045053224792832 40 720 (fun _ => (680,61097845530141564928))) (500+x)) (200+x)) 100 = 75806748523212430252558956779625597267458747399572720298885893798 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 50 807045053224792832 40 720 (fun _ => (680,61097845530141564928))) (500+x)) (300+x)) 100 = 12000259639135739255973317276895436065760339436000855648576995524 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 50 807045053224792832 40 720 (fun _ => (680,61097845530141564928))) (500+x)) (400+x)) 100 = 1296824374412738094043396974883949241211951887023700647575649306 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 50 807045053224792832 40 720 (fun _ => (680,61097845530141564928))) (1000+x)) 100 = 111188939118991074724995418018856766335031003353816762210324415 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 50 807045053224792832 40 720 (fun _ => (680,61097845530141564928))) (1000+x)) (100+x)) 100 = 7485263069541156318577797733549977197270552560347900692022794 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 50 807045053224792832 40 720 (fun _ => (680,61097845530141564928))) (1000+x)) (200+x)) 100 = 393975207052056348011426941790617210548101433821025069188257 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 50 807045053224792832 40 720 (fun _ => (680,61097845530141564928))) (1000+x)) (300+x)) 100 = 16204718894308638854398268406858509058279858451550166835810 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 50 807045053224792832 40 720 (fun _ => (680,61097845530141564928))) (1000+x)) (400+x)) 100 = 520747391343289166377047392349251827369591968360252577790 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 50 807045053224792832 40 720 (fun _ => (680,61097845530141564928))) (1500+x)) 100 = 13071961185226146483171303476770549943805969206854317601 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 50 807045053224792832 40 720 (fun _ => (680,61097845530141564928))) (1500+x)) (100+x)) 100 = 256272180618347860233789983820132166776032480666660622 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 50 807045053224792832 40 720 (fun _ => (680,61097845530141564928))) (1500+x)) (200+x)) 100 = 3923122341625475338297952346097844549364917780128098 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 50 807045053224792832 40 720 (fun _ => (680,61097845530141564928))) (1500+x)) (300+x)) 100 = 46887638385382567184350875798459902161403977171361 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 50 807045053224792832 40 720 (fun _ => (680,61097845530141564928))) (1500+x)) (400+x)) 100 = 437432934204858812389768048661604397963861026752 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower50_50
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower45_50 : Quote := ⟨45,50,40,922337203685477632,387407515050443724,745,344,80,72782577330947227648⟩
theorem lower45_50_ok : Good lower45_50 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower45_50) (h:=700) (by decide +kernel) Acc.Rows40Orders.lower45_50.trialOK_here Acc.Rows40Orders.lower45_50.pricing⟩

def lower47_50 : Quote := ⟨47,50,40,876220343501203712,339176331992026894,733,343,78,70985569093854257152⟩
theorem lower47_50_ok : Good lower47_50 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower47_50) (h:=690) (by decide +kernel) Acc.Rows40Orders.lower47_50.trialOK_here Acc.Rows40Orders.lower47_50.pricing⟩

def lower50_50 : Quote := ⟨50,50,40,807045053224792832,282936428095014894,720,337,76,61097845530141564928⟩
theorem lower50_50_ok : Good lower50_50 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower50_50) (h:=680) (by decide +kernel) Acc.Rows40Orders.lower50_50.trialOK_here Acc.Rows40Orders.lower50_50.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
