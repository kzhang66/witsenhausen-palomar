/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M

@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower44_51
private theorem trial0 : blockTotal (blockTerm 44 76514219867785101312 705) 141 = 3234474323132198896824643225482 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 44 76514219867785101312 705) (141+x)) 141 = 60041799413589880304707659063737 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 44 76514219867785101312 705) (282+x)) 141 = 683347856929403392705268419218476 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 44 76514219867785101312 705) (423+x)) 141 = 4239660487982185757727607209873984 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 44 76514219867785101312 705) (564+x)) 141 = 5479762723386426953330672484956400 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,76514219867785101312))) (0+x)) 100 = 37569601205002329728640841824516342881375926461116746012934 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,76514219867785101312))) (0+x)) (100+x)) 100 = 568341238349867748595486577709095548346873012992523820530762 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,76514219867785101312))) (0+x)) (200+x)) 100 = 6806492175241721531350163577110831458800433908280974934002588 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,76514219867785101312))) (0+x)) (300+x)) 100 = 65159602310765499153613485515833212862576756829718072342619813 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,76514219867785101312))) (0+x)) (400+x)) 100 = 508094303577742699762674929145341547123524840305499392180554640 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,76514219867785101312))) (500+x)) 100 = 3366927844724077621946439337500376291989821026307811893437710849 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,76514219867785101312))) (500+x)) (100+x)) 100 = 21614376939289862307374249594371871132289310476386638610712443954 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,76514219867785101312))) (500+x)) (200+x)) 100 = 109444148791024161724254496786583086605918686799264742843443118496 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,76514219867785101312))) (500+x)) (300+x)) 100 = 37043616002181970722395792592716126147783427028226929467121942102 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,76514219867785101312))) (500+x)) (400+x)) 100 = 5378203099508911190588002421442495408463311864598773131571084859 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,76514219867785101312))) (1000+x)) 100 = 616695317559401633124048470876309018990125109979843318294916846 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,76514219867785101312))) (1000+x)) (100+x)) 100 = 55733693451850981750901008947990882449788633393457715918740203 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,76514219867785101312))) (1000+x)) (200+x)) 100 = 3942088158151753530481138977116777954192650514253196817520524 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,76514219867785101312))) (1000+x)) (300+x)) 100 = 217973062335655978742551626716824000862281282221961057039769 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,76514219867785101312))) (1000+x)) (400+x)) 100 = 9418959937760898916817276697662890941276628776209293685097 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,76514219867785101312))) (1500+x)) 100 = 318004279195421589123209404522836138241416166064283717810 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,76514219867785101312))) (1500+x)) (100+x)) 100 = 8387018322157145766808066811985586981503137545851714739 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,76514219867785101312))) (1500+x)) (200+x)) 100 = 172760798375523027954216207122841960206452186591288451 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,76514219867785101312))) (1500+x)) (300+x)) 100 = 2778866388901362104127042794359527780069584450343389 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,76514219867785101312))) (1500+x)) (400+x)) 100 = 34898008269292474120445782716445356721084781078118 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower44_51
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower45_51
private theorem trial0 : blockTotal (blockTerm 45 74625077048150999040 700) 140 = 3305143133138338560777896382317 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 45 74625077048150999040 700) (140+x)) 140 = 60382753611858695607690446862047 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 45 74625077048150999040 700) (280+x)) 140 = 681204734671752706733500517955136 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 45 74625077048150999040 700) (420+x)) 140 = 4230451831759672760058097260274043 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 45 74625077048150999040 700) (560+x)) 140 = 5450695597223682398320728503941018 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,74625077048150999040))) (0+x)) 100 = 37623881343670202318548928185624666146639337380383550658742 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,74625077048150999040))) (0+x)) (100+x)) 100 = 569712986359207945487481262293714675787591837065734862302451 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,74625077048150999040))) (0+x)) (200+x)) 100 = 6834306454242496272096391107740068268653442485076743094079452 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,74625077048150999040))) (0+x)) (300+x)) 100 = 65621377536658201988810385896768934912966185750889097388204516 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,74625077048150999040))) (0+x)) (400+x)) 100 = 514628944662085007690901536186830583570856935777717332922538600 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,74625077048150999040))) (500+x)) 100 = 3453454012083402072548603524226559536272637005299247249835000727 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,74625077048150999040))) (500+x)) (100+x)) 100 = 23074634570293075840994200955622019498794247704020119949340108520 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,74625077048150999040))) (500+x)) (200+x)) 100 = 107558680672647981099783972345725830406172572873439342218046955077 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,74625077048150999040))) (500+x)) (300+x)) 100 = 30951395915474400920432699338620723752283800215006259705901303443 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,74625077048150999040))) (500+x)) (400+x)) 100 = 4262755803592697679252926767015281823996483719601449934495158035 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,74625077048150999040))) (1000+x)) 100 = 465679266592186285435840867946418850899439179164441420641630798 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,74625077048150999040))) (1000+x)) (100+x)) 100 = 40072998254412447576905688312876196457321175702848522332399703 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,74625077048150999040))) (1000+x)) (200+x)) 100 = 2698262991563200473629152205635361003813137907128925202460752 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,74625077048150999040))) (1000+x)) (300+x)) 100 = 142021235846886596816454874467413773681298940255141689220459 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,74625077048150999040))) (1000+x)) (400+x)) 100 = 5841527088073369327348895555400116563254346602977093982309 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,74625077048150999040))) (1500+x)) 100 = 187720638256622995063304846334506020222258961127906116100 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,74625077048150999040))) (1500+x)) (100+x)) 100 = 4712221201680355062590788064023042165090896457098114560 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,74625077048150999040))) (1500+x)) (200+x)) 100 = 92381792237333312335519409393303020636358324896468720 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,74625077048150999040))) (1500+x)) (300+x)) 100 = 1414219335738886568607681897181728601782788417553403 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 45 922337203685477632 40 745 (fun _ => (700,74625077048150999040))) (1500+x)) (400+x)) 100 = 16902201617500166514542689230270631874569212085244 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower45_51
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower44_50
private theorem trial0 : blockTotal (blockTerm 44 72782577330947227648 705) 141 = 3234471530440004574439886749889 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 44 72782577330947227648 705) (141+x)) 141 = 60040712797113324248281502919767 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 44 72782577330947227648 705) (282+x)) 141 = 683092544353113053674658556871358 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 44 72782577330947227648 705) (423+x)) 141 = 4211671397805925891769397003377636 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 44 72782577330947227648 705) (564+x)) 141 = 5270394817200251326302322179530000 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,72782577330947227648))) (0+x)) 100 = 37569601205002329728640841824516342881375926461116746012934 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,72782577330947227648))) (0+x)) (100+x)) 100 = 568341238349867748595486577709095548346873012992523820530762 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,72782577330947227648))) (0+x)) (200+x)) 100 = 6806492175241721531350163577110831458800433908280974934002588 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,72782577330947227648))) (0+x)) (300+x)) 100 = 65159602310765499153613485515833212862576756829718072342619813 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,72782577330947227648))) (0+x)) (400+x)) 100 = 508094303577742699762674929145341547123524840305499392180554640 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,72782577330947227648))) (500+x)) 100 = 3366927844724077621946439337500376291989821026307811893437710849 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,72782577330947227648))) (500+x)) (100+x)) 100 = 21614376939289862307374249594371871132289310476386638610712443954 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,72782577330947227648))) (500+x)) (200+x)) 100 = 106592594761760899750366122109118747281517895863992930174577539173 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,72782577330947227648))) (500+x)) (300+x)) 100 = 35193818348920848269528560217243182018416843855419930172832402827 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,72782577330947227648))) (500+x)) (400+x)) 100 = 5113680861885502378982501660136874496418103066638604933602654317 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,72782577330947227648))) (1000+x)) 100 = 586577419227486016589383013979331090495152292735435364307413741 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,72782577330947227648))) (1000+x)) (100+x)) 100 = 53015028101517483783022586950888819574921649127929927377193232 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,72782577330947227648))) (1000+x)) (200+x)) 100 = 3749825851603925088979540830468085946333929060938723861997941 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,72782577330947227648))) (1000+x)) (300+x)) 100 = 207342361629355109571751290067404282649532421261774457729559 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,72782577330947227648))) (1000+x)) (400+x)) 100 = 8959591694720238421321478477171248198737370054414283560011 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,72782577330947227648))) (1500+x)) 100 = 302495026919220056517514190354355440573746296136558754002 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,72782577330947227648))) (1500+x)) (100+x)) 100 = 7977978610149486372221129085805928770050982600802337909 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,72782577330947227648))) (1500+x)) (200+x)) 100 = 164335154811011242291521931946305587909452388593000248 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,72782577330947227648))) (1500+x)) (300+x)) 100 = 2643339475871472534378295085971883446003892320982385 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 44 968454063869751552 40 751 (fun _ => (705,72782577330947227648))) (1500+x)) (400+x)) 100 = 33196012322206672233624024812833340992994869598543 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower44_50
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower44_51 : Quote := ⟨44,51,40,968454063869751552,410685715089203271,751,346,81,76514219867785101312⟩
theorem lower44_51_ok : Good lower44_51 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower44_51) (h:=705) (by decide +kernel) Acc.Rows40Orders.lower44_51.trialOK_here Acc.Rows40Orders.lower44_51.pricing⟩

def lower45_51 : Quote := ⟨45,51,40,922337203685477632,392913830665235591,745,345,80,74625077048150999040⟩
theorem lower45_51_ok : Good lower45_51 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower45_51) (h:=700) (by decide +kernel) Acc.Rows40Orders.lower45_51.trialOK_here Acc.Rows40Orders.lower45_51.pricing⟩

def lower44_50 : Quote := ⟨44,50,40,968454063869751552,399159004529602292,751,344,81,72782577330947227648⟩
theorem lower44_50_ok : Good lower44_50 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower44_50) (h:=705) (by decide +kernel) Acc.Rows40Orders.lower44_50.trialOK_here Acc.Rows40Orders.lower44_50.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
