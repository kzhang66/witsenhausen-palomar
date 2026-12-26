/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M

@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower60_30
private theorem trial0 : blockTotal (blockTerm 60 135975755870056759296 575) 115 = 3228132315897717138298652461411 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 60 135975755870056759296 575) (115+x)) 115 = 38655489612383414347919048275623 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 60 135975755870056759296 575) (230+x)) 115 = 334307947957797907815823322405595 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 60 135975755870056759296 575) (345+x)) 115 = 1989783918239392307031763006395540 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 60 135975755870056759296 575) (460+x)) 115 = 3873795287808608405444977505091046 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 60 1637148536541723392 20 609 (fun _ => (575,135975755870056759296))) (0+x)) 100 = 179280204133473710026977924077008825986862180280950294616186 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 60 1637148536541723392 20 609 (fun _ => (575,135975755870056759296))) (0+x)) (100+x)) 100 = 2287686945423019086980363686893612792373003743672748190874149 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 60 1637148536541723392 20 609 (fun _ => (575,135975755870056759296))) (0+x)) (200+x)) 100 = 23788023765090337730604532548899808770423517483897298247668040 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 60 1637148536541723392 20 609 (fun _ => (575,135975755870056759296))) (0+x)) (300+x)) 100 = 207654580997240544150771236864439550135254368246644265889901755 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 60 1637148536541723392 20 609 (fun _ => (575,135975755870056759296))) (0+x)) (400+x)) 100 = 1639215339462156798538764441509490223285411086108423394058744792 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 60 1637148536541723392 20 609 (fun _ => (575,135975755870056759296))) (500+x)) 100 = 16410525006221628148873961785395242112071288273687373249402485779 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 60 1637148536541723392 20 609 (fun _ => (575,135975755870056759296))) (500+x)) (100+x)) 100 = 31552034216252512979670663262553775047698443120336421169621351791 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 60 1637148536541723392 20 609 (fun _ => (575,135975755870056759296))) (500+x)) (200+x)) 100 = 3533224001717791554846488221788046492571498262042186570006692873 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 60 1637148536541723392 20 609 (fun _ => (575,135975755870056759296))) (500+x)) (300+x)) 100 = 299288523609612638697788744431491685836800000568863246828296895 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 60 1637148536541723392 20 609 (fun _ => (575,135975755870056759296))) (500+x)) (400+x)) 100 = 20075061980844419213162587917662613154863304762866277285441296 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 60 1637148536541723392 20 609 (fun _ => (575,135975755870056759296))) (1000+x)) 100 = 1054664657751935360328308618784930494902433253101919927610654 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 60 1637148536541723392 20 609 (fun _ => (575,135975755870056759296))) (1000+x)) (100+x)) 100 = 43379579729992266514782961560438133886783055607213108998513 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 60 1637148536541723392 20 609 (fun _ => (575,135975755870056759296))) (1000+x)) (200+x)) 100 = 1394026025562167941260792210527286663745440266897287386110 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 60 1637148536541723392 20 609 (fun _ => (575,135975755870056759296))) (1000+x)) (300+x)) 100 = 34993270059072160565730800758549285217374096159968271899 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 60 1637148536541723392 20 609 (fun _ => (575,135975755870056759296))) (1000+x)) (400+x)) 100 = 686033373586532550346826059882553959105374546485185462 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 60 1637148536541723392 20 609 (fun _ => (575,135975755870056759296))) (1500+x)) 100 = 10502087468221607316859952262979236206026696538522067 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 60 1637148536541723392 20 609 (fun _ => (575,135975755870056759296))) (1500+x)) (100+x)) 100 = 125516882014156903979440638352762556765550664979399 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 60 1637148536541723392 20 609 (fun _ => (575,135975755870056759296))) (1500+x)) (200+x)) 100 = 1170995809090170477855767947388832021060478112766 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 60 1637148536541723392 20 609 (fun _ => (575,135975755870056759296))) (1500+x)) (300+x)) 100 = 8526509568531296065876348066234474988787241229 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 60 1637148536541723392 20 609 (fun _ => (575,135975755870056759296))) (1500+x)) (400+x)) 100 = 48452530629734038827449868737453434895921331 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower60_30
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower65_30
private theorem trial0 : blockTotal (blockTerm 65 76514219867785101312 575) 115 = 3788575612373913976452117229758 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 65 76514219867785101312 575) (115+x)) 115 = 45367321733969558231832411644448 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 65 76514219867785101312 575) (230+x)) 115 = 392382906185286699197071251419311 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 65 76514219867785101312 575) (345+x)) 115 = 2303748373215063665715679845891022 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 65 76514219867785101312 575) (460+x)) 115 = 3456742099894320178286643934607776 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 65 1821615977278819072 18 606 (fun _ => (575,76514219867785101312))) (0+x)) 100 = 197868125454331873776251759651326262924142110319298900538652 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 65 1821615977278819072 18 606 (fun _ => (575,76514219867785101312))) (0+x)) (100+x)) 100 = 2485026825843116391400499851379000983320021451553118450662927 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 65 1821615977278819072 18 606 (fun _ => (575,76514219867785101312))) (0+x)) (200+x)) 100 = 25472421625443840469799038067713703917568209800911828411854588 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 65 1821615977278819072 18 606 (fun _ => (575,76514219867785101312))) (0+x)) (300+x)) 100 = 219732884570791181721404423696203749030967382104163080854795505 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 65 1821615977278819072 18 606 (fun _ => (575,76514219867785101312))) (0+x)) (400+x)) 100 = 1723483336404109668671874960428175389133434328291640727340037515 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 65 1821615977278819072 18 606 (fun _ => (575,76514219867785101312))) (500+x)) 100 = 17756940184252472577226250554698458771688948073605634887951788006 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 65 1821615977278819072 18 606 (fun _ => (575,76514219867785101312))) (500+x)) (100+x)) 100 = 16917475649495897663230982734512957356985504736571162238370263517 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 65 1821615977278819072 18 606 (fun _ => (575,76514219867785101312))) (500+x)) (200+x)) 100 = 1292480736233730855276650467179017744300696688791252720025341154 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 65 1821615977278819072 18 606 (fun _ => (575,76514219867785101312))) (500+x)) (300+x)) 100 = 86295214220658207369632084619444201861447659913609866544052431 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 65 1821615977278819072 18 606 (fun _ => (575,76514219867785101312))) (500+x)) (400+x)) 100 = 4528749393271141838826522208695305114865805386908872406882904 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 65 1821615977278819072 18 606 (fun _ => (575,76514219867785101312))) (1000+x)) 100 = 185931766666806343945490543621608119198141349954992117450019 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 65 1821615977278819072 18 606 (fun _ => (575,76514219867785101312))) (1000+x)) (100+x)) 100 = 5975011181596431832456441722933462316160014621511445342362 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 65 1821615977278819072 18 606 (fun _ => (575,76514219867785101312))) (1000+x)) (200+x)) 100 = 149986562479836990101191830678495937325756775117678409786 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 65 1821615977278819072 18 606 (fun _ => (575,76514219867785101312))) (1000+x)) (300+x)) 100 = 2940445037574822568478071160738137109292769354476991751 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 65 1821615977278819072 18 606 (fun _ => (575,76514219867785101312))) (1000+x)) (400+x)) 100 = 45013569541437183901061245482280744291325273180550388 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 65 1821615977278819072 18 606 (fun _ => (575,76514219867785101312))) (1500+x)) 100 = 537984747302822215841006096648418778476036153914125 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 65 1821615977278819072 18 606 (fun _ => (575,76514219867785101312))) (1500+x)) (100+x)) 100 = 5019068672691074901542794428931263057290944759697 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 65 1821615977278819072 18 606 (fun _ => (575,76514219867785101312))) (1500+x)) (200+x)) 100 = 36545923685461720888917221281161861799052694366 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 65 1821615977278819072 18 606 (fun _ => (575,76514219867785101312))) (1500+x)) (300+x)) 100 = 207677425709972627642928641258540179252717941 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 65 1821615977278819072 18 606 (fun _ => (575,76514219867785101312))) (1500+x)) (400+x)) 100 = 922656027801551736371124389240115950993826 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower65_30
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower51_29
private theorem trial0 : blockTotal (blockTerm 51 132618502495620923392 605) 121 = 2700944421006636166909533279415 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 51 132618502495620923392 605) (121+x)) 121 = 35934636652539585282509580093920 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 51 132618502495620923392 605) (242+x)) 121 = 333038555214376622819788928213569 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 51 132618502495620923392 605) (363+x)) 121 = 2000983306895340389659910953407013 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 51 132618502495620923392 605) (484+x)) 121 = 3651424536219093676009247619023002 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 51 1637148536541723392 22 645 (fun _ => (605,132618502495620923392))) (0+x)) 100 = 156032072828020673637592135022184085046659230770078396271820 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 51 1637148536541723392 22 645 (fun _ => (605,132618502495620923392))) (0+x)) (100+x)) 100 = 2001262630254164424450896895260836325205033554568138275642939 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 51 1637148536541723392 22 645 (fun _ => (605,132618502495620923392))) (0+x)) (200+x)) 100 = 20740494418385291207440513944528653563139344673243911790340747 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 51 1637148536541723392 22 645 (fun _ => (605,132618502495620923392))) (0+x)) (300+x)) 100 = 177483315856743255386426473911626464147534195943875718792641054 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 51 1637148536541723392 22 645 (fun _ => (605,132618502495620923392))) (0+x)) (400+x)) 100 = 1315746084846697286730439763003003885386938976347928096366133456 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 51 1637148536541723392 22 645 (fun _ => (605,132618502495620923392))) (500+x)) 100 = 9853401249810447645399545177184943740711727158891650467751437663 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 51 1637148536541723392 22 645 (fun _ => (605,132618502495620923392))) (500+x)) (100+x)) 100 = 50785387057791130276004214397910903466270744893035510992560673165 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 51 1637148536541723392 22 645 (fun _ => (605,132618502495620923392))) (500+x)) (200+x)) 100 = 14422381918865407055928326643335903095280120447738358349659386008 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 51 1637148536541723392 22 645 (fun _ => (605,132618502495620923392))) (500+x)) (300+x)) 100 = 1889728096810489872371409098882123667407526671797832905989196695 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 51 1637148536541723392 22 645 (fun _ => (605,132618502495620923392))) (500+x)) (400+x)) 100 = 196589601907830206479731477705988859924923432689015700965151659 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 51 1637148536541723392 22 645 (fun _ => (605,132618502495620923392))) (1000+x)) 100 = 16082402997130626383130712428625867818600876390558701883631472 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 51 1637148536541723392 22 645 (fun _ => (605,132618502495620923392))) (1000+x)) (100+x)) 100 = 1030894154528223952237688369897979977690293184383564755684941 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 51 1637148536541723392 22 645 (fun _ => (605,132618502495620923392))) (1000+x)) (200+x)) 100 = 51650388189927308419489818885136072581695356394878871162274 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 51 1637148536541723392 22 645 (fun _ => (605,132618502495620923392))) (1000+x)) (300+x)) 100 = 2022164184941566938119296880520318065461578806437864151866 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 51 1637148536541723392 22 645 (fun _ => (605,132618502495620923392))) (1000+x)) (400+x)) 100 = 61852081175246046398026136870455612225729575038520115658 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 51 1637148536541723392 22 645 (fun _ => (605,132618502495620923392))) (1500+x)) 100 = 1477759460183359410756620024465148212160347827628999187 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 51 1637148536541723392 22 645 (fun _ => (605,132618502495620923392))) (1500+x)) (100+x)) 100 = 27573028534372320271387758548868187659216060913500346 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 51 1637148536541723392 22 645 (fun _ => (605,132618502495620923392))) (1500+x)) (200+x)) 100 = 401716656028402502177767225364387551325932911248966 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 51 1637148536541723392 22 645 (fun _ => (605,132618502495620923392))) (1500+x)) (300+x)) 100 = 4569167715874514744321173281278165853042304318212 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 51 1637148536541723392 22 645 (fun _ => (605,132618502495620923392))) (1500+x)) (400+x)) 100 = 40566505019017605196477718321999667248146792108 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower51_29
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower60_30 : Quote := ⟨60,30,20,1637148536541723392,123801567082332385,609,369,55,135975755870056759296⟩
theorem lower60_30_ok : Good lower60_30 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower60_30) (h:=575) (by decide +kernel) Acc.Rows40Orders.lower60_30.trialOK_here Acc.Rows40Orders.lower60_30.pricing⟩

def lower65_30 : Quote := ⟨65,30,18,1821615977278819072,87691634217340911,606,346,55,76514219867785101312⟩
theorem lower65_30_ok : Good lower65_30 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower65_30) (h:=575) (by decide +kernel) Acc.Rows40Orders.lower65_30.trialOK_here Acc.Rows40Orders.lower65_30.pricing⟩

def lower51_29 : Quote := ⟨51,29,22,1637148536541723392,181428067902907721,645,368,61,132618502495620923392⟩
theorem lower51_29_ok : Good lower51_29 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower51_29) (h:=605) (by decide +kernel) Acc.Rows40Orders.lower51_29.trialOK_here Acc.Rows40Orders.lower51_29.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
