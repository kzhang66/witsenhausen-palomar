/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M

@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower44_49
private theorem trial0 : blockTotal (blockTerm 44 78451186565583519744 700) 140 = 3159867910068289078154602890910 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 44 78451186565583519744 700) (140+x)) 140 = 57725539166397009211016659250787 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 44 78451186565583519744 700) (280+x)) 140 = 650791837364031893660271071831322 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 44 78451186565583519744 700) (420+x)) 140 = 4026329580932874262458782902416561 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 44 78451186565583519744 700) (560+x)) 140 = 5275474775059723502097378655277581 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 44 945395633777614592 40 746 (fun _ => (700,78451186565583519744))) (0+x)) 100 = 37596059477460305663982192060011510248133262957874909269272 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 44 945395633777614592 40 746 (fun _ => (700,78451186565583519744))) (0+x)) (100+x)) 100 = 569009545277470721931625729913078615062880427765835565074593 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 44 945395633777614592 40 746 (fun _ => (700,78451186565583519744))) (0+x)) (200+x)) 100 = 6820031306587655211705571688934040603403628679292754445172162 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 44 945395633777614592 40 746 (fun _ => (700,78451186565583519744))) (0+x)) (300+x)) 100 = 65384028099957380390112424134984809194796518277302200498359465 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 44 945395633777614592 40 746 (fun _ => (700,78451186565583519744))) (0+x)) (400+x)) 100 = 511260569684726451801673977844666346337318057605326908160407605 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 44 945395633777614592 40 746 (fun _ => (700,78451186565583519744))) (500+x)) 100 = 3408568238062550585433878152301313371097023027062404194597216867 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 44 945395633777614592 40 746 (fun _ => (700,78451186565583519744))) (500+x)) (100+x)) 100 = 22301112765478042636501657177753890026081670987877502708337016996 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 44 945395633777614592 40 746 (fun _ => (700,78451186565583519744))) (500+x)) (200+x)) 100 = 107472327912698296821363949850068119905362675968924863048847407834 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 44 945395633777614592 40 746 (fun _ => (700,78451186565583519744))) (500+x)) (300+x)) 100 = 34075355927438707206009507896781915809573320660222455944249599110 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 44 945395633777614592 40 746 (fun _ => (700,78451186565583519744))) (500+x)) (400+x)) 100 = 4938379815252730390132614319217286678028413551063241652857827299 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 44 945395633777614592 40 746 (fun _ => (700,78451186565583519744))) (1000+x)) 100 = 566402210355558862261678999374918290565220208256267587404598709 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 44 945395633777614592 40 746 (fun _ => (700,78451186565583519744))) (1000+x)) (100+x)) 100 = 51191548125769299812676696680977743425653847962438429565570253 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 44 945395633777614592 40 746 (fun _ => (700,78451186565583519744))) (1000+x)) (200+x)) 100 = 3620851509547832935599967154414832382367923900792334524859328 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 44 945395633777614592 40 746 (fun _ => (700,78451186565583519744))) (1000+x)) (300+x)) 100 = 200210902459943954659155148486325396669194170430504021321149 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 44 945395633777614592 40 746 (fun _ => (700,78451186565583519744))) (1000+x)) (400+x)) 100 = 8651430240917893366973725998864290961426275829223080998582 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 44 945395633777614592 40 746 (fun _ => (700,78451186565583519744))) (1500+x)) 100 = 292090836274902538918147883986520525233228559452992136263 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 44 945395633777614592 40 746 (fun _ => (700,78451186565583519744))) (1500+x)) (100+x)) 100 = 7703579356412081616954996331148658586626170863258574418 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 44 945395633777614592 40 746 (fun _ => (700,78451186565583519744))) (1500+x)) (200+x)) 100 = 158682915566300856209485299672225212259739702723145645 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 44 945395633777614592 40 746 (fun _ => (700,78451186565583519744))) (1500+x)) (300+x)) 100 = 2552422914911226883193928930098389785879646138122673 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 44 945395633777614592 40 746 (fun _ => (700,78451186565583519744))) (1500+x)) (400+x)) 100 = 32054249296823540059991112258455554280471544491003 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower44_49
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower45_49
private theorem trial0 : blockTotal (blockTerm 45 78451186565583519744 695) 139 = 3228769293336935526833324652094 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 45 78451186565583519744 695) (139+x)) 139 = 58047286272132712785959249762841 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 45 78451186565583519744 695) (278+x)) 139 = 648716724919684607896877418134044 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 45 78451186565583519744 695) (417+x)) 139 = 4028357313009130513332482346347506 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 45 78451186565583519744 695) (556+x)) 139 = 5344225976650255153180606283650826 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 45 899278773593340672 40 740 (fun _ => (695,78451186565583519744))) (0+x)) 100 = 37653175007443500915754975642615153703663264594653232681083 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 740 (fun _ => (695,78451186565583519744))) (0+x)) (100+x)) 100 = 570454407085789457593808379174007912755465680926258442759154 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 740 (fun _ => (695,78451186565583519744))) (0+x)) (200+x)) 100 = 6849379318415533490825474942565041321593953273513758746620433 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 740 (fun _ => (695,78451186565583519744))) (0+x)) (300+x)) 100 = 65872800396567450815045820824235600416670663118912263261003529 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 740 (fun _ => (695,78451186565583519744))) (0+x)) (400+x)) 100 = 518219439311999712148745552434595885554526880527783658488582022 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 45 899278773593340672 40 740 (fun _ => (695,78451186565583519744))) (500+x)) 100 = 3501981637926544351053669372954167355271587785532109942861728364 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 740 (fun _ => (695,78451186565583519744))) (500+x)) (100+x)) 100 = 23952957705386917400937483191513040190342358113562839445934533363 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 740 (fun _ => (695,78451186565583519744))) (500+x)) (200+x)) 100 = 106726291180554042736524173205447731849649578202422087967647675109 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 740 (fun _ => (695,78451186565583519744))) (500+x)) (300+x)) 100 = 29125272257934341584045053460796142635609794182442393998169480233 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 740 (fun _ => (695,78451186565583519744))) (500+x)) (400+x)) 100 = 4004061251327005910957517892425965021272378061118994033813719085 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 45 899278773593340672 40 740 (fun _ => (695,78451186565583519744))) (1000+x)) 100 = 437451526068955494498516586839828163826093293187123803523553509 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 740 (fun _ => (695,78451186565583519744))) (1000+x)) (100+x)) 100 = 37644921894340164701355781892170882164471287170225274213294598 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 740 (fun _ => (695,78451186565583519744))) (1000+x)) (200+x)) 100 = 2534782002663707658436414367717113714748695374730042465074385 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 740 (fun _ => (695,78451186565583519744))) (1000+x)) (300+x)) 100 = 133416594888957123839188647643224997725775111584442784782927 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 740 (fun _ => (695,78451186565583519744))) (1000+x)) (400+x)) 100 = 5487606810231473364042490246568077311616845972430433219614 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 45 899278773593340672 40 740 (fun _ => (695,78451186565583519744))) (1500+x)) 100 = 176347219584736990927217667878237266187339984512050697622 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 740 (fun _ => (695,78451186565583519744))) (1500+x)) (100+x)) 100 = 4426722151306296968482157788395363459671751984224673493 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 740 (fun _ => (695,78451186565583519744))) (1500+x)) (200+x)) 100 = 86784662393031874548368204801828341953783109232378934 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 740 (fun _ => (695,78451186565583519744))) (1500+x)) (300+x)) 100 = 1328536117678745532626301434910552555001178425164327 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 45 899278773593340672 40 740 (fun _ => (695,78451186565583519744))) (1500+x)) (400+x)) 100 = 15878148990146658087505843154644045497170391294723 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower45_49
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower46_49
private theorem trial0 : blockTotal (blockTerm 46 76514219867785101312 690) 138 = 3295768703059651858864180469524 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 46 76514219867785101312 690) (138+x)) 138 = 58305652559652964335122085258694 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 46 76514219867785101312 690) (276+x)) 138 = 645707109402731227769001162509337 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 46 76514219867785101312 690) (414+x)) 138 = 4010848162131404350778301999714149 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 46 76514219867785101312 690) (552+x)) 138 = 5301187736860242288640647674806863 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 46 876220343501203712 40 734 (fun _ => (690,76514219867785101312))) (0+x)) 100 = 37684060432013289690762638777163787355880737677892867105081 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 46 876220343501203712 40 734 (fun _ => (690,76514219867785101312))) (0+x)) (100+x)) 100 = 571236968756698872507477480271892003800561636702825468099901 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 46 876220343501203712 40 734 (fun _ => (690,76514219867785101312))) (0+x)) (200+x)) 100 = 6865318694741915291636514170522771228023847915247934357874776 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 46 876220343501203712 40 734 (fun _ => (690,76514219867785101312))) (0+x)) (300+x)) 100 = 66139587059147038428317608172898080937296296933206291171759728 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 46 876220343501203712 40 734 (fun _ => (690,76514219867785101312))) (0+x)) (400+x)) 100 = 522054799336345440956157519848012755089468824922837922302254150 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 46 876220343501203712 40 734 (fun _ => (690,76514219867785101312))) (500+x)) 100 = 3554615204895685187302960935962510353244952159335061183703083475 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 46 876220343501203712 40 734 (fun _ => (690,76514219867785101312))) (500+x)) (100+x)) 100 = 24959594404248410483184578649972005275673853360528368158038882766 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 46 876220343501203712 40 734 (fun _ => (690,76514219867785101312))) (500+x)) (200+x)) 100 = 99809600439339252632857853051273726121344641076153276009451451632 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 46 876220343501203712 40 734 (fun _ => (690,76514219867785101312))) (500+x)) (300+x)) 100 = 24040233291532678113985402619147559338098141235403416666021464935 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 46 876220343501203712 40 734 (fun _ => (690,76514219867785101312))) (500+x)) (400+x)) 100 = 3148362683401891728296696988537544426216680209884971482693285812 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 46 876220343501203712 40 734 (fun _ => (690,76514219867785101312))) (1000+x)) 100 = 327785676358185550698624800843591817961929533285294539281392457 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 46 876220343501203712 40 734 (fun _ => (690,76514219867785101312))) (1000+x)) (100+x)) 100 = 26858289091829342854489756272314734356096566123045702920932078 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 46 876220343501203712 40 734 (fun _ => (690,76514219867785101312))) (1000+x)) (200+x)) 100 = 1721593457107926910803136492549296417714221299051997651017142 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 46 876220343501203712 40 734 (fun _ => (690,76514219867785101312))) (1000+x)) (300+x)) 100 = 86255802742303505413681490256376092566679346013513498863643 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 46 876220343501203712 40 734 (fun _ => (690,76514219867785101312))) (1000+x)) (400+x)) 100 = 3376998727509524710801139402862441382878837512191683549885 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 46 876220343501203712 40 734 (fun _ => (690,76514219867785101312))) (1500+x)) 100 = 103292495213975986850811445467470156349774629490971040554 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 46 876220343501203712 40 734 (fun _ => (690,76514219867785101312))) (1500+x)) (100+x)) 100 = 2467846801092180435653940633045926384404215297781805892 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 46 876220343501203712 40 734 (fun _ => (690,76514219867785101312))) (1500+x)) (200+x)) 100 = 46046743079797446243759090463636723487595433434317928 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 46 876220343501203712 40 734 (fun _ => (690,76514219867785101312))) (1500+x)) (300+x)) 100 = 670863689043434972308547524001283209210291045501516 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 46 876220343501203712 40 734 (fun _ => (690,76514219867785101312))) (1500+x)) (400+x)) 100 = 7630474480387090864332881372815958284504779444415 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower46_49
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower44_49 : Quote := ⟨44,49,40,945395633777614592,399840647958635180,746,347,80,78451186565583519744⟩
theorem lower44_49_ok : Good lower44_49 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower44_49) (h:=700) (by decide +kernel) Acc.Rows40Orders.lower44_49.trialOK_here Acc.Rows40Orders.lower44_49.pricing⟩

def lower45_49 : Quote := ⟨45,49,40,899278773593340672,388262190272033627,740,347,79,78451186565583519744⟩
theorem lower45_49_ok : Good lower45_49 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower45_49) (h:=695) (by decide +kernel) Acc.Rows40Orders.lower45_49.trialOK_here Acc.Rows40Orders.lower45_49.pricing⟩

def lower46_49 : Quote := ⟨46,49,40,876220343501203712,360787254254337254,734,346,78,76514219867785101312⟩
theorem lower46_49_ok : Good lower46_49 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower46_49) (h:=690) (by decide +kernel) Acc.Rows40Orders.lower46_49.trialOK_here Acc.Rows40Orders.lower46_49.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
