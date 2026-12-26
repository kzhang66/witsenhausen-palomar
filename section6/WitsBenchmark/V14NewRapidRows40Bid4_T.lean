/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.BP_V14CP94Depot033_M

@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower43_59
private theorem trial0 : blockTotal (blockTerm 43 84561290617129172992 720) 144 = 3312291277123269355548543675083 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 43 84561290617129172992 720) (144+x)) 144 = 64482111830194623265569281213207 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 43 84561290617129172992 720) (288+x)) 144 = 754613711069181521498539126207801 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 43 84561290617129172992 720) (432+x)) 144 = 4768133317216594361362728087214746 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 43 84561290617129172992 720) (576+x)) 144 = 6504149261419983378349591277116330 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 43 1037629354146162432 40 767 (fun _ => (720,84561290617129172992))) (0+x)) 100 = 37497474116473048979040073778079865675252171518622837923491 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 43 1037629354146162432 40 767 (fun _ => (720,84561290617129172992))) (0+x)) (100+x)) 100 = 566522634265630023966039078058594027686765846996671295697487 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 43 1037629354146162432 40 767 (fun _ => (720,84561290617129172992))) (0+x)) (200+x)) 100 = 6769762476415286966863942600403831702601916934566065890235395 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 43 1037629354146162432 40 767 (fun _ => (720,84561290617129172992))) (0+x)) (300+x)) 100 = 64554106262176704379833825886768691055241164812609587831794104 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 43 1037629354146162432 40 767 (fun _ => (720,84561290617129172992))) (0+x)) (400+x)) 100 = 499641150320307127578931409640188614666315718431002119946246490 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 43 1037629354146162432 40 767 (fun _ => (720,84561290617129172992))) (500+x)) 100 = 3258294784617782807912612814370922488555833023803489466453792926 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 43 1037629354146162432 40 767 (fun _ => (720,84561290617129172992))) (500+x)) (100+x)) 100 = 19948199503797725156871923853275461891542649351653952706191690892 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 43 1037629354146162432 40 767 (fun _ => (720,84561290617129172992))) (500+x)) (200+x)) 100 = 124867706308850058738354726090309736350181433223937149121270125297 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 43 1037629354146162432 40 767 (fun _ => (720,84561290617129172992))) (500+x)) (300+x)) 100 = 58993047075537179149036650063061392911387249159191636651916043927 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 43 1037629354146162432 40 767 (fun _ => (720,84561290617129172992))) (500+x)) (400+x)) 100 = 9046112001520662947999726257285068967581409168784502153386429965 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 43 1037629354146162432 40 767 (fun _ => (720,84561290617129172992))) (1000+x)) 100 = 1086327814895282422972226413007757579281715675353636575399115430 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 43 1037629354146162432 40 767 (fun _ => (720,84561290617129172992))) (1000+x)) (100+x)) 100 = 103057833610568732604708254833489515594736748619289816459887332 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 43 1037629354146162432 40 767 (fun _ => (720,84561290617129172992))) (1000+x)) (200+x)) 100 = 7656490371323709897389562191494978606368813848728153562418949 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 43 1037629354146162432 40 767 (fun _ => (720,84561290617129172992))) (1000+x)) (300+x)) 100 = 444739432460644780113803120782673387866626063937303921324966 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 43 1037629354146162432 40 767 (fun _ => (720,84561290617129172992))) (1000+x)) (400+x)) 100 = 20189645774536609635476848055585395208809855513322402861697 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 43 1037629354146162432 40 767 (fun _ => (720,84561290617129172992))) (1500+x)) 100 = 716142820150651103859567121359502930553867496802745040815 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 43 1037629354146162432 40 767 (fun _ => (720,84561290617129172992))) (1500+x)) (100+x)) 100 = 19844126080813407289164224348046978389125978076393320266 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 43 1037629354146162432 40 767 (fun _ => (720,84561290617129172992))) (1500+x)) (200+x)) 100 = 429480408199053174867754580731394485536654509870122621 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 43 1037629354146162432 40 767 (fun _ => (720,84561290617129172992))) (1500+x)) (300+x)) 100 = 7258634397573665269420587392871892368340292423626138 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 43 1037629354146162432 40 767 (fun _ => (720,84561290617129172992))) (1500+x)) (400+x)) 100 = 95783687466290679569440418431341083172789243192549 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower43_59
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower44_54
private theorem trial0 : blockTotal (blockTerm 44 76514219867785101312 710) 142 = 3310702340967620163668702064821 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 44 76514219867785101312 710) (142+x)) 142 = 62444412293827687126084405498356 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 44 76514219867785101312 710) (284+x)) 142 = 717493078748190822362385990218368 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 44 76514219867785101312 710) (426+x)) 142 = 4476895106960134194783149062486248 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 44 76514219867785101312 710) (568+x)) 142 = 5799703599284817036447848453828520 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 44 991512493961888512 40 756 (fun _ => (710,76514219867785101312))) (0+x)) 100 = 37544408675460384214492224534744661231177430534238484293071 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 40 756 (fun _ => (710,76514219867785101312))) (0+x)) (100+x)) 100 = 567705497418348505487904711520322120433760295473245239226909 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 40 756 (fun _ => (710,76514219867785101312))) (0+x)) (200+x)) 100 = 6793633563586318393274656226597633330762263166464543767847715 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 40 756 (fun _ => (710,76514219867785101312))) (0+x)) (300+x)) 100 = 64947072349648937795752624090297818179231550561781455050463603 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 40 756 (fun _ => (710,76514219867785101312))) (0+x)) (400+x)) 100 = 505112471067109663715119318551198849134341614224683741316419876 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 44 991512493961888512 40 756 (fun _ => (710,76514219867785101312))) (500+x)) 100 = 3328192062738993359937169385376875092229022384667679282840211760 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 40 756 (fun _ => (710,76514219867785101312))) (500+x)) (100+x)) 100 = 21000372590205792678524877837552091774691382705247161693408147983 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 40 756 (fun _ => (710,76514219867785101312))) (500+x)) (200+x)) 100 = 112770150842397852652866370167928095519439872014926641811084044457 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 40 756 (fun _ => (710,76514219867785101312))) (500+x)) (300+x)) 100 = 41302776182057852559898058943731788706530753191568132549760597000 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 40 756 (fun _ => (710,76514219867785101312))) (500+x)) (400+x)) 100 = 6006944705584835284935838114650791444616701115525296678160249620 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 44 991512493961888512 40 756 (fun _ => (710,76514219867785101312))) (1000+x)) 100 = 688481532601433649170631255478089520345412715950148730829052206 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 40 756 (fun _ => (710,76514219867785101312))) (1000+x)) (100+x)) 100 = 62215315201996222119787533745081600038488334029974313045930426 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 40 756 (fun _ => (710,76514219867785101312))) (1000+x)) (200+x)) 100 = 4400475761751165495283236573195435698758045605275025806290846 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 40 756 (fun _ => (710,76514219867785101312))) (1000+x)) (300+x)) 100 = 243318611113199083218225606679046102326268678355435641650446 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 40 756 (fun _ => (710,76514219867785101312))) (1000+x)) (400+x)) 100 = 10514178738836110898725225635810096642247577693530384238855 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 44 991512493961888512 40 756 (fun _ => (710,76514219867785101312))) (1500+x)) 100 = 354981204404050304365538552106976085725516170820223981953 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 40 756 (fun _ => (710,76514219867785101312))) (1500+x)) (100+x)) 100 = 9362244633264424134343695484032056645294268248119800609 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 40 756 (fun _ => (710,76514219867785101312))) (1500+x)) (200+x)) 100 = 192849090670219208392267390775928684627324704423234285 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 40 756 (fun _ => (710,76514219867785101312))) (1500+x)) (300+x)) 100 = 3101987610678263694772556515425343877053426525410763 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 44 991512493961888512 40 756 (fun _ => (710,76514219867785101312))) (1500+x)) (400+x)) 100 = 38955881333354057156540180964805800290523746482355 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower44_54
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower43_59 : Quote := ⟨43,59,40,1037629354146162432,502407304761195156,767,350,84,84561290617129172992⟩
theorem lower43_59_ok : Good lower43_59 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower43_59) (h:=720) (by decide +kernel) Acc.Rows40Orders.lower43_59.trialOK_here Acc.Rows40Orders.lower43_59.pricing⟩

def lower44_54 : Quote := ⟨44,54,40,991512493961888512,428294766060454439,756,346,82,76514219867785101312⟩
theorem lower44_54_ok : Good lower44_54 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower44_54) (h:=710) (by decide +kernel) Acc.Rows40Orders.lower44_54.trialOK_here Acc.Rows40Orders.lower44_54.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
