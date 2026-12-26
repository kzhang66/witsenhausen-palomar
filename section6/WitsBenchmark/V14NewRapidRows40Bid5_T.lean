/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.BP_V14CP94Depot033_M

@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower41_64
private theorem trial0 : blockTotal (blockTerm 41 105898025150340399104 730) 146 = 3154010886010835425412890920416 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 41 105898025150340399104 730) (146+x)) 146 = 63353871628495825262385895485123 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 41 105898025150340399104 730) (292+x)) 146 = 754612487829325763073614234299587 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 41 105898025150340399104 730) (438+x)) 146 = 4842784186375776151223710166546493 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 41 105898025150340399104 730) (584+x)) 146 = 7375262834440296177367066731674467 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 41 1106804644422573312 40 779 (fun _ => (730,105898025150340399104))) (0+x)) 100 = 37434592750046371348192483997485456909862390945948087277256 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 41 1106804644422573312 40 779 (fun _ => (730,105898025150340399104))) (0+x)) (100+x)) 100 = 564941015492932487342662792974508443725465468866430182804103 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 41 1106804644422573312 40 779 (fun _ => (730,105898025150340399104))) (0+x)) (200+x)) 100 = 6737952894850654413293198443400820411346047348326407884278800 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 41 1106804644422573312 40 779 (fun _ => (730,105898025150340399104))) (0+x)) (300+x)) 100 = 64033623991337324501311324299609326160614571360731139329820033 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 41 1106804644422573312 40 779 (fun _ => (730,105898025150340399104))) (0+x)) (400+x)) 100 = 492477175504884900184148614614216381663487577116194811427050265 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 41 1106804644422573312 40 779 (fun _ => (730,105898025150340399104))) (500+x)) 100 = 3169003877814817381415956771836356615959730501113951933587580583 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 41 1106804644422573312 40 779 (fun _ => (730,105898025150340399104))) (500+x)) (100+x)) 100 = 18698236264675821090892157452209362073340620654990929574313511239 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 41 1106804644422573312 40 779 (fun _ => (730,105898025150340399104))) (500+x)) (200+x)) 100 = 134604170850668604683070761319072798798969229004956247726315360116 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 41 1106804644422573312 40 779 (fun _ => (730,105898025150340399104))) (500+x)) (300+x)) 100 = 97384030645610295856388254486837754835583139424563343309426047321 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 41 1106804644422573312 40 779 (fun _ => (730,105898025150340399104))) (500+x)) (400+x)) 100 = 16619698802324525509779069595294115096310677697082900006966765386 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 41 1106804644422573312 40 779 (fun _ => (730,105898025150340399104))) (1000+x)) 100 = 2191189766636957107292373345506123035747127016460895659352185574 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 41 1106804644422573312 40 779 (fun _ => (730,105898025150340399104))) (1000+x)) (100+x)) 100 = 229042170202458742127757842854207496694107988977836402681023145 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 41 1106804644422573312 40 779 (fun _ => (730,105898025150340399104))) (1000+x)) (200+x)) 100 = 18772174911115798006846552518329767987638448925110060440295751 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 41 1106804644422573312 40 779 (fun _ => (730,105898025150340399104))) (1000+x)) (300+x)) 100 = 1203299186879743419591477562493818944869310650589258298989644 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 41 1106804644422573312 40 779 (fun _ => (730,105898025150340399104))) (1000+x)) (400+x)) 100 = 60288030546023969407765161664385154812053210935990952989986 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 41 1106804644422573312 40 779 (fun _ => (730,105898025150340399104))) (1500+x)) 100 = 2360334228923620913728403282535846309799830217859274455715 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 41 1106804644422573312 40 779 (fun _ => (730,105898025150340399104))) (1500+x)) (100+x)) 100 = 72195701237883545053484146666685720321839240486295227309 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 41 1106804644422573312 40 779 (fun _ => (730,105898025150340399104))) (1500+x)) (200+x)) 100 = 1724887440563092348246063947769280976052791251718924484 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 41 1106804644422573312 40 779 (fun _ => (730,105898025150340399104))) (1500+x)) (300+x)) 100 = 32184108266484266093488110871358267033464357525547617 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 41 1106804644422573312 40 779 (fun _ => (730,105898025150340399104))) (1500+x)) (400+x)) 100 = 468896346363768116095414413815492924626091099772203 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower41_64
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower42_59
private theorem trial0 : blockTotal (blockTerm 42 86701969880810192896 725) 145 = 3234076828910054135603163020759 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 42 86701969880810192896 725) (145+x)) 145 = 63953370427694852134887247728857 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 42 86701969880810192896 725) (290+x)) 145 = 754669430841883503060146088700600 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 42 86701969880810192896 725) (435+x)) 145 = 4760030026705477336991099604774812 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 42 86701969880810192896 725) (580+x)) 145 = 6506424081989452874877068508077533 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 42 1083746214330436352 40 773 (fun _ => (725,86701969880810192896))) (0+x)) 100 = 37454638038226711745399347740624864983203263500475317880548 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 42 1083746214330436352 40 773 (fun _ => (725,86701969880810192896))) (0+x)) (100+x)) 100 = 565444813035971368378549565558242105413732813692537380354795 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 42 1083746214330436352 40 773 (fun _ => (725,86701969880810192896))) (0+x)) (200+x)) 100 = 6748071832012516390031698479201452116634209390822080161943160 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 42 1083746214330436352 40 773 (fun _ => (725,86701969880810192896))) (0+x)) (300+x)) 100 = 64198804028829539630394565118679504141451499776310395451524735 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 42 1083746214330436352 40 773 (fun _ => (725,86701969880810192896))) (0+x)) (400+x)) 100 = 494740617163636785321134615583543185307638501636315313481762896 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 42 1083746214330436352 40 773 (fun _ => (725,86701969880810192896))) (500+x)) 100 = 3196947828608109800806788315148903346227343953514023420380645927 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 42 1083746214330436352 40 773 (fun _ => (725,86701969880810192896))) (500+x)) (100+x)) 100 = 19078808207997594473475358846734473068761137826348053540253607726 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 42 1083746214330436352 40 773 (fun _ => (725,86701969880810192896))) (500+x)) (200+x)) 100 = 123835472446556660786279256908648788045029306702074178625415051346 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 42 1083746214330436352 40 773 (fun _ => (725,86701969880810192896))) (500+x)) (300+x)) 100 = 69353840339967725669348931531995734208789951451260104481235836553 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 42 1083746214330436352 40 773 (fun _ => (725,86701969880810192896))) (500+x)) (400+x)) 100 = 11241746530880319039062147553974441140310909305577151289102055852 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 42 1083746214330436352 40 773 (fun _ => (725,86701969880810192896))) (1000+x)) 100 = 1416734789991107657404096683972336763746324512466389755376151380 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 42 1083746214330436352 40 773 (fun _ => (725,86701969880810192896))) (1000+x)) (100+x)) 100 = 141129258094431338661160362271714998745588202955049513821502065 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 42 1083746214330436352 40 773 (fun _ => (725,86701969880810192896))) (1000+x)) (200+x)) 100 = 11013325178718687625513286232115914058323405813739750394125972 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 42 1083746214330436352 40 773 (fun _ => (725,86701969880810192896))) (1000+x)) (300+x)) 100 = 672034749988912659070827022419455864662617777336458508979383 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 42 1083746214330436352 40 773 (fun _ => (725,86701969880810192896))) (1000+x)) (400+x)) 100 = 32050466181984859388125790112920907530113194758141134476132 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 42 1083746214330436352 40 773 (fun _ => (725,86701969880810192896))) (1500+x)) 100 = 1194380828282676556659995973634776411798347547291375214956 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 42 1083746214330436352 40 773 (fun _ => (725,86701969880810192896))) (1500+x)) (100+x)) 100 = 34771992520707787262256477173980356628280764774815818027 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 42 1083746214330436352 40 773 (fun _ => (725,86701969880810192896))) (1500+x)) (200+x)) 100 = 790699694400107235625144316261821790410103299816327535 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 42 1083746214330436352 40 773 (fun _ => (725,86701969880810192896))) (1500+x)) (300+x)) 100 = 14041361878266222114674581650688614554917986373825857 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 42 1083746214330436352 40 773 (fun _ => (725,86701969880810192896))) (1500+x)) (400+x)) 100 = 194691356355178921206684237492994845556151497574549 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower42_59
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower41_64 : Quote := ⟨41,64,40,1106804644422573312,630604855447301731,779,359,86,105898025150340399104⟩
theorem lower41_64_ok : Good lower41_64 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower41_64) (h:=730) (by decide +kernel) Acc.Rows40Orders.lower41_64.trialOK_here Acc.Rows40Orders.lower41_64.pricing⟩

def lower42_59 : Quote := ⟨42,59,40,1083746214330436352,527679925023355724,773,351,85,86701969880810192896⟩
theorem lower42_59_ok : Good lower42_59 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower42_59) (h:=725) (by decide +kernel) Acc.Rows40Orders.lower42_59.trialOK_here Acc.Rows40Orders.lower42_59.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
