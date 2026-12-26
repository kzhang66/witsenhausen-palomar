/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.BP_V14CP94Depot033_M

@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief40_64_40
private theorem trial0 : blockTotal (blockTerm 40 86701969880810192896 745) 149 = 3216920187060815587654154160212 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 40 86701969880810192896 745) (149+x)) 149 = 67685973690987483954205553095540 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 40 86701969880810192896 745) (298+x)) 149 = 825747660942414627990047554056958 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 40 86701969880810192896 745) (447+x)) 149 = 5197943141316694901721994836139153 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 40 86701969880810192896 745) (596+x)) 149 = 6915997581470212902889262271320123 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,86701969880810192896))) (0+x)) 100 = 37362302374677670357150826198651177500622065127853300753264 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,86701969880810192896))) (0+x)) (100+x)) 100 = 563127168217989989531732671363239990517100738836455760601006 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,86701969880810192896))) (0+x)) (200+x)) 100 = 6701624925940833392493642316224526219235030455623293749142910 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,86701969880810192896))) (0+x)) (300+x)) 100 = 63443589508827062239494126354810359017202253545219945166450578 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,86701969880810192896))) (0+x)) (400+x)) 100 = 484467664065022190860128970062103035687034737079251533125395412 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,86701969880810192896))) (500+x)) 100 = 3072041010435240608458081359000643483696947395949077626554615059 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,86701969880810192896))) (500+x)) (100+x)) 100 = 17446134853026285410383771603118286318683731074200360096847765783 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,86701969880810192896))) (500+x)) (200+x)) 100 = 121634185364336196662993078712687469961683374367862649548339051474 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,86701969880810192896))) (500+x)) (300+x)) 100 = 109924850309044746328689438204856944035788000772745924583429895003 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,86701969880810192896))) (500+x)) (400+x)) 100 = 19890560004912008022612100101611612574167090655952472218527670873 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,86701969880810192896))) (1000+x)) 100 = 2757460048446457843072053951797195710746979230943948722428381019 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,86701969880810192896))) (1000+x)) (100+x)) 100 = 302688267771195488083994931340531920950501684293622528025765935 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,86701969880810192896))) (1000+x)) (200+x)) 100 = 26057598924651560910375606966127060972848416107151547033712556 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,86701969880810192896))) (1000+x)) (300+x)) 100 = 1754611358835991052799761357983554895207269032946800151523586 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,86701969880810192896))) (1000+x)) (400+x)) 100 = 92352849896080468371168468885081525744252398957194944888573 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,86701969880810192896))) (1500+x)) 100 = 3798597288528219617906782514559540374128253741603748035074 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,86701969880810192896))) (1500+x)) (100+x)) 100 = 122069969410564740043030816175294294474029161006382745883 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,86701969880810192896))) (1500+x)) (200+x)) 100 = 3064237855959778558304249098043704107575688287171773262 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,86701969880810192896))) (1500+x)) (300+x)) 100 = 60073534722348902738830129799771558137385836820848091 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 40 1199038364791121152 40 795 (fun _ => (745,86701969880810192896))) (1500+x)) (400+x)) 100 = 919630938784876220283323524793314309989027327804003 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief40_64_40
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def brief40_64_40 : Quote := ⟨40,64,40,1199038364791121152,635520405481739793,795,351,89,86701969880810192896⟩
theorem brief40_64_40_ok : Good brief40_64_40 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=brief40_64_40) (h:=745) (by decide +kernel) Acc.Rows34Orders.brief40_64_40.trialOK_here Acc.Rows34Orders.brief40_64_40.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Pack
