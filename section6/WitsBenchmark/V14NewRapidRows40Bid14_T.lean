/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M

@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower70_44
private theorem trial0 : blockTotal (blockTerm 70 105898025150340399104 580) 116 = 4503307933338893909004162992813 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 70 105898025150340399104 580) (116+x)) 116 = 54893612688031370693754204589198 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 70 105898025150340399104 580) (232+x)) 116 = 481135938832865883077622616447580 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 70 105898025150340399104 580) (348+x)) 116 = 2937131338219685797544285788870690 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 70 105898025150340399104 580) (464+x)) 116 = 5575735236330555668050422638872023 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 70 1037629354146162432 27 609 (fun _ => (580,105898025150340399104))) (0+x)) 100 = 116866474476660332114843292665362602340810935554861066984724 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 70 1037629354146162432 27 609 (fun _ => (580,105898025150340399104))) (0+x)) (100+x)) 100 = 1593761196314424417798856049220806753590709343409766740018405 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 70 1037629354146162432 27 609 (fun _ => (580,105898025150340399104))) (0+x)) (200+x)) 100 = 17688725113991871893561158962926661790034632946862729679109814 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 70 1037629354146162432 27 609 (fun _ => (580,105898025150340399104))) (0+x)) (300+x)) 100 = 164992306294418595667213531999015792580075612094342203621036970 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 70 1037629354146162432 27 609 (fun _ => (580,105898025150340399104))) (0+x)) (400+x)) 100 = 1406208025167404286075515406804298659453348155065622707067898805 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 70 1037629354146162432 27 609 (fun _ => (580,105898025150340399104))) (500+x)) 100 = 16997023007458906707092653634820821771884870768827101934224480852 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 70 1037629354146162432 27 609 (fun _ => (580,105898025150340399104))) (500+x)) (100+x)) 100 = 35370287937332008907454622952197785928388618545205767164443330208 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 70 1037629354146162432 27 609 (fun _ => (580,105898025150340399104))) (500+x)) (200+x)) 100 = 2391745809837147239998450565039976295251520226067190949077317805 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 70 1037629354146162432 27 609 (fun _ => (580,105898025150340399104))) (500+x)) (300+x)) 100 = 123827649183788980465972538333685259490615537192231421912989127 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 70 1037629354146162432 27 609 (fun _ => (580,105898025150340399104))) (500+x)) (400+x)) 100 = 5076556187408024968172189630169529767129407776371091278562296 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 70 1037629354146162432 27 609 (fun _ => (580,105898025150340399104))) (1000+x)) 100 = 162831924551943513548238456967824252200426674317107757478885 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 70 1037629354146162432 27 609 (fun _ => (580,105898025150340399104))) (1000+x)) (100+x)) 100 = 4087452174427969756169625225150199693689783567714564360795 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 70 1037629354146162432 27 609 (fun _ => (580,105898025150340399104))) (1000+x)) (200+x)) 100 = 80133365250338312638528756155268418139438036910392301518 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 70 1037629354146162432 27 609 (fun _ => (580,105898025150340399104))) (1000+x)) (300+x)) 100 = 1226715261808521774888798052042966558845818478896219145 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 70 1037629354146162432 27 609 (fun _ => (580,105898025150340399104))) (1000+x)) (400+x)) 100 = 14661225587086098315793107942948823991987870962927319 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 70 1037629354146162432 27 609 (fun _ => (580,105898025150340399104))) (1500+x)) 100 = 136780256497377886078083712407062503109425430346430 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 70 1037629354146162432 27 609 (fun _ => (580,105898025150340399104))) (1500+x)) (100+x)) 100 = 995952081275712281534817788207097270052265743326 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 70 1037629354146162432 27 609 (fun _ => (580,105898025150340399104))) (1500+x)) (200+x)) 100 = 5659450095142863122060570700558676612525438794 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 70 1037629354146162432 27 609 (fun _ => (580,105898025150340399104))) (1500+x)) (300+x)) 100 = 25131116081058499902201659555230293969251303 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 70 1037629354146162432 27 609 (fun _ => (580,105898025150340399104))) (1500+x)) (400+x)) 100 = 91261781852657985269424116422472835439399 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower70_44
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower46_42
private theorem trial0 : blockTotal (blockTerm 46 70985569093854257152 680) 136 = 3144514269235212437780958754972 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 46 70985569093854257152 680) (136+x)) 136 = 53848759586140938294380769979631 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 46 70985569093854257152 680) (272+x)) 136 = 584212927880232364793184144971097 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 46 70985569093854257152 680) (408+x)) 136 = 3549819306926198729083454666561098 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 46 70985569093854257152 680) (544+x)) 136 = 4440319404095029180643593902882767 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 46 899278773593340672 39 724 (fun _ => (680,70985569093854257152))) (0+x)) 100 = 41397636423499875858564387833016775134935296301081287705853 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 46 899278773593340672 39 724 (fun _ => (680,70985569093854257152))) (0+x)) (100+x)) 100 = 621009982901328421264101809551315197324915392061080099581845 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 46 899278773593340672 39 724 (fun _ => (680,70985569093854257152))) (0+x)) (200+x)) 100 = 7392711245538771716349668290777848258799869032071069977835797 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 46 899278773593340672 39 724 (fun _ => (680,70985569093854257152))) (0+x)) (300+x)) 100 = 70646229471540106259818116690973442897614893456821196853557838 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 46 899278773593340672 39 724 (fun _ => (680,70985569093854257152))) (0+x)) (400+x)) 100 = 554532048779310382210118072699069815846193241687211360908199459 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 46 899278773593340672 39 724 (fun _ => (680,70985569093854257152))) (500+x)) 100 = 3776187652301694955441188570780024758284281893512075933977704742 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 46 899278773593340672 39 724 (fun _ => (680,70985569093854257152))) (500+x)) (100+x)) 100 = 27157219707567787293375128970669253961074479950370089223044364180 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 46 899278773593340672 39 724 (fun _ => (680,70985569093854257152))) (500+x)) (200+x)) 100 = 82559256464409429936321360506322204048965928693600170298057828176 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 46 899278773593340672 39 724 (fun _ => (680,70985569093854257152))) (500+x)) (300+x)) 100 = 17134856682696104028985632698250116777840571844100169893145419421 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 46 899278773593340672 39 724 (fun _ => (680,70985569093854257152))) (500+x)) (400+x)) 100 = 2253374123481296754744943976892167181794215814362511442883784164 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 46 899278773593340672 39 724 (fun _ => (680,70985569093854257152))) (1000+x)) 100 = 234944285625468435635238805829934289426503073204368624975824592 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 46 899278773593340672 39 724 (fun _ => (680,70985569093854257152))) (1000+x)) (100+x)) 100 = 19255062207700647545313834777871224365009074374965942731345482 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 46 899278773593340672 39 724 (fun _ => (680,70985569093854257152))) (1000+x)) (200+x)) 100 = 1234264567295529289922380104378533581361784772835955774806664 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 46 899278773593340672 39 724 (fun _ => (680,70985569093854257152))) (1000+x)) (300+x)) 100 = 61839677699739397888182373570595281692914517384112854547966 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 46 899278773593340672 39 724 (fun _ => (680,70985569093854257152))) (1000+x)) (400+x)) 100 = 2421084382279942716156759739419121516834600391328870055095 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 46 899278773593340672 39 724 (fun _ => (680,70985569093854257152))) (1500+x)) 100 = 74053878965895975122451756673539032786088352331122324969 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 46 899278773593340672 39 724 (fun _ => (680,70985569093854257152))) (1500+x)) (100+x)) 100 = 1769282739743368093545504702751596176469445492465416621 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 46 899278773593340672 39 724 (fun _ => (680,70985569093854257152))) (1500+x)) (200+x)) 100 = 33012465662246882451091826886017171512729976041353592 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 46 899278773593340672 39 724 (fun _ => (680,70985569093854257152))) (1500+x)) (300+x)) 100 = 480964841774633880941899065866669618674684677413594 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 46 899278773593340672 39 724 (fun _ => (680,70985569093854257152))) (1500+x)) (400+x)) 100 = 5470544928049872403201318923619663139572232630287 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower46_42
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower70_44 : Quote := ⟨70,44,27,1037629354146162432,130234192197564055,609,359,56,105898025150340399104⟩
theorem lower70_44_ok : Good lower70_44 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower70_44) (h:=580) (by decide +kernel) Acc.Rows40Orders.lower70_44.trialOK_here Acc.Rows40Orders.lower70_44.pricing⟩

def lower46_42 : Quote := ⟨46,42,39,899278773593340672,308456253297121422,724,343,76,70985569093854257152⟩
theorem lower46_42_ok : Good lower46_42 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower46_42) (h:=680) (by decide +kernel) Acc.Rows40Orders.lower46_42.trialOK_here Acc.Rows40Orders.lower46_42.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
