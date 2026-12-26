/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M

@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower47_35
private theorem trial0 : blockTotal (blockTerm 47 91147274934564028416 650) 130 = 2848061962043442244883741174497 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 47 91147274934564028416 650) (130+x)) 130 = 44170168813850233738447524533613 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 47 91147274934564028416 650) (260+x)) 130 = 451105966072374377256090633966414 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 47 91147274934564028416 650) (390+x)) 130 = 2730767776405688711954981811349059 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 47 91147274934564028416 650) (520+x)) 130 = 3974077564063289291918820162761042 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 47 1129863074514710272 32 693 (fun _ => (650,91147274934564028416))) (0+x)) 100 = 76360067659383958237558846950491068856637860741838015445596 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 47 1129863074514710272 32 693 (fun _ => (650,91147274934564028416))) (0+x)) (100+x)) 100 = 1067911643824506171163139854640866944794453402241643486537563 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 47 1129863074514710272 32 693 (fun _ => (650,91147274934564028416))) (0+x)) (200+x)) 100 = 11930654229328133561659665486931734997994082821636674073741321 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 47 1129863074514710272 32 693 (fun _ => (650,91147274934564028416))) (0+x)) (300+x)) 100 = 108089948378865476826985949818483412170148100967057686633082515 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 47 1129863074514710272 32 693 (fun _ => (650,91147274934564028416))) (0+x)) (400+x)) 100 = 818914841493137430097528155322711597183364585705789466749880045 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 47 1129863074514710272 32 693 (fun _ => (650,91147274934564028416))) (500+x)) 100 = 5617070274050336069498981139723972420391717155727897628319739344 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 47 1129863074514710272 32 693 (fun _ => (650,91147274934564028416))) (500+x)) (100+x)) 100 = 49044511140842752188703728013264463594830331224161456032213040187 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 47 1129863074514710272 32 693 (fun _ => (650,91147274934564028416))) (500+x)) (200+x)) 100 = 50367119531005242341949797942371497302911168383622045967621119124 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 47 1129863074514710272 32 693 (fun _ => (650,91147274934564028416))) (500+x)) (300+x)) 100 = 8231174846670536723095937940619194502006784648544154677702783279 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 47 1129863074514710272 32 693 (fun _ => (650,91147274934564028416))) (500+x)) (400+x)) 100 = 1034215204701688513567304397224602276180051444000685899957192251 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 47 1129863074514710272 32 693 (fun _ => (650,91147274934564028416))) (1000+x)) 100 = 102837429745654800285348143464633857374395331498876670700441558 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 47 1129863074514710272 32 693 (fun _ => (650,91147274934564028416))) (1000+x)) (100+x)) 100 = 8025489319929656266516767286783051925646474783354038486369915 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 47 1129863074514710272 32 693 (fun _ => (650,91147274934564028416))) (1000+x)) (200+x)) 100 = 489723590418291380469517805362508786843653161485862127786084 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 47 1129863074514710272 32 693 (fun _ => (650,91147274934564028416))) (1000+x)) (300+x)) 100 = 23355807235123118395642223381898529830228615954999717897335 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 47 1129863074514710272 32 693 (fun _ => (650,91147274934564028416))) (1000+x)) (400+x)) 100 = 870369289795396487494634698426343078317146161429954915129 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 47 1129863074514710272 32 693 (fun _ => (650,91147274934564028416))) (1500+x)) 100 = 25339050867974948728559834292147146220404126004766691483 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 47 1129863074514710272 32 693 (fun _ => (650,91147274934564028416))) (1500+x)) (100+x)) 100 = 576198788870558507220525211193713723531675332623364286 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 47 1129863074514710272 32 693 (fun _ => (650,91147274934564028416))) (1500+x)) (200+x)) 100 = 10232223152163750164940076847214010058748422088439922 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 47 1129863074514710272 32 693 (fun _ => (650,91147274934564028416))) (1500+x)) (300+x)) 100 = 141875511933031533031582957157259865125206604144299 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 47 1129863074514710272 32 693 (fun _ => (650,91147274934564028416))) (1500+x)) (400+x)) 100 = 1535722346303476404943929531880768969594682054175 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower47_35
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower47_33
private theorem trial0 : blockTotal (blockTerm 47 105898025150340399104 640) 128 = 2715319648376284142385537854324 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 47 105898025150340399104 640) (128+x)) 128 = 40719983419798577597596648743986 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 47 105898025150340399104 640) (256+x)) 128 = 407241970937502808860077754209792 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 47 105898025150340399104 640) (384+x)) 128 = 2467982531510332255094126162514784 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 47 105898025150340399104 640) (512+x)) 128 = 3905902992979490815167683022846330 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 47 1268213655067532032 29 683 (fun _ => (640,105898025150340399104))) (0+x)) 100 = 96610475768255959146080097784839108113628890428089072906515 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 47 1268213655067532032 29 683 (fun _ => (640,105898025150340399104))) (0+x)) (100+x)) 100 = 1313365334073000196449511730293171012566105525275250853711056 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 47 1268213655067532032 29 683 (fun _ => (640,105898025150340399104))) (0+x)) (200+x)) 100 = 14303982021498197194555381420176505969369756824282958773440278 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 47 1268213655067532032 29 683 (fun _ => (640,105898025150340399104))) (0+x)) (300+x)) 100 = 126880161633674208594325357813733989845256289645018410844319447 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 47 1268213655067532032 29 683 (fun _ => (640,105898025150340399104))) (0+x)) (400+x)) 100 = 948434208284522786445215164042375786164645967133047051464096483 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 47 1268213655067532032 29 683 (fun _ => (640,105898025150340399104))) (500+x)) 100 = 6548116684215437598695441313838941136418178394095695999347588829 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 47 1268213655067532032 29 683 (fun _ => (640,105898025150340399104))) (500+x)) (100+x)) 100 = 55965641299001585856968246161476908158323200459625280453806179030 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 47 1268213655067532032 29 683 (fun _ => (640,105898025150340399104))) (500+x)) (200+x)) 100 = 41858849287251237229454130722405149253643702058978744712971708308 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 47 1268213655067532032 29 683 (fun _ => (640,105898025150340399104))) (500+x)) (300+x)) 100 = 6793230061797778058427245377834376280698028010981447694225631452 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 47 1268213655067532032 29 683 (fun _ => (640,105898025150340399104))) (500+x)) (400+x)) 100 = 854283082757934223524536969827827360064303805893314990383720160 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 47 1268213655067532032 29 683 (fun _ => (640,105898025150340399104))) (1000+x)) 100 = 84969090135565034142449298246410471937730345218251587446177189 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 47 1268213655067532032 29 683 (fun _ => (640,105898025150340399104))) (1000+x)) (100+x)) 100 = 6631279966296535879450089540660646493725344846013325713105382 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 47 1268213655067532032 29 683 (fun _ => (640,105898025150340399104))) (1000+x)) (200+x)) 100 = 404649182194120144239038738011114535758361309112312851664206 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 47 1268213655067532032 29 683 (fun _ => (640,105898025150340399104))) (1000+x)) (300+x)) 100 = 19298462503174956406750788574524353593570499438139445128477 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 47 1268213655067532032 29 683 (fun _ => (640,105898025150340399104))) (1000+x)) (400+x)) 100 = 719169740109746237447205480659724567818794460852008149778 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 47 1268213655067532032 29 683 (fun _ => (640,105898025150340399104))) (1500+x)) 100 = 20937180248487506017360249495562212687485605028529266551 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 47 1268213655067532032 29 683 (fun _ => (640,105898025150340399104))) (1500+x)) (100+x)) 100 = 476102201667222061173710803922205378433162584063607261 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 47 1268213655067532032 29 683 (fun _ => (640,105898025150340399104))) (1500+x)) (200+x)) 100 = 8454693180553625110910951484191003035129420812344563 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 47 1268213655067532032 29 683 (fun _ => (640,105898025150340399104))) (1500+x)) (300+x)) 100 = 117229062096510857389913824205693860101638942917048 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 47 1268213655067532032 29 683 (fun _ => (640,105898025150340399104))) (1500+x)) (400+x)) 100 = 1268938437182135414189081573131957583057116274916 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower47_33
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower48_33
private theorem trial0 : blockTotal (blockTerm 48 93454679184974266368 640) 128 = 2832100891332036345497566290231 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 48 93454679184974266368 640) (128+x)) 128 = 42472253642422579112919913491328 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 48 93454679184974266368 640) (256+x)) 128 = 424795845493373892782781634176229 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 48 93454679184974266368 640) (384+x)) 128 = 2560780132069713864888454992944181 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 48 93454679184974266368 640) (512+x)) 128 = 3802275833484316513175890616070884 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 48 1337388945343942912 28 682 (fun _ => (640,93454679184974266368))) (0+x)) 100 = 103905488277729974545260213089816321919249717611118434946423 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 48 1337388945343942912 28 682 (fun _ => (640,93454679184974266368))) (0+x)) (100+x)) 100 = 1398556168724724823148927800449221055891793776288893019934571 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 48 1337388945343942912 28 682 (fun _ => (640,93454679184974266368))) (0+x)) (200+x)) 100 = 15088662630260451763624150475362459893681556681416693089758792 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 48 1337388945343942912 28 682 (fun _ => (640,93454679184974266368))) (0+x)) (300+x)) 100 = 132657660384563502520019535289455343877273247133764259516713254 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 48 1337388945343942912 28 682 (fun _ => (640,93454679184974266368))) (0+x)) (400+x)) 100 = 983467108304320796688497883427829455826369560183270589194192437 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 48 1337388945343942912 28 682 (fun _ => (640,93454679184974266368))) (500+x)) 100 = 6738681228619200456044215499877939636259979187631580889532418790 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 48 1337388945343942912 28 682 (fun _ => (640,93454679184974266368))) (500+x)) (100+x)) 100 = 53963436107479951262496720826619829499813278749751364450077405796 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 48 1337388945343942912 28 682 (fun _ => (640,93454679184974266368))) (500+x)) (200+x)) 100 = 34465242899836454553770243305980631292876931289091246296795548100 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 48 1337388945343942912 28 682 (fun _ => (640,93454679184974266368))) (500+x)) (300+x)) 100 = 5327304408480349798151223022272610364226595284793986239246044128 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 48 1337388945343942912 28 682 (fun _ => (640,93454679184974266368))) (500+x)) (400+x)) 100 = 639423852845442201647245462159592971398854449011478275287906491 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 48 1337388945343942912 28 682 (fun _ => (640,93454679184974266368))) (1000+x)) 100 = 60575916195033485075898163094362392659025896552645513480298574 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 48 1337388945343942912 28 682 (fun _ => (640,93454679184974266368))) (1000+x)) (100+x)) 100 = 4500737347737175515683725639792511500312261793986709940264391 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 48 1337388945343942912 28 682 (fun _ => (640,93454679184974266368))) (1000+x)) (200+x)) 100 = 261436528041921847265222644026358554081767001136125998519126 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 48 1337388945343942912 28 682 (fun _ => (640,93454679184974266368))) (1000+x)) (300+x)) 100 = 11868351572105449647206052181864259434597466806633541109921 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 48 1337388945343942912 28 682 (fun _ => (640,93454679184974266368))) (1000+x)) (400+x)) 100 = 420980036409544369263043892835803804702442584960551917309 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 48 1337388945343942912 28 682 (fun _ => (640,93454679184974266368))) (1500+x)) 100 = 11665244827840219363110929175562776489045278497091389863 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 48 1337388945343942912 28 682 (fun _ => (640,93454679184974266368))) (1500+x)) (100+x)) 100 = 252467360978248281419553726878290898666635314020178563 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 48 1337388945343942912 28 682 (fun _ => (640,93454679184974266368))) (1500+x)) (200+x)) 100 = 4266942652654787236356727892132318369796465547830664 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 48 1337388945343942912 28 682 (fun _ => (640,93454679184974266368))) (1500+x)) (300+x)) 100 = 56305839265778613443080072427018200825997579941699 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 48 1337388945343942912 28 682 (fun _ => (640,93454679184974266368))) (1500+x)) (400+x)) 100 = 580021361161271570492260069552137623255106458663 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower48_33
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower47_35 : Quote := ⟨47,35,32,1129863074514710272,265972413944281439,693,353,70,91147274934564028416⟩
theorem lower47_35_ok : Good lower47_35 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower47_35) (h:=650) (by decide +kernel) Acc.Rows40Orders.lower47_35.trialOK_here Acc.Rows40Orders.lower47_35.pricing⟩

def lower47_33 : Quote := ⟨47,33,29,1268213655067532032,261032090402459481,683,359,68,105898025150340399104⟩
theorem lower47_33_ok : Good lower47_33 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower47_33) (h:=640) (by decide +kernel) Acc.Rows40Orders.lower47_33.trialOK_here Acc.Rows40Orders.lower47_33.pricing⟩

def lower48_33 : Quote := ⟨48,33,28,1337388945343942912,235965111901051328,682,354,68,93454679184974266368⟩
theorem lower48_33_ok : Good lower48_33 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower48_33) (h:=640) (by decide +kernel) Acc.Rows40Orders.lower48_33.trialOK_here Acc.Rows40Orders.lower48_33.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
