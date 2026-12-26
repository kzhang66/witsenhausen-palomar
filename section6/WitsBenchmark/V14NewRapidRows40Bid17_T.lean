/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M

@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower48_30
private theorem trial0 : blockTotal (blockTerm 48 114145802919501070336 625) 125 = 2635429084507319197094486665199 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 48 114145802919501070336 625) (125+x)) 125 = 37559960049367399998919722613556 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 48 114145802919501070336 625) (250+x)) 125 = 363651231140992502880253155926507 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 48 114145802919501070336 625) (375+x)) 125 = 2185806384061552636110758615426524 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 48 114145802919501070336 625) (500+x)) 125 = 3614571794581743439361341565378508 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 48 1567973246265312512 24 667 (fun _ => (625,114145802919501070336))) (0+x)) 100 = 136808288222731570768250871621311169293711131760796148446744 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 667 (fun _ => (625,114145802919501070336))) (0+x)) (100+x)) 100 = 1777712428765767086599650469476953298150833854900309926962053 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 667 (fun _ => (625,114145802919501070336))) (0+x)) (200+x)) 100 = 18589214007581999840315404834472025159056241617070885637283505 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 667 (fun _ => (625,114145802919501070336))) (0+x)) (300+x)) 100 = 159356473030676457361079863754934254800501838080641181019610724 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 667 (fun _ => (625,114145802919501070336))) (0+x)) (400+x)) 100 = 1164794094240549947198746094513698988489699230326561409231458087 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 48 1567973246265312512 24 667 (fun _ => (625,114145802919501070336))) (500+x)) 100 = 8122682441795603852466659875964211785498282707417886375662442827 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 667 (fun _ => (625,114145802919501070336))) (500+x)) (100+x)) 100 = 55634211814545778430577834097038440816174959742495643121986802048 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 667 (fun _ => (625,114145802919501070336))) (500+x)) (200+x)) 100 = 25122881166319170795791724871759385750572983451729057024462255764 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 667 (fun _ => (625,114145802919501070336))) (500+x)) (300+x)) 100 = 3846300325695270682687012044108579116027354353897501915408040675 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 667 (fun _ => (625,114145802919501070336))) (500+x)) (400+x)) 100 = 462342009979690376054786652758243397891994882383713435924577455 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 48 1567973246265312512 24 667 (fun _ => (625,114145802919501070336))) (1000+x)) 100 = 43813721323996367431779248097469502739207406576705270206592892 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 667 (fun _ => (625,114145802919501070336))) (1000+x)) (100+x)) 100 = 3255447622200413454104109449869692080308224986749121029451438 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 667 (fun _ => (625,114145802919501070336))) (1000+x)) (200+x)) 100 = 189101559378411714536155079537311683457025321288641089488033 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 667 (fun _ => (625,114145802919501070336))) (1000+x)) (300+x)) 100 = 8584587354906572229235416130318449257853762912333450805247 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 667 (fun _ => (625,114145802919501070336))) (1000+x)) (400+x)) 100 = 304502273748105735156054594929145927786065298570306841627 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 48 1567973246265312512 24 667 (fun _ => (625,114145802919501070336))) (1500+x)) 100 = 8437677038739781226435860355222608437245503972429769418 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 667 (fun _ => (625,114145802919501070336))) (1500+x)) (100+x)) 100 = 182614088853226482217680480934307021767354468292882027 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 667 (fun _ => (625,114145802919501070336))) (1500+x)) (200+x)) 100 = 3086354773630695963467253078133156228187818479332164 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 667 (fun _ => (625,114145802919501070336))) (1500+x)) (300+x)) 100 = 40727005254035211589718270522427216244267226975380 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 48 1567973246265312512 24 667 (fun _ => (625,114145802919501070336))) (1500+x)) (400+x)) 100 = 419539667243921599469461705767358602929846781309 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower48_30
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower49_30
private theorem trial0 : blockTotal (blockTerm 49 117035417677800275968 620) 124 = 2681008443990646663514844272014 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 49 117035417677800275968 620) (124+x)) 124 = 37562555023441052827640560998481 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 49 117035417677800275968 620) (248+x)) 124 = 359848537628095125559681318124538 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 49 117035417677800275968 620) (372+x)) 124 = 2165544113485927725501533106885822 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 49 117035417677800275968 620) (496+x)) 124 = 3657433134733097514396320900002790 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 49 1544914816173175552 24 661 (fun _ => (620,117035417677800275968))) (0+x)) 100 = 137174511206828022926901772935073253976849828644832904557845 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 49 1544914816173175552 24 661 (fun _ => (620,117035417677800275968))) (0+x)) (100+x)) 100 = 1784542202309577966303782215400940549265809511887889822934152 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 49 1544914816173175552 24 661 (fun _ => (620,117035417677800275968))) (0+x)) (200+x)) 100 = 18694838458436823487686973919667721230234578939007726357036734 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 49 1544914816173175552 24 661 (fun _ => (620,117035417677800275968))) (0+x)) (300+x)) 100 = 160764305825969401260291631069731273739884790113867685214271090 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 49 1544914816173175552 24 661 (fun _ => (620,117035417677800275968))) (0+x)) (400+x)) 100 = 1182371568075329731311504422718617918632202169857748698082594195 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 49 1544914816173175552 24 661 (fun _ => (620,117035417677800275968))) (500+x)) 100 = 8386547246678432802226328487173792803845835215135577305442938777 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 49 1544914816173175552 24 661 (fun _ => (620,117035417677800275968))) (500+x)) (100+x)) 100 = 54383608025525819866814230166506725077475576535421090522353251019 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 49 1544914816173175552 24 661 (fun _ => (620,117035417677800275968))) (500+x)) (200+x)) 100 = 22028818055173367095665023551278015972323265570376485352018931884 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 49 1544914816173175552 24 661 (fun _ => (620,117035417677800275968))) (500+x)) (300+x)) 100 = 3201293734390273658902239898222258368544224373468810910077007512 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 49 1544914816173175552 24 661 (fun _ => (620,117035417677800275968))) (500+x)) (400+x)) 100 = 366678151001696553783212469609170239068169241195430552205940309 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 49 1544914816173175552 24 661 (fun _ => (620,117035417677800275968))) (1000+x)) 100 = 33086696055402244312687186908190183610491334805379536145006917 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 49 1544914816173175552 24 661 (fun _ => (620,117035417677800275968))) (1000+x)) (100+x)) 100 = 2340346346129836877503974972542616954674883687305966405266765 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 49 1544914816173175552 24 661 (fun _ => (620,117035417677800275968))) (1000+x)) (200+x)) 100 = 129407694027549380916298017165118683500991554407140519063530 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 49 1544914816173175552 24 661 (fun _ => (620,117035417677800275968))) (1000+x)) (300+x)) 100 = 5591917596691706431280596402831998017150315659934740128300 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 49 1544914816173175552 24 661 (fun _ => (620,117035417677800275968))) (1000+x)) (400+x)) 100 = 188795158505135734103048888373902684200218942770053554738 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 49 1544914816173175552 24 661 (fun _ => (620,117035417677800275968))) (1500+x)) 100 = 4979267869275825568670539898207465062681700101835230197 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 49 1544914816173175552 24 661 (fun _ => (620,117035417677800275968))) (1500+x)) (100+x)) 100 = 102565925321308191340031263099814892960283165307622990 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 49 1544914816173175552 24 661 (fun _ => (620,117035417677800275968))) (1500+x)) (200+x)) 100 = 1649778221279135053795570378041821675779910845087335 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 49 1544914816173175552 24 661 (fun _ => (620,117035417677800275968))) (1500+x)) (300+x)) 100 = 20718511083494277553748365954820906265607103954638 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 49 1544914816173175552 24 661 (fun _ => (620,117035417677800275968))) (1500+x)) (400+x)) 100 = 203110186675185906433693151869976837032612547678 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower49_30
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower51_30
private theorem trial0 : blockTotal (blockTerm 51 123035951856966811648 610) 122 = 2767262151059658758071770352529 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 51 123035951856966811648 610) (122+x)) 122 = 37460562954038235511599801311673 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 51 123035951856966811648 610) (244+x)) 122 = 351166811297903032828822591270212 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 51 123035951856966811648 610) (366+x)) 122 = 2114390516523737378181023025274176 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 51 123035951856966811648 610) (488+x)) 122 = 3718192207729039592349247040762056 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 51 1567973246265312512 23 650 (fun _ => (610,123035951856966811648))) (0+x)) 100 = 146875985196519316376758708848464913698142758490362203608499 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 51 1567973246265312512 23 650 (fun _ => (610,123035951856966811648))) (0+x)) (100+x)) 100 = 1899237246577413446798780363583514463559779936917164039637531 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 51 1567973246265312512 23 650 (fun _ => (610,123035951856966811648))) (0+x)) (200+x)) 100 = 19823363057665376896712044641397390037108318207489904042210244 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 51 1567973246265312512 23 650 (fun _ => (610,123035951856966811648))) (0+x)) (300+x)) 100 = 170561955559509675138537723414974632602886167979299179307093820 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 51 1567973246265312512 23 650 (fun _ => (610,123035951856966811648))) (0+x)) (400+x)) 100 = 1267073557283746742315549355476300380004926057848712274838155015 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 51 1567973246265312512 23 650 (fun _ => (610,123035951856966811648))) (500+x)) 100 = 9395256715505561988740337201765373902518052624401054785731497239 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 51 1567973246265312512 23 650 (fun _ => (610,123035951856966811648))) (500+x)) (100+x)) 100 = 52306436795288311713952435340233379574483777214368338365403977216 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 51 1567973246265312512 23 650 (fun _ => (610,123035951856966811648))) (500+x)) (200+x)) 100 = 15928255033016951945813391015408891584000331112467325522654079502 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 51 1567973246265312512 23 650 (fun _ => (610,123035951856966811648))) (500+x)) (300+x)) 100 = 2087825484030199136762141472117041939087519556286799699530652465 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 51 1567973246265312512 23 650 (fun _ => (610,123035951856966811648))) (500+x)) (400+x)) 100 = 217119644243031325555345506912959842071320232665492419244643295 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 51 1567973246265312512 23 650 (fun _ => (610,123035951856966811648))) (1000+x)) 100 = 17761015936533342289889222752336498554077788090546498626225703 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 51 1567973246265312512 23 650 (fun _ => (610,123035951856966811648))) (1000+x)) (100+x)) 100 = 1138488706444939017972365960944214087213033867928750814614571 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 51 1567973246265312512 23 650 (fun _ => (610,123035951856966811648))) (1000+x)) (200+x)) 100 = 57041119272154193572603057352997205631466490415100049811328 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 51 1567973246265312512 23 650 (fun _ => (610,123035951856966811648))) (1000+x)) (300+x)) 100 = 2233216592031271364595636104031784823202217479368787040423 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 51 1567973246265312512 23 650 (fun _ => (610,123035951856966811648))) (1000+x)) (400+x)) 100 = 68307556086513240144408271682932918168471635028793644108 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 51 1567973246265312512 23 650 (fun _ => (610,123035951856966811648))) (1500+x)) 100 = 1631992574282875645767489467826386390772476228290096296 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 51 1567973246265312512 23 650 (fun _ => (610,123035951856966811648))) (1500+x)) (100+x)) 100 = 30450813565983023231496189800609549232697230531082240 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 51 1567973246265312512 23 650 (fun _ => (610,123035951856966811648))) (1500+x)) (200+x)) 100 = 443643649194327064235101370823291111880887523416396 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 51 1567973246265312512 23 650 (fun _ => (610,123035951856966811648))) (1500+x)) (300+x)) 100 = 5046049765050746472772183060989551745701114072129 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 51 1567973246265312512 23 650 (fun _ => (610,123035951856966811648))) (1500+x)) (400+x)) 100 = 44800413114945762553134602448184766223605101532 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower51_30
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower48_30 : Quote := ⟨48,30,24,1567973246265312512,218090181030822621,667,362,65,114145802919501070336⟩
theorem lower48_30_ok : Good lower48_30 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower48_30) (h:=625) (by decide +kernel) Acc.Rows40Orders.lower48_30.trialOK_here Acc.Rows40Orders.lower48_30.pricing⟩

def lower49_30 : Quote := ⟨49,30,24,1544914816173175552,206989669813945228,661,363,64,117035417677800275968⟩
theorem lower49_30_ok : Good lower49_30 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower49_30) (h:=620) (by decide +kernel) Acc.Rows40Orders.lower49_30.trialOK_here Acc.Rows40Orders.lower49_30.pricing⟩

def lower51_30 : Quote := ⟨51,30,23,1567973246265312512,187729072990892154,650,365,62,123035951856966811648⟩
theorem lower51_30_ok : Good lower51_30 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower51_30) (h:=610) (by decide +kernel) Acc.Rows40Orders.lower51_30.trialOK_here Acc.Rows40Orders.lower51_30.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
