/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.BP_V14NewRapidRows40Bid6_M

@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower48_28
private theorem trial0 : blockTotal (blockTerm 48 114145802919501070336 620) 124 = 2572684516718408777896739629006 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 48 114145802919501070336 620) (124+x)) 124 = 36042577589814477795545953903407 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 48 114145802919501070336 620) (248+x)) 124 = 344986318817967688557293389329748 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 48 114145802919501070336 620) (372+x)) 124 = 2057294442431818177417681633525405 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 48 114145802919501070336 620) (496+x)) 124 = 3387880694851292400594392445762585 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 48 1729382256910271232 22 662 (fun _ => (620,114145802919501070336))) (0+x)) 100 = 154122039063122516359807998410755133046791444184756550619749 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 48 1729382256910271232 22 662 (fun _ => (620,114145802919501070336))) (0+x)) (100+x)) 100 = 1966773765920715179594307899886220216488039812714180496756116 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 48 1729382256910271232 22 662 (fun _ => (620,114145802919501070336))) (0+x)) (200+x)) 100 = 20221651499484838468803558720018059352448375150724552338003371 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 48 1729382256910271232 22 662 (fun _ => (620,114145802919501070336))) (0+x)) (300+x)) 100 = 170705600187698408477067978841146649909324663067627286822066620 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 48 1729382256910271232 22 662 (fun _ => (620,114145802919501070336))) (0+x)) (400+x)) 100 = 1231501210934222470946847762502473536087803413171073506955267877 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 48 1729382256910271232 22 662 (fun _ => (620,114145802919501070336))) (500+x)) 100 = 8521491188029116500901958672186746288916597611620422062398159609 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 48 1729382256910271232 22 662 (fun _ => (620,114145802919501070336))) (500+x)) (100+x)) 100 = 51349498215218635377345542566220632751434049771917762548285388340 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 48 1729382256910271232 22 662 (fun _ => (620,114145802919501070336))) (500+x)) (200+x)) 100 = 20272625032602173705854402841069260096917931367074362652970010271 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 48 1729382256910271232 22 662 (fun _ => (620,114145802919501070336))) (500+x)) (300+x)) 100 = 3106426152849285807245855959435049990924622287400331986152300709 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 48 1729382256910271232 22 662 (fun _ => (620,114145802919501070336))) (500+x)) (400+x)) 100 = 373951646828841840137102753588936077519818463635795306664725960 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 48 1729382256910271232 22 662 (fun _ => (620,114145802919501070336))) (1000+x)) 100 = 35445363988233009334973112872004111060607274109338215076175065 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 48 1729382256910271232 22 662 (fun _ => (620,114145802919501070336))) (1000+x)) (100+x)) 100 = 2633730671103997317513968900926961276010482583550861019910380 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 48 1729382256910271232 22 662 (fun _ => (620,114145802919501070336))) (1000+x)) (200+x)) 100 = 152987853351334847444287340978709868018793005659096746518520 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 48 1729382256910271232 22 662 (fun _ => (620,114145802919501070336))) (1000+x)) (300+x)) 100 = 6945146057385980018755035272698251317248718775410164924048 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 48 1729382256910271232 22 662 (fun _ => (620,114145802919501070336))) (1000+x)) (400+x)) 100 = 246349968160523996641336799235515312486612770355389017258 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 48 1729382256910271232 22 662 (fun _ => (620,114145802919501070336))) (1500+x)) 100 = 6826292130489540209447812181334933517244600280893813398 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 48 1729382256910271232 22 662 (fun _ => (620,114145802919501070336))) (1500+x)) (100+x)) 100 = 147739373315858032079954243574298416336482873446577573 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 48 1729382256910271232 22 662 (fun _ => (620,114145802919501070336))) (1500+x)) (200+x)) 100 = 2496938341193132834426321887945161576457464557837732 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 48 1729382256910271232 22 662 (fun _ => (620,114145802919501070336))) (1500+x)) (300+x)) 100 = 32949167677554939602015017274245106345734542589094 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 48 1729382256910271232 22 662 (fun _ => (620,114145802919501070336))) (1500+x)) (400+x)) 100 = 339418102768206024929896816564684709247923741313 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower48_28
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower49_27
private theorem trial0 : blockTotal (blockTerm 49 123035951856966811648 610) 122 = 2554461356333666531646711710852 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 49 123035951856966811648 610) (122+x)) 122 = 34576715836407999880703996466321 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 49 123035951856966811648 610) (244+x)) 122 = 323731843067578762698189864730045 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 49 123035951856966811648 610) (366+x)) 122 = 1925938865341762001758928082275495 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 49 123035951856966811648 610) (488+x)) 122 = 3318478765814660701987389880138365 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 49 1752440687002408192 21 651 (fun _ => (610,123035951856966811648))) (0+x)) 100 = 164258986736394331517901098242069633536825409075208672777511 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 49 1752440687002408192 21 651 (fun _ => (610,123035951856966811648))) (0+x)) (100+x)) 100 = 2084786396406308384293967661447977167173246930113163456912484 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 49 1752440687002408192 21 651 (fun _ => (610,123035951856966811648))) (0+x)) (200+x)) 100 = 21372390644900453007755322290303866831766223717644130245500234 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 49 1752440687002408192 21 651 (fun _ => (610,123035951856966811648))) (0+x)) (300+x)) 100 = 180699949173309376668295074336546729019492275449542710384904225 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 49 1752440687002408192 21 651 (fun _ => (610,123035951856966811648))) (0+x)) (400+x)) 100 = 1318828206688794212356756182878817324828869773635905230008002910 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 49 1752440687002408192 21 651 (fun _ => (610,123035951856966811648))) (500+x)) 100 = 9571085566310032864125823110284292929193270575689987539205568302 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 49 1752440687002408192 21 651 (fun _ => (610,123035951856966811648))) (500+x)) (100+x)) 100 = 50394890367436044455853614187677355316588183779082133857321690379 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 49 1752440687002408192 21 651 (fun _ => (610,123035951856966811648))) (500+x)) (200+x)) 100 = 15761205491728468639515796537451893320815357899183081428649088301 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 49 1752440687002408192 21 651 (fun _ => (610,123035951856966811648))) (500+x)) (300+x)) 100 = 2284214082976613799226865526086185840058983225080651217541407795 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 49 1752440687002408192 21 651 (fun _ => (610,123035951856966811648))) (500+x)) (400+x)) 100 = 262026710468275658581808536174292902400133765097502037243070416 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 49 1752440687002408192 21 651 (fun _ => (610,123035951856966811648))) (1000+x)) 100 = 23649260061969254562840559057437257064622253808557627945808937 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 49 1752440687002408192 21 651 (fun _ => (610,123035951856966811648))) (1000+x)) (100+x)) 100 = 1672846735652570957511091179247557308108022415171380459020975 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 49 1752440687002408192 21 651 (fun _ => (610,123035951856966811648))) (1000+x)) (200+x)) 100 = 92499060557732625621086975038935219928227923679552307480403 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 49 1752440687002408192 21 651 (fun _ => (610,123035951856966811648))) (1000+x)) (300+x)) 100 = 3997036382626953307702124987738008123326873352272966470373 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 49 1752440687002408192 21 651 (fun _ => (610,123035951856966811648))) (1000+x)) (400+x)) 100 = 134948543636560500784377092866288637250957053592193770706 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 49 1752440687002408192 21 651 (fun _ => (610,123035951856966811648))) (1500+x)) 100 = 3559121717602960736346444044686744264004095114226885502 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 49 1752440687002408192 21 651 (fun _ => (610,123035951856966811648))) (1500+x)) (100+x)) 100 = 73312909036712010607592991614699028628645116445584504 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 49 1752440687002408192 21 651 (fun _ => (610,123035951856966811648))) (1500+x)) (200+x)) 100 = 1179241939214200585684485957053817980127603541822380 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 49 1752440687002408192 21 651 (fun _ => (610,123035951856966811648))) (1500+x)) (300+x)) 100 = 14809346420670087639574037579244264962909502498894 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 49 1752440687002408192 21 651 (fun _ => (610,123035951856966811648))) (1500+x)) (400+x)) 100 = 145180757226530763650599185698730600131433739533 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower49_27
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower52_27
private theorem trial0 : blockTotal (blockTerm 52 135975755870056759296 595) 119 = 2674484757923099054013721935636 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 52 135975755870056759296 595) (119+x)) 119 = 34363591725741360576566931695857 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 52 135975755870056759296 595) (238+x)) 119 = 311182431409949416283063175898670 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 52 135975755870056759296 595) (357+x)) 119 = 1852517170357125934026711301605797 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 52 135975755870056759296 595) (476+x)) 119 = 3426755885673196054942936482233675 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 52 1752440687002408192 20 634 (fun _ => (595,135975755870056759296))) (0+x)) 100 = 175550493814890887922422432565708400170305070823176145117030 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 52 1752440687002408192 20 634 (fun _ => (595,135975755870056759296))) (0+x)) (100+x)) 100 = 2221240809497169634209053390715208954237885832177101533879109 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 52 1752440687002408192 20 634 (fun _ => (595,135975755870056759296))) (0+x)) (200+x)) 100 = 22786897695216386004566968988741957143115374967039132576253267 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 52 1752440687002408192 20 634 (fun _ => (595,135975755870056759296))) (0+x)) (300+x)) 100 = 194171807638532771288932743699146693130687173643825629596831052 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 52 1752440687002408192 20 634 (fun _ => (595,135975755870056759296))) (0+x)) (400+x)) 100 = 1453193358931154064705167909098805762202453563060426482266726934 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 52 1752440687002408192 20 634 (fun _ => (595,135975755870056759296))) (500+x)) 100 = 11634001308603579585056097981021040635873200804427631738632747737 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 52 1752440687002408192 20 634 (fun _ => (595,135975755870056759296))) (500+x)) (100+x)) 100 = 46090039895454201781679179579137405949468008394415966593123548182 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 52 1752440687002408192 20 634 (fun _ => (595,135975755870056759296))) (500+x)) (200+x)) 100 = 9841502109619073466287660166387299001460657028432283788718411584 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 52 1752440687002408192 20 634 (fun _ => (595,135975755870056759296))) (500+x)) (300+x)) 100 = 1227043609942578464705894946544081270784948187134384326476668400 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 52 1752440687002408192 20 634 (fun _ => (595,135975755870056759296))) (500+x)) (400+x)) 100 = 121684490897526203613506108833963626869570274957675169496059599 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 52 1752440687002408192 20 634 (fun _ => (595,135975755870056759296))) (1000+x)) 100 = 9478314158010678630933035751022136234837792321935325271978626 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 52 1752440687002408192 20 634 (fun _ => (595,135975755870056759296))) (1000+x)) (100+x)) 100 = 578369499051798887698490886225996310531250512808659775666762 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 52 1752440687002408192 20 634 (fun _ => (595,135975755870056759296))) (1000+x)) (200+x)) 100 = 27583480147841229872536105037189868446216161832632947926965 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 52 1752440687002408192 20 634 (fun _ => (595,135975755870056759296))) (1000+x)) (300+x)) 100 = 1027916297466275697619224662155115322338483524217957379621 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 52 1752440687002408192 20 634 (fun _ => (595,135975755870056759296))) (1000+x)) (400+x)) 100 = 29925715357415414876319359625039656763073519964675819517 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 52 1752440687002408192 20 634 (fun _ => (595,135975755870056759296))) (1500+x)) 100 = 680497508084112103112103934616984530017521883881496056 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 52 1752440687002408192 20 634 (fun _ => (595,135975755870056759296))) (1500+x)) (100+x)) 100 = 12084375208008391744482770556972848966124820149294449 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 52 1752440687002408192 20 634 (fun _ => (595,135975755870056759296))) (1500+x)) (200+x)) 100 = 167556638980773638026882815968530006588639767955044 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 52 1752440687002408192 20 634 (fun _ => (595,135975755870056759296))) (1500+x)) (300+x)) 100 = 1813706076035758276045088320764506241698770129050 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 52 1752440687002408192 20 634 (fun _ => (595,135975755870056759296))) (1500+x)) (400+x)) 100 = 15324002483271292254244890654553187825942447343 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows40Orders.lower52_27
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def lower48_28 : Quote := ⟨48,28,22,1729382256910271232,196199295284287319,662,362,64,114145802919501070336⟩
theorem lower48_28_ok : Good lower48_28 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower48_28) (h:=620) (by decide +kernel) Acc.Rows40Orders.lower48_28.trialOK_here Acc.Rows40Orders.lower48_28.pricing⟩

def lower49_27 : Quote := ⟨49,27,21,1752440687002408192,184059400031670604,651,365,62,123035951856966811648⟩
theorem lower49_27_ok : Good lower49_27 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower49_27) (h:=610) (by decide +kernel) Acc.Rows40Orders.lower49_27.trialOK_here Acc.Rows40Orders.lower49_27.pricing⟩

def lower52_27 : Quote := ⟨52,27,20,1752440687002408192,162787687083104948,634,369,59,135975755870056759296⟩
theorem lower52_27_ok : Good lower52_27 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=lower52_27) (h:=595) (by decide +kernel) Acc.Rows40Orders.lower52_27.trialOK_here Acc.Rows40Orders.lower52_27.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Pack
