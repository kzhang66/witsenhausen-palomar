/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GainTrace
public import WitsBenchmark.BP_V14CP94Depot033_M

@[expose] public section

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief46_32_21
private theorem trial0 : blockTotal (blockTerm 46 129344140002308390912 635) 127 = 2539469051633278181889153040492 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 46 129344140002308390912 635) (127+x)) 127 = 37443525718857127463573018949180 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 46 129344140002308390912 635) (254+x)) 127 = 370480604088932882936135687207751 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 46 129344140002308390912 635) (381+x)) 127 = 2256334173056600309925355320484750 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 46 129344140002308390912 635) (508+x)) 127 = 3955922406414099467291680657396458 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 46 1913849697647366912 21 679 (fun _ => (635,129344140002308390912))) (0+x)) 100 = 160857946378217313136637059507288639742187937636401774687754 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 46 1913849697647366912 21 679 (fun _ => (635,129344140002308390912))) (0+x)) (100+x)) 100 = 2024846870305791502934252487269214444434643953192238932475819 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 46 1913849697647366912 21 679 (fun _ => (635,129344140002308390912))) (0+x)) (200+x)) 100 = 20494464758543917849141009368432262369754229366407846591965595 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 46 1913849697647366912 21 679 (fun _ => (635,129344140002308390912))) (0+x)) (300+x)) 100 = 169596410876234824127508856796322993636187496978670139871545021 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 46 1913849697647366912 21 679 (fun _ => (635,129344140002308390912))) (0+x)) (400+x)) 100 = 1187139619146344797590587236309534301051356800611703544050452501 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 46 1913849697647366912 21 679 (fun _ => (635,129344140002308390912))) (500+x)) 100 = 7693856424790224369912144372808523268171633022479682704662328127 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 46 1913849697647366912 21 679 (fun _ => (635,129344140002308390912))) (500+x)) (100+x)) 100 = 54691001992446792639347442269785776904698956390537807147946363068 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 46 1913849697647366912 21 679 (fun _ => (635,129344140002308390912))) (500+x)) (200+x)) 100 = 33100269594439967688354164170237614607714938405751556660669409786 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 46 1913849697647366912 21 679 (fun _ => (635,129344140002308390912))) (500+x)) (300+x)) 100 = 5653462132208600623520929109494355923144360290770116213362213217 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 46 1913849697647366912 21 679 (fun _ => (635,129344140002308390912))) (500+x)) (400+x)) 100 = 748625156884843991231945813834011205728224158092443332635078750 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 46 1913849697647366912 21 679 (fun _ => (635,129344140002308390912))) (1000+x)) 100 = 78234211795172364722245231138863055116627770559550252660362392 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 46 1913849697647366912 21 679 (fun _ => (635,129344140002308390912))) (1000+x)) (100+x)) 100 = 6413841168004473875502705023966380849640885175963220084883265 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 46 1913849697647366912 21 679 (fun _ => (635,129344140002308390912))) (1000+x)) (200+x)) 100 = 411147876076262562328740024584597288884552213874887350787308 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 46 1913849697647366912 21 679 (fun _ => (635,129344140002308390912))) (1000+x)) (300+x)) 100 = 20599600166212655316071762818518681898004810502091001593986 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 46 1913849697647366912 21 679 (fun _ => (635,129344140002308390912))) (1000+x)) (400+x)) 100 = 806495011241993466749865695204424326440602893293204173306 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 46 1913849697647366912 21 679 (fun _ => (635,129344140002308390912))) (1500+x)) 100 = 24668320936167930069758318966549848893596362839019667979 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 46 1913849697647366912 21 679 (fun _ => (635,129344140002308390912))) (1500+x)) (100+x)) 100 = 589371350332801363490914494295665530967196182495165658 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 46 1913849697647366912 21 679 (fun _ => (635,129344140002308390912))) (1500+x)) (200+x)) 100 = 10996886499232584164146719618320085370833503900264091 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 46 1913849697647366912 21 679 (fun _ => (635,129344140002308390912))) (1500+x)) (300+x)) 100 = 160215714571422682602087740226080410729290366031793 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 46 1913849697647366912 21 679 (fun _ => (635,129344140002308390912))) (1500+x)) (400+x)) 100 = 1822310467218251887660812606581048664105367665343 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief46_32_21
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief46_34_36
private theorem trial0 : blockTotal (blockTerm 46 76514219867785101312 660) 132 = 2860951413496519143918400934141 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 46 76514219867785101312 660) (132+x)) 132 = 45869527343381395656885632652006 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 46 76514219867785101312 660) (264+x)) 132 = 477580587546291726456028711873290 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 46 76514219867785101312 660) (396+x)) 132 = 2847090177067220881207068860977359 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 46 76514219867785101312 660) (528+x)) 132 = 3684731756138638916064218223802752 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 46 968454063869751552 36 704 (fun _ => (660,76514219867785101312))) (0+x)) 100 = 54407448982273848261071289031627399602433153027639305888107 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 46 968454063869751552 36 704 (fun _ => (660,76514219867785101312))) (0+x)) (100+x)) 100 = 791855480953967549037296651927781185353459367942380640673804 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 46 968454063869751552 36 704 (fun _ => (660,76514219867785101312))) (0+x)) (200+x)) 100 = 9174240799648839792785010443760447049906255555576737680768344 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 46 968454063869751552 36 704 (fun _ => (660,76514219867785101312))) (0+x)) (300+x)) 100 = 85747912102981981429240328928343689244112115567577327057911708 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 46 968454063869751552 36 704 (fun _ => (660,76514219867785101312))) (0+x)) (400+x)) 100 = 664230028091802574640924131410964705979109983481878398423108171 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 46 968454063869751552 36 704 (fun _ => (660,76514219867785101312))) (500+x)) 100 = 4560066235589981346146050446102801283009864772025491810542055801 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 46 968454063869751552 36 704 (fun _ => (660,76514219867785101312))) (500+x)) (100+x)) 100 = 36788011297351419987441163586034591604075747957041776996233535506 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 46 968454063869751552 36 704 (fun _ => (660,76514219867785101312))) (500+x)) (200+x)) 100 = 61258138628576646094761163407382138339724424320066310304240851401 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 46 968454063869751552 36 704 (fun _ => (660,76514219867785101312))) (500+x)) (300+x)) 100 = 10640080191828965066375509528780921556571133725262643147709460343 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 46 968454063869751552 36 704 (fun _ => (660,76514219867785101312))) (500+x)) (400+x)) 100 = 1402901134216419496197333549705798626365698265089432736500231837 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 46 968454063869751552 36 704 (fun _ => (660,76514219867785101312))) (1000+x)) 100 = 146451794538284492624121057795079600589217822969658815633111793 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 46 968454063869751552 36 704 (fun _ => (660,76514219867785101312))) (1000+x)) (100+x)) 100 = 12004812059548689859507927834975034482835110808829352443622438 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 46 968454063869751552 36 704 (fun _ => (660,76514219867785101312))) (1000+x)) (200+x)) 100 = 769535230409096212565889017642823658624156140877185168853572 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 46 968454063869751552 36 704 (fun _ => (660,76514219867785101312))) (1000+x)) (300+x)) 100 = 38555697117678021457697606302898014148100043173006429440896 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 46 968454063869751552 36 704 (fun _ => (660,76514219867785101312))) (1000+x)) (400+x)) 100 = 1509493983967110418907946165886027635009234136371380131895 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 46 968454063869751552 36 704 (fun _ => (660,76514219867785101312))) (1500+x)) 100 = 46171000396358980373351375799670427140756586566127281056 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 46 968454063869751552 36 704 (fun _ => (660,76514219867785101312))) (1500+x)) (100+x)) 100 = 1103109728487578681551719413510164692317529624848500370 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 46 968454063869751552 36 704 (fun _ => (660,76514219867785101312))) (1500+x)) (200+x)) 100 = 20582562202505845747979493972758636148885294006785268 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 46 968454063869751552 36 704 (fun _ => (660,76514219867785101312))) (1500+x)) (300+x)) 100 = 299871232731603793048447662434951134504358450316113 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 46 968454063869751552 36 704 (fun _ => (660,76514219867785101312))) (1500+x)) (400+x)) 100 = 3410767085827125831085723028624038659730047837583 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief46_34_36
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief47_31_24
private theorem trial0 : blockTotal (blockTerm 47 105898025150340399104 635) 127 = 2651084266136630974253879287822 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 47 105898025150340399104 635) (127+x)) 127 = 39089223607182674892979024328985 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 47 105898025150340399104 635) (254+x)) 127 = 386609677455648383905266670291843 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 47 105898025150340399104 635) (381+x)) 127 = 2325348788783990526400903925998512 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 47 105898025150340399104 635) (508+x)) 127 = 3666200048489162400591885612424251 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 47 1637148536541723392 24 678 (fun _ => (635,105898025150340399104))) (0+x)) 100 = 135782111161710934397581159498470049568823099332075442689954 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 47 1637148536541723392 24 678 (fun _ => (635,105898025150340399104))) (0+x)) (100+x)) 100 = 1758660108450687142282232001068938927200156039373205704534765 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 47 1637148536541723392 24 678 (fun _ => (635,105898025150340399104))) (0+x)) (200+x)) 100 = 18296625466811587602946383971041768940232063946177304504058746 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 47 1637148536541723392 24 678 (fun _ => (635,105898025150340399104))) (0+x)) (300+x)) 100 = 155503097531526831475359097623373295468266582931466912733309329 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 47 1637148536541723392 24 678 (fun _ => (635,105898025150340399104))) (0+x)) (400+x)) 100 = 1117806346568176270661897080369574316162318592981815696696004408 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 47 1637148536541723392 24 678 (fun _ => (635,105898025150340399104))) (500+x)) 100 = 7461706501986383555620976054495635896964094877795886796071162578 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 47 1637148536541723392 24 678 (fun _ => (635,105898025150340399104))) (500+x)) (100+x)) 100 = 53872972114288920016461951945011157340733158110765748978659529321 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 47 1637148536541723392 24 678 (fun _ => (635,105898025150340399104))) (500+x)) (200+x)) 100 = 30285642582425883789848271153138104485987193223204499132539169451 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 47 1637148536541723392 24 678 (fun _ => (635,105898025150340399104))) (500+x)) (300+x)) 100 = 4916852432976291504487514489823603483085497431465581966380999535 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 47 1637148536541723392 24 678 (fun _ => (635,105898025150340399104))) (500+x)) (400+x)) 100 = 620459261902690695396026098705092297540856592100186050689450201 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 47 1637148536541723392 24 678 (fun _ => (635,105898025150340399104))) (1000+x)) 100 = 61747140143888778641751897480431366437534472841453872794651061 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 47 1637148536541723392 24 678 (fun _ => (635,105898025150340399104))) (1000+x)) (100+x)) 100 = 4819283709677279671990742588860351629578874113089478867361098 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 47 1637148536541723392 24 678 (fun _ => (635,105898025150340399104))) (1000+x)) (200+x)) 100 = 294080972399062575833974518467159639442672317346302071377803 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 47 1637148536541723392 24 678 (fun _ => (635,105898025150340399104))) (1000+x)) (300+x)) 100 = 14025271794277871599845330317597993988225360534148081596467 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 47 1637148536541723392 24 678 (fun _ => (635,105898025150340399104))) (1000+x)) (400+x)) 100 = 522660900805246295467240744290953916331329508683537881863 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 47 1637148536541723392 24 678 (fun _ => (635,105898025150340399104))) (1500+x)) 100 = 15216220809727021684364103623148160948553571879185656551 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 47 1637148536541723392 24 678 (fun _ => (635,105898025150340399104))) (1500+x)) (100+x)) 100 = 346010119196271970552885078556588641970576620432609268 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 47 1637148536541723392 24 678 (fun _ => (635,105898025150340399104))) (1500+x)) (200+x)) 100 = 6144498775940370053140840928952698106720776511537196 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 47 1637148536541723392 24 678 (fun _ => (635,105898025150340399104))) (1500+x)) (300+x)) 100 = 85196921189122608184171341814469376405674571685060 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 47 1637148536541723392 24 678 (fun _ => (635,105898025150340399104))) (1500+x)) (400+x)) 100 = 922208589959343335684070892099589339588516478666 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows34Orders.brief47_31_24
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Pack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def brief46_32_21 : Quote := ⟨46,32,21,1913849697647366912,238315244046315828,679,367,67,129344140002308390912⟩
theorem brief46_32_21_ok : Good brief46_32_21 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=brief46_32_21) (h:=635) (by decide +kernel) Acc.Rows34Orders.brief46_32_21.trialOK_here Acc.Rows34Orders.brief46_32_21.pricing⟩

def brief46_34_36 : Quote := ⟨46,34,36,968454063869751552,266486881134125594,704,346,72,76514219867785101312⟩
theorem brief46_34_36_ok : Good brief46_34_36 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=brief46_34_36) (h:=660) (by decide +kernel) Acc.Rows34Orders.brief46_34_36.trialOK_here Acc.Rows34Orders.brief46_34_36.pricing⟩

def brief47_31_24 : Quote := ⟨47,31,24,1637148536541723392,227169828132332489,678,359,67,105898025150340399104⟩
theorem brief47_31_24_ok : Good brief47_31_24 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries (q:=brief47_31_24) (h:=635) (by decide +kernel) Acc.Rows34Orders.brief47_31_24.trialOK_here Acc.Rows34Orders.brief47_31_24.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Pack
