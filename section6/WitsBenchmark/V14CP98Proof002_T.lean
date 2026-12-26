/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.WarmReplayAffine_T

@[expose] public section

/- V14FitPathFewer -/
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2300000
set_option Elab.async false

def triangle :=
  ∀ d : Fin 50, ∀ t : Fin (d.val+1),
    priceTest ⟨139+d.val,by omega⟩ ⟨t.val,by omega⟩ 0 50

theorem active_count :
    (∑ d : Fin 50, (d.val+1)) + 74509 = 75784 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => j+1),Finset.sum_add_distrib,Finset.sum_range_id]
  norm_num

end Wits.Gaussian.V14.FitPath
end
end

/- V14FitPathSource -/
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath.Red
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked Local.Numbers
set_option maxHeartbeats 3200000
set_option maxRecDepth 4400
set_option Elab.async false

def c98_6_fields : ℕ := 0x1268e2fc93932dbc9ee7f5650921cb28d387894acb124a76a60254ae4532acefbe95a10f14aec20ee58344eb2c7f03b966f8a0cb4e94ea5b217c12de24ef9717813cb9db5365d738512ef7c839798717cbd943fa5f2898f2fbe96697f1f5ccc01128a603f61330361d79823c7e4c1501a660b702b305dffa982dc0acc1501a6608f1f930361d7980fd84cc01128a5fc7d732fbe96697ca263cbd943fa5e61c5f2ef7c83975ce144b9db5365c5e04f2de24ef96c85f04b4e94ea59be2832c7f03b960d13acaec20ee56843c52acefbe952b914ca76a60252b2c4928d38789424872c9ee7f564e4cb6f268e2fc92f8c0d49541626495578b2400b4c91a925148a7e12a43d0d9d212d0b99036b4cc7ea64023dc31051e155b68ea289bc71c2e863730b2b1abbfb38cedd51463ddc22301eb2117236e78b19dddc55012fa2892547134e6228927ff8c453833220912dd0f3fa978719a83c348e60618211910afa3a484f056ec230fcf20f48319068129b82ad99b410c90c2060ccaf01d7a8180530bfbfdc70a5fc756a8fd00fd87de25473ea1713df288beef8008607b5d233bd5c6ba5e84d988f2d9ad778c52ffbc0e3c79ddcae24ed8febd761c37f3ab7c2ddd307994e826c167363fbfb959df95c80ac52e2a1b2f709e3eab7f573fdbcdb718dd0445d6dccc29368b6131b180a52d751fc86af1484351c8719a6015bed18e530680d8c9b3a9c3919a647f8cbbcbb465234723233f1898eb0e0ac5e09a16234284b0bbe84182ed30cbffd43c5f41d802f427a79771ffc4ba15f965c4df41adc875c16b4fa44b42de5d595a0f1ac4ea1d15f825a0ae481b35667aec2ad5bfe553be19aa86790953784b1295e8a214808a5aa28f1fc508d4d1a7e9b3293c678329cc18354da80e12677e58530dff62970154e4ac9d69a509c3612576fe691510b947f3ddd239fe6151a315508bb2fae452748ea23addf10f1369e862951742652a920db31f1042162080b61863fae8291f815f98f95f16a7b5b32a3d043d91e2ddad4eed0136761a5c83a6734e1ce10de4e47797270f52b937d82e81b9b594cda5892e6bed0ec3557dd01a5d13fcd075aa867034e532e6dfc19268b40c6d135862390ca3085c3397f802f0bd6d3fe5d8f4662e3501196d1b598b44b8bc5906d372bf500c95b3d4b4ab6d93054a067e29c617f149e88e0a2d4892505c94c27a88ac9391f2209a815d84c3bc98259c8cf128e282c9274bdc483e55023a241d91933ad88aaf18c446466f21b9bd990a132488330a1440ae1171fe305a8fb80f747bf950a3d1b4a51e1e1188ed7cc6c7508ea839abecd1c6acba0e005cd46e5eff8365fbb31ac91210d31ae4467faf0a33366041938b780c6ba8b061dbf30302f71517b983f8bae2ed85c0112a2d4a6f8164b35c0af91eb856693642a86c9c14ed8210a4c51e0511322627e3de613a016209a79df84bfd7ca2560fca126297d890ad51c4726cf822fd6671134a6a8875c644428d8ce20b85211015dc507e83da83e301181e90eb70f05cda076205283a0ca801c8655e0e040b486e2e49c36218be1a97ad50d10227866aa244326cec018c40800c299db05f903102eecedc170a7790b50053858dcaec2b9faf2156a0a30a82dfe8528bd24288349413e1cc309c1b3b04c99c9c2595d2e1270c8b090c06204702c1422d562611160af08615ce041c2e7c20400f60fd09f207c13e503cd67141dd3f500e9f938072b31c038399b41b8f3380d81f8c069ebff833e8af8196ff1a0c76e32061b73a82fe007017745da0b7d6b105a0d9802c1c0c0159aaf60a94ada052e80a828993d413e128c09bbcd004c3faf025542f0124616808f1f130460dd2022498cc10c7d1e08364830404bef01f761bc0f64c04078806803af3b801cd6ba40e1b54a06e6673035ff1281a686300cea0f60650ac4031681d018282c00bcf7f405c61ed02d292e016134780aca41205460f10293cd70142705809d900404cfd490259de181260d2808fa76c0462ce20224753810be380082d6d203fe61c01f346b80f3cdd00770ba403a1fce01c60a200dda85406c343c034d13e019c7aa00c951080623fce02ff225017656d80b6a7b40591e7802b7aaa015360d80a58dc8050c126027636201335e20095e67404919a4023a54b0116176008796740421a8802039c900fb589807a842803bb73001d1aa400e2f0c006e9778035e3be01a420600ccb1e8063b9bc0309510017aa7400b870e8059d5c402bc0b80154ecc00a60568050d7b40275cf40132a43009549b0048ad0402360a8011385f00861a88041446801fc35600f74f40078573003a8dcc01c7d1600ddc20006be1280347a30019868e00c6a4800609c2002efbb0016d8ec00b1c1300566dc802a05700146dde009ee68004d3dd80258b7c0123f8c008de690044f5d802182d00104890007e970003d810001de14000e83ee0070d0c0036cc3001a9d7000ced0e00646fe0030c5c8017aec000b7fb60059534002b5d900150d3c00a3806004f5c8002684b8012b1a4009127000466fe00222d9801095500080bb0003e73b001e4bc000eb22000720cc003750d001ad3c000d02840064f0a0030f1d0017bb3000b816800593ec002b4350014f89800a2a2c004ed32002633b00128350008f89400458cc0021b2c00105388007e8cc003d4dc001db1f000e6218006f7580035fac001a240
def c98_6_totals : ℕ := 0x1c0ecc161cdf4fd28126f145612db7403c8a19b7b152342daafd59296cc33e182b617286615ae6494eb8d6077b79e6a6e1cade34ec223605a508dd618d157efad16815884c833bf7591599ba08b0eccca26338765ba1a1b032916f584d922e073d6c7e80bd68635c6d79cb1625d78ed88b3c32e8c32a2300e60fd1f8aab0328eb2cd7f3436354be69e4fd35e9cceb6baf025259b975b1dbcb2b9a88fe5f5c3c1a3252dd1f817856c2f319cab4e762b0e59dba1802aca1cfad8d62aeb5954b0279c344577c03f3eab7228b5fd5932e3ea0ab6a7a2cd551de0352aa435265614fbe35262a6b13844252c1d3c3129159b4ca146531c3cea1fd0f1ac50687a79ba7e9511bf13cf404a349d4f3355c4e126e199a6bec066cd33a35071e98a8d4b174bc045d1925963469752a635694c940b1d1aa497295cc8246ff6d01d2136610848f772fcf64729eec2a234c4f8029181eab2788aee2888344e6dd8f5222b8463a90f1e600d086711aab242a9eacbda10dd9376906379908a82011089240739a6f81ff38f5ba0fd6c5c2b07d9f0aa713e446b75b1edce5a7e0f4be9aeaa794bff1333c1cd78a11dca1841d8ec3030e107508d8c7139fd52bb51cbb6077a4e3c2e2a4270d67717d37e64b3501bb0f49d90db785cbb06cb5ad33d35d8290039aab07ef5cd35232b0068a741aff33d34dcc019a9ca755ccb51de40664abee22b31d814bce98ad68ed38c378beaae60c45ecf72fe6d244817b60cb69cbbc8181c65cf13260c2dffd400696c3dbc3bcb441133ba5932f9b202c2360a1115d6f88dacace4bcd42558a37a8b2a51b7d8614ef820c9ca5b4059fc51f7611cf288b124fd140d93b3ec9eafc22de4e7adcd1226cfa1a6013314571d097d8aae964b1503783251f9073d925aabb2d4912f5c3ac47c61fca6237b025899189d768bc8ab456c66448e6ea7f21e2140cd90bed614e48467ffc68416e1f4932054db7c50ff9b1d5e87e4aa17e83e65537b81ed367e5c0f3a717868785c6bc703b741fea21d5dc200f8e81188abc729d74b1a389a8c7301bf3ec2a68dcda773646d0db941235d8948561a95e293f0d201b8a1467ad1e370332e278af19439b7a68c786f3314627b70f30309b2959c17fd075fc8bd699fcbc5d786862c2e1f72ae116c21148f8b3a90bef858a3a601a2bbad1abf15929eff60aa445bc5053fcb6e42296d0a668146e915570a13a8c4a44f8314d022735d76d31355c46db0988a758e84b36275d62514ea5d412481004109032cd0184715451ec2309ec770114547b8f0883227ce0431fb4d0621147f359104d3b5d388086fd3c83f54ae8ae1f343ce8f0f5fb73f98792fa91e83bb35cf821d68b95080e7c8479c0722a6e394383ade89c1bb1823620da3693e106b7578b0c34ea46ade1a0e2008a0cd4292490650ee070831c09f02c187e1674c0c0e8577285ef4ab8a42ebce88541700e4fc40b523d7d085924d08ec2bde1cbba1596078a60a9f0ec468539d38d8029232ed90143cf704a09f4b56a604e5bc2c50268b0cd9612f529d7f0952ec6130495e43e782414a096411be1481a08b96db3e044a28b1c421bed0d0610972a1330827f2c7c04026629081f88822f80f7fdcb0d079e349ad03be791b201d709837c0e779e0a7071bebff9037e3df0541b75f63200d7ddfceb06a0d1d5d0341911e7c1997800960c921417e062c9f40503084f435417d41b1b20bb3add2605bf0dd7202d2553d4c162aaef9c0ae2211ca0557d7d6d029f8042b8149a2622c0a1ce3a0104f6b84c1026fadf73013216ea6e09636ce3f049b6b3c38242bc7f6411bf7ac4e08b53698b0445adca482188a934410734177c0811bcdd803f53e58a01f0f78e580f3bbef6207787e7e703a9dca7601cbe37e940e17f525206e8fd2c2036349ef681a92f31700d06ebfea0662bdad4032148fa50188bc3f800c07b1ea805e54809d02e39e374816a6d167c0b195c0be057027b0102aa0fccc014e2501c40a3b068240502eb93d027465a770133c83174096bd49fa049d2647d024269863811b3bc00c08aaf112a043e6e11c0213e703a810465b6e807f78e08203e65cf9e01e8ab9d080ef2d11600750e541c039490d4b01c086b6a80db79beb806b63822e0348ab48c019b499e400c934a30c0626cfb60030251d010178c78b280b847971805a1fca9602c12db590158d59c780a89d67280527174440284ec0ea013b4ad59009a21d11404b57f552024d3db1d01200018f008cc18180044c9c1a60219d72a10106d021600806a104003ebdc24601ea70a7200ef977a1007509fc480392b532e01bec5ebd00da34754006a90a6cc0340a40da01969639d00c68721f8060ee4e0c02f52c59e0171a43bc00b47140c005814079402afd86ac014fb5ed300a3d637a804ff3ba1802703910801309481c00949b056004880170c0235e563c01140c4ab0086a63430041ac93e802007a8fe00f9ec9bb0079dfcc0803b6d634401cf9b9ae00e207aea006e314470035b76dc001a2f12ce00cc328760063857640030804ac8017a2956000b844d670059c88d2002bbe39680154f754800a618dc20050e7f8d80276818ec0133135a400958b4b60048d25ef80237561ac01143a53200867b2cb0041778c3801fde1dc800f82daa80078c9c16003ac8661001c9ae20000deb3132006c5a6740034b6dcc8019a4c6b000c7944e00061127c6002f35dd58016f560e400b29ef4c0056d9444002a39440001486bb8c009fa4422004d97cc60025b5ced00125350f4008e78df2004538d300021a110e801056044c007ef4af6003da8ad7001df165f800e8a1b840070f2a040036d52fc001a9de5f800ceb39400064507900030ad95400179e59b800b7557180058eead4002b2269e0014eb2f8800a24c010004eb031400262574700127d7088008f60b4000457a4f80021a9a1d00104eb660007e616c8003d3480e001da2f13000e592168006f202e80035c845e001a0660f000c974f50006172d78002f2102e0016c9dcf000b045258005532d7c00292bdd20013e42d600099ba8e8004a3cf040023d79a400114ce6a0008593578004070f40001f14814000efc5a100073937300037b18c8001ad43d4000ceb87a00063842d0002fe4028001709c26000b141070005533c080028f00940013a933c0009702a00004874f380022bf8dc0010a7cb80007fa9280003d1ebb0001d3e89c000dfbc480006ae85c000330be2800185ad70000b9c448000587b260002a1ab9800140407c00098148e00048230c000222cca000102b4300007a394c00039a7990001b26908000cc32000005fc9f60002cd5de00014ef3c00009bf878000486850000217ff30000f7070000071595400033bf78000177c810000a960b80004bb7c80002183180000ea660000064df780002a86f0000116e9c00006dc2f0000287f600000d4858000034480000000000
def c98_6_quick (i : ℕ) := (c98_6_fields >>> ((i-100)*29)) % 536870912
def mass (i : ℕ) := if 100 ≤ i ∧ i < 633 then c98_6_quick i else pw i
def cells (b : ℕ) := (c98_6_totals >>> (b*37)) % 137438953472

theorem mass_eq : mass = pw := by
  have hs : ∀ i : Fin 533, c98_6_quick (i.val+100) = pw (i.val+100) := by decide +kernel
  funext i
  rw [mass]
  split
  next hi =>
    have h := hs ⟨i-100,by omega⟩
    dsimp only at h
    rwa [show i-100+100=i by omega] at h
  rfl

theorem cells_eq {b : ℕ} (hb : b ≤ 533) : cells b = shell 100 (b+99) := by
  have hs : ∀ d : Fin 533, cells (d.val+1) = cells d.val + mass (100+d.val) := by decide +kernel
  rw [shell,show b+99+1-100 = b by omega]
  induction b with
  | zero => decide +kernel
  | succ b ih =>
    rw [run,←ih (by omega),←mass_eq]
    exact hs ⟨b,hb⟩

def test (j : Fin 19) (a b : ℕ) :=
  decide (b ≤ 533 ∧ 35 * cells b ≤
    100 * (cap (a+1) + run (fun d => pay (mass (b+d)) (min (profileInt (16+j.val) d) 35000000)) 100))

def batch (j : Fin 19) : ℕ → List ℕ → Bool
  | _,[] => true
  | a,b::ks => test j a b && batch j (b+1) ks

def finish : ℕ → List ℕ → ℕ
  | a,[] => a
  | _,b::ks => finish (b+1) ks

variable {i : Fin 1201} {j : Fin 19}

theorem pays {a b : ℕ} (ha : a ≤ i.val) (hb : i.val ≤ b) (ht : test j a b = true) :
    -100*Envelope.loss ((i.val:ℤ)-600) ≤ left100 label (redAt i j) := by
  rw [test,decide_eq_true_eq,mass_eq] at ht
  rw [cells_eq ht.1] at ht
  change b ≤ 533 ∧ 35 * shell 100 (b+99) ≤ 100 * (cap (a+1) + discount b j) at ht
  have he := payable_cover b j (by omega)
  have hm := payable_decrease (show (i.val:ℤ)-600 ≤ (b:ℤ)-600 by omega) j
  rw [same_cost] at hm
  have hh := label_pay (redAt i j)
  have hc := cap_mono (show a+1 ≤ i.val+1 by omega) (by omega)
  rw [left100,Envelope.loss,show ((i.val:ℤ)-600+601).toNat=i.val+1 by omega]
  omega

theorem intervals (a : ℕ) (ks : List ℕ) (h : batch j a ks = true)
    (ha : a ≤ i.val) (hb : i.val < finish a ks) :
    -100*Envelope.loss ((i.val:ℤ)-600) ≤ left100 label (redAt i j) := by
  induction ks generalizing a with
  | nil => rw [finish] at hb;omega
  | cons b ks ih =>
    rw [batch,Bool.and_eq_true] at h
    rw [finish] at hb
    rcases le_or_gt i.val b with ht|ht
    · exact pays ha ht h.1
    exact ih _ h.2 ht hb

end Wits.Gaussian.V14.FitPath.Red
end
end

/- V14FitPathRedBatches -/
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath.Red
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 15000000
set_option maxRecDepth 4400
set_option Elab.async false

def batches : Fin 19 → List ℕ := ![[367, 379, 390, 400, 409, 416, 422, 428, 433, 437, 440, 443, 445, 447, 448, 449, 450, 451], [369, 383, 396, 407, 416, 424, 431, 437, 442, 446, 449, 452, 454, 456, 457, 458, 459], [370, 386, 400, 412, 422, 431, 438, 444, 449, 453, 456, 459, 461, 463, 464, 465, 466, 467], [372, 389, 404, 417, 428, 438, 446, 452, 457, 461, 464, 467, 469, 471, 472, 473, 474], [374, 393, 409, 423, 435, 445, 453, 460, 465, 469, 472, 474, 476, 477, 478, 479, 480], [375, 395, 413, 428, 441, 452, 460, 467, 472, 476, 479, 481, 483, 484, 485, 486], [377, 398, 417, 433, 447, 458, 467, 474, 479, 483, 486, 488, 489, 490, 491, 492], [378, 401, 421, 438, 452, 463, 472, 479, 484, 488, 491, 493, 494, 495, 496, 497], [380, 404, 425, 443, 458, 470, 479, 486, 491, 494, 497, 499, 500, 501, 502], [381, 406, 428, 447, 462, 474, 483, 490, 495, 499, 501, 503, 504, 505, 506], [383, 410, 433, 452, 468, 480, 489, 496, 501, 504, 506, 508, 509, 510], [384, 412, 436, 456, 472, 484, 493, 500, 505, 508, 510, 512, 513, 514], [385, 414, 439, 460, 476, 488, 497, 504, 509, 512, 514, 515, 516, 517], [387, 417, 443, 464, 480, 493, 502, 508, 512, 515, 517, 519, 520, 521], [388, 419, 445, 467, 484, 497, 506, 512, 516, 519, 521, 522, 523, 524], [389, 421, 448, 470, 487, 500, 509, 515, 519, 522, 524, 525, 526, 527], [390, 423, 451, 473, 490, 503, 512, 518, 522, 525, 527, 528, 529], [391, 424, 452, 475, 492, 505, 514, 520, 524, 527, 529, 530, 531, 532], [391, 425, 454, 477, 495, 508, 517, 523, 527, 530, 532, 533]]
theorem checked : ∀ j : Fin 19, batch j 354 (batches j) = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Red
end
end

/- V14FitPathFinish -/
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2300000
set_option Elab.async false

def required (j : Fin 19) := Red.finish 354 (Red.batches j)
def remaining := ∀ j : Fin 19, ∀ i : Fin 1201, required j ≤ i.val →
    -100*Envelope.loss ((i.val:ℤ)-600) ≤ left100 label (redAt i j)

theorem coarse_done (hr : remaining) (i : Fin 1201) (hi : 354 ≤ i.val)
    (j : Fin 19) :
    -100*Envelope.loss ((i.val:ℤ)-600) ≤ left100 label (redAt i j) := by
  rcases lt_or_ge i.val (required j) with ha|ha
  · exact Red.intervals 354 (Red.batches j) (Red.checked j) hi ha
  exact hr j i ha

theorem coarse_total : (∑ j : Fin 19, (1201 - required j)) = 13279 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Finset.sum_empty]
  decide +kernel

theorem endpoint_total :
    (∑ d : Fin 50, (d.val+1)) + 74509 + (∑ j : Fin 19, (1201 - required j)) = 89063 := by
  rw [active_count,coarse_total]

end Wits.Gaussian.V14.FitPath
end
end

/- V14FitPathLeftPrice -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2500000
set_option Elab.async false

variable {i : Fin 1201} {r a b : Fin 51}
def fresh (i : Fin 1201) (b : Fin 51) := (i.val:ℤ)-600-((b.val:ℤ)+38)

theorem left_mass (he : b.val = a.val+1) :
    let t := pointMass (fresh i b)
    let m := massKey (greenAt i a r)
    let n := massKey (greenAt i b r)
    m+t ≤ n ∧ 100*n < 100*m+104*t+100 := by
  dsimp only [greenAt,massKey]
  let j := -((b.val:ℤ)+38)
  let A := Finset.Icc (-((a.val:ℤ)+38)) ((r.val:ℤ)+38)
  have hh : j ∉ A := by rw [Finset.mem_Icc]; unfold j; omega
  have hj : |j| ≤ 88 := by rw [abs_le]; unfold j; omega
  have hs : Finset.Icc (-((b.val:ℤ)+38)) ((r.val:ℤ)+38) = insert j A := by
    ext k
    simp only [A,Finset.mem_Icc,Finset.mem_insert]
    unfold j
    omega
  unfold stateWeight
  rw [hs,fresh,sub_eq_add_neg _ ((b.val:ℤ)+38)]
  exact inserted_mass A _ hh hj

theorem small_price : ∀ z : Fin 6, unitG (z.val+38) ≤ 12000000 := by decide +kernel

theorem less_cap {m n t : ℕ} (hp : t = 0 ∨ 100000 ≤ t)
    (hn : 100*n < 100*m+104*t+100) :
    100*capCost n ≤ 100*capCost m+2*t := by
  unfold capCost
  omega

theorem low_step {m n t c z w : ℕ}
    (hp : t = 0 ∨ 100000 ≤ t) (hm : m+t ≤ n) (hn : 100*n < 100*m+104*t+100)
    (hc : c ≤ 20000000) (hz : z ≤ w) :
    100*Route.mixed z c n + 14*t ≤ 100*(pay t 35000000+Route.mixed w c m) := by
  by_cases ht : t = 0
  · rw [show n = m by omega,ht]
    simp only [pay,zero_mul,Nat.zero_div,mul_zero,add_zero,zero_add,mixed]
    omega
  have ht' := hp.resolve_left ht
  have hu := Nat.mul_le_mul_left (n-m) (show c+(1450000-c) ≤ 20000000 by omega)
  rw [Nat.mul_add,Nat.sub_mul,Nat.sub_mul] at hu
  have h1 := Nat.mul_le_mul_right c (show m ≤ n by omega)
  have h2 := Nat.mul_le_mul_right (1450000-c) (show m ≤ n by omega)
  unfold pay Route.mixed
  rw [show (10:ℕ)^8=100000000 by decide]
  omega

theorem cap_rise (v u x y t : ℕ) (z : ℤ) (h : 100*u ≤ 100*v+2*t) (he : y ≤ x) :
    z + 100*((min u y:ℕ):ℤ) ≤ z + 100*((min v x:ℕ):ℤ) + 2*t := by omega

theorem opening_drop (u v x y t : ℕ) (z : ℤ) (h : 100*u ≤ 100*v+2*t) (he : y ≤ x)
    (ht : t=0 ∨ 100000 ≤ t) :
    100*((z+100*((min u y:ℕ):ℤ))/100)+14*t ≤
    100*((35*t+z+100*((min v x:ℕ):ℤ))/100) := by omega

theorem left_shift (he : b.val = a.val+1) (hb : b.val ≤ 5) (i : Fin 1201) (r : Fin 51) :
    let p := greenAt i a r
    let q := greenAt i b r
    let t := pointMass (fresh i b)
    100*(vertexPay q:ℤ) ≤ 100*vertexPay p + 12*t ∧
    closing q ≤ closing p + 2*t ∧
    100*(opening q / 100) + 14*t ≤ 100*(opening p / 100) := by
  intro p q t
  let j := fresh i b
  let x := (i.val:ℤ)-600
  have hx : coord p = x := rfl
  have hy : coord q = x := rfl
  have hp : lo p = j+1 := by rw [lo,hx]; change x-((a.val:ℤ)+38)=_; unfold j fresh x;omega
  have hq : lo q = j := rfl
  have hk : hi p = hi q := rfl
  have h0 : -800 ≤ j := by unfold j fresh;omega
  have hc : (j-x).natAbs = b.val+38 := by unfold j fresh x;omega
  have hs : occupied q = insert j (occupied p) := by
    ext k
    simp only [occupied,Finset.mem_Icc,Finset.mem_insert,hp,hq,hk]
    have := surrounding q
    omega
  have h2 : j ∉ occupied p := by rw [occupied,Finset.mem_Icc,hp];omega
  have h3 : untilFirst p = insert j (untilFirst q) := by
    ext k
    simp only [untilFirst,Finset.mem_Ico,Finset.mem_insert,hp,hq]
    omega
  have h4 : j ∉ untilFirst q := by rw [untilFirst,Finset.mem_Ico,hq];omega
  have ht := point_or_zero j
  have hm := left_mass (i:=i) (r:=r) he
  try dsimp only at hm
  have hd := less_cap ht hm.2
  refine ⟨?_,?_,?_⟩
  · have hu := small_price ⟨b.val,by omega⟩
    dsimp only at hu
    have hv : 100*vertexTerm x j ≤ 12*pointMass j := by
      rw [vertexTerm,hc,pay]
      have := Nat.mul_le_mul_left (pointMass j) hu
      omega
    change 100*((∑ k ∈ occupied q, vertexTerm x k:ℕ):ℤ) ≤
      100*((∑ k ∈ occupied p, vertexTerm x k:ℕ):ℤ) + 12*pointMass j
    rw [hs,Finset.sum_insert h2]
    omega
  · have hh : toll p = toll q := rfl
    change standard100 (beyondLast p) + 100*((min (capCost (massKey q)) (toll q):ℕ):ℤ)
      ≤ standard100 (beyondLast p) + 100*((min (capCost (massKey p)) (toll p):ℕ):ℤ)+2*pointMass j
    exact cap_rise _ _ _ _ _ _ hd hh.ge
  have he' : (∑ k ∈ fringe (untilFirst q) q, extraCost x k) ≤
      ∑ k ∈ fringe (untilFirst p) p, extraCost x k := by
    apply Finset.sum_le_sum_of_subset
    simp only [fringe,hx,hy,h3]
    intro k h
    obtain ⟨hu,hv⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hu,hv⟩
  change 100*((standard100 (untilFirst q)+100*((min (capCost (massKey q))
    (∑ k ∈ fringe (untilFirst q) q, extraCost x k):ℕ):ℤ))/100)+14*pointMass j ≤
    100*((standard100 (untilFirst p)+100*((min (capCost (massKey p))
    (∑ k ∈ fringe (untilFirst p) p, extraCost x k):ℕ):ℤ))/100)
  have hst : standard100 (untilFirst p) = 35*pointMass j + standard100 (untilFirst q) := by
    rw [standard100,h3,Finset.sum_insert h4];rfl
  rw [hst]
  exact opening_drop _ _ _ _ _ _ hd he' ht

end Wits.Gaussian.V14.FitPath
end
end

/- V14FitPathMixedBase -/
section
open MeasureTheory Set
noncomputable section
namespace Wits.Gaussian.V14.FitPath.Mix
open Local Local.Low Local.Charge Local.Table Local.Numbers TableBound
set_option maxHeartbeats 2600000
set_option Elab.async false

def base : ℕ := 327680000
def upper (u : ℕ) := 400000 * base^256 / (base+u^2)^256 + 1
def weightAt (u : ℕ) : ℕ :=
  if u < 1600 then 10 else if u < 1800 then 27 else if u < 1920 then 52
  else if u < 2080 then 76 else if u < 2240 then 95 else 100

theorem adjust (x y z : ℝ) (h : 400000*x/y ≤ z) : (0.4:ℝ)/(y/x) ≤ z/10^6 := by
  convert div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 10^6) using 1
  rw [div_div_eq_mul_div]
  ring

theorem envelope {z : ℝ} (u : ℕ) (hz : (u:ℝ)/800 ≤ z) :
    bell z ≤ (upper u:ℝ)/10^6 := by
  rw [bell_expr]
  have hb : 0 < (base:ℝ) := by norm_num [base]
  have ha : 0 < ((base:ℝ) + u^2) := by positivity
  have hq : ((base:ℝ) + u^2) / base ≤ Real.exp (z^2/2/256) := by
    apply le_trans _ (Real.add_one_le_exp _)
    have hh := pow_le_pow_left₀ (by positivity) hz 2
    norm_num [base]
    linarith only [hh]
  have hp := pow_le_pow_left₀ (by positivity) hq 256
  rw [← Real.exp_nat_mul, show (↑(256:ℕ):ℝ)*(z^2/2/256) = z^2/2 by ring,div_pow] at hp
  have ht : (0.4:ℝ)/(((base:ℝ) + u^2)^256 / (base:ℝ)^256) ≤ (upper u:ℝ)/10^6 := by
    have hd := (division (400000*base^256) ((base+u^2)^256)
      (pow_pos (Nat.add_pos_left (by decide : 0 < base) _) _)).2
    have he : (400000:ℝ)*(base:ℝ)^256/((base:ℝ)+u^2)^256 ≤ upper u := by
      simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,upper] at hd ⊢
      exact hd.le
    exact adjust _ _ _ he
  apply le_trans _ ht
  exact div_le_div₀ (by norm_num) (by linarith only [GridBound.unit_upper]) (by positivity) hp

theorem level (u : ℕ) : ladder ((u:ℝ)/800) ≤ (weightAt u:ℝ)/100 := by
  rw [ladder,abs_of_nonneg (by positivity)]
  have h (p : ℕ) : (u:ℝ)/800 < (p:ℝ)/800 ↔ u < p := by
    rw [div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 800),Nat.cast_lt]
  have a := h 1600
  have b := h 1800
  have c := h 1920
  have d := h 2080
  have e := h 2240
  norm_num at a b c d e
  unfold weightAt
  norm_num only [show (2.25:ℝ)=9/4 by norm_num,show (2.4:ℝ)=12/5 by norm_num,show (2.6:ℝ)=13/5 by norm_num,show (2.8:ℝ)=14/5 by norm_num]
  simp only [a,b,c,d,e]
  split_ifs <;> norm_num

def denom : ℕ := 25^3*100*10^6*10000^2
def L (a b i p : ℕ) := b^3*weightAt (b*(i+1))*upper (a*i)*p^2
def U (a b i p : ℕ) := b^3*100*upper (a*(31-i))*(10000-p)^2

theorem harm_bound (x y p : ℝ) (hx : 0 < x) (hy : 0 ≤ y) :
    Packet.harm x y ≤ x*p^2+y*(1-p)^2 := by
  have hm := Packet.square x y 0 1 p hx hy
  simp only [sub_zero,one_pow,mul_one] at hm
  rw [hm]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))

end Wits.Gaussian.V14.FitPath.Mix
end
end

/- V14FitPathMixedCell -/
section
open MeasureTheory Set
noncomputable section
namespace Wits.Gaussian.V14.FitPath.Mix
open Local Local.Low Local.Charge Local.Table Local.Numbers TableBound
set_option maxHeartbeats 2100000
set_option Elab.async false

theorem cell {a b i p : ℕ} {t g n : ℝ} (ha : gap a ≤ g) (hb : g ≤ gap b)
    (hn : 0 ≤ n) (hi : i < 32) (hp : p ≤ 10000)
    (ht : t ∈ Icc (point 32 i) (point 32 (i+1))) :
    Charge.bill true g 1 n t ≤ ((L a b i p:ℝ) + (U a b i p:ℝ)*n) / denom := by
  have hg : 0 ≤ g := le_trans (by unfold gap; positivity) ha
  have h0 : 0 ≤ t := le_trans (cell_bounds hi).1 ht.1
  have h1 : t ≤ 1 := ht.2.trans (cell_bounds hi).2.2
  have hz := mul_le_mul ha ht.1 (cell_bounds hi).1 hg
  have hy := mul_le_mul hb ht.2 h0 (hg.trans hb)
  have hv := mul_le_mul ha (sub_le_sub_left ht.2 1) (sub_nonneg.mpr (cell_bounds hi).2.2) hg
  have hwl := ladder_order (mul_nonneg hg h0) (show g*t ≤ ((b*(i+1):ℕ):ℝ)/800 by
    unfold gap Charge.point at hy
    push_cast at hy ⊢
    linarith only [hy])
  have hw := hwl.trans (level _)
  have hr := envelope (a*i) (show ((a*i:ℕ):ℝ)/800 ≤ g*t by
    unfold gap Charge.point at hz
    push_cast at hz ⊢
    linarith only [hz])
  have hs := envelope (a*(31-i)) (show ((a*(31-i):ℕ):ℝ)/800 ≤ g*(1-t) by
    unfold gap Charge.point at hv
    rw [Nat.cast_mul,Nat.cast_sub (by omega : i ≤ 31)]
    push_cast at hv ⊢
    linarith only [hv])
  rw [show g*(1-t) = -(g*(t-1)) by ring,bell_neg] at hs
  simp only [Charge.bill,Charge.weight,if_true,mul_one,one_mul,core]
  apply le_trans (mul_le_mul_of_nonneg_left (harm_bound _ _ ((p:ℝ)/10000)
    (mul_pos (ladder_pos _).1 (bell_plus _)) (mul_nonneg hn (bell_plus _).le)) (by positivity))
  have hl := mul_le_mul hw hr (bell_plus _).le (by positivity)
  have hl' := mul_le_mul_of_nonneg_right hl (sq_nonneg ((p:ℝ)/10000))
  have hr' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hn) (sq_nonneg (1-(p:ℝ)/10000))
  have hc := mul_le_mul (pow_le_pow_left₀ hg hb 3) (add_le_add hl' hr')
    (add_nonneg (mul_nonneg (mul_nonneg (ladder_pos _).1.le (bell_plus _).le) (sq_nonneg _))
      (mul_nonneg (mul_nonneg hn (bell_plus _).le) (sq_nonneg _))) (pow_nonneg (hg.trans hb) 3)
  refine hc.trans (le_of_eq ?_)
  unfold gap L U denom
  rw [Nat.cast_mul _ ((10000-p)^2),Nat.cast_pow (10000-p),Nat.cast_sub hp]
  push_cast
  ring

end Wits.Gaussian.V14.FitPath.Mix
end
end

/- V14FitPathMixedUpper -/
section
open MeasureTheory Set
noncomputable section
namespace Wits.Gaussian.V14.FitPath.Mix
open Local Local.Charge Local.Low Local.Table Local.Numbers
set_option maxHeartbeats 2800000
set_option Elab.async false

def Tested (a b m : ℕ) (P : ℕ → ℕ) : Prop :=
  (∀ i : Fin 32, P i.val ≤ 10000) ∧
  5 * run (fun i => L a b i (P i)) 32 ≤ 32 * denom ∧
  100 * run (fun i => U a b i (P i)) 32 ≤ 32 * m * denom

theorem sum_upper {a b m : ℕ} {g n : ℝ} {P : ℕ → ℕ}
    (ha : gap a ≤ g) (hb : g ≤ gap b) (hg : 0 < g) (hn : 0 ≤ n)
    (ht : Tested a b m P) :
    (∫ t in Ioo (0:ℝ) 1, Charge.bill true g 1 n t) ≤ 0.2+((m:ℝ)/100)*n := by
  let f := Charge.bill true g 1 n
  let u (i : ℕ) := ((L a b i (P i):ℝ) + (U a b i (P i):ℝ)*n) / denom
  have hi : IntegrableOn f (Ioo 0 1) := (restricted (continuous_const (y:=(0:ℝ))) (le_refl (0:ℝ))
    (by intro y; rw [abs_zero]; positivity) hg zero_le_one hn 0 true).1
  have hh (i : ℕ) (h : i ∈ Finset.range 32) :
      IntervalIntegrable f volume (point 32 i) (point 32 (i+1)) := by
    obtain ⟨hl,he,hr⟩ := cell_bounds (Finset.mem_range.mp h)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le he.le).mpr (hi.mono_set (Ioo_subset_Ioo hl hr))
  have hsum (i : ℕ) (h : i ∈ Finset.range 32) :
      (∫ t in point 32 i..point 32 (i+1), f t) ≤ u i / 32 := by
    have hle := Finset.mem_range.mp h
    refine le_trans (intervalIntegral.integral_mono_on (cell_bounds hle).2.1.le (hh i h)
      (intervalIntegrable_const (c:=u i))
      (fun _ h => cell ha hb hn hle (ht.1 ⟨i,hle⟩) h)) ?_
    rw [intervalIntegral.integral_const,smul_eq_mul,point,point]
    push_cast
    exact le_of_eq (by ring)
  have hle := Finset.sum_le_sum hsum
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun i h => hh i (Finset.mem_range.mpr h)),
    show point 32 0=0 by simp [point],show point 32 32=1 by norm_num [point],
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at hle
  apply hle.trans
  unfold u
  rw [← Finset.sum_div,← Finset.sum_div,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Nat.cast_sum,← Nat.cast_sum,run_eq,run_eq]
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr ht.2.1
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr ht.2.2
  have hd : (0:ℝ) < denom := by norm_num [denom]
  push_cast at h₁ h₂
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 32),div_le_iff₀ hd]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hn]

theorem sum_lower {s j : ℕ} (hs : 1 < s) (hS : s ≤ 200) (hj : 0 < j) :
    rational s 512 (mixedValue s j) ≤
      ∫ t in Ioo (0:ℝ) 1, Charge.bill true (gap s) 1 (((j:ℝ)/64)^2) t := by
  have ha := gap_pos (show 0 < s-1 by omega)
  have hg := gap_pos (show 0 < s by omega)
  have hk : gap s ∈ Icc (gap (s-1)) (gap (s+1)) := by
    rw [step_down hs.le,step_up];constructor <;> linarith
  have hn : 0 < ((j:ℝ)/64)^2 := by positivity
  have hi := (restricted (continuous_const (y:=(0:ℝ))) (le_refl (0:ℝ))
    (by intro y; rw [abs_zero]; positivity) hg zero_le_one hn.le 0 true).1
  unfold mixedValue
  rw [total_exact]
  apply mesh_sum (by decide) hi
  intro i hj' hh
  obtain ⟨hl,hx,hr⟩ := cell_bounds hj'
  apply le_trans (mix_amount hs hS hj' (by decide) hj)
  apply mix_cell (Local.Low.ladder_pos _).1 hn ha hk hk hl hr hx _ hh
  intro t ht
  exact ladder_order (mul_nonneg ha.le hl) (mul_le_mul hk.1 ht.1 hl hg.le)

theorem cap {a b s m r : ℕ} {P : ℕ → ℕ} (ht : Tested a b m P)
    (hs : 1 < s) (hS : s ≤ 200) (ha : a ≤ s) (hb : s ≤ b) (hm : m ≤ r+1) :
    mixedEntry s r ≤ 20000000 := by
  apply Finset.sup'_le
  intro j hj
  have hn : 0 ≤ ((j:ℝ)/64)^2 := sq_nonneg _
  have hu := sum_upper (g:=gap s) (by unfold gap;gcongr) (by unfold gap;gcongr)
    (gap_pos (by omega)) hn ht
  have hl := sum_lower hs hS (show 0 < j from (Finset.mem_Icc.mp hj).1)
  have he : (m:ℝ)/100 ≤ (r+1:ℝ)/100 := by gcongr;exact_mod_cast hm
  have h := (mix_arith s j r).trans (show _ ≤ 0.2 from max_le (by norm_num)
    (by linarith only [hu,hl,mul_le_mul_of_nonneg_right he hn]))
  exact (Nat.cast_le (α:=ℝ)).mp (by push_cast; linarith only [h])

end Wits.Gaussian.V14.FitPath.Mix
end
end

/- V14FitPathMixedBands -/
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath.Mix
open Local Local.Table Local.Numbers
set_option maxHeartbeats 16000000
set_option maxRecDepth 1200
set_option Elab.async false

def pick (u i : ℕ) := (u >>> (14*i)) % 16384

theorem test102 : Tested 102 105 31 (pick 0x9c0e6fc9bbe6da9ae668298aa59c92ee35e8555ec86c418a75e2d8f850ed8e850a8f5a2c1478613c832907f013b0308077012402d006c011) := by
  unfold Tested
  decide +kernel

theorem test106 : Tested 106 108 27 (pick 0x9c2a7069c026f59b8a6c39a3a63496764a68c6e0be76e1b4b59d54e9581d0ca54c8ffa2cf077312e42e8070410c027805d00dc020004c00b) := by
  unfold Tested
  decide +kernel

theorem test109 : Tested 109 111 23 (pick 0x9c3270a9c1a7009bd26df9aea67a982e54d903e20e7d51b32609965b5ca51a3570503b2cd073e11d82a906380e6021004b00ac0180038008) := by
  unfold Tested
  decide +kernel

theorem test112 : Tested 112 113 20 (pick 0x9c3a70d9c2e7079bfe6f29b6e6b199925dc93ba3578315d4f69254b24a1d30c5b591032e7075b11a828e05c80cf01cc040008c013002c006) := by
  unfold Tested
  decide +kernel

theorem test114 : Tested 114 115 18 (pick 0x9c3e70e9c327099c126fb9ba66c99a36620956e40086e1e816e255ef4e413e037cd16a2f1c75a115027405700bf01a003800780100024004) := by
  unfold Tested
  decide +kernel

theorem test116 : Tested 116 118 17 (pick 0x9c3e70e9c3670b9c1e7009bca6d79a96647966a46088fdece69356734f813f937611172d506e70fd823104bc0a2015802e006000d0018003) := by
  unfold Tested
  decide +kernel

theorem test119 : Tested 119 122 17 (pick 0x9c3e70f9c3a70d9c2e7069bf66eb9b2268498025078d020346fb57fb45c4e9e39a115f2d2c6b10edc1fc0428089011c02400480090014002) := by
  unfold Tested
  decide +kernel

theorem test123 : Tested 123 130 17 (pick 0x9c3e70f9c3e70e9c3670a9c166f99b8a6b3994e592907216e73f173a40e8bc124808a82a745fd0ca419b033406500c401800300060008001) := by
  unfold Tested
  decide +kernel

theorem test131 : Tested 131 150 17 (pick 0x9c3e70f9c3e70f9c3e70e9c327079bf66e69aca63e950632f7cf98e744289ec154c31f08481c608680f501b8031005800a00100020004000) := by
  unfold Tested
  decide +kernel

theorem test151 : Tested 151 200 17 (pick 0x9c3e70f9c3e70f9c3e70f9c3e70f9c3a70c9c1a6f39af261d91860105ee4d66176c2320318047007800f002800a001000100000000000000) := by
  unfold Tested
  decide +kernel

def bucket (s : ℕ) : ℕ := if s ≤ 105 then 31 else if s ≤ 108 then 27 else if s ≤ 111 then 23 else if s ≤ 113 then 20 else if s ≤ 115 then 18 else if s ≤ 118 then 17 else if s ≤ 122 then 17 else if s ≤ 130 then 17 else if s ≤ 150 then 17 else 17

theorem clearance : ∀ z : Fin 112, ∀ j : Fin 19,
    let s := z.val+88
    Cutoff.cutoff s ≤ 1000000*(33+j.val) →
    102 ≤ s ∧ bucket s ≤ 17+j.val ∧ 35000000 ≤ profileInt (16+j.val) (s-43) := by
  decide +kernel

theorem licensed {s : ℕ} (j : Fin 19) (hl : 88 ≤ s) (hr : s < 200)
    (hc : Cutoff.cutoff s ≤ 1000000*(33+j.val)) :
    102 ≤ s ∧ 35000000 ≤ profileInt (16+j.val) (s-43) ∧
      mixedEntry s (16+j.val) ≤ 20000000 := by
  have hh := clearance ⟨s-88,by omega⟩ j
  try dsimp only at hh
  rw [show s-88+88=s by omega] at hh
  obtain ⟨ha,hb,hd⟩ := hh hc
  refine ⟨ha,hd,?_⟩
  unfold bucket at hb
  split at hb
  · exact cap test102 (by omega) (by omega) (by omega) (by omega) (by omega)
  split at hb
  · exact cap test106 (by omega) (by omega) (by omega) (by omega) (by omega)
  split at hb
  · exact cap test109 (by omega) (by omega) (by omega) (by omega) (by omega)
  split at hb
  · exact cap test112 (by omega) (by omega) (by omega) (by omega) (by omega)
  split at hb
  · exact cap test114 (by omega) (by omega) (by omega) (by omega) (by omega)
  split at hb
  · exact cap test116 (by omega) (by omega) (by omega) (by omega) (by omega)
  split at hb
  · exact cap test119 (by omega) (by omega) (by omega) (by omega) (by omega)
  split at hb
  · exact cap test123 (by omega) (by omega) (by omega) (by omega) (by omega)
  split at hb
  · exact cap test131 (by omega) (by omega) (by omega) (by omega) (by omega)
  exact cap test151 (by omega) (by omega) (by omega) (by omega) (by omega)
end Wits.Gaussian.V14.FitPath.Mix
end
end

/- V14FitPathLeftChange -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 3000000
set_option Elab.async false

variable {i : Fin 1201} {r a b : Fin 51}

theorem price_change {S : Finset ℤ} {k x y : ℤ} {u s m n : ℕ}
    (ht : k ∉ S) (hm : m+pointMass k ≤ n) (hn : 100*n < 100*m+104*pointMass k+100)
    (hc : mixedEntry s u ≤ 20000000) (hp : 35000000 ≤ dUnit y u k) :
    100*mixedPrice S x y u s n +14*pointMass k ≤
      100*mixedPrice (insert k S) x y u s m := by
  let L := ∑ t ∈ S, lowNat y u t
  let H := ∑ t ∈ S, highNat x y u t
  have h := nat_charges x y u k
  have hx : lowNat y u k = pay (pointMass k) 35000000 := by rw [lowNat,min_eq_right hp]
  have hz : H-L ≤ highNat x y u k+H-(lowNat y u k+L) := by omega
  have hv := low_step (point_or_zero k) hm hn hc hz
  rw [←hx] at hv
  unfold mixedPrice
  rw [Finset.sum_insert ht,Finset.sum_insert ht]
  unfold H L at hv
  try dsimp only
  omega

theorem clearance_green : ∀ i : Fin 29, 32000000 < Cutoff.cutoff (88+i.val) := by decide +kernel

theorem change_incoming {u : Vertex} (he : b.val = a.val+1) (hb : b.val ≤ 5)
    (hp : legal u (greenAt i a r)) (hs : coord (greenAt i a r)-coord u < 200) :
    legal u (greenAt i b r) ∧ 100*shortFee u (greenAt i b r)+14*pointMass (fresh i b)
      ≤ 100*shortFee u (greenAt i a r) := by
  let x := (i.val:ℤ)-600
  let y := coord u
  let s := (x-y).toNat
  let p := greenAt i a r
  let q := greenAt i b r
  let k := fresh i b
  have hl : 88 ≤ x-y := hp.1
  have hr : x-y < 200 := hs
  have hid : coord p = x := rfl
  have hq : coord q = x := rfl
  have hd : coord u = y := rfl
  have ho : lo p = k+1 := by rw [lo,hid];change x-((a.val:ℤ)+38)=_;unfold x k fresh;omega
  have hv : lo q = k := rfl
  obtain ⟨hc,hf⟩ := hp.2 hs
  change Cutoff.cutoff s ≤ 1000000*(Cutoff.limitBin u.kind+16) at hc
  change noCollision y x u.kind (.fine a r) at hf
  cases hu : u.kind with
  | fine l r' =>
    rw [hu,Cutoff.limitBin] at hc
    rw [hu,noCollision,FitsShort] at hf
    simp only [abs_le,le_min_iff] at hf
    have h0 : x-y < 117 := by split at hf <;> omega
    have ha := clearance_green ⟨s-88,by unfold s;omega⟩
    dsimp only at ha
    rw [show 88+(s-88)=s by unfold s;omega] at ha
    omega
  | coarse j =>
    rw [hu,Cutoff.limitBin] at hc
    have hh := Mix.licensed (s:=s) j (by unfold s;omega) (by unfold s;omega) (by omega)
    refine ⟨⟨hl,fun _ => ⟨?_,?_⟩⟩,?_⟩
    · change Cutoff.cutoff s ≤ 1000000*(Cutoff.limitBin u.kind+16)
      rw [hu,Cutoff.limitBin]; exact hc
    · change noCollision y x u.kind (.fine b r)
      rw [hu,noCollision]
      omega
    have hy : hi u = y := by rw [hi,hd,hu];simp [spaceR]
    have hxy : y < k := by unfold k fresh;unfold x at *;omega
    have hgg : betweenSet u p = insert k (betweenSet u q) := by
      ext t
      simp only [betweenSet,Finset.mem_Ioo,Finset.mem_insert,ho,hv]
      omega
    have hff : k ∉ betweenSet u q := by rw [betweenSet,Finset.mem_Ioo,hv];omega
    have hz : 35000000 ≤ dUnit y (16+j.val) k :=
      hh.2.1.trans (profile_rises (by omega) (by unfold s k fresh x;omega))
    have hm := left_mass (i:=i) (r:=r) he
    dsimp only at hm
    change 100*shortFee u q+14*pointMass k ≤ 100*shortFee u p
    have hqp : q.kind = .fine b r := rfl
    have hpp : p.kind = .fine a r := rfl
    rw [shortFee,shortFee,hu,hqp,hpp]
    change 100*dgFee u q j + _ ≤ 100*dgFee u p j
    rw [dgFee,dgFee,hgg]
    exact price_change hff hm.1 hm.2 hh.2.2 hz

end Wits.Gaussian.V14.FitPath
end
end

/- V14FitPathLeftMove -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2400000
set_option Elab.async false

variable {i : Fin 1201} {r a b : Fin 51}

theorem left_saving (he : b.val = a.val+1) (hb : b.val ≤ 5) (i : Fin 1201) (r : Fin 51) :
    100*incoming i b r + 14*pointMass (fresh i b) ≤ 100*incoming i a r := by
  have hz := optimal (greenAt i a r)
  rw [incoming,incoming]
  generalize label (greenAt i a r) = z at hz ⊢
  cases hz with
  | start =>
    have ho := label_right (greenAt i b r)
    unfold right100 redCost at ho
    have hh := (left_shift he hb i r).2.2
    change _ ≤ 100*((vertexPay (greenAt i a r):ℤ) +
      (opening (greenAt i a r)/100-Envelope.loss (coord (greenAt i b r)-200)) - _)
    omega
  | @step u _ z hu hl =>
    obtain ⟨he',hp⟩ := change_incoming he hb hl.1 hl.2
    have ht : label u ≤ z := csInf_le (prefix_bounded u) hu
    have hq := label_step he' hl.2
    change _ ≤ 100*((vertexPay (greenAt i a r):ℤ)+(z+shortFee u (greenAt i a r))-_)
    omega

theorem left_advance (he : b.val = a.val+1) (hb : b.val ≤ 5) (i : Fin 1201) (r : Fin 51) :
    left100 label (greenAt i b r) ≤ left100 label (greenAt i a r) := by
  have hh := left_saving he hb i r
  have hv := left_shift he hb i r
  dsimp only [incoming] at hh
  dsimp only [left100] at hv ⊢
  omega

theorem five_or_more (i : Fin 1201) (l r : Fin 51) :
    left100 label (greenAt i (max l 5) r) ≤ left100 label (greenAt i l r) := by
  rcases le_total 5 l with h|h
  · rw [max_eq_left h]
  rw [max_eq_right h]
  have aux (j : Fin 51) (h₁ : l ≤ j) (h₂ : j.val ≤ 5) :
      left100 label (greenAt i j r) ≤ left100 label (greenAt i l r) := by
    induction eqk : j.val generalizing j with
    | zero => rw [show j = l by omega]
    | succ k ih =>
      rcases eq_or_ne j l with he|he
      · rw [he]
      let b : Fin 51 := ⟨k,by omega⟩
      exact le_trans (left_advance (a:=b) (by dsimp [b];omega) h₂ i r)
        (ih b (by change l.val ≤ k;omega) (by dsimp [b];omega) rfl)
  exact aux 5 h (by decide)

end Wits.Gaussian.V14.FitPath
end
end

/- V14FitPathThinCount -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2800000
set_option Elab.async false

theorem total_filter {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (P : Y → Prop) [DecidablePred P] (f : X → Y)
    (hm : ∀ x, ¬P (f x)) (hi : Function.Injective f) :
    (Finset.univ.filter P).card + Fintype.card X ≤ Fintype.card Y := by
  have h : Disjoint (Finset.univ.filter P) (Finset.univ.image f) := by
    rw [Finset.disjoint_left]
    intro j hj hf
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hf
    exact hm x (Finset.mem_filter.mp hj).2
  have ht := Finset.card_le_univ (Finset.univ.filter P ∪ Finset.univ.image f)
  rw [Finset.card_union_of_disjoint h,Finset.card_image_of_injective _ hi,Finset.card_univ] at ht
  exact ht

end Wits.Gaussian.V14.FitPath
end
end

/- V14FitPathThin -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2500000
set_option Elab.async false

def small_triangle :=
  ∀ d : Fin 45, ∀ t : Fin (d.val+1),
    priceTest ⟨144+d.val,by omega⟩ ⟨5+t.val,by omega⟩ 0 50
end Wits.Gaussian.V14.FitPath
end
end

/- V14FitPathBeyond -/
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath.Beyond
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2300000
set_option Elab.async false

variable {u v : Vertex} {s t : ℤ}

/-- Vertices with no occupied source cells, and with any red prices already
    past the 90-cell reserve on the entire source. -/
def Outside (v : Vertex) := 500 < lo v ∧ (∀ j, v.kind = .coarse j → 590 ≤ coord v)

theorem zero_point {k : ℤ} (h : 500 < k) : pointMass k = 0 := by
  rw [pointMass,if_neg (by rw [Numbers.window,Finset.mem_Icc];omega)]

theorem far_allowance : Envelope.loss 464 + 7012 ≤ Envelope.loss 501 ∧
    Envelope.loss 410 + 242560 ≤ Envelope.loss 501 := by
  unfold Envelope.loss
  decide +kernel

theorem later (hv : Outside v) : 501 ≤ coord v := by
  have := surrounding v
  have := hv.1
  omega

theorem elsewhere (hu : coord u ≤ 464) (hv : Outside v) :
    Envelope.loss (coord u) + 7012 ≤ Envelope.loss (coord v) :=
  (add_le_add (loss_mono hu (by decide)) le_rfl).trans
    (far_allowance.1.trans (loss_mono (later hv) (upper_coord v)))

theorem reserve (hu : coord u ≤ 410) (hv : Outside v) :
    Envelope.loss (coord u) + 242560 ≤ Envelope.loss (coord v) :=
  (add_le_add (loss_mono hu (by decide)) le_rfl).trans
    (far_allowance.2.trans (loss_mono (later hv) (upper_coord v)))

theorem clip {α : Type} [AddCommMonoid α] (hv : Outside v) (u : Vertex)
    {f : ℤ → α} (h0 : ∀ k, 500 < k → f k = 0) :
    (∑ k ∈ beyondLast u, f k) = ∑ k ∈ betweenSet u v, f k := by
  have hx := surrounding v
  have hy := upper_coord v
  have hz := hv.1
  symm
  apply Finset.sum_subset
  · intro k hk
    rw [betweenSet,Finset.mem_Ioo] at hk
    rw [beyondLast,Finset.mem_Ioc];omega
  intro k hk hh
  rw [beyondLast,Finset.mem_Ioc] at hk
  rw [betweenSet,Finset.mem_Ioo] at hh
  exact h0 _ (by omega)

theorem gap_size (hs : coord v-coord u < 200) : (betweenSet u v).card ≤ 199 := by
  have := surrounding v
  have := surrounding u
  rw [betweenSet,Int.card_Ioo];omega

theorem low_eq {v : Vertex} (hv : Outside v) {j : Fin 19} (hj : v.kind = .coarse j)
    (k : ℤ) : lowNat (coord v) (16+j.val) k = pay (pointMass k) 35000000 := by
  by_cases h : 500 < k
  · simp only [lowNat,pay,zero_point h,zero_mul,Nat.zero_div]
  have := hv.2 _ hj
  exact low_stop (by omega) (by omega) (by omega)

theorem opening_bound (hv : Outside v) :
    3499781991720 ≤ opening v + 100*1001 := by
  have hl : Numbers.window ⊆ untilFirst v := by
    intro k hk
    have := hv.1
    rw [Numbers.window,Finset.mem_Icc] at hk
    rw [untilFirst,Finset.mem_Ico];omega
  rw [←standard_total,opening,tail100]
  cases hk : v.kind with
  | fine l r =>
    have hh : standard100 Numbers.window ≤ standard100 (untilFirst v) :=
      Finset.sum_le_sum_of_subset_of_nonneg hl (fun _ _ _ => by positivity)
    dsimp only
    omega
  | coarse j =>
    let f (k : ℤ) : ℤ := if |k-coord v| ≤ 99 then 100*(lowNat (coord v) (16+j.val) k:ℤ)
                         else 35*pointMass k
    have hh : (∑ k ∈ Numbers.window, f k) ≤ ∑ k ∈ untilFirst v, f k :=
      Finset.sum_le_sum_of_subset_of_nonneg hl (fun _ _ _ => by unfold f;split <;> positivity)
    have hz (k : ℤ) (h : k ∈ Numbers.window) : 35*(pointMass k:ℤ) ≤ f k+100 := by
      unfold f
      rw [low_eq hv hk]
      split
      · exact pay35 le_rfl _
      omega
    have ht := Finset.sum_le_sum hz
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
      show Numbers.window.card = 1001 from by rw [Numbers.window,Int.card_Icc];decide] at ht
    change standard100 Numbers.window ≤ (∑ k ∈ untilFirst v, f k) + 100*1001
    unfold standard100
    omega

theorem closing_nonneg (v : Vertex) : 0 ≤ closing v := by
  rw [closing,tail100]
  cases v.kind with
  | fine _ _ => exact add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  | coarse j => exact Finset.sum_nonneg fun _ _ => by split <;> positivity

end Wits.Gaussian.V14.FitPath.Beyond
end
end

/- V14FitPathBeyondD -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Beyond
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2500000
set_option Elab.async false

variable {u v : Vertex} {i : Fin 19}

theorem red_clip (hv : Outside v) (hu : u.kind = .coarse i) :
    closing u = ∑ k ∈ betweenSet u v, redCell u i k := by
  rw [closing,tail100,hu]
  apply clip hv
  intro k hk
  simp [redCell,lowNat,pay,zero_point hk]

theorem red_price (hv : Outside v) (hu : u.kind = .coarse i) :
    ∑ k ∈ betweenSet u v, lowNat (coord u) (16+i.val) k ≤ shortFee u v := by
  rw [shortFee,hu]
  cases ht : v.kind with
  | fine _ _ => exact Nat.le_add_right _ _
  | coarse j =>
    change _ ≤ twoD u v i j
    apply Finset.sum_le_sum
    intro k _
    rw [low_eq hv ht]
    exact le_min le_rfl (Nat.div_le_div_right (Nat.mul_le_mul_left _ (min_le_right _ _)))

theorem red_suffix (hv : Outside v) (hu : u.kind = .coarse i)
    (hl : 88 ≤ coord v-coord u) (hs : coord v-coord u < 200) :
    closing u + 100*Envelope.loss (coord u) ≤
      100*(shortFee u v:ℤ) + 100*Envelope.loss (coord v) := by
  rw [red_clip hv hu]
  have ht := red_price hv hu
  rcases le_or_gt (coord u) 464 with hx|hx
  · have hh := Finset.sum_le_sum (s:=betweenSet u v) (fun k _ => Red.rounded_cap u i k)
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Nat.cast_sum,Finset.sum_const,nsmul_eq_mul] at hh
    have hm := gap_size hs
    have he := elsewhere hx hv
    omega
  have he : (∑ k ∈ betweenSet u v, redCell u i k) =
      ∑ k ∈ betweenSet u v, 100*(lowNat (coord u) (16+i.val) k:ℤ) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hy := surrounding u
    rw [betweenSet,Finset.mem_Ioo] at hk
    by_cases hz : 500 < k
    · simp [redCell,lowNat,pay,zero_point hz]
    rw [redCell,if_pos (by rw [abs_le];omega)]
  rw [he,←Finset.mul_sum,←Nat.cast_sum]
  have hx := loss_mono (show coord u ≤ coord v by omega) (upper_coord v)
  omega

variable {a b : Fin 51}

theorem green_clip (hv : Outside v) (hu : u.kind = .fine a b) :
    closing u = standard100 (betweenSet u v) +
      100*(endFee (coord u) (fringe (beyondLast u) u) (massKey u):ℤ) := by
  have hm : standard100 (beyondLast u) = standard100 (betweenSet u v) :=
    clip hv _ (by intro k hk;rw [zero_point hk,Nat.cast_zero,mul_zero])
  rw [closing,tail100,hu]
  exact congrArg (·+_) hm

theorem zero_green (hu : u.kind = .fine a b) (hx : 465 ≤ coord u) : closing u = 0 := by
  have ht : 500 < hi u := by rw [hi,hu,spaceR];omega
  have hz (k) (hk : k ∈ beyondLast u) : pointMass k = 0 := by
    rw [beyondLast,Finset.mem_Ioc] at hk
    exact zero_point (by omega)
  have hf : (∑ k ∈ fringe (beyondLast u) u, extraCost (coord u) k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [extraCost,pay,hz k (Finset.mem_filter.mp hk).1]
  have hh : standard100 (beyondLast u) = 0 := Finset.sum_eq_zero
    (fun k hk => by simp [hz k hk])
  rw [closing,tail100,hu]
  simp only [hh,endFee,hf,ending,Nat.min_zero,Nat.cast_zero,mul_zero,add_zero]

theorem clip_extra (hv : Outside v) (u : Vertex) :
    endFee (coord u) (fringe (beyondLast u) u) (massKey u) ≤
      ∑ k ∈ betweenSet u v, extraCost (coord u) k := by
  rw [←clip hv u (by intro k hk;simp [extraCost,pay,zero_point hk])]
  exact (min_le_right _ _).trans
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

theorem green_base (hv : Outside v) (hu : u.kind = .fine a b) :
    closing u ≤ 100*(baseline (betweenSet u v) 45000000:ℤ)+100 := by
  have h := clip_extra hv u
  have he := Finset.sum_le_sum (s:=betweenSet u v) (fun k _ => Collar.extra_le (coord u) k)
  rw [←Finset.sum_mul,←Finset.sum_mul] at he
  rw [green_clip hv hu,standard100,←Finset.mul_sum,←Nat.cast_sum,baseline,zMass,pay]
  rw [show (10:ℕ)^8 = 100000000 by decide]
  omega

end Wits.Gaussian.V14.FitPath.Beyond
end
end

/- V14FitPathBeyondG -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Beyond
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2700000
set_option Elab.async false

variable {u v : Vertex} {a b : Fin 51} {j : Fin 19}

theorem outer_prices : ∀ d : Fin 21, Local.Numbers.massInt (480+d.val) ≤ 201000 :=
  by decide +kernel

theorem remote_price {k : ℤ} (h : 480 ≤ k) : pointMass k ≤ 201000 := by
  unfold pointMass
  split
  next hh =>
    rw [Numbers.window, Finset.mem_Icc] at hh
    have hp := outer_prices ⟨k.natAbs-480,by omega⟩
    dsimp only at hp
    rwa [show 480+(k.natAbs-480)=k.natAbs by omega] at hp
  decide

def adjustment (u : Vertex) := if coord u ≤ 410 then 201000 else 0

theorem remote_cost (h : 391 ≤ coord u) {k : ℤ}
    (hk : k ∈ fringe (beyondLast u) u \ Collar.side (betweenSet u v) (coord u))
    (hv : v.kind = .coarse j) (hl : 590 ≤ coord v) :
    extraCost (coord u) k ≤ if coord u ≤ 410 then 20100 else 0 := by
  have ht : lo v = coord v := by simp [lo,hv,spaceL]
  have hu := surrounding u
  simp only [fringe,beyondLast,Collar.side,betweenSet,Finset.mem_sdiff,Finset.mem_filter,
    Finset.mem_Ioc,Finset.mem_Ioo,abs_le] at hk
  split
  next =>
    have hm := Collar.extra_le (coord u) k
    have hz := remote_price (k:=k) (by omega)
    omega
  have hz : 500 < k := by omega
  simp [extraCost,pay,zero_point hz]

theorem clipped_guard (h : 391 ≤ coord u) (hm : coord u ≤ 464)
    (hv : v.kind = .coarse j) (hl : 590 ≤ coord v) :
    endFee (coord u) (fringe (beyondLast u) u) (massKey u) ≤
      (∑ k ∈ Collar.side (betweenSet u v) (coord u), extraCost (coord u) k) + adjustment u := by
  let S := fringe (beyondLast u) u
  let Q := Collar.side (betweenSet u v) (coord u)
  have hr : (S \ Q).card ≤ 10 := by
    have hh : S \ Q ⊆ Finset.Icc (coord u+90) (coord u+99) := by
      intro k hk
      have hx := surrounding u
      have ht : lo v = coord v := by simp [lo,hv,spaceL]
      simp only [S,Q,fringe,beyondLast,Collar.side,betweenSet,Finset.mem_sdiff,Finset.mem_filter,
        Finset.mem_Ioc,Finset.mem_Ioo,abs_le] at hk
      rw [Finset.mem_Icc];omega
    apply (Finset.card_le_card hh).trans
    rw [Int.card_Icc];omega
  have hb : (∑ k ∈ S \ Q, extraCost (coord u) k) ≤ adjustment u := by
    apply le_trans (Finset.sum_le_sum (fun k hk => remote_cost h hk hv hl))
    rw [Finset.sum_const,smul_eq_mul]
    unfold S Q at hr
    unfold adjustment
    split <;> omega
  have hs := Finset.sum_sdiff (Finset.inter_subset_left (s₁:=S) (s₂:=Q)) (f:=extraCost (coord u))
  rw [show S \ (S ∩ Q) = S \ Q by ext k;simp] at hs
  have ht : (∑ k ∈ S ∩ Q, extraCost (coord u) k) ≤ ∑ k ∈ Q, extraCost (coord u) k :=
    Finset.sum_le_sum_of_subset Finset.inter_subset_right
  apply le_trans (min_le_right (massKey u*1450000/10^8) _)
  change (∑ k ∈ S, extraCost (coord u) k) ≤ (∑ k ∈ Q, extraCost (coord u) k) + adjustment u
  omega

end Wits.Gaussian.V14.FitPath.Beyond
end
end

/- V14FitPathBeyondMix -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Beyond
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2700000
set_option Elab.async false

variable {u v : Vertex} {a b : Fin 51} {j : Fin 19}

theorem adding {d f e g p q z : ℕ} (h : d+f ≤ e) (k : g ≤ f+z)
    (l : g ≤ p) (m : min p (e-d) ≤ q+1) : d+g ≤ d+q+z+1 := by omega

theorem mixed_guarded (h : 391 ≤ coord u) (hm : coord u ≤ 464)
    (hv : v.kind = .coarse j) (hl : 590 ≤ coord v) (hs : coord v-coord u < 200) :
    (∑ k ∈ betweenSet u v, lowNat (coord v) (16+j.val) k) +
      endFee (coord u) (fringe (beyondLast u) u) (massKey u) ≤
    gdFee u v j + adjustment u + 1 := by
  let W := betweenSet u v
  have hh : (∑ k ∈ W, lowNat (coord v) (16+j.val) k) +
      (∑ k ∈ Collar.side W (coord u), extraCost (coord u) k) ≤
      ∑ k ∈ W, highNat (coord u) (coord v) (16+j.val) k := by
    rw [Collar.side,Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k hk
    split
    next ha =>
      by_cases ht : 500 < k
      · rw [highNat,if_pos ha]
        simp only [lowNat,extraCost,pay,zero_point ht,zero_mul,Nat.zero_div,add_zero,le_refl]
      have hy : lo v = coord v := by simp [lo,hv,spaceL]
      have hu := surrounding u
      rw [show W=betweenSet u v by rfl,betweenSet,Finset.mem_Ioo] at hk
      exact Collar.extra_absorbed _ _ _ _ (by omega) (by omega) ha
    rw [add_zero]
    exact nat_charges _ _ _ _
  have hb := clipped_guard h hm hv hl
  have ht : endFee (coord u) (fringe (beyondLast u) u) (massKey u) ≤
      massKey u * 1450000 / 10^8 := min_le_left _ _
  have hr := Collar.mixed_round (massKey u) (mixedEntry (coord v-coord u).toNat (16+j.val))
    ((∑ k ∈ W, highNat (coord u) (coord v) (16+j.val) k) -
      (∑ k ∈ W, lowNat (coord v) (16+j.val) k))
  exact adding hh hb ht hr

theorem green_suffix (hv : Outside v) (hu : u.kind = .fine a b)
    (hl : 88 ≤ coord v-coord u) (hs : coord v-coord u < 200) :
    closing u + 100*Envelope.loss (coord u) ≤
      100*(shortFee u v:ℤ) + 100*Envelope.loss (coord v) := by
  rcases le_or_gt (coord u) 464 with hx|hx
  · have he := elsewhere hx hv
    rw [shortFee,hu]
    cases h : v.kind with
    | fine l r =>
      have hh := green_base hv hu
      dsimp only
      omega
    | coarse j =>
      have ha := hv.2 _ h
      have ht := mixed_guarded (by omega) hx h ha hs
      have hw (k : ℤ) : 35*(pointMass k:ℤ) ≤ 100*(lowNat (coord v) (16+j.val) k:ℤ)+100 :=
        by rw [low_eq hv h];exact pay35 le_rfl _
      have hh := Finset.sum_le_sum (s:=betweenSet u v) (fun k _ => hw k)
      rw [←standard100,Finset.sum_add_distrib,←Finset.mul_sum,←Nat.cast_sum,Finset.sum_const,
        nsmul_eq_mul] at hh
      have hc := gap_size hs
      have hd : Envelope.loss (coord u) + adjustment u + 200 ≤ Envelope.loss (coord v) := by
        unfold adjustment
        split
        next hk => have := reserve hk hv;omega
        omega
      rw [green_clip hv hu]
      dsimp only
      omega
  rw [zero_green hu (by omega)]
  have he := loss_mono (show coord u ≤ coord v by omega) (upper_coord v)
  omega

end Wits.Gaussian.V14.FitPath.Beyond
end
end

/- V14FitPathInsideCount -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath
set_option maxHeartbeats 2400000
set_option Elab.async false

abbrev Drop := (Fin 1012 × Fin 5) ⊕ (Σ x : Fin 46, Fin (57-x.val))
def omitted : Drop → ℕ
  | .inl z => 4539+z.1.val*51+z.2.val
  | .inr z => (1044+z.1.val+z.2.val)*51+z.1.val+5

theorem at_least (x y : ℕ) (h : x < 46) : 5 ≤ ((1044+x+y)*51+x+5)%51 := by
  have ht : ((1044+x+y)*51+x+5)%51 = x+5 := by omega
  omega

theorem distinct : Function.Injective omitted := by
  intro x y h
  cases x <;> cases y <;> simp only [omitted] at h
  · congr 1; ext <;> omega
  · rename_i u v
    have hx : (4539+u.1.val*51+u.2.val)%51 < 5 := by clear h;omega
    have hy : 5 ≤ ((1044+v.1.val+v.2.val)*51+v.1.val+5)%51 := at_least _ _ v.1.isLt
    rw [h] at hx
    exact absurd hx (not_lt.mpr hy)
  · rename_i u v
    have hx : (4539+v.1.val*51+v.2.val)%51 < 5 := by clear h;omega
    have hy : 5 ≤ ((1044+u.1.val+u.2.val)*51+u.1.val+5)%51 := at_least _ _ u.1.isLt
    rw [h] at hy
    exact absurd hx (not_lt.mpr hy)
  rename_i u v
  rcases u with ⟨x,i⟩
  rcases v with ⟨y,j⟩
  try dsimp only at h
  have he : x = y := by ext;omega
  subst y
  rw [show i=j by ext;omega]

theorem omitted_size : Fintype.card Drop = 6647 := by
  unfold Drop
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,Fintype.card_fin]
  simp only [Fintype.card_fin,Fin.sum_univ_succ,Fin.sum_univ_zero,Finset.sum_empty]
  decide +kernel

theorem inside_coarse : (∑ j : Fin 19, (1190 - required j)) = 13070 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Finset.sum_empty]
  decide +kernel

end Wits.Gaussian.V14.FitPath
end
end

/- V14FitPathInside -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2600000
set_option Elab.async false

open Beyond

def keptRed := ∀ j : Fin 19, ∀ i : Fin 1201, i.val < 1190 → required j ≤ i.val →
    -100*Envelope.loss ((i.val:ℤ)-600) ≤ left100 label (redAt i j)

end Wits.Gaussian.V14.FitPath
end
end

/- V14FitPathDigit -/
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath.Pool
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2600000
set_option maxRecDepth 1400
set_option Elab.async false

def base : ℕ := 2^64
def read (x j : ℕ) := (x >>> (64*j)) % base
def pack (f : ℕ → ℕ) (n : ℕ) := run (fun i => f i <<< (64*i)) n

theorem expand (f : ℕ → ℕ) (n : ℕ) :
    pack f n = ∑ i ∈ Finset.range n, f i * base^i := by
  simp only [pack,←run_eq,Nat.shiftLeft_eq,base,pow_mul]

theorem digits (x j : ℕ) : read x j = x / base^j % base := by
  simp only [read,Nat.shiftRight_eq_div_pow,base,pow_mul]

theorem chunk (x j : ℕ) : read x j = x % base^(j+1) / base^j := by
  rw [digits,pow_succ,Nat.mod_mul_right_div_self]

theorem size {N : ℕ} (f : ℕ → ℕ) (h : ∀ k ∈ Finset.range N, f k < base) :
    (∑ k ∈ Finset.range N, f k * base^k) < base^N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ']
    have ha := ih fun k hk => h k (Finset.range_mono n.le_succ hk)
    have hb := h n (Finset.mem_range.mpr n.lt_succ_self)
    exact lt_of_lt_of_le (Nat.add_lt_add_right ha _)
      (by rw [add_comm (base^n),←Nat.succ_mul];exact Nat.mul_le_mul_right _ hb)

theorem extract {N j : ℕ} (f : ℕ → ℕ) (h : ∀ k ∈ Finset.range N, f k < base)
    (hj : j < N) : read (∑ k ∈ Finset.range N, f k * base^k) j = f j := by
  induction N with
  | zero => omega
  | succ n ih =>
    have hp : ∀ k ∈ Finset.range n, f k < base :=
      fun k hk => h k (Finset.range_mono n.le_succ hk)
    rw [Finset.sum_range_succ]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with h'|h'
    · subst j
      rw [digits,Nat.add_mul_div_right _ _ (pow_pos (show 0 < base by decide) n),
        Nat.div_eq_of_lt (size f hp),zero_add,
        Nat.mod_eq_of_lt (h n (Finset.mem_range.mpr n.lt_succ_self))]
    rw [←ih hp h',chunk,chunk]
    obtain ⟨d,hd⟩ := pow_dvd_pow base (show j+1 ≤ n from h')
    conv_lhs =>
      rw [hd,mul_comm (base^(j+1)) d,←mul_assoc,Nat.add_mul_mod_self_right]

def layer (f : ℕ → ℕ) (t i : ℕ) :=
  if i ≤ t ∧ t < i+1201 then f i * pw (t-i) else 0
def column (f : ℕ → ℕ) (t : ℕ) := ∑ i ∈ Finset.range 201, layer f t i

theorem times (f : ℕ → ℕ) {i : ℕ} (hi : i < 201) :
    f i * base^i * pack pw 1201 =
      ∑ t ∈ Finset.range 1401, layer f t i * base^t := by
  rw [expand,Finset.mul_sum]
  symm
  rw [←Finset.sum_filter_of_ne (p:=fun t => i ≤ t ∧ t < i+1201) (by
    intro t _ ht
    by_contra h
    rw [layer,if_neg h,zero_mul] at ht
    exact ht rfl)]
  symm
  refine Finset.sum_bij (fun j _ => i+j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter,Finset.mem_range];(try dsimp only);omega
  · intro j _ k _ h;(try dsimp only at h);omega
  · intro t ht
    rw [Finset.mem_filter,Finset.mem_range] at ht
    exact ⟨t-i,Finset.mem_range.mpr (by omega),by (try dsimp only);omega⟩
  intro j hj
  rw [Finset.mem_range] at hj
  try dsimp only
  rw [layer,if_pos (by omega),Nat.add_sub_cancel_left,pow_add]
  ring

theorem convolution (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 35000000) {t : ℕ} (ht : t < 1401) :
    read (pack f 201 * pack pw 1201) t = column f t := by
  have hp (i : ℕ) : pw i ≤ 319152122 := by
    rw [←at_site (x:=(i:ℤ)-600) rfl]
    exact point_max _
  have hc (k : ℕ) (_ : k ∈ Finset.range 1401) : column f k < base := by
    have he (i : ℕ) (_ : i ∈ Finset.range 201) : layer f k i ≤ 35000000*319152122 := by
      unfold layer
      split
      · exact Nat.mul_le_mul (hf _) (hp _)
      exact Nat.zero_le _
    exact lt_of_le_of_lt (Finset.sum_le_sum he) (by rw [Finset.sum_const,smul_eq_mul,Finset.card_range];decide)
  rw [expand f,Finset.sum_mul,
    Finset.sum_congr rfl (fun i h => times f (Finset.mem_range.mp h)),Finset.sum_comm]
  simp only [←Finset.sum_mul]
  exact extract _ hc ht

end Wits.Gaussian.V14.FitPath.Pool
end
end

/- V14FitPathWindow -/
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath.Pool
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
open Local.Numbers
set_option maxHeartbeats 2400000
set_option Elab.async false

def guardRow (i : ℕ) :=
  if 1 ≤ i ∧ i ≤ 61 then min 10000000 (400*(520-4*(100-i+1))*(520-4*(100-i+1))) else 0

def redRow (j : Fin 19) (i : ℕ) :=
  if 1 ≤ i ∧ i ≤ 199 then 35000000 - profileInt (16+j.val) (dist 100 i) else 0

def valueAt (x : ℤ) (f : ℕ → ℕ) :=
  read (pack f 201 * pack pw 1201) (x+700).toNat

theorem guard_max (i : ℕ) : guardRow i ≤ 35000000 := by
  unfold guardRow;split
  · exact le_trans (min_le_left _ _) (by decide)
  decide

theorem red_max (j : Fin 19) (i : ℕ) : redRow j i ≤ 35000000 := by
  unfold redRow;split <;> omega

variable {f : ℕ → ℕ} {x : ℤ}

theorem at_offset (hx : -600 ≤ x) (hy : x ≤ 600) (i : ℕ) :
    layer f (x+700).toNat i = f i * pointMass (x+100-i) := by
  rw [layer]
  split
  next h =>
    rw [at_site (i:=(x+700).toNat-i) (by omega)]
  next h =>
    have hm : x+100-i ∉ Numbers.window := by rw [Numbers.window,Finset.mem_Icc];omega
    rw [pointMass,if_neg hm,mul_zero]

theorem packed (hx : -600 ≤ x) (hy : x ≤ 600) (hf : ∀ i, f i ≤ 35000000) :
    valueAt x f =
    ∑ k ∈ Finset.Icc (x-100) (x+100), f (x+100-k).toNat * pointMass k := by
  rw [valueAt,convolution _ hf (by omega),column]
  refine Finset.sum_bij (fun i _ => x+100-i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc];(try dsimp only);omega
  · intro j _ k _ h;(try dsimp only at h);omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact ⟨(x+100-k).toNat,Finset.mem_range.mpr (by omega),by (try dsimp only);omega⟩
  intro i _
  try dsimp only
  rw [at_offset hx hy,show (x+100-(x+100-(i:ℤ))).toNat=i by omega]

theorem reserve_cover {u : Vertex} {a b : Fin 51} (hu : u.kind = .fine a b) :
    endFee (coord u) (fringe (beyondLast u) u) (massKey u) ≤
      valueAt (coord u) guardRow / 100000000 := by
  apply le_trans (min_le_right _ _)
  rw [Nat.le_div_iff_mul_le (by decide : 0<100000000),
    packed (lower_coord u) (upper_coord u) guard_max,Finset.sum_mul]
  have hx : hi u = coord u+((b.val:ℤ)+38) := by rw [hi,hu];rfl
  have hs (k : ℤ) (hk : k ∈ fringe (beyondLast u) u) :
      39 ≤ k-coord u ∧ k-coord u ≤ 99 := by
    rw [fringe,Finset.mem_filter,beyondLast,Finset.mem_Ioc,abs_le] at hk;omega
  have hs' : fringe (beyondLast u) u ⊆ Finset.Icc (coord u-100) (coord u+100) := by
    intro k hk;rw [Finset.mem_Icc];have := hs k hk;omega
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hs')
  apply Finset.sum_le_sum
  intro k hk
  have := hs k hk
  rw [guardRow,if_pos (by omega),show 100-(coord u+100-k).toNat=(k-coord u).natAbs by omega,
    extraCost,extraUnit,Table.reserve,pay,mul_comm _ (pointMass k)]
  exact Nat.div_mul_le_self _ _

end Wits.Gaussian.V14.FitPath.Pool
end
end

