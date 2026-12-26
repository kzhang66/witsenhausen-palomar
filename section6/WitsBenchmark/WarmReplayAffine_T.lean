/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracChainGrouped
public import WitsBenchmark.V14GeoPosition
public import WitsBenchmark.V14PacketResult
public import WitsBenchmark.V14GeoTableRows
public import WitsBenchmark.V14ChainAffineBare

@[expose] public section

-- V14ChainLevels df4f84d4323d931af9382b1885b21443c669de06f8dfa5fa33918653ef7549aa
section

namespace Wits.Gaussian.Local.Chain.Envelope

set_option maxHeartbeats 18000000
set_option maxRecDepth 10000

/-- Prefix loss caps in path units, starting at the empty prefix, then coordinates
    -600 through 600. These are 36-bit digits, least significant first. -/
def data : ℕ := 0x449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc29f9449cbfa1f449cbb990449cb931c449cb25a3449caa51d449ca1c8b449c9617b449c89d0b449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c89172449c85bb2449c83b5f449c7d0d0449c75a63449c6ef84449c6a5fc449c69a5c449c67a10449c6427d449c5cece449c53ff2449c4c360449c3f496449c320a8449c28112449c1dd15449c12a09449c0421e449bf33e3449be313e449bced32449bbb413449ba39d7449b8b1c6449b71fa5449b595a4449b42068449b2c7d5449b1308a449b076f6449afc6ec449aeedd1449ae0c15449ad6365449acb204449abe728449ab0923449aa1d10449a8e478449a79d71449a64269449a4c9fa449a3473f449a1f5c4449a07d514499ee8704499da6804499d04b94499c20514499b54504499a502c4499901234499838374499763f8449967bc9449954bfb44994203444992abb9449913b5d4498fa1e04498dcf354498c1b474498a5b2f44988877244986567e449842c2d44981d67f4497f384b4497c75e2449799178449768cb4449741a634497182b44496edfa34496c1dd744968fe6e44965e0b14496279494495ee7f54495b2fee449577b8d44953693b4494f2c794494acfaa449462802449415dfe4493c54c7449371028449318e4f4492be0e544925c9504491fc82b4491a685844914a87d4490ea02a4490882314490217c0448fb7fb1448f4d286448edb93e448e6856a448dfba79448d8ce04448d1fbc9448cac66e448c33c43448bb8068448b35341448aaeaaa448a2200844899062d4488fded44488682f74487ce51d4487319b444868d9f74485e67f4448534a8644848172b4483d14a844831ab73448261b3b44819f66b4480d8062448009c39447f3347a447e593d0447d74408447c8c901447b99b1a447aa51814479ac8654478b8cdc4477bcd6b4476b7f234475aa2fb44749444b447385be84472728fa447153a3444702cddc446efb21a446dbe120446c78645446b25e5c4469ca8774468649ff4466f239e446577c1b4463ef5c544625c7c64460bd765445f11a32445d6140f445bacc564459f3468445830156445662a664454848fc44529a02a4450a142b444e997b0444c83397444a5f01f44482a8c14445e735f444395914444132229443ec0a48443c3db404439ab4d144370646b4434530dc44318c415442eb3e04442bcb8a44428d4a944425d19134422bbd93441f93162441c559dd44190435a4415a173d441227b47440e9a5d7440af7b6e44074037144037231243ff8c79343fb9326343f7818b143f359ef343ef193e643eac232a43e652ef643e1ce46d43dd33d9643d88309543d3b759e43cee0bc143c9f20cf43c4e8c5543bfc23af43ba804b343b5232e243afab86d43aa17a4e43a464986439e9358c4398a3e6c43929751d438c6c67c43862842e437fc2b7043793d12843729756e436bd6c7d4364fee3d435e0699c4356ec17d434fac9c7434849de44340c3fb2433917f384331475a543294fa794321340a04318f2ae743108918b4307fbaef42ff4942b42f66da6c42ed6741f42e438a5742dae040442d15ba1b42c7ac82f42bdd3ad042b3cdddd42a99b8d8429f3e5114294b397e4289f8d74427f10a704273f983b4268b0c6f425d3a2ce425194bd14245bc1a04239b16ac422d760a542210662642146446842078e44b41fa82de041ed4347141dfcde2a41d220f6b41c43f80d41b625e7f41a7d2b4c41994aea9418a88876417b8eebd416c5d2e1415cef6e2414d487dc413d71117412d5f3ff411d168d5410c8fe1d40fbcac7b40eac9ba640d987f1640c8086cd40b648b0d40a448c3340920b448407f8b1aa406ccbc044059cbf35404689d2d4033055c9401f3af10400b2f1313ff6dd31d3fe247d103fcd6c90b3fb84b1b43fa2e46503f8d353053f7741b7b3f61045e63f4a818d13f33b473b3f1c9fc2c3f05448a13eedadcbb3ed5ca9983ebd9e3f43ea525a053e8c630503e73656e63e5a1ebe23e408aa493e26a92903e0c79f663df1fc5173dd730bab3dbc1a6793da0bf5303d851590c3d691f17c3d4cd848e3d30424b43d135b7723cf624bbf3cd89c4ff3cbac3b2f3c9c98ce73c7e204233c5f5f80e3c404f3603c20ead803c01365fd3be12dee43bc0d4b1c3ba027c233b7f291dc3b5dd83303b3c34b433b1a3fc9d3af7f62593ad55bba73ab26c3fd3a8f2b6dd3a6b963f73a47af3d93a237530f39feecbfc39da1874639b4efbd8398f745633969a5a5b39438396e391d0f7de38f646cae38cf2d7fd38a7c0c733880026f33857f1e4b382f8e4733806d9c6437ddd1dd137b4798ff378acf03c3760d3ed5373688d08370bf0fdc36e10c95236b5d88bd368a53192365e7f4a036325c73f3605ea13635d929c6635ac19b27357ebc51f35511227435231a86b34f4d752434c64670b349769abd3468429e93438d038034091453133d9150e433a8cb1103378399e833476031f33163fee332e4e0ce332b33a6fb32814db79324f1c566321ca642f31e9eb2e931b6eaf4f3183aac5c31502764a311c6137130e85b9ff30b416f53307f92050304ad4b7c3015e6a2b2fe0bab772fab50b1f2f75ac24a2f3fcd4122f09b376c2ed3618352e9cd8c912e66184002e2f1f2532df7f28832dc08ff0a2d88f755b2d512f1ca2d19353f42ce10807c2ca8ab49f2c701f5d22c37635c02bfe7bd322bc5666222b8c245092b52b973a2b19234922adf633222aa57e08b2a6b703122a313be0629f6e51f129bc68cad2981cd208294710495290c312e328d135673289619a7d285adff64281f8be1127e41afd227a891648276cee194273132ef726f56f51426b99c9e7267db69082641becce2605b3c6b25c998fe8258d6e9172551377942514f126724d89e0df249c3fe9a245fd670f2423658d623e6ea4c423aa6a41b236de386223315878b22f4cb83822b83acb5227baa488223fe10d72205ddc6f21cbda26c2191d46e62157cf8d2211dcbf8e20e3cae4f20a9cd8dd206fd40b42035e15521ffc05e9b1fc2366791f886d8291f4eafcbc1f14fa89b1edb52fab1ea1b5cd51e6828a061e2ea7cfd1df53f2151dbbed6ef1d82ae5f11d498130f1d10686dd1cd7636851c9e74bf71c659c1f81c2cdbb481bf433a181bbba58bd1b83322d41b4ada7a91b129ff0f1ada829f21aa284df71a6aa5d681a32e8ecc19fb4c15a19c3d3d91198c7d5af19554d4cb191e414db18e75eb6818b0ac911187a213081843c05f5180d8804217d77bfa217a19a5b7176be5cbf17365e553170104a4916cbdac411696df81f166216c1e162d7decf15f91872115c4e58731590e6166155d1c27d15298611c14f627b4e14c2fed0b14901154a145d61c98142ae998913f8ab54813c6a6e541394dc57e13634e49e1331faf461300e4dd012d00bb31129f6f875126f12eef123ef420b120f1545f11df769f611b01778e1180faf5811521ef9e1123850dc10f53233610c724bf5109959fd3106bd416f103e917991011939a10fe4db2530fb86740c0f8c39ec10f60528e40f34b0ed90f09577770ede4484b0eb378b480e88f5b4e0e5eba1b90e34c6f050e0b1eff30de1c408c0db8b173f0d8fe8d9a0d676998b0d3f337020d174808d0cefa678a0cc84e9ab0ca1421070c7a7fd180c54088b00c2dde88c0c08002660be26c1990bbd22a200b98252a60b737252b0b4f0a81f0b2af11ac0b0722b0f0ae39f1170ac0673460a9d7b0840a7ada9c00a5884fcd0a367afee0a14bc40a09f3483af09d21f53009b141de60990aef43097066856095069aee0930b71c909114eb8708f232c3308d361fde08b4db73308969e79a0878aaf56085b01b29083da181e08208a37a0803bc24407e7370f607cafa45f07af059480793599d00777f5598075cd87ab0742036ef072776ed8070d31c9806f3357fe06d97f28d06c00ea6306a6e4237068dfeb4606755e0e7065d022ca0644eaea4062d177f506158773005fe3ad1f05e7310c805d06a56305b9e629205a3a38b3058da260d0577e27820562630d8054d23c4c0538247f2052364f5b050ee46bc04faa281e04e69f0cc04d2d9c5b04bf51ef804ac072210498f9246048627bd304739225f046137f50044f28dfc043d56c22042bbf3b9041a60fd104093b97203f84e57003e798c4a03d71a76003c6d303303b6c1fe903a6e6fe003974195a0387d1586037895d8103698ea90035abb5b1034c1b7ff033daea92032f7466703216c48f031395dec0305f0b8f02f87c66a02eb3875a02de2475702d13ff4d02c48a81d02b803abd02abaaff6029f800c80293826000287b1889027c0d14e0270949250265478fb025a259b9024f2e4400244611800239bda5f022f437d00224f22d8021ac94590210c855d0206eeedf01fd3c9dc01f3b0f6601ea4b92201e10c28801d7f218a01cefcf5f01c62c53201bd7fc3601b4f6d9e01ac915ab01a44ea98019c2e74e0194304c8018c53bc70184986f8017cfddb9017583977016e293b60166ee61d015fd2a2a0158d59740151f6dd1014b360df014492c65013e0ca370137a34160131563f3012b253bf01250fd67011f15cca011936ab701137209a010dc789b010836cfb0102bf7f200fd613bc00f81bace00f2ee76a00edd941000e8dbb3200e3f575e00df2632700da6d92e00d5cb42900d13eeb300ccc83bc00c86780400c41c04300bfe535b00bbc2c2c00b7b45bf00b3b9b4b00afd27cf00abfedc900a83f49100a49211500a0f6eb5009d6d8c50099f5aec00968f09400933955f008ff44f0008cbfae700899b31000868693100838190f00808be8d007da55a9007acda4e007804893007549c7000729d211006ffe5a6006d6d352006ae976f006872e3b0066094180063ac56d00615beb3005f17c5d005cdfaf5005ab3722005892d7300567daa2005473b63005274c7e005080abe004e972fc004cb8237004ae353d004918922004757ae70045a07a10043f2c6f00424e67a0040b32f8003f20f15003d9782c003c1940f003aa364b003935c610037d03b80036729dc00351cbab0033ce354003286e99003146b6700300d786002edb0eb002daf580002c8a348002b6b830002a5324c002940fab002834e6000272ec8600262e845002533fd200243f15500234fb13002265b4800218103e0020a1847001fc71be001ef1b05001e21276001d55691001c8e5b1001bcbe65001b0df2a001a5467900199f2ea0018ee3180018415900017988fb0016f3c00001652d3d0015b5b7f00151c56a0014869c70013f4756001365ce70012da93c001252b380011ce1b600114cb8d0010ce7af0010534f8000fdb26a000f65ee6000ef3979000e84118000e174cb000dad398000d45c90000ce0eca000c7e950000c1eb49000bc13d8000b66215000b0d534000ab6c65000a626c5000a103a40009c022c0009721a600092614e0008dc061000893e3500084da1b0008093520007c6942000785b410007468980007090bf0006cd30b000692ee200065a3b70006230f10005ed5fd0005b925200058655e000554ea8000524da60004f61d20004c8ab400049c7d10004718b0000447cd300041f3d40003f7d360003d18930003ac58300038838d00036525700034317b000322095000301f460002e2d2e0002c49f90002a754800028aebf00026f612000254ae800023acf6000221be500020976c0001f1f410001db3160001c52a60001afdad00019b3e00001875050001740ce00016170200014f76d00013e1c700012d5d800011d36300010da340000fea120000f02cc0000e242a0000d4dfb0000c80090000bba2e0000afc2e0000a45e900009972300008efbf000084f8b00007b6610000724160000698820000613850000594f3000051cb000004aa8e000043e7200003d8380000377c1000031ced00002c7a00000277b8000022d1400001e7a200001a741000016bd500001354500001037900000d65200000adc40000089ac0000069f7000004e9100000376500000245b00000155f000000a5e00000034500000003800000003700000003600000003600000003500000003500000003400000003400000003300000003300000003300000003200000003200000003100000003100000003100000003000000002f00000002f00000002f00000002e00000002e00000002e00000002d00000002d00000002d00000002d000000000

def cap (i : ℕ) : ℕ := (data >>> (36*i)) % 68719476736


private def checks (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && checks p n

private theorem checked {P : ℕ → Prop} [DecidablePred P] {n : ℕ}
    (h : checks (fun i => decide (P i)) n = true) (i : Fin n) : P i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [checks, Bool.and_eq_true] at h
    by_cases hi : i.val = n
    · rw [hi]
      exact of_decide_eq_true h.1
    · exact ih h.2 ⟨i.val, by omega⟩

theorem growing : ∀ i : Fin 1201, cap i.val ≤ cap (i.val + 1) :=
  checked (P := fun i => cap i ≤ cap (i + 1)) (by decide +kernel)

theorem central_test : ∀ i : Fin 701,
    cap (i.val+1) + cap (min 701 (1001-i.val)) + 16844797424 ≤ 34997819917 :=
  checked (P := fun i => cap (i+1) + cap (min 701 (1001-i)) + 16844797424 ≤ 34997819917)
    (by decide +kernel)

theorem extended_test : ∀ i : Fin 731,
    cap (i.val+1) + cap (min 731 (1001-i.val)) + 16722443141 ≤ 34997819917 :=
  checked (P := fun i => cap (i+1) + cap (min 731 (1001-i)) + 16722443141 ≤ 34997819917)
    (by decide +kernel)

theorem plain_test : ∀ i : Fin 1001,
    cap (i.val+1) + cap (1001-i.val) + 16580064060 ≤ 34997819917 :=
  checked (P := fun i => cap (i+1) + cap (1001-i) + 16580064060 ≤ 34997819917) (by decide +kernel)

theorem last_test : cap 731 + 16698930006 ≤ 34997819917 ∧
    cap 1201 + 16579826864 ≤ 34997819917 := by decide +kernel

theorem cap_mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ 1201) : cap i ≤ cap j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact le_trans (ih (by omega)) (growing ⟨j, by omega⟩)

/-- Loss bound for all terminals with coordinate at most x. -/
def loss (x : ℤ) : ℤ := (cap (x+601).toNat : ℤ)

theorem loss_nonneg (x : ℤ) : 0 ≤ loss x := Int.ofNat_nonneg _

theorem loss_mono {x y : ℤ} (h : x ≤ y) (hy : y ≤ 600) : loss x ≤ loss y :=
  Int.ofNat_le.mpr (cap_mono (by omega) (by omega))

theorem loss_end {x : ℤ} (hx : x ≤ 600) :
    loss x + (if x ≤ 130 then 16698930006 else 16579826864) ≤ 34997819917 := by
  obtain ⟨hm,hn⟩ := last_test
  unfold loss
  split
  · have := cap_mono (show (x+601).toNat ≤ 731 by omega) (by omega)
    omega
  · have := cap_mono (show (x+601).toNat ≤ 1201 by omega) (by omega)
    omega

/-- Maximum threshold for long jumps over the indicated window. -/
def farGoal (x y : ℤ) : ℤ :=
  if x ≤ 100 ∧ -100 ≤ y then 16800307992
  else if x ≤ 130 ∧ -130 ≤ y then 16699808326 else 0

theorem loss_pair {x y : ℤ} (hx : -600 ≤ x) (hxy : 200 ≤ y-x) (hy : y ≤ 600) :
    loss x + loss (-y) + farGoal x y ≤ 34997819917 := by
  have h : (x+601).toNat = (x+600).toNat+1 := by omega
  unfold farGoal loss
  rw [h]
  split
  · have ha := central_test ⟨(x+600).toNat, by omega⟩
    have hb := cap_mono (show (-y+601).toNat ≤ min 701 (1001-(x+600).toNat) by omega)
      (by omega)
    try dsimp only at ha
    omega
  split
  · have ha := extended_test ⟨(x+600).toNat, by omega⟩
    have hb := cap_mono (show (-y+601).toNat ≤ min 731 (1001-(x+600).toNat) by omega)
      (by omega)
    try dsimp only at ha
    omega
  · have ha := plain_test ⟨(x+600).toNat, by omega⟩
    have hb := cap_mono (show (-y+601).toNat ≤ 1001-(x+600).toNat by omega) (by omega)
    try dsimp only at ha
    omega

end Wits.Gaussian.Local.Chain.Envelope

end

-- V14ChainRed 505be11de6d3a6968c9372fadbb390b26b5334c0e9e05b6b9c71584ac56322b9
section

namespace Wits.Gaussian.Local.Chain.Envelope.Red
set_option maxHeartbeats 16000000
set_option maxRecDepth 3000

/-- Maximum reflected right index certified for each left coordinate. -/
def inner (i : ℕ) := (0x1a434a698d41a93546acd61ad35c6bcd81b13646ccda1b636e6e0dc9ba3766f0de9be37e700e09c2386710e31c7390724e51cb398734e71cf3a0744e91d33a8754eb1d83b2768ed9dc3ba778ef9e03c2788f19e43ca798f39e83d27a8f61ed3dc7bcf81f13e47ccfa1f53ec7dcfc1f93f47ecfe1fd3fc7fd0020140480d0220540c81d0420941482d0620d41c83d0821142484d0a21542c8590ba184328690da1c43a8790fa2044288911a2444a89913a284528a51522b4588b51722f4608c5192334688d51b2374708e51d23a4768f11ea3e47e90120a4248691122a4648e92124a4949492d2624d49c93d282514a494d2a2554ac9592ba584b29692da5c4ba9792fa604c2989312634c8995332674d09a53526b4d89b136a6e4de9c138a724e69d13aa764ec9dd3c2794f49ed3e27d4fc9f93fa80502a0941a8450aa1943287510a254528b518a3546a8e51ea4148a92526a514a29552ca5d4c299534a694da9c53aa794fa9f540a85512a3548a9152aa654eaa1542a9554aad562ad55aab957ab0562ac5592b3568ad15aab656eae15c2b9574aed5dabc57aaf95f2bf580b0560ac2586b0d622c558cb1963ac8590b25652cb596b3166acd59cb3d67ad05a2b45692d35a6b516a2d55acb596bad85b0b656cada5b6b6d6e2dc5bab756f2df5beb81702e15c2b89712e35c6b91722e55cab99732e75ceba1742e95d2ba9752ea5d6bad762ec5dabb576aee5dcbbd77aef5e0bc1782f15e2bc5792f25e4bcd79af35e8bd17a2f55eabd57aaf65ecbd97baf75eebdd7c2f85f0be17caf95f2be57cafa5f4be97d2fa5f6bed7dafb5f6bed7e2fc5f8bf17e2fc5fabf57eafd5fabf57eafe5fcbf97f2fe5fcbf97f2ff5febfd7faff5febfd7faff5fec0180300600c0180300600c0180300600c0180b01602c0580b01602c0580b01602c0580b01602c0580b01602c0581302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981302604c0981303606c0d81b03606c0d81b03606c0d81b03606c0d81b03606c0d81b03606c0d81b03606c0d81b03606c0d81b03606c0d81b03606c0d81b03606c0d81b03606c0d81b03606c0d81b03606c0d81b03 >>> (11*i)) % 2048
def outer (i : ℕ) := (0x1a73506a4d51ab3586b4d71af3606c4d91b33686d4db1b83726e8dd9bc37a6f8df9c0382708e19c438a718e39c839472ce61cd39c73ce81d13a474cea1d53ac75cec1d93b476cee1dd3be780f09e23c6790f29e63ce7a0f49ea3d67b0f69ee3de7c0f89f23e67d4fb1f73f07e4fd1fb3f87f4ff1ff40080501203408815032074108250520b4188350720f41e84108a124268510aa1642e8610ca1a4368710ea1e43e88110a224468911222544c89d142294548ad1622d45c8bd182314648cd1a23546c8dd1c2384728e91da3c47a8f91fa4048290921a4448a91923a484929252524b4989352724f4a0945292534a89552b2574b09652ca5a4b69712ea5e4be98130a624c699132a664ce99d342694d49ad3626d4dc9bd382714e49cd3a2744ea9d93ba784f29e93da7c4fa9f93fa7f500a0541283508a1543287510a254528a516a3146a8e51ea4148a92526a4d4a29552ca5d4c299534a6d4e29c53aa794faa0542a8951aa3548a95532a7550aa5552aa556ab156aae55eac1582b1564acd5a2b556cad95bab8572ae95dabb578af55f2bf580b0160ac2586b1162ac558cb1d642c9592b2965acc59ab35672cf5a0b4568ad25a6b516a2d55acb5d6bad85b2b696d2db5b8b756eade5beb81702e15c4b8971ae45cab95732e75ceba174ae95d4bad75aec5dabb5772ef5debc178af15e4bc979af45e8bd57aaf65eebdd7c2f85f2be57d2fa5f6bf17e2fd5fabf97f2ff5fec0180301602c0981302606c0d8230460ac158330660cc1d83b08610c2184b09612c298530a616c2d8630c618c3186b0d61ac398730e61ec3d87b0f620c4188310622c4588b11624c4989312626c4d89b13626c518a314628c518a31562ac558ab1562ac598b31662cc598b31662ec5d8bb1762ec5d8bb17630c618c318630c618c318630c618cb19632c658cb19632c658cb19632c658cb1a634c698d31a634c698d31a634c698d31a634c698d31a634c698d31a636c6d8db1b636c6d8db1b636c6d8db1b636c6d8db1b636c6d8db1b636c6d8db1b636c6d8db1b636c6d8db1b636c6d8db1b636c6d8db1b636c6d8db1b636c6d8db1b636c6d8db1b636c6d8db1b636c6d8db1b636c6d8db1b636c6d8db1b636c6d8db1b636c6d8db1b636c6d8db1b636c6d8db1b >>> (11*i)) % 2048

theorem cutoffs : ∀ i : Fin 601,
    (inner i.val ≤ 1201 ∧ min 701 (1003-i.val) ≤ inner i.val ∧
    cap (i.val+1) + cap (inner i.val) + 16800307992 + 200 ≤ 34997819917) ∧
    (outer i.val ≤ 1201 ∧ min 731 (1003-i.val) ≤ outer i.val ∧
    cap (i.val+1) + cap (outer i.val) + 16698930006 + 200 ≤ 34997819917) := by decide +kernel

def qualifies (x y : ℤ) :=
  if -100 ≤ y then (601-y).toNat ≤ inner (x+600).toNat
  else if -130 ≤ y then (601-y).toNat ≤ outer (x+600).toNat else True

def target (y : ℤ) : ℤ :=
  if -100 ≤ y then 16800307992 else if -130 ≤ y then 16698930006 else 0

theorem almost_long {x y : ℤ} (hl : -600 ≤ x) (hx : x ≤ 0) (h : 198 ≤ y-x) :
    qualifies x y := by
  have hc := cutoffs ⟨(x+600).toNat,by omega⟩
  try dsimp only at hc
  unfold qualifies
  split_ifs <;> first | trivial | omega

theorem credit {x y : ℤ} (hl : -600 ≤ x) (hx : x ≤ 0) (hy : -130 ≤ y)
    (h : qualifies x y) : loss x + loss (-y) + target y + 200 ≤ 34997819917 := by
  have hc := cutoffs ⟨(x+600).toNat,by omega⟩
  try dsimp only at hc
  unfold loss target
  rw [show (x+601).toNat = (x+600).toNat+1 by omega,
    show -y+601=601-y by omega]
  unfold qualifies at h
  split
  · rename_i hg
    rw [if_pos hg] at h
    have := cap_mono h hc.1.1
    omega
  · rename_i hg
    rw [if_neg hg, if_pos hy] at h
    have := cap_mono h hc.2.1
    omega

end Wits.Gaussian.Local.Chain.Envelope.Red

end

-- V14ChainCash 0c66a821b4d85cb023e90d8ebea7913f5a52cae1e522248161764911b4069593
section

namespace Wits.Gaussian.Local.Chain.Envelope.Cash

set_option maxRecDepth 30000
set_option maxHeartbeats 32000000

/-- Integer source recurrence for the ten intervals below. -/
def unit : ℕ := 10^24
def up (n b : ℕ) := (n+b-1)/b
def horner (a b : ℕ) : ℕ → ℕ
  | 0 => 2*unit
  | j+1 => unit + up (horner a b j*a) (b*(18-j))

def power (n : ℕ) : ℕ → ℕ
  | 0 => n
  | j+1 => up (power n j * power n j) unit

def expUpper (a b : ℕ) := power (horner a (64*b) 18) 6
def phiInt : ℕ := 39894228040143
def polyN (j : ℕ) := 228880615234375+78124*j^2
def common : ℕ := 228881835937500
def massInt (j : ℕ) :=
  (10^11*phiInt*unit*polyN j)/(10^14*common*125*expUpper (j*j) 31250)
def centered (i : ℕ) := massInt ((i-500)+(500-i))
def prefixMass : ℕ → ℕ
  | 0 => 0
  | i+1 => prefixMass i + centered i

private theorem boxes :
    100 * cap 35 ≤ 35 * prefixMass 1 ∧
    100 * cap 84 ≤ 35 * prefixMass 36 ∧
    100 * cap 134 ≤ 35 * prefixMass 85 ∧
    100 * cap 186 ≤ 35 * prefixMass 135 ∧
    100 * cap 241 ≤ 35 * prefixMass 187 ∧
    100 * cap 299 ≤ 35 * prefixMass 242 ∧
    100 * cap 363 ≤ 35 * prefixMass 300 ∧
    100 * cap 438 ≤ 35 * prefixMass 364 ∧
    100 * cap 542 ≤ 35 * prefixMass 439 ∧
    100 * cap 1001 ≤ 35 * prefixMass 543 := by decide +kernel

private theorem within {l i r : ℕ} (hr : r ≤ 1001) (hl : l ≤ i) (hi : i ≤ r)
    (h : 100 * cap r ≤ 35 * prefixMass l) : 100 * cap i ≤ 35 * prefixMass i := by
  have ha := cap_mono hi (by omega)
  have hb : prefixMass l ≤ prefixMass i := by
    clear hi ha
    induction i, hl using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => rw [prefixMass]; omega
  omega

theorem prefix_funds {i : ℕ} (hi : i ≤ 1001) : 100 * cap i ≤ 35 * prefixMass i := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := boxes
  by_cases hz : i = 0
  · rw [hz]
    decide +kernel
  by_cases hu : i ≤ 35
  · exact within (by decide) (by omega) hu h1
  by_cases hu : i ≤ 84
  · exact within (by decide) (by omega) hu h2
  by_cases hu : i ≤ 134
  · exact within (by decide) (by omega) hu h3
  by_cases hu : i ≤ 186
  · exact within (by decide) (by omega) hu h4
  by_cases hu : i ≤ 241
  · exact within (by decide) (by omega) hu h5
  by_cases hu : i ≤ 299
  · exact within (by decide) (by omega) hu h6
  by_cases hu : i ≤ 363
  · exact within (by decide) (by omega) hu h7
  by_cases hu : i ≤ 438
  · exact within (by decide) (by omega) hu h8
  by_cases hu : i ≤ 542
  · exact within (by decide) (by omega) hu h9
  exact within (by decide) (by omega) hi h10

end Wits.Gaussian.Local.Chain.Envelope.Cash

end

-- V14ChainMargin f67747b8a55a067b5aaf03b02443600d571fce1dd9b24d840cdc1f456191af4c
section

namespace Wits.Gaussian.Local.Chain.Envelope
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000

/-- Prefix totals through source index 312, as 37-bit digits. -/
private def prefixData : ℕ := 0x31c09f02c187e1674c0c0e8577285ef4ab8a42ebce88541700e4fc40b523d7d085924d08ec2bde1cbba1596078a60a9f0ec468539d38d8029232ed90143cf704a09f4b56a604e5bc2c50268b0cd9612f529d7f0952ec6130495e43e782414a096411be1481a08b96db3e044a28b1c421bed0d0610972a1330827f2c7c04026629081f88822f80f7fdcb0d079e349ad03be791b201d709837c0e779e0a7071bebff9037e3df0541b75f63200d7ddfceb06a0d1d5d0341911e7c1997800960c921417e062c9f40503084f435417d41b1b20bb3add2605bf0dd7202d2553d4c162aaef9c0ae2211ca0557d7d6d029f8042b8149a2622c0a1ce3a0104f6b84c1026fadf73013216ea6e09636ce3f049b6b3c38242bc7f6411bf7ac4e08b53698b0445adca482188a934410734177c0811bcdd803f53e58a01f0f78e580f3bbef6207787e7e703a9dca7601cbe37e940e17f525206e8fd2c2036349ef681a92f31700d06ebfea0662bdad4032148fa50188bc3f800c07b1ea805e54809d02e39e374816a6d167c0b195c0be057027b0102aa0fccc014e2501c40a3b068240502eb93d027465a770133c83174096bd49fa049d2647d024269863811b3bc00c08aaf112a043e6e11c0213e703a810465b6e807f78e08203e65cf9e01e8ab9d080ef2d11600750e541c039490d4b01c086b6a80db79beb806b63822e0348ab48c019b499e400c934a30c0626cfb60030251d010178c78b280b847971805a1fca9602c12db590158d59c780a89d67280527174440284ec0ea013b4ad59009a21d11404b57f552024d3db1d01200018f008cc18180044c9c1a60219d72a10106d021600806a104003ebdc24601ea70a7200ef977a1007509fc480392b532e01bec5ebd00da34754006a90a6cc0340a40da01969639d00c68721f8060ee4e0c02f52c59e0171a43bc00b47140c005814079402afd86ac014fb5ed300a3d637a804ff3ba1802703910801309481c00949b056004880170c0235e563c01140c4ab0086a63430041ac93e802007a8fe00f9ec9bb0079dfcc0803b6d634401cf9b9ae00e207aea006e314470035b76dc001a2f12ce00cc328760063857640030804ac8017a2956000b844d670059c88d2002bbe39680154f754800a618dc20050e7f8d80276818ec0133135a400958b4b60048d25ef80237561ac01143a53200867b2cb0041778c3801fde1dc800f82daa80078c9c16003ac8661001c9ae20000deb3132006c5a6740034b6dcc8019a4c6b000c7944e00061127c6002f35dd58016f560e400b29ef4c0056d9444002a39440001486bb8c009fa4422004d97cc60025b5ced00125350f4008e78df2004538d300021a110e801056044c007ef4af6003da8ad7001df165f800e8a1b840070f2a040036d52fc001a9de5f800ceb39400064507900030ad95400179e59b800b7557180058eead4002b2269e0014eb2f8800a24c010004eb031400262574700127d7088008f60b4000457a4f80021a9a1d00104eb660007e616c8003d3480e001da2f13000e592168006f202e80035c845e001a0660f000c974f50006172d78002f2102e0016c9dcf000b045258005532d7c00292bdd20013e42d600099ba8e8004a3cf040023d79a400114ce6a0008593578004070f40001f14814000efc5a100073937300037b18c8001ad43d4000ceb87a00063842d0002fe4028001709c26000b141070005533c080028f00940013a933c0009702a00004874f380022bf8dc0010a7cb80007fa9280003d1ebb0001d3e89c000dfbc480006ae85c000330be2800185ad70000b9c448000587b260002a1ab9800140407c00098148e00048230c000222cca000102b4300007a394c00039a7990001b26908000cc32000005fc9f60002cd5de00014ef3c00009bf878000486850000217ff30000f7070000071595400033bf78000177c810000a960b80004bb7c80002183180000ea660000064df780002a86f0000116e9c00006dc2f0000287f600000d4858000034480000000000

private def slot (n : ℕ) : ℕ := (prefixData >>> (37*n)) % 137438953472

private theorem recurrence : ∀ i : Fin 313,
    slot (i.val+1) = slot i.val + Cash.centered i.val := by decide +kernel

private theorem slot_value (n : ℕ) (h : n ≤ 313) : slot n = Cash.prefixMass n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have hh := recurrence ⟨n,by omega⟩
    try dsimp only at hh
    rw [hh, ih (by omega), Cash.prefixMass]

private theorem losses : ∀ i : Fin 354,
    16*slot (i.val-99) + 19*slot (i.val-40) + 100*i.val ≤ 100*cap (i.val+1) := by
  decide +kernel

theorem margin {x : ℤ} (hx : -600 ≤ x) (hu : x ≤ -247) :
    16 * (Cash.prefixMass (x+501).toNat : ℤ) + 19 * Cash.prefixMass (x+560).toNat +
    100 * (x+600) ≤ 100 * loss x := by
  have hh := losses ⟨(x+600).toNat,by omega⟩
  try dsimp only at hh
  rw [slot_value _ (by omega), slot_value _ (by omega),
    show (x+600).toNat - 99 = (x+501).toNat by omega,
    show (x+600).toNat - 40 = (x+560).toNat by omega,
    show (x+600).toNat + 1 = (x+601).toNat by omega] at hh
  unfold loss
  omega

end Wits.Gaussian.Local.Chain.Envelope

end

-- V14ChainWalk 0e7d79ca51896e4452bb1f8151bf050a3f0fd4c11aad91a32601cc946e1bd73c
section

namespace Wits.Gaussian.Local.Chain.Envelope.Early
set_option maxHeartbeats 40000000
set_option maxRecDepth 3000

def words : ℕ := 0x6e9778035e3be01a420600ccb1e8063b9bc0309510017aa7400b870e8059d5c402bc0b80154ecc00a60568050d7b40275cf40132a43009549b0048ad0402360a8011385f00861a88041446801fc35600f74f40078573003a8dcc01c7d1600ddc20006be1280347a30019868e00c6a4800609c2002efbb0016d8ec00b1c1300566dc802a05700146dde009ee68004d3dd80258b7c0123f8c008de690044f5d802182d00104890007e970003d810001de14000e83ee0070d0c0036cc3001a9d7000ced0e00646fe0030c5c8017aec000b7fb60059534002b5d900150d3c00a3806004f5c8002684b8012b1a4009127000466fe00222d9801095500080bb0003e73b001e4bc000eb22000720cc003750d001ad3c000d02840064f0a0030f1d0017bb3000b816800593ec002b4350014f89800a2a2c004ed32002633b00128350008f89400458cc0021b2c00105388007e8cc003d4dc001db1f000e6218006f7580035fac001a240
def point (i : ℕ) : ℕ := (words >>> (29*i)) % 536870912

theorem point_ok : ∀ i : Fin 99, point i.val = Cash.centered i.val := by decide +kernel

def pm (i d : ℕ) := if i+d < 100 then 0 else point (i+d-100)
def ug (d : ℕ) := (3842500*d^2*625-400*d^2*d^2)/(625*625)
def ue (d : ℕ) := min 10000000 (400*(520-4*(d+1))*(520-4*(d+1)))
def corr (n t u : ℕ) :=
  if n=0 then 0 else if t ≤ n then 480*(n*u-t^2)/(n*10^8) else 480*(u+n-2*t)/10^8

structure Totals where
  m : ℕ
  t : ℕ
  u : ℕ
  e : ℕ
  a : ℕ

def initial : Totals := ⟨0,0,0,0,0⟩
def step (s : Totals) (d p : ℕ) : Totals :=
  ⟨s.m+p, s.t+d*p, s.u+d^2*p, s.e+p*ug d/10^8, s.a+p*ue d/10^8⟩

def walk (i : ℕ) : ℕ → Totals
 | 0 => initial
 | d+1 => step (walk i d) (d+1) (pm i (d+1))

def fee (s : Totals) (a : ℕ) : ℕ :=
  min ((s.m+corr s.m s.t s.u)*1450000/10^8) (a-s.a)

def stands (i : ℕ) (s : Totals) : Prop :=
  35*s.m ≤ 100*(cap (i+1) + s.e + fee s (walk i 99).a)

private def valid (i : ℕ) : ℕ → Bool
 | 0 => true
 | d+1 => decide (35*(walk i d).m ≤
    100*(cap (i+1) + (walk i d).e + fee (walk i d) (walk i 99).a)) && valid i d

private theorem tests : ∀ i : Fin 100, valid i.val 89 = true := by decide +kernel

theorem holds (i d : ℕ) (hi : i ≤ 99) (hd : d ≤ 88) : stands i (walk i d) := by
  suffices ∀ n, d < n → valid i n = true → stands i (walk i d) from
    this 89 (by omega) (tests ⟨i,by omega⟩)
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn h
    rw [valid, Bool.and_eq_true] at h
    by_cases he : d = n
    · rw [he]
      unfold stands
      exact of_decide_eq_true h.1
    · exact ih (by omega) h.2

end Wits.Gaussian.Local.Chain.Envelope.Early

end

-- V14ChainReserve 67ec3bdae17ed467ce9c162053913c9f8002980dc0b6e68dc0e4944e29a84edd
section

noncomputable section
namespace Wits.Gaussian.Local.Chain.Envelope
open Low Sites Charge Numbers Table Route Marked Location Cutoff

set_option maxHeartbeats 1900000

def baseSet (i : ℕ) : Finset ℤ := (Finset.range i).image (fun j : ℕ => (j:ℤ)-500)

theorem horner_eq (a b j : ℕ) : Cash.horner a b j = Numbers.horner a b j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Cash.horner, Numbers.horner, ih]; rfl

theorem power_eq (a j : ℕ) : Cash.power a j = Numbers.power a j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Cash.power, Numbers.power, ih]; rfl

theorem centered_eq (i : ℕ) : Cash.centered i = centered i := by
  unfold Cash.centered centered Cash.massInt massInt Cash.expUpper expUpper
  rw [horner_eq, power_eq]
  rfl

theorem prefix_eq (i : ℕ) : Cash.prefixMass i = prefixMass i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Cash.prefixMass, prefixMass, ih, centered_eq]

theorem base_set_sum {i : ℕ} (hi : i ≤ 1001) :
    standard100 (baseSet i) = 35 * (Cash.prefixMass i : ℤ) := by
  rw [prefix_eq]
  unfold standard100 baseSet
  rw [Finset.sum_image (by intro j _ k _ he; grind), ← Finset.mul_sum,
    ← Nat.cast_sum, ← prefix_mass]
  refine congrArg (fun t : ℕ => 35 * (t:ℤ)) ?_
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hw : (j:ℤ)-500 ∈ Numbers.window := by
    rw [Numbers.window, Finset.mem_Icc]
    omega
  rw [pointMass, if_pos hw, centered, show j-500+(500-j)=((j:ℤ)-500).natAbs by omega]

theorem base_subset (v : Vertex) {k : ℤ} (hk : k ∈ baseSet (coord v + 401).toNat) :
    k ∈ untilFirst v ∧ ¬ |k - coord v| ≤ 99 := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
  rw [Finset.mem_range] at hj
  rw [untilFirst, Finset.mem_Ico, abs_le]
  have := surrounding v
  omega

theorem base_paid (v : Vertex) : standard100 (baseSet (coord v + 401).toNat) ≤ opening v := by
  have sub : baseSet (coord v + 401).toNat ⊆ untilFirst v := fun _ hk => (base_subset v hk).1
  rw [opening, tail100]
  cases v.kind with
  | coarse j =>
    let f (k : ℤ) : ℤ :=
      if |k - coord v| ≤ 99 then 100 * (lowNat (coord v) (16+j.val) k : ℤ)
      else 35 * pointMass k
    have hs : standard100 (baseSet (coord v + 401).toNat) =
        ∑ k ∈ baseSet (coord v + 401).toNat, f k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [show f k = 35 * pointMass k from if_neg (base_subset v hk).2]
    rw [hs]
    apply Finset.sum_le_sum_of_subset_of_nonneg sub
    intro k _ _
    unfold f
    split <;> omega
  | fine l r =>
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

theorem reserve (v : Vertex) : 100 * loss (coord v - 200) ≤ opening v := by
  have hu : (coord v + 401).toNat ≤ 1001 := by unfold coord; omega
  have h := Cash.prefix_funds hu
  apply le_trans _ (base_paid v)
  rw [base_set_sum hu, loss, show coord v - 200 + 601 = coord v + 401 by omega]
  omega

end Wits.Gaussian.Local.Chain.Envelope

end
end

-- V14ChainBoundary d10edd3007ab6cf0f3df61d77003fcbf0413ab7b7860070acc154b9d75f02cc6
section

noncomputable section
namespace Wits.Gaussian.Local.Chain.Envelope
open Low Sites Charge Numbers Table Route Marked Location Cutoff
set_option maxHeartbeats 1800000

variable {D : Vertex → ℤ} {u v : Vertex}

theorem lower_coord (u : Vertex) : -600 ≤ coord u := by
  unfold coord
  omega

theorem upper_coord (u : Vertex) : coord u ≤ 600 := by
  unfold coord
  omega

theorem end_reflect (v : Vertex) : opening (mirror v) = closing v := by
  have hs : (opening (mirror v) : ℝ) = (closing v : ℝ) := by
    rw [opening, closing, scaled_end, scaled_end, tail_flip (rays_reverse v) v]
  exact_mod_cast hs

theorem reverse_end (D : Vertex → ℤ) (v : Vertex) :
    reverse100 D v = left100 D (mirror v) + 3499781991720 := by
  rw [reverse100, left100, ← end_reflect (mirror v), mirror_twice]
  omega

theorem far_gate (W : Marked.Band) (k : ℤ) (h : 200 ≤ coord v - coord u)
    (hi : W.i + 1 < W.j) (hj : W.j < 200) (hV : (W.V : ℤ) ≤ k) (ho : (W.other : ℤ) ≤ k) :
    gate W u v ≤ if coord u ≤ W.span ∧ -W.span ≤ coord v then k else 0 := by
  unfold gate
  split
  · split
    · rw [Marked.Band.floor, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
      simpa using hV
    · exact ho
  · exact le_rfl

theorem far_target (h : 200 ≤ coord v - coord u) : edgeTarget u v ≤ farGoal (coord u) (coord v) := by
  have ha := far_gate central 16800307992 h (by decide) (by decide) (by decide) (by decide)
  have hb := far_gate extended 16699808326 h (by decide) (by decide) (by decide) (by decide)
  change gate central u v ≤ (if coord u ≤ 100 ∧ -100 ≤ coord v then 16800307992 else 0) at ha
  change gate extended u v ≤ (if coord u ≤ 130 ∧ -130 ≤ coord v then 16699808326 else 0) at hb
  have hm : outerA u v = 0 := by unfold outerA; split <;> omega
  have hn : outerB u v = 0 := by unfold outerB; split <;> omega
  rw [edgeTarget, hm, hn]
  unfold farGoal
  split_ifs at * <;> omega

/-- Local bounds for each single vertex. The shift by 200 allows exactly the
    preceding terminals separated by a long jump. -/
def EndBounds (D : Vertex → ℤ) : Prop :=
  ∀ v, -100 * loss (coord v) ≤ left100 D v ∧
    100 * loss (coord v - 200) ≤ right100 D v

theorem singles (he : EndBounds D)
    (hv : ∀ v, vertexTarget v + redCost D v ≤ D (mirror v)) (v : Vertex) : singleTest D v := by
  obtain ⟨hl,hr⟩ := he v
  refine ⟨?_,?_,hv v⟩
  · have := loss_nonneg (coord v - 200)
    omega
  · have := loss_end (upper_coord v)
    unfold left100 at hl
    unfold finalTarget
    omega

theorem long_join (he : EndBounds D) (h : 200 ≤ coord v - coord u) : bigTest D u v := by
  have hu := (he u).1
  have hv := (he v).2
  have hr := (he (mirror v)).1
  rw [mirror_at] at hr
  have hm := loss_mono (show coord u ≤ coord v - 200 by omega)
    (show coord v - 200 ≤ 600 by have := upper_coord v; omega)
  have hp := loss_pair (lower_coord u) h (upper_coord v)
  have ht := far_target h
  have hf := reverse_end D v
  unfold bigTest
  omega

theorem ends (he : EndBounds D) : CheckEnds D := by
  intro u v h
  exact ⟨u,v,v,same_bucket_refl _,same_bucket_refl _,same_bucket_refl _,le_rfl,le_rfl,le_rfl,
    long_join he h⟩

theorem grouped_of_envelope (he : EndBounds D)
    (hv : ∀ v, vertexTarget v + redCost D v ≤ D (mirror v)) (hs : CheckFrontiers D) :
    IntegerChecks D :=
  ⟨singles he hv, ends he, hs⟩

end Wits.Gaussian.Local.Chain.Envelope

end
end

-- V14ChainBellman 34793b7afca03fe7d4a7715b5ee3ec4a41496e5376af4a284fbd998a3489a1f1
section

noncomputable section
namespace Wits.Gaussian.Local.Chain.Envelope
open Low Sites Charge Numbers Table Route Marked Location Cutoff

set_option maxHeartbeats 2400000

variable {u v : Vertex} {z : ℤ}

/-- Starting charges include the reserve for all possible preceding long jumps. -/
def shortProgram : Program where
  start v := opening v / 100 - loss (coord v - 200)
  price v := vertexPay v
  finish _ := 0
  between u v := shortFee u v
  allowed u v := legal u v ∧ coord v - coord u < 200
  increasing _ _ h := goes_up h.1
  empty := 0

def prefixCosts (v : Vertex) : Set ℤ := {z | shortProgram.Path v z}
def label (v : Vertex) : ℤ := sInf (prefixCosts v)

theorem path_nonnegative (h : shortProgram.Path v z) : (vertexPay v : ℤ) ≤ z := by
  induction h with
  | start v =>
    have h := reserve v
    change (vertexPay v : ℤ) ≤ vertexPay v + (opening v / 100 - loss (coord v - 200))
    omega
  | @step u v z hp he ih =>
    change (vertexPay v : ℤ) ≤ vertexPay v + (z + shortFee u v)
    omega

theorem prefix_bounded (v : Vertex) : BddBelow (prefixCosts v) :=
  ⟨(vertexPay v : ℤ),fun _ h => path_nonnegative h⟩

theorem optimal (v : Vertex) : shortProgram.Path v (label v) :=
  Int.csInf_mem (s := prefixCosts v) ⟨_,Program.Path.start _⟩ (prefix_bounded v)

theorem label_pay (v : Vertex) : (vertexPay v : ℤ) ≤ label v :=
  path_nonnegative (optimal v)

theorem label_nonneg (v : Vertex) : 0 ≤ label v := le_trans (by omega) (label_pay v)

theorem label_right (v : Vertex) : 100 * loss (coord v - 200) ≤ right100 label v := by
  have hh : label v ≤ (vertexPay v : ℤ) + (opening v / 100 - loss (coord v - 200)) :=
    csInf_le (prefix_bounded v) (Program.Path.start v)
  unfold right100 redCost
  omega

theorem label_step (he : legal u v) (hs : coord v - coord u < 200) :
    label v ≤ (vertexPay v : ℤ) + (label u + shortFee u v) :=
  csInf_le (prefix_bounded v) (Program.Path.step (optimal u) ⟨he,hs⟩)

theorem ordinary (he : legal u v) (hs : coord v - coord u < 200) :
    0 ≤ joint label false u v := by
  have h := label_step he hs
  simp only [joint,trial,Bool.false_eq_true,if_false,redCost]
  omega

theorem maximal {D : Vertex → ℤ}
    (hr : ∀ v, 100 * loss (coord v - 200) ≤ right100 D v)
    (hs : ∀ u v, legal u v → coord v - coord u < 200 → 0 ≤ joint D false u v)
    (v : Vertex) : D v ≤ label v := by
  suffices ∀ {w : Vertex} {z : ℤ}, shortProgram.Path w z → D w ≤ z from this (optimal v)
  intro w z h
  induction h with
  | start w =>
    have h := hr w
    unfold right100 redCost at h
    change D w ≤ (vertexPay w : ℤ) + (opening w / 100 - loss (coord w - 200))
    omega
  | @step u w z hp he ih =>
    have h := hs u w he.1 he.2
    simp only [joint,trial,Bool.false_eq_true,if_false,redCost] at h
    change D w ≤ (vertexPay w : ℤ) + (z + shortFee u w)
    omega

theorem mark_reflect (v : Vertex) (x : ℤ) (j : ℕ) (d : ℤ) :
    mark (mirror v) x j d = mark v x j d := by
  have hm : bandD (mirror v) j ↔ bandD v j := by
    unfold bandD
    rw [kind_mirror]
    cases v.kind <;> simp [reverseState]
  have hh : (|coord (mirror v)| ≤ x ∧ bandD (mirror v) j) ↔ (|coord v| ≤ x ∧ bandD v j) := by
    rw [mirror_at, abs_neg, hm]
  unfold mark
  split_ifs <;> tauto

theorem vertex_reflect (v : Vertex) : vertexTarget (mirror v) = vertexTarget v := by
  simp only [vertexTarget, mark_reflect]

def bothTargets (u v : Vertex) := max (edgeTarget u v) (edgeTarget (mirror v) (mirror u))

/-- Remaining numerical comparisons after removing ordinary transitions, all long
    joins, unmarked vertices, reflected duplicates and joins covered before fees. -/
structure Remaining : Prop where
  left : ∀ v, -100 * loss (coord v) ≤ left100 label v
  vertices : ∀ v, coord v ≤ 0 → 0 < vertexTarget v →
    vertexTarget v + (vertexPay v : ℤ) ≤ label v + label (mirror v)
  joins : ∀ u v, legal u v → coord v - coord u < 200 → coord u + coord v ≤ 0 →
    label u + label (mirror v) < bothTargets u v →
      bothTargets u v ≤ label u + (shortFee u v : ℤ) + label (mirror v)

theorem pay_target (h : Remaining) (v : Vertex) :
    vertexTarget v + redCost label v ≤ label (mirror v) := by
  unfold redCost
  by_cases hm : 0 < vertexTarget v
  · by_cases hv : coord v ≤ 0
    · have := h.vertices v hv hm
      omega
    · have ht := h.vertices (mirror v) (by rw [mirror_at]; omega)
        (by rw [vertex_reflect]; exact hm)
      rw [vertex_reflect, vertex_flip, mirror_twice] at ht
      omega
  · have := label_pay v
    have := label_nonneg (mirror v)
    omega

theorem left_join (h : Remaining) (he : legal u v) (hs : coord v - coord u < 200)
    (hc : coord u + coord v ≤ 0) :
    bothTargets u v ≤ label u + (shortFee u v : ℤ) + label (mirror v) := by
  by_cases hh : label u + label (mirror v) < bothTargets u v
  · exact h.joins _ _ he hs hc hh
  · omega

theorem marked (h : Remaining) (he : legal u v) (hs : coord v - coord u < 200) :
    0 ≤ joint label true u v := by
  simp only [joint,trial,if_true]
  by_cases hc : coord u + coord v ≤ 0
  · have hh := left_join h he hs hc
    unfold bothTargets at hh
    omega
  · have hh := left_join h (legal_mirror he)
      (by rw [mirror_at, mirror_at]; omega) (by rw [mirror_at, mirror_at]; omega)
    rw [bothTargets, mirror_twice, mirror_twice, short_flip] at hh
    omega

theorem frontiers (h : Remaining) : CheckFrontiers label := by
  intro u v he hs j
  refine ⟨u,v,⟨rfl,rfl⟩,⟨rfl,rfl⟩,le_rfl,le_rfl,le_rfl,le_rfl,?_⟩
  cases j
  · exact ordinary he hs
  · exact marked h he hs

theorem complete (h : Remaining) : IntegerChecks label :=
  grouped_of_envelope (fun v => ⟨h.left v,label_right v⟩) (pay_target h) (frontiers h)

end Wits.Gaussian.Local.Chain.Envelope

end
end

-- V14ChainTailRow 5bdd55c3069741a6d3c56e6b8651626613ab8401720c743085c2956f28cfafc6
section

noncomputable section
namespace Wits.Gaussian.Local.Chain.Envelope
open Low Sites Charge Numbers Table Route Marked Location Cutoff

set_option maxHeartbeats 16000000
set_option maxRecDepth 7000

variable {x : ℤ} {v : Vertex}

theorem clipped_window (hx : x ≤ 500) :
    Numbers.window.filter (fun k => k ≤ x) = baseSet (x+501).toNat := by
  ext k
  rw [Numbers.window, Finset.mem_filter, Finset.mem_Icc, baseSet, Finset.mem_image]
  constructor
  · intro h
    refine ⟨(k+500).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    omega
  · rintro ⟨j,hj,rfl⟩
    rw [Finset.mem_range] at hj
    omega

theorem sum_clip (hx : x ≤ 500) (b : ℤ) :
    (∑ k ∈ Numbers.window, if k ≤ x then b * (pointMass k : ℤ) else 0) =
      b * (Cash.prefixMass (x+501).toNat : ℤ) := by
  rw [← Finset.sum_filter, clipped_window hx, ← Finset.mul_sum]
  have h := base_set_sum (show (x+501).toNat ≤ 1001 by omega)
  rw [standard100, ← Finset.mul_sum] at h
  exact congrArg (fun z : ℤ => b * z) (by omega)

def deduction (x k : ℤ) : ℤ :=
  (if k ≤ x then 16 * (pointMass k : ℤ) else 0) +
  (if k ≤ x+59 then 19 * (pointMass k : ℤ) else 0) +
  (if k ≤ x+99 then 100 else 0)

theorem deductions (hx : -600 ≤ x) (hu : x ≤ -247) :
    (∑ k ∈ Numbers.window, deduction x k) ≤ 100 * loss x := by
  have hc : (∑ k ∈ Numbers.window, if k ≤ x+99 then (100:ℤ) else 0) = 100 * (x+600) := by
    rw [← Finset.sum_filter, clipped_window (by omega), Finset.sum_const, nsmul_eq_mul,
      baseSet, Finset.card_image_of_injective _ (by intro i j h; change (i:ℤ)-500=(j:ℤ)-500 at h; omega), Finset.card_range]
    omega
  unfold deduction
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_clip (by omega),
    sum_clip (by omega), hc, show x+59+501 = x+560 by omega]
  exact margin hx hu

theorem covered_sum (U : Finset ℤ) (f : ℤ → ℤ) (hf : ∀ i, 0 ≤ f i) :
    (∑ k ∈ Numbers.window, if k ∈ U then f k else 0) ≤ ∑ k ∈ U, f k := by
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hk => (Finset.mem_filter.mp hk).2)
    (fun i _ _ => hf i)

theorem coarse_grid : ∀ j : Fin 19, ∀ d : Fin 99,
    (if d.val+1 ≤ 59 then 16000000 else 35000000) ≤
      min (profileInt (16+j.val) (d.val+1)) 35000000 := by decide +kernel

theorem fine_grid : ∀ d : Fin 13, 35000000 ≤ Route.unitG (d.val + 76) := by decide +kernel

theorem pay35 {c : ℕ} (hc : 35000000 ≤ c) (m : ℕ) :
    35 * (m : ℤ) ≤ 100 * (Route.pay m c : ℤ) + 100 := by
  have hh := Nat.mul_le_mul_left m hc
  unfold Route.pay
  norm_num
  omega

theorem pay16 {c : ℕ} (hc : 16000000 ≤ c) (m : ℕ) :
    16 * (m : ℤ) ≤ 100 * (Route.pay m c : ℤ) + 100 := by
  have hh := Nat.mul_le_mul_left m hc
  unfold Route.pay
  norm_num
  omega

def redCell (v : Vertex) (j : Fin 19) (k : ℤ) : ℤ :=
  if |k-coord v| ≤ 99 then 100*(lowNat (coord v) (16+j.val) k:ℤ)
  else 35*(pointMass k:ℤ)

theorem red_row {j : Fin 19} (hv : v.kind = .coarse j) (k : ℤ) (hk : k ∈ Numbers.window) :
    35 * (pointMass k : ℤ) ≤ (if k ∈ beyondLast v then redCell v j k else 0) +
      deduction (coord v) k := by
  rw [Numbers.window, Finset.mem_Icc] at hk
  have he : k ∈ beyondLast v ↔ coord v < k := by
    rw [beyondLast, Finset.mem_Ioc, hi, hv, spaceR]
    omega
  unfold deduction
  by_cases hs : k ≤ coord v
  · rw [if_neg (mt he.mp (by omega)), if_pos hs, if_pos (by omega), if_pos (by omega)]
    omega
  rw [if_pos (he.mpr (by omega)), if_neg hs, redCell]
  split
  · rename_i h
    rw [abs_le] at h
    have hp := coarse_grid j ⟨(k-coord v).natAbs-1, by omega⟩
    try dsimp only at hp
    rw [show (k-coord v).natAbs-1+1 = (k-coord v).natAbs by omega] at hp
    rw [if_pos (show k ≤ coord v+99 by omega)]
    unfold lowNat dUnit
    by_cases hd : k ≤ coord v+59
    · rw [if_pos hd]
      rw [if_pos (by omega)] at hp
      have := pay16 hp (pointMass k)
      omega
    · rw [if_neg hd]
      rw [if_neg (by omega)] at hp
      have := pay35 hp (pointMass k)
      omega
  · split_ifs <;> omega

theorem green_row (hx : coord v ≤ -576) (k : ℤ) (hk : k ∈ Numbers.window) :
    35 * (pointMass k : ℤ) ≤
      (if k ∈ occupied v then 100*(vertexTerm (coord v) k : ℤ) else 0) +
      (if k ∈ beyondLast v then 35*(pointMass k : ℤ) else 0) + deduction (coord v) k := by
  rw [Numbers.window, Finset.mem_Icc] at hk
  have hw := surrounding v
  have hs : k ∈ occupied v ↔ k ≤ hi v := by rw [occupied,Finset.mem_Icc]; omega
  have ht : k ∈ beyondLast v ↔ hi v < k := by rw [beyondLast,Finset.mem_Ioc]; omega
  unfold deduction
  by_cases hb : k ≤ hi v
  · rw [if_pos (hs.mpr hb), if_neg (mt ht.mp (by omega)), if_neg (by omega),
      if_neg (by omega), if_pos (by omega)]
    have hp := fine_grid ⟨(k-coord v).natAbs-76, by omega⟩
    try dsimp only at hp
    rw [show (k-coord v).natAbs-76+76 = (k-coord v).natAbs by omega] at hp
    have := pay35 hp (pointMass k)
    unfold vertexTerm
    omega
  · rw [if_pos (ht.mpr (by omega))]
    split_ifs <;> omega

set_option maxRecDepth 1000

theorem solved_tail (hx : coord v ≤ -247)
    (hf : ∀ l r, v.kind = .fine l r → coord v ≤ -576) :
    -100 * loss (coord v) ≤ left100 label v := by
  have h0 := deductions (lower_coord v) hx
  have h1 := label_pay v
  have h2 := standard_total
  unfold left100
  cases he : v.kind with
  | coarse j =>
    have h3 := Finset.sum_le_sum (s := Numbers.window) (red_row he)
    rw [Finset.sum_add_distrib, ← standard100] at h3
    have h4 := covered_sum (beyondLast v) (redCell v j)
      (fun _ => by unfold redCell; split <;> omega)
    have h5 : closing v = ∑ k ∈ beyondLast v, redCell v j k := by
      rw [closing, tail100, he]
      rfl
    omega
  | fine l r =>
    have h3 := Finset.sum_le_sum (s := Numbers.window) (green_row (hf l r he))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← standard100] at h3
    have h4 := covered_sum (occupied v)
      (fun k => 100*(vertexTerm (coord v) k:ℤ)) (fun _ => mul_nonneg (by decide) (Int.ofNat_nonneg _))
    rw [← Finset.mul_sum, ← Nat.cast_sum] at h4
    have h5 := covered_sum (beyondLast v) (fun k => 35*(pointMass k:ℤ))
      (fun _ => mul_nonneg (by decide) (Int.ofNat_nonneg _))
    have h6 : vertexPay v = ∑ k ∈ occupied v, vertexTerm (coord v) k := by
      rw [vertexPay,he,rowPrice,occupied,lo,hi,he,spaceL,spaceR]
      rfl
    try dsimp only at h4 h5
    rw [← h6] at h4
    have h7 : (∑ k ∈ beyondLast v, 35*(pointMass k:ℤ)) ≤ closing v := by
      rw [closing, tail100, he]
      exact le_add_of_nonneg_right (mul_nonneg (by decide) (Int.ofNat_nonneg _))
    omega

theorem reduced (hl : ∀ v, -576 < coord v →
      ((∃ l r, v.kind = .fine l r) ∨ -247 < coord v) →
      -100 * loss (coord v) ≤ left100 label v)
    (hv : ∀ v, coord v ≤ 0 → 0 < vertexTarget v →
      vertexTarget v + (vertexPay v : ℤ) ≤ label v + label (mirror v))
    (hj : ∀ u v, legal u v → coord v - coord u < 200 → coord u + coord v ≤ 0 →
      label u + label (mirror v) < bothTargets u v →
      bothTargets u v ≤ label u + (shortFee u v : ℤ) + label (mirror v)) :
    IntegerChecks label := by
  apply complete
  refine ⟨?_,hv,hj⟩
  intro v
  by_cases h : coord v ≤ -576
  · exact solved_tail (by omega) (fun _ _ _ => h)
  by_cases h' : coord v ≤ -247
  · cases he : v.kind with
    | coarse j =>
      exact solved_tail h' (fun l r hg => by rw [he] at hg; contradiction)
    | fine l r => exact hl v (by omega) (.inl ⟨l,r,he⟩)
  exact hl v (by omega) (.inr (by omega))

end Wits.Gaussian.Local.Chain.Envelope

end
end

-- V14ChainEarly 8419fe1b66dc8dc147059c0c660978f4913bd8fcb3b529e9776aecd51a88a792
section

noncomputable section
namespace Wits.Gaussian.Local.Chain.Envelope.Early
open Low Sites Charge Numbers Table Route Marked Location Cutoff
set_option maxHeartbeats 3000000
set_option maxRecDepth 1000

variable {x : ℤ} {d i : ℕ} {v : Vertex}

theorem source_at (hi : i ≤ 99) (hd : d ≤ 99) (hx : x = (i:ℤ) - 600) :
    pm i d = pointMass (x + d) := by
  rw [pm, pointMass]
  split
  · rw [if_neg (by rw [Numbers.window, Finset.mem_Icc]; omega)]
  · have hm := point_ok ⟨i+d-100,by omega⟩
    try dsimp only at hm
    rw [hm, centered_eq, centered, if_pos (by rw [Numbers.window, Finset.mem_Icc]; omega),
      show i+d-100-500+(500-(i+d-100)) = (x+d).natAbs by omega]

def columns (d : ℕ) := Finset.Icc (1:ℤ) (d:ℤ)

structure Computed (x : ℤ) (d : ℕ) (s : Totals) : Prop where
  m : s.m = ∑ k ∈ columns d, pointMass (x+k)
  t : (s.t : ℤ) = ∑ k ∈ columns d, k * (pointMass (x+k) : ℤ)
  u : s.u = ∑ k ∈ columns d, k.natAbs^2 * pointMass (x+k)
  e : s.e = ∑ k ∈ columns d, vertexTerm x (x+k)
  a : s.a = ∑ k ∈ columns d, extraCost x (x+k)

theorem computed (hi : i ≤ 99) (hd : d ≤ 99) (hx : x = (i:ℤ) - 600) :
    Computed x d (walk i d) := by
  induction d with
  | zero =>
    have h : columns 0 = ∅ := by ext k; rw [columns, Finset.mem_Icc]; simp; omega
    constructor <;> rw [h, Finset.sum_empty] <;> rfl
  | succ d ih =>
    have h := ih (by omega)
    have he : columns (d+1) = insert ((d+1:ℕ):ℤ) (columns d) := by
      ext k
      simp only [columns, Finset.mem_Icc, Finset.mem_insert]
      omega
    have hn : ((d+1:ℕ):ℤ) ∉ columns d := by rw [columns, Finset.mem_Icc]; omega
    have hp := source_at hi hd hx
    have hu : vertexTerm x (x + (d+1:ℕ)) = pointMass (x + (d+1:ℕ)) * ug (d+1) / 10^8 := by
      rw [vertexTerm, add_sub_cancel_left, Int.natAbs_natCast]
      rfl
    have ha : extraCost x (x + (d+1:ℕ)) = pointMass (x + (d+1:ℕ)) * ue (d+1) / 10^8 := by
      rw [extraCost, extraUnit, Table.reserve, add_sub_cancel_left, Int.natAbs_natCast]
      rfl
    constructor
    · simp only [walk, step, hp, he, Finset.sum_insert hn, h.m, add_comm]
    · rw [he, Finset.sum_insert hn]
      simp only [walk, step, hp, Nat.cast_add, Nat.cast_mul, h.t]
      rw [add_comm]
    · simp only [walk, step, hp, he, Finset.sum_insert hn, Int.natAbs_natCast, h.u, add_comm]
    · simp only [walk, step, hp, he, Finset.sum_insert hn, h.e, hu, add_comm]
    · simp only [walk, step, hp, he, Finset.sum_insert hn, h.a, ha, add_comm]

theorem restricted {A : Type} [AddCommMonoid A] (f : ℤ → A) (lo : ℤ)
    (hl : lo ≤ 0) (hf : ∀ j ≤ 0, f j = 0) (d : ℕ) :
    (∑ j ∈ Finset.Icc lo (d:ℤ), f j) = ∑ j ∈ columns d, f j := by
  symm
  apply Finset.sum_subset
  · intro j hj
    rw [columns, Finset.mem_Icc] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j hj hh
    rw [Finset.mem_Icc] at hj
    rw [columns, Finset.mem_Icc] at hh
    exact hf j (by omega)

theorem point_zero (hx : x ≤ -501) (k : ℤ) (hk : k ≤ 0) : pointMass (x+k) = 0 := by
  rw [pointMass, if_neg (by rw [Numbers.window, Finset.mem_Icc]; omega)]

theorem mass_computed {s : Totals} (hc : Computed x d s) (hx : x ≤ -501) (l : ℤ)
    (hl : l ≤ 0) :
    stateWeight x (-l) (d:ℤ) = s.m + corr s.m s.t s.u := by
  have hm := restricted (fun k => pointMass (x+k)) l hl (point_zero hx) d
  have ht := restricted (fun k => k * (pointMass (x+k) : ℤ)) l hl
    (fun k hk => by (try dsimp only); rw [point_zero hx k hk]; simp) d
  have hu := restricted (fun k => k.natAbs^2 * pointMass (x+k)) l hl
    (fun k hk => by (try dsimp only); rw [point_zero hx k hk, mul_zero]) d
  unfold stateWeight computeMass zMass zLinear zSquare origin
  rw [neg_neg, hm, ht, hu, ← hc.m, ← hc.t, ← hc.u, Int.natAbs_natCast]
  rfl

theorem covered_columns (hb : hi v = coord v + (d:ℤ)) (f : ℤ → ℕ)
    (hf : ∀ k ≤ 0, f (coord v + k) = 0) :
    (∑ k ∈ occupied v, f k) = ∑ k ∈ columns d, f (coord v + k) := by
  have hl : lo v - coord v ≤ 0 := by have := surrounding v; omega
  rw [← restricted _ _ hl hf]
  symm
  refine Finset.sum_bij (fun k _ => coord v + k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [occupied, Finset.mem_Icc]
    (try dsimp only)
    omega
  · intro k _ k' _ h
    (try dsimp only at h)
    omega
  · intro k hk
    rw [occupied, Finset.mem_Icc] at hk
    refine ⟨k - coord v, Finset.mem_Icc.mpr (by omega), ?_⟩
    try dsimp only
    omega
  · intros; rfl

theorem outer_columns {w : Totals} (hb : hi v = coord v + (d:ℤ)) (hd : d ≤ 99)
    (hc : Computed (coord v) d s) (ha : Computed (coord v) 99 w) :
    (∑ k ∈ fringe (beyondLast v) v, extraCost (coord v) k) = w.a - s.a := by
  have hsub : columns d ⊆ columns 99 := by
    intro j hj
    simp only [columns, Finset.mem_Icc] at hj ⊢
    omega
  have hs := Finset.sum_sdiff hsub (f := fun k => extraCost (coord v) (coord v+k))
  rw [← hc.a, ← ha.a] at hs
  have hm : (∑ k ∈ columns 99 \ columns d, extraCost (coord v) (coord v+k)) =
      ∑ k ∈ fringe (beyondLast v) v, extraCost (coord v) k := by
    have hx := upper_coord v
    refine Finset.sum_bij (fun k _ => coord v + k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [columns, Finset.mem_sdiff, Finset.mem_Icc] at hk
      rw [fringe, Finset.mem_filter, beyondLast, Finset.mem_Ioc, abs_le]
      (try dsimp only)
      omega
    · intro k _ k' _ h
      (try dsimp only at h)
      omega
    · intro k hk
      rw [fringe, Finset.mem_filter, beyondLast, Finset.mem_Ioc, abs_le] at hk
      refine ⟨k - coord v, ?_, ?_⟩
      · simp only [columns, Finset.mem_sdiff, Finset.mem_Icc]
        omega
      · try dsimp only
        omega
    · intros; rfl
  rw [hm] at hs
  omega

theorem all_mass (hb : hi v = coord v + (d:ℤ)) (hx : coord v ≤ -501)
    (hc : Computed (coord v) d s) :
    standard100 Numbers.window ≤ 35 * (s.m : ℤ) + standard100 (beyondLast v) := by
  have ho : standard100 (occupied v) = 35 * (s.m : ℤ) := by
    rw [standard100, ← Finset.mul_sum, ← Nat.cast_sum,
      covered_columns hb pointMass (point_zero hx), ← hc.m]
  rw [← ho]
  have hd : Disjoint (occupied v) (beyondLast v) := by
    rw [Finset.disjoint_left]
    intro k hk hh
    rw [occupied, Finset.mem_Icc] at hk
    rw [beyondLast, Finset.mem_Ioc] at hh
    omega
  have hsub : Numbers.window ⊆ occupied v ∪ beyondLast v := by
    intro k hk
    rw [Numbers.window, Finset.mem_Icc] at hk
    rw [Finset.mem_union, occupied, Finset.mem_Icc, beyondLast, Finset.mem_Ioc]
    have := surrounding v
    omega
  unfold standard100
  rw [← Finset.sum_union hd]
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro k _ _
  exact mul_nonneg (by decide) (Int.ofNat_nonneg _)

theorem prefix_solved (hx : coord v ≤ -501) :
    -100 * loss (coord v) ≤ left100 label v := by
  cases hv : v.kind with
  | coarse j =>
    exact solved_tail (by omega) (fun l r hg => by rw [hv] at hg; contradiction)
  | fine l r =>
    let d := r.val+38
    let i := v.coord.val
    have hi : i ≤ 99 := by unfold i; unfold coord at hx; omega
    have he : coord v = (i:ℤ)-600 := rfl
    have hb : Chain.hi v = coord v + (d:ℤ) := by
      rw [Chain.hi, hv, spaceR]
      unfold d
      omega
    have hd : d ≤ 88 := by unfold d; omega
    have hc := computed hi (show d ≤ 99 by omega) he
    have ha := computed hi (show 99 ≤ 99 by omega) he
    have hs := all_mass hb hx hc
    rw [standard_total] at hs
    have hp : vertexPay v = (walk i d).e := by
      have hm : vertexPay v = ∑ k ∈ occupied v, vertexTerm (coord v) k := by
        rw [vertexPay,hv,rowPrice,occupied,lo,Chain.hi,hv,spaceL,spaceR]
        rfl
      rw [hm, covered_columns hb _ (by
        intro k hk
        rw [vertexTerm, point_zero hx k hk, Route.pay, zero_mul, Nat.zero_div]), ← hc.e]
    have hq : massKey v = (walk i d).m + corr (walk i d).m (walk i d).t (walk i d).u := by
      have hm := mass_computed hc hx (-((l.val:ℤ)+38)) (by omega)
      rw [neg_neg] at hm
      rw [massKey, hv]
      convert hm using 2; grind
    have hf : closing v = standard100 (beyondLast v) +
        100 * (fee (walk i d) (walk i 99).a : ℤ) := by
      rw [closing, tail100, hv]
      simp only
      rw [endFee, hq, outer_columns hb (by omega) hc ha]
      rfl
    have hc' : loss (coord v) = (cap (i+1) : ℤ) := by
      rw [loss, show (coord v+601).toNat = i+1 by omega]
    have hh := label_pay v
    have hg := holds i d hi hd
    unfold stands at hg
    unfold left100
    omega

theorem reduced_checks (hl : ∀ v, -501 < coord v →
      ((∃ l r, v.kind = .fine l r) ∨ -247 < coord v) →
      -100 * loss (coord v) ≤ left100 label v)
    (hv : ∀ v, coord v ≤ 0 → 0 < vertexTarget v →
      vertexTarget v + (vertexPay v : ℤ) ≤ label v + label (mirror v))
    (hj : ∀ u v, legal u v → coord v - coord u < 200 → coord u + coord v ≤ 0 →
      label u + label (mirror v) < bothTargets u v →
      bothTargets u v ≤ label u + (shortFee u v : ℤ) + label (mirror v)) :
    IntegerChecks label := by
  refine reduced ?_ hv hj
  intro v _ h
  rcases le_or_gt (coord v) (-501) with hx|hx
  · exact prefix_solved hx
  · exact hl v hx h

end Wits.Gaussian.Local.Chain.Envelope.Early

end
end

-- V14ChainRedPair e13f81a4a39b738a4442425804650a5658876a96e6d5edb15b959a278d2a3240
section

noncomputable section
namespace Wits.Gaussian.Local.Chain.Envelope.Red
open Low Sites Charge Numbers Table Route Marked Location Cutoff
set_option maxHeartbeats 2800000
set_option maxRecDepth 1200

variable {u v : Vertex} {i j : Fin 19}

theorem regular_cap (v : Vertex) (j : Fin 19) (k : ℤ) :
    redCell v j k ≤ 35 * (pointMass k : ℤ) := by
  unfold redCell
  split
  · have hh := Nat.mul_le_mul_left (pointMass k)
      (min_le_right (dUnit (coord v) (16+j.val) k) 35000000)
    unfold lowNat Route.pay
    rw [show (10:ℕ)^8 = 100000000 by decide]
    omega
  · exact le_rfl

theorem rounded_cap (v : Vertex) (j : Fin 19) (k : ℤ) :
    redCell v j k ≤ 100 * (lowNat (coord v) (16+j.val) k : ℤ) + 100 := by
  unfold redCell
  split
  · omega
  · rename_i hp
    rw [abs_le] at hp
    rw [low_stop (by omega) (by omega) (by omega)]
    exact pay35 le_rfl _

def cells := Finset.Icc (-800:ℤ) 800

theorem clipped {U : Finset ℤ} (h : U ⊆ cells) (f : ℤ → ℤ) :
    (∑ k ∈ cells, if k ∈ U then f k else 0) = ∑ k ∈ U, f k := by
  rw [← Finset.sum_filter]
  have he : cells.filter (fun k => k ∈ U) = U := by
    ext k
    rw [Finset.mem_filter]
    exact ⟨fun hh => hh.2,fun hu => ⟨h hu,hu⟩⟩
  rw [he]

theorem full_mass : standard100 cells = standard100 Numbers.window := by
  symm
  apply Finset.sum_subset
  · intro k hk
    rw [Numbers.window, Finset.mem_Icc] at hk
    rw [cells, Finset.mem_Icc]
    omega
  · intro k _ hk
    rw [pointMass, if_neg hk, Nat.cast_zero, mul_zero]

def coin (u v : Vertex) (i j : Fin 19) (k : ℤ) :=
  min (lowNat (coord u) (16+i.val) k) (lowNat (coord v) (16+j.val) k)

theorem per_cell (u v : Vertex) (i j : Fin 19) (k : ℤ) :
    (if k ∈ beyondLast u then redCell u i k else 0) +
    (if k ∈ untilFirst v then redCell v j k else 0) ≤
    35 * (pointMass k : ℤ) +
    (if k ∈ betweenSet u v then 100 * (coin u v i j k : ℤ) + 100 else 0) := by
  have hg := regular_cap u i k
  have hh := regular_cap v j k
  have ha := rounded_cap u i k
  have hb := rounded_cap v j k
  have hboth : k ∈ beyondLast u → k ∈ untilFirst v → k ∈ betweenSet u v := by
    simp only [beyondLast,untilFirst,betweenSet,Finset.mem_Ioc,Finset.mem_Ico,Finset.mem_Ioo]
    omega
  rw [coin, Nat.cast_min]
  split_ifs <;> first | omega | tauto

theorem overlap (u v : Vertex) (i j : Fin 19) :
    (∑ k ∈ beyondLast u, redCell u i k) + (∑ k ∈ untilFirst v, redCell v j k) ≤
    standard100 Numbers.window + (100 * (twoD u v i j : ℤ) + (betweenSet u v).card * (100:ℤ)) := by
  have ha := lower_coord u
  have hb := upper_coord v
  have hc := surrounding u
  have hd := surrounding v
  have hl : beyondLast u ⊆ cells := by
    intro k hk
    rw [beyondLast,Finset.mem_Ioc] at hk
    rw [cells,Finset.mem_Icc]
    omega
  have hr : untilFirst v ⊆ cells := by
    intro k hk
    rw [untilFirst,Finset.mem_Ico] at hk
    rw [cells,Finset.mem_Icc]
    omega
  have hm : betweenSet u v ⊆ cells := by
    intro k hk
    rw [betweenSet,Finset.mem_Ioo] at hk
    rw [cells,Finset.mem_Icc]
    omega
  have h := Finset.sum_le_sum (s := cells) (fun k _ => per_cell u v i j k)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, clipped hl, clipped hr, clipped hm,
    ← standard100, full_mass, Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
    Finset.sum_const, nsmul_eq_mul] at h
  exact h

theorem red_value (hu : u.kind = .coarse i) (hv : v.kind = .coarse j)
    (hx : coord u ≤ 0) : bothTargets u v = target (coord v) := by
  have ng {w : Vertex} {k : Fin 19} (h : w.kind = .coarse k) : ¬green w := by
    rintro ⟨l,r,hg⟩
    rw [h] at hg
    contradiction
  have ha := ng hu
  have hb := ng (w := mirror v) (k := j) (by rw [kind_mirror,hv]; rfl)
  simp only [bothTargets,edgeTarget,gate,outerA,outerB,ha,hb,false_and,if_false,mirror_at,
    central,extended,target]
  split_ifs <;> omega

theorem red_join (hl : ∀ v, -100 * loss (coord v) ≤ left100 label v)
    (hu : u.kind = .coarse i) (hv : v.kind = .coarse j) (hx : coord u ≤ 0)
    (hs : coord v - coord u < 200) (hq : qualifies (coord u) (coord v)) :
    bothTargets u v ≤ label u + (shortFee u v : ℤ) + label (mirror v) := by
  rw [red_value hu hv hx]
  by_cases hy : -130 ≤ coord v
  · have hn := credit (lower_coord u) hx hy hq
    have ha := hl u
    have hb := hl (mirror v)
    unfold left100 at ha hb
    rw [mirror_at, ← end_reflect, mirror_twice] at hb
    have he : closing u + opening v ≤
        3499781991720 + (100 * (shortFee u v : ℤ) + (betweenSet u v).card * (100:ℤ)) := by
      have hm := overlap u v i j
      rw [standard_total] at hm
      rw [closing,opening,tail100,tail100,shortFee,hu,hv]
      exact hm
    have hc : (betweenSet u v).card ≤ 199 := by
      rw [betweenSet, Int.card_Ioo]
      have hh := surrounding u
      have hg := surrounding v
      omega
    omega
  · have ha := label_nonneg u
    have hb := label_nonneg (mirror v)
    rw [target, if_neg (by omega), if_neg hy]
    omega

structure Pending : Prop where
  endings : ∀ v, -501 < coord v → (green v ∨ -247 < coord v) →
    -100 * loss (coord v) ≤ left100 label v
  centers : ∀ v, coord v ≤ 0 → 0 < vertexTarget v →
    vertexTarget v + (vertexPay v : ℤ) ≤ label v + label (mirror v)
  edges : ∀ u v, legal u v → coord v - coord u < 200 → coord u + coord v ≤ 0 →
    (green u ∨ green v ∨ (coord v - coord u < 198 ∧ ¬qualifies (coord u) (coord v))) →
    label u + label (mirror v) < bothTargets u v →
    bothTargets u v ≤ label u + (shortFee u v : ℤ) + label (mirror v)

theorem all_endings (h : Pending) (v : Vertex) : -100 * loss (coord v) ≤ left100 label v := by
  rcases le_or_gt (coord v) (-501) with hx|hx
  · exact Early.prefix_solved hx
  rcases le_or_gt (coord v) (-247) with hy|hy
  · cases he : v.kind with
    | coarse j => exact solved_tail hy (fun l r hg => by rw [he] at hg; contradiction)
    | fine l r => exact h.endings v hx (.inl ⟨l,r,he⟩)
  exact h.endings v hx (.inr hy)

theorem reduced_checks (h : Pending) : IntegerChecks label := by
  apply complete
  refine ⟨all_endings h,h.centers,?_⟩
  intro u v he hs hc hp
  have hx : coord u ≤ 0 := by
    have hn := goes_up he
    unfold coord at hc ⊢
    omega
  cases hu : u.kind with
  | fine l r => exact h.edges u v he hs hc (.inl ⟨l,r,hu⟩) hp
  | coarse i =>
    cases hv : v.kind with
    | fine l r => exact h.edges u v he hs hc (.inr (.inl ⟨l,r,hv⟩)) hp
    | coarse j =>
      by_cases hq : qualifies (coord u) (coord v)
      · exact red_join (all_endings h) hu hv hx hs hq
      have hg : coord v - coord u < 198 :=
        lt_of_not_ge (fun hg => hq (almost_long (lower_coord u) hx hg))
      exact h.edges u v he hs hc (.inr (.inr ⟨hg,hq⟩)) hp

end Wits.Gaussian.Local.Chain.Envelope.Red

end
end

-- V14ChainWidth 772cbe8163f34928f144cb73c71525aa8abf3c46d5c1d5d12213de1da5f60d59
section

namespace Wits.Gaussian.Local.Chain.Envelope.Collar

set_option maxHeartbeats 16000000
set_option maxRecDepth 3000

def windows (both : Bool) (i : ℕ) : ℕ :=
  ((if both then 0x19532e660cc99a336674cf19f340684d11a434a698d39a83526acd61ad35c6bcd81b13666d0da9b636e6e0dc9ba3786f4df1bf380704e11c3388718e39c8392728e59cc39a738e79d13a474cea1d53ac75cec1d93b476cee1de3be780f09e23c6790f29e63ce7a0f49ea3d67b0f71ef3e07c4f91f33e87d4fb1f73f07e4fd1fb3f87f4ff1ff40080501203408815032074108250520a41683106a0e41e84108a124268510aa1642e8610ca1943486d0e21d43c87d1022144488d1222544a89913a284528a915a2c45a8b917a2f4608c5192334688d51b2374708e11ca3a4768f11ea3e47e9012024148490d2224548c91d23a4849292925a4c49a9352724f4a0945292534a69512aa564ae9612c2594b496d2e25d4ba9792fa604c2985312634c899532a664ce9a134a694d49ad3626d4da9b937a704e09c5392734e69d13aa764ec9dd3c2794f29e93da7c4f89f53f27e4fea0140a81504a0d41a8450aa154328750ea2144a89514a2d45a8c51aa354728f51ea4148291524a4949a93528a554aa9652ca5d4ba98532a654d29a536a6d4e29c53aa754f29f53ea81502a1542a89512a2546a8d522a454aa95532a654ea9d53aa8550aa554aaa554aa955aab558ab1562ad55aab5572ae55cabd57aaf560ac1582b1562ac5592b2564acd59ab3566ad15a2b456aad55aab556cad95b2b656eadd5bab756eae15c2b8570ae55cab9572ae55d2ba574ae95d2ba576aed5dabb576aed5e2bc578af15e2bc578af55eabd57aaf55eabd57aaf55f2be57caf95f2be57caf95f2bf57eafd5fabf57eafd5fabf57eafd5fabf580b01602c0580b01602c0580b01602c0580b01602c0580b0560ac1582b0560ac1582b0560ac1582b0560ac1582b0560ac1582b0560ac1582b0560ac1582b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2584b09612c2 else 0x19d33c67cd01a2346690d29a634e6a0d49ab3586b4d71af3606c4d91b336a6d8db9b83726e8dd9bc37a6f8e01c138470ce21c538c71ce41c939472ce69ce39e740e89d23a6750ea9d63ae760ec9da3b8774ef1df3c0784f11e33c8794f31e73d07a4f51eb3d87b8f79f03e27c8f99f43ea7d8fb9f83f27e8fd9fc3fa7f8ffa0040280901a0440a81903a0841282905a0c41a83907a0f420845092134288550b2174308650d21b4388750f21f44088110a2244689112a2644e8a114a2a4568b116a2e45c8bd182314648cd1a23546c8dd1c2394748e91da3c47a8f91fa4048290921a44488915232474909252524b49893526a4e49e94128a524a69512aa554ac95d2c2594b496d2e25c4ba9792fa604c298931a634c8995332674d09a534a6a4d69b136a6e4dc9bd382714e49cd39a744ea9d93ba784f09e53d27b4f89f53ea7e4fea0140a81504a0d4228450aa1943a88510a254528b516a3146a8e51ea3d48291524a4949a94528a554b29752ea614ca99534a6d4e29c53aa794f29f540a8150aa2544a8d522a454aa99532a7550aa154aa9554aad55aac558ab5572ae55eabd582b1562ac9592b3566ad15a2b556cad95bab7570ae15cab9574ae95dabb578af15eabd57caf95f2bf57eb01602c1582b05612c2586b0d61ac4588b1562ac558cb19632c758eb21642c8592b2564ac9594b29652cb596b2d662cc598b3166acd59ab35672ce59cb3967acf59eb3d682d05a0b41682d15a2b4568ad15a4b49692d25a4b4969ad35a6b4d69ad35a8b516a2d45a8b516a2d55aab556aad55aab556aad65acb596b2d65acb596b2d65acb596bad75aeb5d6bad75aeb5d6bad75aeb5d6c2d85b0b616c2d85b0b616c2d85b0b616c2d85b0b616c2d85b0b656cad95b2b656cad95b2b656cad95b2b656cad95b2b656cad95b2b656cad95b2b656cad95b2b656cad95b2b656cada5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da5b4b696d2da) >>> (11*i)) % 2048

def enlarged (both : Bool) (i : ℕ) : ℕ :=
  ((if both then 0x198332668cd99d33c67cd01a134468cd29a634e6a0d49aa3586b4d71af3606c4d91b336a6d8db9b83726e8dd9bc37c6fce01c138470ce21c538c71ce49ca396730e69ce39e740e89d23a6750eb1d73b0764ed1db3b8774ef1df3c0784f11e43ca798f39e83d27a8f59ec3da7b8f79f03e27c8f99f43ea7dcfc1f93f47ecfe1fd3fc7fd0020140480d01a0440a81903a0841282905a0c41a83907a1042284909a1442a8550b2174308650d21b4388750f21f4408851122244689112a2644e8a114a2a4568b116a2e45c8bd182314648cd1a23546c8dd1c2384728e91da3c47a8f91fa40480905212434889152324749092124a4a49693126a4e49c93d282514a494d2a2554aa9592ba584b29692d25b4b89752f25f4be98130a624c6991322654cc99d342694d29a935a6c4da9b53726f4e09c138a724e69d13a2754ec9dd3ba784f29e93da7b4f89f53f27e4fea0140281504a0d41a8450aa1943287510a2144a8a514a2d4628c51aa3947a8f520a4548a92524a4d4a29452aa594b297530a614ca99534a6d4da9c538a754ea9e53ea7d502a0542a85512a2546a91522a554aa99532a754eaa1542a9552aa9552ab556aad562ac55aab5572ae55eabd57ab0560ac558ab1564ac959ab3566ad15a2b456aad55aab656cadd5bab756eae15c2b8572ae55caba574ae95d2bb576aed5e2bc578af15eabd57aaf55f2be57caf95f2bf57eafd5fabf580b01602c0580b0560ac1582b0560ac2584b09612c2584b0d61ac3586b0d61ac3586b11622c4588b11622c4588b1162ac558ab1562ac558ab1562ac558cb19632c658cb19632c658cb19632c658cb1963ac758eb1d63ac758eb1d63ac758eb1d63ac758eb1d63ac758eb1d642c8590b21642c8590b21642c8590b21642c8590b21642c8590b21642c8590b21642c8590b21642c8590b21642c8590b21642c8590b21642c9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9592b2564ac9 else 0x19f340688d19a434a698d39a83526a8d61ad35c6bcd81b13646ccda1b536e6e0dc9ba3766f0de9be37e700e09c2388714e31c7390724e51cb398734e71cf3a0748e99d43aa758eb9d83b2768ed9dc3ba778ef9e03c278cf21e53cc79cf41e93d47acf61ed3dc7bcf81f13e47ccfa1f63ee7e0fc9fa3f67f0fe9fe3fe80100a0240681102a0640e82104a0941482d0620d41c83d0821142484d0a21542c85d0c21943486d0da1c43a8790fa2044288911a2444a89913a284528a915a2b4588b51722f4608c5192334688d51b2374708e11ca3a4768f11ea3e47e90120a424869112224548c91d2424949492d2624d49c93927a504a294929a544aa9592ba574b09652d25b4b89752f25f4be98130a624c699132a664ce99d342694d49ad3626d4da9b937a704e29c939a734e89d53b2774f09e53ca7a4f69f13ea7e4fc9fd40281504a0d41a8450aa1943a87510a254528b518a3146a8e51ea3d48291524a4d49a9452aa594b297530a654d29a536a714ea9d53ca7d4faa0542a89512a3548a9152aa654ea9d542a9552aa955aab558ab556aae55eabd582b1562ac959ab3568ad15aab656cadd5bab8572ae55d2ba576af15e2bd57aaf95f2bf57eb0160ac1584b0961ac3588b1162ac558cb1963ac758eb21642c9592b29652cb596b2d662cc59ab3566ace59cb3d67acf5a0b41682d15a2b49692d25a6b4d69ad45a8b516a2d55aab556b2d65acb596bad75aeb616c2d85b0b656cad95b2b656d2da5b4b696dadb5b6b6d6dadb5b8b716e2dc5b8b756eadd5bab756eade5bcb796f2de5bcb796f2df5beb7d6fadf5beb7d6fae05c0b81702e05c0b81702e05c0b8570ae15c2b8570ae15c2b8570ae15c2b85712e25c4b89712e25c4b89712e25c4b89712e25c4b89712e25c4b8d71ae35c6b8d71ae35c6b8d71ae35c6b8d71ae35c6b8d71ae35c6b8d71ae35c6b8d71ae35c6b8d71ae35c6b8d71ae35c6b8d722e45c8b91722e45c8b91722e45c8b91722e45c8b91722e45c8b91722e45c8b91722e45c8b91722e45c8b91722e45c8b91722e45c8b91722e45c8b91722e45c8b91722e45c8b91722e45c8b91722e45c8b91722e45c8b91722e45c8b91722e45c8b91722e45c8b91722e45c8b91722e45c8b91722e45c8b91722e45c8b91722e4) >>> (11*i)) % 2048

def debit (both : Bool) : ℕ := if both then 638304242 else 319152121

theorem cut : ∀ b : Bool, ∀ i : Fin 601,
    (windows b i.val ≤ 1201 ∧
      cap (i.val+1) + cap (windows b i.val) + 16800307992 + debit b + 200 ≤ 34997819917) ∧
    (enlarged b i.val ≤ 1201 ∧
      cap (i.val+1) + cap (enlarged b i.val) + 16699808326 + debit b + 200 ≤ 34997819917) := by
  decide +kernel

def funded (both : Bool) (x y : ℤ) :=
  -130 ≤ y ∧ (601-y).toNat ≤
    if -100 ≤ y then windows both (x+600).toNat else enlarged both (x+600).toNat

theorem credit {x y : ℤ} {both : Bool} (hl : -600 ≤ x) (hx : x ≤ 0) (h : funded both x y) :
    loss x + loss (-y) + farGoal x y + debit both + 200 ≤ 34997819917 := by
  have hc := cut both ⟨(x+600).toNat, by omega⟩
  try dsimp only at hc
  unfold loss farGoal
  rw [show (x+601).toNat = (x+600).toNat+1 by omega, show -y+601=601-y by omega]
  obtain ⟨hy, hh⟩ := h
  by_cases h1 : -100 ≤ y
  · rw [if_pos h1] at hh
    rw [if_pos (show x ≤ 100 ∧ -100 ≤ y by omega)]
    have := cap_mono hh hc.1.1
    omega
  · rw [if_neg h1] at hh
    rw [if_neg (show ¬(x ≤ 100 ∧ -100 ≤ y) by omega),
      if_pos (show x ≤ 130 ∧ -130 ≤ y by omega)]
    have := cap_mono hh hc.2.1
    omega

end Wits.Gaussian.Local.Chain.Envelope.Collar

end

-- V14ChainCollar d4ed77f1b7256adea0a1a685c5af75fdc741687c1a7535c28826a3ed0e19a6e5
section

noncomputable section
namespace Wits.Gaussian.Local.Chain.Envelope.Collar
open Low Sites Charge Numbers Table Route Marked Location Cutoff
set_option maxHeartbeats 12000000
set_option maxRecDepth 1100

variable {u v : Vertex}

/-- Indices of the first 89 cells on a side of the open gap. -/
def side (W : Finset ℤ) (x : ℤ) := W.filter (fun k => |k - x| ≤ 89)

theorem missed_right (h : 179 ≤ coord v - coord u) :
    (fringe (beyondLast u) u \ side (betweenSet u v) (coord u)).card ≤ 10 := by
  have ha := surrounding u
  have hb := surrounding v
  have hs : fringe (beyondLast u) u \ side (betweenSet u v) (coord u) ⊆
      Finset.Icc (coord u+90) (coord u+99) := by
    intro k hk
    simp only [fringe,beyondLast,side,betweenSet,Finset.mem_sdiff,Finset.mem_filter,
      Finset.mem_Ioc,Finset.mem_Ioo,abs_le] at hk
    rw [Finset.mem_Icc]
    omega
  apply (Finset.card_le_card hs).trans
  rw [Int.card_Icc]
  omega

theorem missed_left (h : 179 ≤ coord v - coord u) :
    (fringe (untilFirst v) v \ side (betweenSet u v) (coord v)).card ≤ 10 := by
  have ha := surrounding u
  have hb := surrounding v
  have hs : fringe (untilFirst v) v \ side (betweenSet u v) (coord v) ⊆
      Finset.Icc (coord v-99) (coord v-90) := by
    intro k hk
    simp only [fringe,untilFirst,side,betweenSet,Finset.mem_sdiff,Finset.mem_filter,
      Finset.mem_Ico,Finset.mem_Ioo,abs_le] at hk
    rw [Finset.mem_Icc]
    omega
  apply (Finset.card_le_card hs).trans
  rw [Int.card_Icc]
  omega

theorem extra_le (x k : ℤ) : extraCost x k * 100000000 ≤ pointMass k * 10000000 := by
  unfold extraCost Route.pay
  exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (min_le_left _ _))

theorem supplement_le {W S : Finset ℤ} {x : ℤ}
    (h : (S \ side W x).card ≤ 10) (p : ℕ) :
    endFee x S p ≤ (∑ k ∈ side W x, extraCost x k) + 319152120 := by
  have hb : (∑ k ∈ S \ side W x, extraCost x k) ≤ 319152120 := by
    have hc : ∀ k ∈ S \ side W x, extraCost x k ≤ 31915212 := by
      intro k _
      have hh := extra_le x k
      have := point_max k
      omega
    apply (Finset.sum_le_sum hc).trans
    rw [Finset.sum_const, smul_eq_mul]
    omega
  have hs := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := side W x))
    (f := extraCost x)
  have he : S \ (S ∩ side W x) = S \ side W x := by ext k; simp
  rw [he] at hs
  have hh : (∑ k ∈ S ∩ side W x, extraCost x k) ≤ ∑ k ∈ side W x, extraCost x k :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => Nat.zero_le _)
  unfold endFee Route.ending
  omega

theorem mixed_round (p c a : ℕ) :
    min (p * 1450000 / 10^8) a ≤ Route.mixed a c p + 1 := by
  have hh : p * 1450000 ≤ p * c + p * (1450000-c) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [Route.mixed, show (10:ℕ)^8 = 100000000 by decide]
  omega

theorem charge_grid : ∀ j : Fin 19, ∀ d : Fin 110,
    45000000 ≤ profileInt (16+j.val) (d.val+90) := by decide +kernel

theorem extra_absorbed (i k : ℤ) (j : Fin 19) (l : ℤ)
    (hlo : 90 ≤ (l-k).natAbs) (hhi : (l-k).natAbs < 200)
    (h : |l-i| ≤ 89) :
    lowNat k (16+j.val) l + extraCost i l ≤ highNat i k (16+j.val) l := by
  have hg := charge_grid j ⟨(l-k).natAbs-90,by omega⟩
  try dsimp only at hg
  rw [show (l-k).natAbs-90+90=(l-k).natAbs by omega] at hg
  have hx := extra_le i l
  rw [highNat, if_pos h, lowNat, dUnit, min_eq_right (by omega), min_eq_right hg]
  unfold Route.pay
  rw [show (10:ℕ)^8 = 100000000 by decide]
  omega

theorem mixed_end {W S : Finset ℤ} {x y : ℤ} (j : Fin 19) (p s : ℕ)
    (h : (S \ side W x).card ≤ 10)
    (hw : ∀ l ∈ W, |l-x| ≤ 89 → 90 ≤ (l-y).natAbs ∧ (l-y).natAbs < 200) :
    (∑ l ∈ W, lowNat y (16+j.val) l) + endFee x S p ≤
      mixedPrice W x y (16+j.val) s p + 319152121 := by
  have hm : (∑ l ∈ W, lowNat y (16+j.val) l) + (∑ k ∈ side W x, extraCost x k) ≤
      ∑ l ∈ W, highNat x y (16+j.val) l := by
    rw [side, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro l hl
    split
    · rename_i ha
      exact extra_absorbed x y j l (hw l hl ha).1 (hw l hl ha).2 ha
    · rw [add_zero]
      exact nat_charges _ _ _ _
  have hh := supplement_le h p
  have hb : endFee x S p ≤ p * 1450000 / 10^8 := min_le_left _ _
  have hr := mixed_round p (mixedEntry s (16+j.val))
    ((∑ l ∈ W, highNat x y (16+j.val) l)-(∑ l ∈ W, lowNat y (16+j.val) l))
  dsimp only [mixedPrice]
  omega

theorem green_end (h : 179 ≤ coord v - coord u) :
    (∑ k ∈ betweenSet u v, Route.pay (pointMass k) 35000000) +
      endFee (coord u) (fringe (beyondLast u) u) (massKey u) +
      endFee (coord v) (fringe (untilFirst v) v) (massKey v) ≤
    baseline (betweenSet u v) 45000000 + 638304240 := by
  have ha := supplement_le (missed_right h) (massKey u)
  have hb := supplement_le (missed_left h) (massKey v)
  have hh : (∑ k ∈ betweenSet u v, Route.pay (pointMass k) 35000000) +
      (∑ k ∈ side (betweenSet u v) (coord u), extraCost (coord u) k) +
      (∑ k ∈ side (betweenSet u v) (coord v), extraCost (coord v) k) ≤
      baseline (betweenSet u v) 45000000 := by
    rw [side, side, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, baseline, Route.pay]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 10^8)).mpr
    rw [zMass, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    have hx := extra_le (coord u) k
    have hy := extra_le (coord v) k
    rw [Route.pay, show (10:ℕ)^8 = 100000000 by decide]
    simp only [abs_le]
    clear ha hb
    generalize pointMass k = m at hx hy ⊢
    generalize extraCost (coord u) k = a at hx ⊢
    generalize extraCost (coord v) k = b at hy ⊢
    generalize coord u = cu at h ⊢
    generalize coord v = cv at h ⊢
    have hq := Nat.div_mul_le_self (m*35000000) 100000000
    generalize m*35000000/100000000 = q at hq ⊢
    split_ifs <;> grind
  omega

def cell (v : Vertex) (k : ℤ) : ℤ :=
  match v.kind with
  | .coarse j => redCell v j k
  | .fine _ _ => 35 * pointMass k

def piece (v : Vertex) (k : ℤ) : ℕ :=
  match v.kind with
  | .coarse j => lowNat (coord v) (16+j.val) k
  | .fine _ _ => Route.pay (pointMass k) 35000000

def extraBill (v : Vertex) (W : Finset ℤ) : ℕ :=
  match v.kind with
  | .coarse _ => 0
  | .fine _ _ => endFee (coord v) (fringe W v) (massKey v)

def penalty (v : Vertex) : ℕ :=
  match v.kind with
  | .coarse _ => 0
  | .fine _ _ => 319152121

theorem cell_cap (v : Vertex) (k : ℤ) :
    cell v k ≤ 35 * (pointMass k : ℤ) ∧ cell v k ≤ 100 * (piece v k : ℤ) + 100 := by
  rw [cell,piece]
  cases v.kind with
  | coarse j => exact ⟨Red.regular_cap _ _ _, Red.rounded_cap _ _ _⟩
  | fine _ _ => exact ⟨le_rfl, pay35 le_rfl _⟩

theorem actual_tail (v : Vertex) (W : Finset ℤ) :
    tail100 W v = (∑ k ∈ W, cell v k) + 100 * (extraBill v W : ℤ) := by
  unfold tail100 cell extraBill
  cases v.kind with
  | coarse j => simp only [Nat.cast_zero,mul_zero,add_zero]; rfl
  | fine l r => rfl

def overlapBill (u v : Vertex) : ℕ :=
  ∑ k ∈ betweenSet u v, min (piece u k) (piece v k)

theorem comparison (h : 179 ≤ coord v - coord u) (hs : coord v - coord u < 200) :
    overlapBill u v + extraBill u (beyondLast u) + extraBill v (untilFirst v) ≤
    shortFee u v + penalty u + penalty v := by
  have ha := surrounding u
  have hb := surrounding v
  cases hu : u.kind with
  | coarse i =>
    cases hv : v.kind with
    | coarse j =>
      rw [shortFee, extraBill, extraBill, penalty, penalty, hu, hv]
      simp only [overlapBill,twoD,piece,hu,hv]
      exact le_rfl
    | fine l r =>
      have hm := mixed_end i (massKey v) (coord v - coord u).toNat (y := coord u)
        (missed_left h) (by
          intro k hk hq
          rw [betweenSet, Finset.mem_Ioo] at hk
          rw [abs_le] at hq
          omega)
      have hp : overlapBill u v ≤ ∑ k ∈ betweenSet u v, lowNat (coord u) (16+i.val) k := by
        apply Finset.sum_le_sum
        intro k _
        rw [piece,hu]
        exact min_le_left _ _
      simp only [shortFee,dgFee,extraBill,penalty,hu,hv]
      omega
  | fine l r =>
    cases hv : v.kind with
    | coarse j =>
      have hm := mixed_end j (massKey u) (coord v - coord u).toNat (y := coord v)
        (missed_right h) (by
          intro k hk hq
          rw [betweenSet, Finset.mem_Ioo] at hk
          rw [abs_le] at hq
          omega)
      have hp : overlapBill u v ≤ ∑ k ∈ betweenSet u v, lowNat (coord v) (16+j.val) k := by
        apply Finset.sum_le_sum
        intro k _
        simp only [piece,hv]
        exact min_le_right _ _
      simp only [shortFee,gdFee,extraBill,penalty,hu,hv]
      omega
    | fine p q =>
      have hm := green_end h
      simp only [shortFee,extraBill,penalty,hu,hv,overlapBill,piece,min_self]
      omega

end Wits.Gaussian.Local.Chain.Envelope.Collar

end
end

-- V14ChainBalance 6d065aca14a3db503b39699b37e959ec406ae434fa383f16ee0e3b5397808637
section

noncomputable section
namespace Wits.Gaussian.Local.Chain.Envelope.Collar
open Low Sites Charge Numbers Table Route Marked Location Cutoff
set_option maxHeartbeats 3400000
set_option maxRecDepth 1300

variable {u v : Vertex}

theorem per_cell (u v : Vertex) (k : ℤ) :
    (if k ∈ beyondLast u then cell u k else 0) +
    (if k ∈ untilFirst v then cell v k else 0) ≤
    35 * (pointMass k : ℤ) +
    (if k ∈ betweenSet u v then 100 * ((min (piece u k) (piece v k) : ℕ) : ℤ) + 100 else 0) := by
  have ha := cell_cap u k
  have hb := cell_cap v k
  have hboth : k ∈ beyondLast u → k ∈ untilFirst v → k ∈ betweenSet u v := by
    simp only [beyondLast,untilFirst,betweenSet,Finset.mem_Ioc,Finset.mem_Ico,Finset.mem_Ioo]
    omega
  rw [Nat.cast_min]
  split_ifs <;> first | omega | tauto

theorem gap_bound (u v : Vertex) :
    (∑ k ∈ beyondLast u, cell u k) + (∑ k ∈ untilFirst v, cell v k) ≤
    standard100 Numbers.window + (100 * (overlapBill u v : ℤ) + (betweenSet u v).card * (100:ℤ)) := by
  have ha := lower_coord u
  have hb := upper_coord v
  have hc := surrounding u
  have hd := surrounding v
  have hl : beyondLast u ⊆ Red.cells := by
    intro k hk
    rw [beyondLast,Finset.mem_Ioc] at hk
    rw [Red.cells,Finset.mem_Icc]
    omega
  have hr : untilFirst v ⊆ Red.cells := by
    intro k hk
    rw [untilFirst,Finset.mem_Ico] at hk
    rw [Red.cells,Finset.mem_Icc]
    omega
  have hm : betweenSet u v ⊆ Red.cells := by
    intro k hk
    rw [betweenSet,Finset.mem_Ioo] at hk
    rw [Red.cells,Finset.mem_Icc]
    omega
  have h := Finset.sum_le_sum (s := Red.cells) (fun k _ => per_cell u v k)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Red.clipped hl, Red.clipped hr,
    Red.clipped hm, ← standard100, Red.full_mass, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Nat.cast_sum, Finset.sum_const, nsmul_eq_mul] at h
  exact h

def full (u v : Vertex) : Bool :=
  match u.kind,v.kind with
  | .fine _ _, .fine _ _ => true
  | _, _ => false

theorem penalty_le (u v : Vertex) : penalty u + penalty v ≤ debit (full u v) := by
  unfold penalty full
  cases u.kind <;> cases v.kind <;> norm_num [debit]

theorem offset (h : 179 ≤ coord v - coord u) (hs : coord v - coord u < 200) :
    closing u + opening v ≤ 3499781991720 +
      100 * ((shortFee u v : ℤ) + debit (full u v) + 200) := by
  have hc : (betweenSet u v).card ≤ 199 := by
    rw [betweenSet, Int.card_Ioo]
    have hh := surrounding u
    have hg := surrounding v
    omega
  have hg := gap_bound u v
  rw [standard_total] at hg
  have hp := penalty_le u v
  have hm := comparison h hs
  rw [closing, opening, actual_tail, actual_tail]
  omega

theorem long_gate (W : Marked.Band) (k : ℤ) (h : 179 ≤ coord v - coord u)
    (hi : W.i + 1 < 179) (hU : (W.U : ℤ) ≤ k) (hV : (W.V : ℤ) ≤ k)
    (ho : (W.other : ℤ) ≤ k) :
    gate W u v ≤ if coord u ≤ W.span ∧ -W.span ≤ coord v then k else 0 := by
  unfold gate
  split
  · split
    · rw [Marked.Band.floor, if_neg (by omega), if_neg (by omega)]
      split
      · simpa using hU
      split
      · simpa using hV
      · simp only [Int.floor_zero]
        omega
    · exact ho
  · exact le_rfl

theorem long_edge (h : 179 ≤ coord v - coord u) : edgeTarget u v ≤ farGoal (coord u) (coord v) := by
  have ha := long_gate central 16800307992 h (by decide) (by decide) (by decide) (by decide)
  have hb := long_gate extended 16699808326 h (by decide) (by decide) (by decide) (by decide)
  change gate central u v ≤ (if coord u ≤ 100 ∧ -100 ≤ coord v then 16800307992 else 0) at ha
  change gate extended u v ≤ (if coord u ≤ 130 ∧ -130 ≤ coord v then 16699808326 else 0) at hb
  have hm : outerA u v = 0 := by unfold outerA; split <;> omega
  have hn : outerB u v = 0 := by unfold outerB; split <;> omega
  rw [edgeTarget, hm, hn]
  unfold farGoal
  split_ifs at * <;> omega

theorem either_edge (h : 179 ≤ coord v - coord u) :
    bothTargets u v ≤ farGoal (coord u) (coord v) := by
  apply max_le (long_edge h)
  have hh := long_edge (u := mirror v) (v := mirror u) (by rw [mirror_at,mirror_at]; omega)
  rw [mirror_at,mirror_at] at hh
  apply hh.trans
  unfold farGoal
  split_ifs <;> omega

theorem funded_join (hl : ∀ v, -100 * loss (coord v) ≤ left100 label v)
    (h : 179 ≤ coord v - coord u) (hs : coord v - coord u < 200)
    (hc : coord u + coord v ≤ 0) (hf : funded (full u v) (coord u) (coord v)) :
    bothTargets u v ≤ label u + (shortFee u v : ℤ) + label (mirror v) := by
  have hh := credit (lower_coord u) (show coord u ≤ 0 by omega) hf
  have ha := hl u
  have hb := hl (mirror v)
  unfold left100 at ha hb
  rw [mirror_at, ← end_reflect, mirror_twice] at hb
  have ht := either_edge h
  have hm := offset h hs
  omega

/-- The reduced finite obligations for the path-label certificate. -/
structure Checks : Prop where
  endings : ∀ v, -501 < coord v → (green v ∨ -247 < coord v) →
    -100 * loss (coord v) ≤ left100 label v
  centers : ∀ v, coord v ≤ 0 → 0 < vertexTarget v →
    vertexTarget v + (vertexPay v : ℤ) ≤ label v + label (mirror v)
  edges : ∀ u v, legal u v → coord v - coord u < 200 → coord u + coord v ≤ 0 →
    (green u ∨ green v ∨ (coord v - coord u < 198 ∧ ¬Red.qualifies (coord u) (coord v))) →
    (coord v - coord u < 179 ∨ ¬funded (full u v) (coord u) (coord v)) →
    label u + label (mirror v) < bothTargets u v →
    bothTargets u v ≤ label u + (shortFee u v : ℤ) + label (mirror v)

theorem certificate (h : Checks) : IntegerChecks label := by
  have hl (v : Vertex) : -100 * loss (coord v) ≤ left100 label v := by
    rcases le_or_gt (coord v) (-501) with hx|hx
    · exact Early.prefix_solved hx
    rcases le_or_gt (coord v) (-247) with hy|hy
    · cases he : v.kind with
      | coarse j => exact solved_tail hy (fun l r hg => by rw [he] at hg; contradiction)
      | fine l r => exact h.endings v hx (.inl ⟨l,r,he⟩)
    exact h.endings v hx (.inr hy)
  apply Red.reduced_checks
  refine ⟨h.endings,h.centers,?_⟩
  intro u v he hs hc hr hp
  rcases lt_or_ge (coord v - coord u) 179 with hq|hq
  · exact h.edges u v he hs hc hr (.inl hq) hp
  by_cases hf : funded (full u v) (coord u) (coord v)
  · exact funded_join hl hq hs hc hf
  · exact h.edges u v he hs hc hr (.inr hf) hp

end Wits.Gaussian.Local.Chain.Envelope.Collar

end
end

-- V14GeoConclusion 7d52c8e96af3bd7e553816c3d65a1697c3796e1dfe622dcea4adbe4083ed1605
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Location Marked

theorem located_checked (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hh : Chain.Envelope.Collar.Checks) :
    Located (R (p.fit T)) ∧ Count (R (p.fit T)) ∧ Locations (R (p.fit T)) := by
  obtain ⟨hl,_,S,hs,hn,_,hr⟩ := Chain.clustered_checked ht hp
    (by rw [hk]; norm_num) (Chain.Envelope.Collar.certificate hh) (Wits.Gaussian.V14.Red.classical_upper hk hp)
  exact ⟨hl,count hs hn,location hl hs hr⟩

theorem central_checked (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hh : Chain.Envelope.Collar.Checks) (ha : Neighbors (R (p.fit T)) a b) (hm : Meets a b 4) :
    SingleSwitch (R (p.fit T)) a b ∧ FullSwitch (R (p.fit T)) a b :=
  inner ht (located_checked ht hk hp hh).2.2 ha hm.1 hm.2

theorem branches_checked (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hh : Chain.Envelope.Collar.Checks) (hn : ∀ U ∈ p.canonical, Numerical p U) :
    Count (R (p.fit T)) ∧ Side (R (p.fit T)) T ∧
    ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧ Side (fun x => R (p.fit T) (-x)) U := by
  exact ⟨(located_checked ht hk hp hh).2.1,both ht (by rw [hk]; norm_num)
    (fun _ hu => (located_checked hu hk hp hh).2.2) hn⟩

end Wits.Gaussian.V14.Geo

end
end

-- V14PacketLocations 5c153720c7afa791cc914adf8a4ff3ba629b0299aea0a8dd70f5c128f86d9211
section
open MeasureTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.PacketEstimate
open Parameters Local Local.Low Local.Scatter Local.Scatter.Narrow Trace TableBound
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ}
variable {p : Parameters} {T f : ℝ → ℝ} {a b d e k l m n r t u v w x y z : ℝ}

open Geo

theorem of_locations (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hc : InteriorList (R (p.fit T))) (hs : ∀ U ∈ p.canonical, Locations (R (p.fit U)))
    (hn : ∀ U ∈ p.canonical, Numerical p U) :
    MainAndOuter (R (p.fit T)) T ∧
      ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧
        MainAndOuter (R (p.fit U)) U := by
  obtain ⟨U,hu,hw,he⟩ := reflected ht
  have hb := two_sided ht hu hp hk hc (funext he) (right_side ht hk (hs T ht) (hn T ht))
    (right_side hu hk (hs U hu) (hn U hu))
  exact ⟨hb.1,U,hu,hw,hb.2⟩

theorem E12_from_E4_checks (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hh : Local.Chain.Envelope.Collar.Checks) (hn : ∀ U ∈ p.canonical, Numerical p U) :
    MainAndOuter (R (p.fit T)) T ∧
      ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧
        MainAndOuter (R (p.fit U)) U := by
  obtain ⟨C,hC,_⟩ := (located_checked ht hk hp hh).2.1
  exact of_locations ht hp (by rw [hk];norm_num) ⟨C,hC⟩
    (fun _ hu => (located_checked hu hk hp hh).2.2) hn
end Wits.Gaussian.V14.PacketEstimate

end
end

-- V14GeoTables 2886ffc94f96986a23e9abd9111479137bd0f38b447e7bea80a13af44d47439e
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Location

def columnsA (i : ℤ) := (i:ℝ) ∈ Icc (40:ℝ) 113
def columnsQ (j : ℤ) := (j:ℝ) ∈ Icc (60:ℝ) 167
def columnsDV (α k : ℤ) := (α:ℝ) ∈ Icc (-120:ℝ) 199 ∧ (k:ℝ) ∈ Icc (0:ℝ) 95

structure RealTables (p : Parameters) (F : ℤ → ℤ → ℕ → ℝ) : Prop where
  rows : ∀ α k, columnsDV α k → Flight α k (F α k)
  cut : ∀ i, columnsA i → 0.0220 ≤ tableDelta p i 167 cutValues 0
  far : ∀ i j, columnsA i → columnsQ j → 0.0150 ≤ tableDelta p i j (farValues j) 0
  bad : ∀ i j α k, columnsA i → columnsQ j → columnsDV α k → retained j α k →
    excluded j α k → ∃ N : ℝ, 0 < N ∧
      0.0035 ≤ tableDelta p i j (F α k) (press p i j α k N)

variable {F : ℤ → ℤ → ℕ → ℝ}

theorem numerical_from_tables (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (h : RealTables p F) : Numerical p T := by
  intro b a r hb _ _ hn hx
  have hK : p.k^2=0.04 := by rw [hk];norm_num
  have hw := windows ht hK hb.1 hn.1 hb.2.1 hn.2.1 hn.2.2.1.le hn.2.2.2.le hx
  have hs := split ht hK hb.1 hb.2.1 hn
  have hf := known_future ht hK hb.2.1 hn.2.1 hx
  constructor
  · intro i hi he
    refine (h.cut i hi.1).trans (table_upper ht hk hp hw hs hi (by norm_num)
      ?_ (fun n _ => cut_rows hf he n) (cap_nonneg ht r))
    constructor <;> linarith
  · intro u ho i j α k hi hc hr he
    have hd : columnsDV α k := ⟨hc.2.1,hc.2.2.1⟩
    obtain ⟨N,hN,hg⟩ := h.bad i j α k hi.1 hc.1 hd hr he
    exact hg.trans (table_upper ht hk hp hw hs hi hc.1 hc.2.2.2.1
      (exit_rows hf ho hc (h.rows α k hd)) (exit_gain ht hp hK hx hw ho hi hc hN))
  intro i j hi hj hr he
  exact (h.far i j hi.1 hj).trans (table_upper ht hk hp hw hs hi hj hr
    (fun n _ => far_rows he hr n) (cap_nonneg ht r))

theorem branches_from_tables (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hh : Chain.Envelope.Collar.Checks) (hn : RealTables p F) :
    Count (R (p.fit T)) ∧ Side (R (p.fit T)) T ∧
    ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧ Side (fun x => R (p.fit T) (-x)) U :=
  branches_checked ht hk hp hh (fun _ hu => numerical_from_tables hu hk hp hn)

end Wits.Gaussian.V14.Geo

end
end

-- V14PacketTables b97701128cc465b76c4f41d9d910dbc6970b6157f586d5687d8429f2b2491222
section
open MeasureTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.PacketEstimate
open Parameters Local Local.Low Local.Scatter Local.Scatter.Narrow Trace TableBound
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ}
variable {p : Parameters} {T f : ℝ → ℝ} {a b d e k l m n r t u v w x y z : ℝ}

open Geo

theorem E12_from_tables {F : ℤ → ℤ → ℕ → ℝ}
    (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hh : Local.Chain.Envelope.Collar.Checks) (hn : RealTables p F) :
    MainAndOuter (R (p.fit T)) T ∧
      ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧
        MainAndOuter (R (p.fit U)) U :=
  E12_from_E4_checks ht hk hp hh (fun _ hu => numerical_from_tables hu hk hp hn)
end Wits.Gaussian.V14.PacketEstimate

end
end

-- V14ChainCandidate 60cbb9b7878e74ad230c6f63c304f88b338668e62eb4e0ff514a1db7e301dd58
section

noncomputable section
namespace Wits.Gaussian.Local.Chain.Envelope.Boxes
open Low Sites Charge Numbers Table Route Marked Location Cutoff
set_option maxHeartbeats 1300000

variable {D : Vertex → ℤ} {u v : Vertex} {goal r s : ℤ}

end Wits.Gaussian.Local.Chain.Envelope.Boxes

end
end

-- V14FitPathIncoming dac865b8af68b240cf14ee19e06c8c96c54ba9b8612da7ff16ade5ca51ec5343
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2400000
set_option Elab.async false

def greenAt (i : Fin 1201) (l r : Fin 51) : Vertex := ⟨i,.fine l r⟩
def incoming (i : Fin 1201) (l r : Fin 51) :=
  label (greenAt i l r) - (vertexPay (greenAt i l r):ℤ)

variable {i : Fin 1201} {l a b : Fin 51} {u v w : Vertex}

theorem at_mass (h : a ≤ b) : massKey (greenAt i l a) ≤ massKey (greenAt i l b) := by
  simp only [greenAt,massKey]
  exact state_mono le_rfl (by omega) _

theorem at_open (h : a ≤ b) : opening (greenAt i l a) ≤ opening (greenAt i l b) := by
  have hm := at_mass (i:=i) (l:=l) h
  simp only [opening,tail100,greenAt,endFee]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr
    (ending_mono _ hm)) (by decide))

theorem at_edge (u : Vertex) (i : Fin 1201) (l a b : Fin 51) :
    legal u (greenAt i l b) ↔ legal u (greenAt i l a) := by
  unfold legal
  cases hk : u.kind <;> rfl

theorem at_fee (u : Vertex) (h : a ≤ b) :
    shortFee u (greenAt i l a) ≤ shortFee u (greenAt i l b) := by
  have hh : incomingGroup (greenAt i l a) (greenAt i l b) := ⟨rfl,rfl⟩
  rw [← fee_at_key,← fee_at_key,grouped_fee (show grouped u u from ⟨rfl,rfl⟩) hh]
  exact rising_fee _ _ le_rfl (at_mass h)

theorem incoming_le {z : ℤ} (hp : shortProgram.Path v z)
    (hx : coord w = coord v) (ho : opening w ≤ opening v)
    (he : ∀ u, legal u v → legal u w) (hf : ∀ u, shortFee u w ≤ shortFee u v) :
    label w - (vertexPay w:ℤ) ≤ z - (vertexPay v:ℤ) := by
  cases hp with
  | start v =>
    have h := label_right w
    change label w - (vertexPay w:ℤ) ≤ (vertexPay v:ℤ) +
      (opening v / 100 - Envelope.loss (coord v - 200)) - vertexPay v
    unfold right100 redCost at h
    rw [hx] at h
    omega
  | @step u v z hu hl =>
    have hd : label u ≤ z := csInf_le (prefix_bounded u) hu
    have hg := label_step (he u hl.1) (by rw [hx]; exact hl.2)
    have hm := hf u
    change label w - (vertexPay w:ℤ) ≤ (vertexPay v:ℤ) + (z + shortFee u v) - vertexPay v
    omega

/-- Prefix monotonicity before the terminal vertex, for the actual optimized
    Bellman label including long-jump reserves and all allowed short edges. -/
theorem incoming_rises (i : Fin 1201) (l : Fin 51) : Monotone (incoming i l) := by
  intro a b h
  exact incoming_le (optimal _) rfl (at_open h) (fun u => (at_edge u i l a b).mp)
    (fun u => at_fee u h)

end Wits.Gaussian.V14.FitPath

end
end

-- V14FitPathRaw 16a34c56714780e43e920b9ea51f6860cd4af7da3339b2a81125e994eab66944
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Table Local.Route Local.Numbers
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false

def run (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => run f n + f n

theorem run_eq (f : ℕ → ℕ) (n : ℕ) : (∑ i ∈ Finset.range n, f i) = run f n := by
  induction n with
  | zero => simp [run]
  | succ n ih => rw [run,Finset.sum_range_succ,ih]

def dist (i j : ℕ) := i-j+(j-i)
def pw (k : ℕ) := if dist k 600 ≤ 500 then massInt (dist k 600) else 0
def block (i l r : ℕ) (w : ℕ → ℕ) :=
  run (fun j => w j * pw (i+j-l)) (l+r+1)
def nAt (i l r : ℕ) := block i l r (fun _ => 1)
def linAt (i l r : ℕ) := block i l r id
def tAt (i l r : ℕ) := dist (linAt i l r) (l*nAt i l r)
def uAt (i l r : ℕ) := block i l r (fun j => dist j l ^2)
def massAt (i l r : ℕ) :=
  nAt i l r + delta (nAt i l r) (tAt i l r) (uAt i l r)
def priceAt (i l r : ℕ) :=
  run (fun j => pay (pw (i+j-l)) (unitG (dist j l))) (l+r+1)
def shell (a b : ℕ) := run (fun j => pw (a+j)) (b+1-a)
def debit (a b k r : ℕ) :=
  run (fun j => pay (pw (a+j)) (min (profileInt r (dist (a+j) k)) 35000000)) (b+1-a)
def charged (a b i k r : ℕ) :=
  run (fun j => pay (pw (a+j)) (min (profileInt r (dist (a+j) k))
    (if dist (a+j) i ≤ 89 then 45000000 else 35000000))) (b+1-a)

end Wits.Gaussian.V14.FitPath

end
end

-- V14FitPathIncrement 07a7501b8fa02f53a37a042a19d0746b2f23586272fb8a9eb5c1a2e4a649103d
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2500000
set_option Elab.async false

theorem inserted_mass (S : Finset ℤ) (N : ℤ → ℕ) {j : ℤ}
    (hj : j ∉ S) (hj' : |j| ≤ 88) :
    computeMass S N + N j ≤ computeMass (insert j S) N ∧
    100*computeMass (insert j S) N < 100*computeMass S N + 104*N j + 100 := by
  have hi := exact_mass (insert j S) N
  have hs := exact_mass S N
  have hu := Sites.added_mono (Finset.subset_insert j S) (N:=weights N) (fun i _ => weight_pos_raw N i)
  have ht := Int.floor_mono (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 480/10^8))
  have hm := (Int.cast_le (R:=ℝ)).mpr ht
  rw [Sites.multiplier,Sites.count,Finset.sum_insert hj] at hi
  rw [Sites.multiplier,Sites.count] at hs
  have hw : weights N j = (N j:ℝ) := rfl
  rw [hw] at hi
  constructor
  · apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_add]
    linarith only [hi,hs,hm]
  obtain ⟨v,hv,he⟩ := (Sites.optimum_shift S (N:=weights N) (fun i _ => weight_pos_raw N i)).2
  have hh := (Sites.optimum_shift (insert j S) (N:=weights N)
    (fun i _ => weight_pos_raw N i)).1 v hv
  rw [Sites.dispCost, Finset.sum_insert hj, hw, ← Sites.dispCost, ← he] at hh
  have hv' : |(j:ℝ)+v| ≤ 89 :=
    (abs_add_le _ _).trans (add_le_add (by exact_mod_cast hj' : |(j:ℝ)| ≤ 88) hv |>.trans (by norm_num))
  have hv'' := pow_le_pow_left₀ (abs_nonneg _) hv' 2
  rw [sq_abs] at hv''
  have hpos := Nat.cast_nonneg (α:=ℝ) (N j)
  have hmul := mul_le_mul_of_nonneg_right hv'' hpos
  have hfl := Int.floor_le (480/(10:ℝ)^8 * Sites.added (insert j S) (weights N))
  have hfr := Int.lt_floor_add_one (480/(10:ℝ)^8 * Sites.added S (weights N))
  apply (Nat.cast_lt (α:=ℝ)).mp
  push_cast
  linarith only [hi,hs,hh,hmul,hfl,hfr,hpos]

theorem large_point : ∀ i : Fin 501, 100000 ≤ Local.Numbers.massInt i.val := by decide +kernel

theorem point_or_zero (x : ℤ) : pointMass x = 0 ∨ 100000 ≤ pointMass x := by
  unfold pointMass
  split
  next hx =>
    rw [Numbers.window,Finset.mem_Icc] at hx
    exact .inr (large_point ⟨x.natAbs,by omega⟩)
  exact .inl rfl

variable {i : Fin 1201} {l a b : Fin 51}

theorem increment (he : b.val = a.val+1) :
    let x := coord (greenAt i l b)
    let t := pointMass (x + ((b.val:ℤ)+38))
    let m := massKey (greenAt i l a)
    let n := massKey (greenAt i l b)
    m+t ≤ n ∧ 100*n < 100*m+104*t+100 := by
  dsimp only [greenAt,massKey]
  let j := (b.val:ℤ)+38
  let A := Finset.Icc (-((l.val:ℤ)+38)) ((a.val:ℤ)+38)
  have hh : j ∉ A := by rw [Finset.mem_Icc]; unfold j; omega
  have hj : |j| ≤ 88 := by rw [abs_le]; unfold j; omega
  have hs : Finset.Icc (-((l.val:ℤ)+38)) j = insert j A := by
    ext k
    simp only [A,Finset.mem_Icc,Finset.mem_insert]
    unfold j
    omega
  unfold stateWeight
  rw [hs]
  exact inserted_mass A _ hh hj

end Wits.Gaussian.V14.FitPath

end
end

-- V14FitPathTurns e8e52b6d5136108d0febf43ff0edea9437a5af3186b6ca4971c94db468ff879d
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 1700000
set_option Elab.async false

def capCost (m : ℕ) := m*1450000/10^8

theorem effort_grid : ∀ b : Fin 51,
    (b.val ≤ 35 → unitG (b.val+38) ≤ 32733612) ∧
    (35 < b.val → 33635741 ≤ unitG (b.val+38)) ∧
    (b.val ≤ 47 → unitG (b.val+38) ≤ 44365846) ∧
    (47 < b.val → 45414594 ≤ unitG (b.val+38)) := by decide +kernel

theorem extra_grid : ∀ b : Fin 51,
    min 10000000 (400*(520-4*(b.val+38+1))*(520-4*(b.val+38+1))) = 10000000 :=
  by decide +kernel

variable {t m n : ℕ}

theorem cap_debit (b : Fin 51) (ho : t = 0 ∨ 100000 ≤ t)
    (hl : m+t ≤ n) (hu : 100*n < 100*m + 104*t + 100) :
    (b.val ≤ 35 → 100*(pay t (unitG (b.val+38))+capCost n) ≤ 35*t + 100*capCost m) ∧
    (35 < b.val → 35*t + 100*capCost m ≤ 100*(pay t (unitG (b.val+38))+capCost n)) := by
  obtain ⟨hx,hy,_⟩ := effort_grid b
  unfold pay capCost
  rcases ho with rfl | ho
  · rw [show n = m by omega];simp
  constructor
  · intro h
    have hh : _ / 10^8 ≤ _ / 10^8 := Nat.div_le_div_right (Nat.mul_le_mul_left t (hx h))
    omega
  intro h
  have hh : _ / 10^8 ≤ _ / 10^8 := Nat.div_le_div_right (Nat.mul_le_mul_left t (hy h))
  omega

theorem guard_debit (b : Fin 51) (ho : t = 0 ∨ 100000 ≤ t) :
    (b.val ≤ 47 → 100*pay t (unitG (b.val+38)) ≤ 35*t + 100*pay t 10000000) ∧
    (47 < b.val → 35*t + 100*pay t 10000000 ≤ 100*pay t (unitG (b.val+38))) := by
  obtain ⟨_,_,hx,hy⟩ := effort_grid b
  unfold pay
  rcases ho with rfl | ho
  · simp
  constructor
  · intro h
    have hh : _ / 10^8 ≤ _ / 10^8 := Nat.div_le_div_right (Nat.mul_le_mul_left t (hx h))
    omega
  intro h
  have hh : _ / 10^8 ≤ _ / 10^8 := Nat.div_le_div_right (Nat.mul_le_mul_left t (hy h))
  omega

end Wits.Gaussian.V14.FitPath

end
end

-- V14FitPathTerminal 81a4b8df43da87ec6c0d31d9660ecf4cb98bd717f2055090473a979cc3bbeeca
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2400000
set_option Elab.async false

def rawFinish (v : Vertex) : ℤ :=
  100 * (vertexPay v:ℤ) + standard100 (beyondLast v)
def toll (v : Vertex) := ∑ j ∈ fringe (beyondLast v) v, extraCost (coord v) j
def cappedFinish (i : Fin 1201) (l r : Fin 51) :=
  let v := greenAt i l r
  rawFinish v + 100 * (capCost (massKey v):ℤ)
def guardedFinish (i : Fin 1201) (l r : Fin 51) :=
  let v := greenAt i l r
  rawFinish v + 100 * (toll v:ℤ)

variable {i : Fin 1201} {l a b : Fin 51}

theorem terminal_price (i : Fin 1201) (l a : Fin 51) :
    100*label (greenAt i l a) + closing (greenAt i l a) =
      100*incoming i l a + min (cappedFinish i l a) (guardedFinish i l a) := by
  simp only [incoming,cappedFinish,guardedFinish,rawFinish,toll,capCost,closing,tail100,
    greenAt,endFee,ending,Nat.cast_min]
  omega

theorem next_vertex (he : b.val = a.val+1) :
    let x := coord (greenAt i l b)
    let j := x + ((b.val:ℤ)+38)
    let t := pointMass j
    let p := greenAt i l a
    let q := greenAt i l b
    vertexPay q = pay t (unitG (b.val+38)) + vertexPay p ∧
      standard100 (beyondLast p) = 35*(t:ℤ) + standard100 (beyondLast q) ∧
      toll p = pay t 10000000 + toll q := by
  intro x j t p q
  have hs : coord p = x := rfl
  have hv : coord q = x := rfl
  have hm : -600 ≤ x ∧ x ≤ 600 := ⟨lower_coord q,upper_coord q⟩
  have hp : hi p = j-1 := by rw [hi,hs]; change x+((a.val:ℤ)+38)=_; unfold j;omega
  have hq : hi q = j := rfl
  have hr : j ≤ 800 := by unfold j;omega
  have hc : j-x = (b.val:ℤ)+38 := by unfold j;omega
  have ha : (j-x).natAbs = b.val+38 := by rw [hc];omega
  have hd : |j-x| ≤ 99 := by rw [hc,abs_le];omega
  have h1 : occupied q = insert j (occupied p) := by
    have hl : lo p = lo q := rfl
    ext k
    simp only [occupied,Finset.mem_Icc,Finset.mem_insert,hl,hp,hq]
    have := surrounding q
    omega
  have h2 : j ∉ occupied p := by rw [occupied,Finset.mem_Icc,hp];omega
  have h3 : beyondLast p = insert j (beyondLast q) := by
    ext k
    simp only [beyondLast,Finset.mem_Ioc,Finset.mem_insert,hp,hq]
    omega
  have h4 : j ∉ beyondLast q := by rw [beyondLast,Finset.mem_Ioc,hq];omega
  have h5 : fringe (beyondLast p) p = insert j (fringe (beyondLast q) q) := by
    ext k
    simp only [fringe,Finset.mem_filter,h3,Finset.mem_insert,hs,hv]
    aesop
  have h6 : j ∉ fringe (beyondLast q) q := by simp [fringe,h4]
  refine ⟨?_,?_,?_⟩
  · change (∑ k ∈ occupied q, vertexTerm x k) =
      _ + (∑ k ∈ occupied p, vertexTerm x k)
    rw [h1,Finset.sum_insert h2,vertexTerm,ha]
  · rw [standard100,h3,Finset.sum_insert h4];rfl
  rw [toll,h5,Finset.sum_insert h6,hs,toll,hv,extraCost,extraUnit,Table.reserve,ha,extra_grid]
  
end Wits.Gaussian.V14.FitPath

end
end

-- V14FitPathMin 318028b77edb1759cca5a0f93fb3c600c0abc77d9f4fe6c21d557d9ac8511541
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2600000
set_option Elab.async false

def Valley (f : Fin 51 → ℤ) (k : Fin 51) :=
  ∀ a b : Fin 51, b.val = a.val+1 →
    (b.val ≤ k.val → f b ≤ f a) ∧ (k.val < b.val → f a ≤ f b)

def project (a b k : Fin 51) := max a (min b k)

variable {a b c k : Fin 51} {f : Fin 51 → ℤ}

theorem ordering (hf : Valley f k) (hab : a ≤ b) :
    (b ≤ k → f b ≤ f a) ∧ (k ≤ a → f a ≤ f b) := by
  induction n : b.val-a.val generalizing b with
  | zero =>
    rw [show b = a by omega]
    exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩
  | succ n ih =>
    let d : Fin 51 := ⟨b.val-1,by omega⟩
    have hh : d.val = b.val-1 := rfl
    have ht := ih (b:=d) (by omega) (by omega)
    have hv := hf d b (by omega)
    exact ⟨fun hb => le_trans (hv.1 hb) (ht.1 (by omega)),
      fun ha => le_trans (ht.2 ha) (hv.2 (by omega))⟩

theorem projected (hf : Valley f k) (ha : a ≤ c) (hb : c ≤ b) : f (project a b k) ≤ f c := by
  rcases le_total k c with hx|hx
  · have hh : min b k = k := min_eq_right (le_trans hx hb)
    rw [project,hh]
    exact (ordering hf (max_le ha hx)).2 (le_max_right _ _)
  rw [project,max_eq_right (ha.trans (le_min hb hx))]
  exact (ordering hf (le_min hb hx)).1 (min_le_right _ _)

theorem cap_turn (i : Fin 1201) (l : Fin 51) : Valley (cappedFinish i l) 35 := by
  intro a b he
  have hm := increment (i:=i) (l:=l) he
  have hs := next_vertex (i:=i) (l:=l) he
  try dsimp only at hm hs
  have hh := cap_debit b (point_or_zero _) hm.1 hm.2
  dsimp only [cappedFinish,rawFinish]
  have hk : (35:Fin 51).val = 35 := rfl
  omega

theorem guard_turn (i : Fin 1201) (l : Fin 51) : Valley (guardedFinish i l) 47 := by
  intro a b he
  have hs := next_vertex (i:=i) (l:=l) he
  try dsimp only at hs
  have hh := guard_debit b (point_or_zero (coord (greenAt i l b) + ((b.val:ℤ)+38)))
  dsimp only [guardedFinish,rawFinish]
  have hk : (47:Fin 51).val = 47 := rfl
  omega

def deduction (i : Fin 1201) (l a b : Fin 51) :=
  min (cappedFinish i l (project a b 35)) (guardedFinish i l (project a b 47))

/-- Both terminal adjustments are priced exactly at every intermediate count.
    Only the incoming prefix needs a lower bound at the left endpoint. -/
theorem whole_interval (i : Fin 1201) (l : Fin 51) (ha : a ≤ c) (hb : c ≤ b) :
    100*incoming i l a + deduction i l a b ≤
      100*label (greenAt i l c) + closing (greenAt i l c) := by
  rw [terminal_price]
  exact add_le_add (mul_le_mul_of_nonneg_left (incoming_rises i l ha) (by decide))
    (min_le_min (projected (cap_turn i l) ha hb) (projected (guard_turn i l) ha hb))

end Wits.Gaussian.V14.FitPath

end
end

-- V14FitPathReduced 1d99ea2b420b1f19bf90a6b4971eb872cfb3742a20c982ea6eb41da7ecf33f8f
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2400000
set_option Elab.async false

abbrev Spans := Fin 1201 → Fin 51 → Finset (Fin 51 × Fin 51)
def priceTest (i : Fin 1201) (l a b : Fin 51) :=
  3499781991720 ≤ 100*(Envelope.loss ((i.val:ℤ)-600) + incoming i l a) + deduction i l a b

def covered (U : Finset (Fin 51 × Fin 51)) :=
  ∀ r : Fin 51, ∃ ab ∈ U, ab.1 ≤ r ∧ r ≤ ab.2

structure GreenChecks (U : Spans) : Prop where
  includes : ∀ i : Fin 1201, 100 ≤ i.val → ∀ l, covered (U i l)
  tests : ∀ i : Fin 1201, 100 ≤ i.val → ∀ l, ∀ ab ∈ U i l, priceTest i l ab.1 ab.2

theorem green_end {U : Spans} (hu : GreenChecks U) (i : Fin 1201) (hi : 100 ≤ i.val)
    (l r : Fin 51) :
    -100*Envelope.loss (coord (greenAt i l r)) ≤ left100 label (greenAt i l r) := by
  obtain ⟨⟨a,b⟩,hp,ha,hb⟩ := hu.includes i hi l r
  have ht := hu.tests i hi l (a,b) hp
  dsimp only [priceTest] at ht
  have hs := whole_interval i l (a:=a) (b:=b) ha hb
  rw [left100,show coord (greenAt i l r) = (i.val:ℤ)-600 from rfl]
  omega

structure Checks (U : Spans) : Prop where
  endpoints : GreenChecks U
  coarse : ∀ i : Fin 1201, 354 ≤ i.val → ∀ j : Fin 19,
    -100*Envelope.loss ((i.val:ℤ)-600) ≤ left100 label ⟨i,.coarse j⟩
  centers : ∀ v, coord v ≤ 0 → 0 < vertexTarget v →
    vertexTarget v + (vertexPay v : ℤ) ≤ label v + label (mirror v)
  edges : ∀ u v, legal u v → coord v - coord u < 200 → coord u + coord v ≤ 0 →
    (green u ∨ green v ∨ (coord v - coord u < 198 ∧ ¬Red.qualifies (coord u) (coord v))) →
    (coord v - coord u < 179 ∨ ¬Collar.funded (Collar.full u v) (coord u) (coord v)) →
    label u + label (mirror v) < bothTargets u v →
    bothTargets u v ≤ label u + (shortFee u v : ℤ) + label (mirror v)

theorem certificate {U : Spans} (h : Checks U) : IntegerChecks label := by
  apply Collar.certificate
  refine ⟨?_,h.centers,h.edges⟩
  rintro ⟨i,kind⟩ hi hv
  change -501 < (i.val:ℤ)-600 at hi
  cases kind with
  | coarse j =>
    have hg : -247 < (i.val:ℤ)-600 := hv.resolve_left (by simp [green])
    exact h.coarse i (by omega) j
  | fine l r => exact green_end h.endpoints i (by omega) l r

theorem lower_bound {U : Spans} (h : Checks U) {p : Parameters}
    (hs : p.σ = 5) (hk : p.k^2 = 0.04) : 0.16577160197 < p.optimum :=
  (path_bound_checked hs hk (certificate h)).1

end Wits.Gaussian.V14.FitPath

end
end

-- V14FitPathMoments 7d9b5db15c4acb5fa586da266a32cb07383e86c7abba7bbdb21be538fc2b0fba
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 3200000
set_option Elab.async false

theorem at_site {x : ℤ} {i : ℕ} (h : x = (i:ℤ)-600) : pointMass x = pw i := by
  rw [pointMass,pw,show x.natAbs = dist i 600 from by unfold dist;omega]
  unfold dist
  rw [Numbers.window]
  split_ifs <;> first | rfl | simp only [Finset.mem_Icc] at *; omega

theorem offset_at (i l r : ℕ) {A : Type} [AddCommMonoid A]
    (f : ℤ → A) (g : ℕ → A)
    (h : ∀ j : ℕ, f ((i:ℤ)-600+(j-l)) = g j) :
    (∑ k ∈ Finset.Icc ((i:ℤ)-600-l) (i-600+r), f k) = ∑ j ∈ Finset.range (l+r+1),g j := by
  symm
  refine Finset.sum_bij (fun j _ => (i:ℤ)-600+((j:ℤ)-l)) ?_ ?_ ?_ (fun j _ => (h j).symm)
  · intro j hj;rw [Finset.mem_range] at hj;rw [Finset.mem_Icc];(try dsimp only);omega
  · intros;(try dsimp only at *);omega
  intro k hk
  rw [Finset.mem_Icc] at hk
  refine ⟨(k+600-i+l).toNat,Finset.mem_range.mpr (by omega),?_⟩
  (try dsimp only);omega

theorem offset_moment (i l r : ℕ) (hi : l ≤ i) {A : Type} [AddCommMonoid A]
    (f : ℤ → ℕ → A) :
    (∑ k ∈ Finset.Icc (-(l:ℤ)) r, f k (origin pointMass (i-600) k)) =
      ∑ j ∈ Finset.range (l+r+1), f ((j:ℤ)-l) (pw (i+j-l)) := by
  symm
  refine Finset.sum_bij (fun j _ => (j:ℤ)-l) ?_ ?_ ?_ ?_
  · intro j hj;rw [Finset.mem_range] at hj;rw [Finset.mem_Icc];(try dsimp only);omega
  · intros;(try dsimp only at *);omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨(k+l).toNat,Finset.mem_range.mpr (by omega),?_⟩
    (try dsimp only);omega
  intro j _
  try dsimp only
  rw [origin,at_site (i:=i+j-l) (by omega)]

theorem price_eq (i l r : ℕ) (hi : l ≤ i) :
    vertexTotal (Finset.Icc ((i:ℤ)-600-l) (i-600+r)) (i-600) = priceAt i l r := by
  rw [priceAt,←run_eq,vertexTotal]
  apply offset_at i l r
  intro j
  rw [vertexTerm,at_site (i:=i+j-l) (by omega),show
    ((i:ℤ)-600+((j:ℤ)-l)-(i-600)).natAbs = dist j l by unfold dist;omega]

theorem mass_eq (i l r : ℕ) (hi : l ≤ i) :
    stateWeight ((i:ℤ)-600) l r = massAt i l r := by
  let S := Finset.Icc (-(l:ℤ)) r
  let N := origin pointMass (i-600)
  have hm : zMass S N = nAt i l r := by
    simpa [zMass,S,N,nAt,block,←run_eq] using offset_moment i l r hi (fun _ n => n)
  have hu : zSquare S N = uAt i l r := by
    have he (j : ℕ) : ((j:ℤ)-l).natAbs = dist j l := by unfold dist;omega
    simpa only [zSquare,S,N,uAt,block,←run_eq,he] using
      offset_moment i l r hi (fun k n => k.natAbs^2*n)
  have ht : zLinear S N = (linAt i l r:ℤ) - (l*nAt i l r:ℕ) := by
    have he := offset_moment i l r hi (fun k n => k*(n:ℤ))
    change zLinear S N = _ at he
    rw [he,linAt,nAt,block,block,←run_eq,←run_eq]
    simp only [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,id_eq,one_mul,
      Nat.cast_sum,Nat.cast_mul]
  have hh : (zLinear S N).natAbs = tAt i l r := by
    rw [ht]
    unfold tAt dist
    omega
  change computeMass S N = _
  rw [computeMass,hm,hu,hh]
  rfl

end Wits.Gaussian.V14.FitPath

end
end

-- V14FitPathSite 6a359efee36e9ef3b575416d6d029c0a95d898817a56edd17cbb9e0e06dc9f20
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2500000
set_option Elab.async false

theorem shift_sum (a b : ℕ) (f : ℤ → ℕ) (g : ℕ → ℕ)
    (h : ∀ j : ℕ, f ((a:ℤ)-600+j) = g j) :
    (∑ k ∈ Finset.Icc ((a:ℤ)-600) (b-600), f k) = run g (b+1-a) := by
  rw [←run_eq]
  symm
  refine Finset.sum_bij (fun j _ => (a:ℤ)-600+j) ?_ ?_ ?_ (fun j _ => (h j).symm)
  · intro j hj;rw [Finset.mem_range] at hj;rw [Finset.mem_Icc];(try dsimp only);omega
  · intros;(try dsimp only at *);omega
  intro k hk
  rw [Finset.mem_Icc] at hk
  refine ⟨(k+600-a).toNat,Finset.mem_range.mpr (by omega),?_⟩
  try dsimp only
  omega

theorem shell_eq (a b : ℕ) :
    standard100 (Finset.Icc ((a:ℤ)-600) (b-600)) = 35 * (shell a b:ℤ) := by
  rw [standard100,←Finset.mul_sum,←Nat.cast_sum,shell,
    shift_sum a b pointMass (fun j => pw (a+j)) (fun j => at_site (by omega))]

theorem tail_paid (i : Fin 1201) (l r : Fin 51) :
    3499781991720 ≤ 35*(shell 100 (i.val+(r.val+38)):ℤ) +
      standard100 (beyondLast (greenAt i l r)) := by
  let v := greenAt i l r
  let U := Finset.Icc ((100:ℕ)-600:ℤ) (↑(i.val+(r.val+38):ℕ)-600)
  have hx : hi v = (i.val:ℤ)-600+((r.val:ℤ)+38) := rfl
  have hd : Disjoint U (beyondLast v) := by
    rw [Finset.disjoint_left]
    intro k hk hh
    rw [Finset.mem_Icc] at hk
    rw [beyondLast,Finset.mem_Ioc] at hh
    omega
  have hs : Numbers.window ⊆ U ∪ beyondLast v := by
    intro k hk
    rw [Numbers.window,Finset.mem_Icc] at hk
    unfold U
    rw [Finset.mem_union, Finset.mem_Icc,beyondLast,Finset.mem_Ioc]
    omega
  rw [←standard_total,←shell_eq]
  change standard100 Numbers.window ≤ standard100 U + standard100 (beyondLast v)
  unfold standard100
  rw [←Finset.sum_union hd]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => mul_nonneg (by decide) (Int.ofNat_nonneg _))

theorem vertex_paid {i : Fin 1201} {l : Fin 51} (hi : 100 ≤ i.val) (hl : i.val ≤ 138+l.val)
    (r : Fin 51) :
    priceAt i.val (i.val-100) (r.val+38) ≤ vertexPay (greenAt i l r) := by
  rw [←price_eq _ _ _ (by omega)]
  change vertexTotal _ _ ≤ vertexTotal (occupied (greenAt i l r)) _
  apply Finset.sum_le_sum_of_subset
  simp only [occupied,lo,Chain.hi,greenAt,spaceL,spaceR,coord]
  exact Finset.Icc_subset_Icc (by omega) (by omega)

theorem mass_paid {i : Fin 1201} {l : Fin 51} (hl : i.val ≤ 138+l.val)
    (r : Fin 51) :
    massAt i.val (i.val-100) (r.val+38) ≤ massKey (greenAt i l r) := by
  rw [←mass_eq _ _ _ (by omega)]
  simp only [greenAt,massKey,coord]
  exact state_mono (by omega) (by omega) _

end Wits.Gaussian.V14.FitPath

end
end

-- V14FitPathRed a1c39141512e834f8f4902d1a7413483e8a5f51105baa025e46c5ca59924de72
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked Local.Numbers
set_option maxHeartbeats 2500000
set_option Elab.async false

def redAt (i : Fin 1201) (j : Fin 19) : Vertex := ⟨i,.coarse j⟩

def bill (x : ℤ) (j : Fin 19) (k : ℤ) : ℤ :=
  if |k-x| ≤ 99 then 100*(lowNat x (16+j.val) k:ℤ) else 35*pointMass k

def payable (x : ℤ) (j : Fin 19) :=
  ∑ k ∈ Finset.Icc x 800, bill x j k

theorem first_price : ∀ j : Fin 19,
    min (profileInt (16+j.val) 0) 35000000 = 1000000*(16+j.val) := by decide +kernel

theorem same_cost (i : Fin 1201) (j : Fin 19) :
    payable ((i.val:ℤ)-600) j =
    100*(vertexPay (redAt i j):ℤ) + closing (redAt i j) := by
  let x := (i.val:ℤ)-600
  have hf : Finset.Icc x 800 = insert x (Finset.Ioc x 800) := by
    ext k
    simp only [Finset.mem_insert,Finset.mem_Icc,Finset.mem_Ioc]
    unfold x;omega
  have hn : x ∉ Finset.Ioc x (800:ℤ) := by simp
  change (∑ k ∈ Finset.Icc x 800, bill x j k) = _
  rw [hf,Finset.sum_insert hn,bill,if_pos (by simp),lowNat,dUnit,sub_self,Int.natAbs_zero,
    first_price]
  simp only [vertexPay,rowPrice,closing,tail100,redAt,beyondLast,hi,spaceR,add_zero,bill]
  rfl

theorem bill_decrease {x y k : ℤ} (h : x ≤ y) (hk : y ≤ k) (j : Fin 19) :
    bill y j k ≤ bill x j k := by
  unfold bill
  by_cases hy : |k-y| ≤ 99
  · rw [if_pos hy]
    by_cases hx : |k-x| ≤ 99
    · rw [if_pos hx]
      have ht := profile_rises (show 16+j.val ≤ 35 by omega)
        (show (k-y).natAbs ≤ (k-x).natAbs by omega)
      exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr
        (Nat.div_le_div_right (Nat.mul_le_mul_left _ (min_le_min_right _ ht)))) (by decide)
    rw [if_neg hx,lowNat,pay]
    have ht := Nat.mul_le_mul_left (pointMass k)
      (min_le_right (dUnit y (16+j.val) k) 35000000)
    omega
  rw [if_neg hy,if_neg (by rw [abs_le] at hy ⊢;omega)]

theorem payable_decrease {x y : ℤ} (h : x ≤ y) (j : Fin 19) : payable y j ≤ payable x j := by
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc h (le_refl (800:ℤ))) (f:=bill x j)
    (fun k _ _ => by unfold bill; split <;> omega))
  exact Finset.sum_le_sum (fun k hk => bill_decrease h (Finset.mem_Icc.mp hk).1 j)

def discount (b : ℕ) (j : Fin 19) :=
  run (fun d => pay (pw (b+d)) (min (profileInt (16+j.val) d) 35000000)) 100

theorem discount_eq (b : ℕ) (j : Fin 19) :
    (∑ k ∈ Finset.Icc ((b:ℤ)-600) (b-600+99), bill (b-600) j k) =
    100 * (discount b j:ℤ) := by
  let f := lowNat ((b:ℤ)-600) (16+j.val)
  have hs := shift_sum b (b+99) f (fun d => pay (pw (b+d)) (min (profileInt (16+j.val) d) 35000000))
    (fun d => by rw [show f _ = lowNat ((b:ℤ)-600) (16+j.val) ((b:ℤ)-600+d) by rfl,
      lowNat,dUnit,add_sub_cancel_left,Int.natAbs_natCast,at_site (i:=b+d) (by omega)])
  rw [show b+99+1-b = 100 by omega,show (↑(b+99:ℕ)-600:ℤ) = b-600+99 by omega] at hs
  rw [discount,←hs,Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  rw [bill,if_pos (by rw [abs_le];omega)]


theorem payable_cover (b : ℕ) (j : Fin 19) (hb : b ≤ 1100) :
    3499781991720 + 100 * (discount b j:ℤ) ≤ 35 * (shell 100 (b+99):ℤ) + payable (b-600) j := by
  let x := (b:ℤ)-600
  have h : x ≤ 500 := by unfold x;omega
  · have hu : Finset.Icc x 800 =
        Finset.Icc x (x+99) ∪ Finset.Ioc (x+99) 800 := by
      ext k
      simp only [Finset.mem_union,Finset.mem_Icc,Finset.mem_Ioc];omega
    have hd : Disjoint (Finset.Icc x (x+99)) (Finset.Ioc (x+99) (800:ℤ)) := by
      rw [Finset.disjoint_left];intros k h1 h2;rw [Finset.mem_Icc] at h1;rw [Finset.mem_Ioc] at h2
      omega
    have he : (∑ k ∈ Finset.Ioc (x+99) 800, bill x j k) = standard100 (Finset.Ioc (x+99) 800) := by
      apply Finset.sum_congr rfl
      intro k hk;rw [Finset.mem_Ioc] at hk
      rw [bill,if_neg (by rw [abs_le];omega)]
    have hs : Numbers.window ⊆ Finset.Icc (-500) (x+99) ∪ Finset.Ioc (x+99) 800 := by
      intro k hk
      rw [Numbers.window,Finset.mem_Icc] at hk
      rw [Finset.mem_union,Finset.mem_Icc,Finset.mem_Ioc];omega
    have ha : Disjoint (Finset.Icc (-500) (x+99)) (Finset.Ioc (x+99) (800:ℤ)) := by
      rw [Finset.disjoint_left];intros k h1 h2;rw [Finset.mem_Icc] at h1;rw [Finset.mem_Ioc] at h2
      omega
    have ht : standard100 Numbers.window ≤ standard100 _ :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => mul_nonneg (by decide) (Int.ofNat_nonneg _))
    rw [standard_total,standard100,Finset.sum_union ha] at ht
    have hm := shell_eq 100 (b+99)
    rw [show (↑(b+99:ℕ)-600:ℤ) = x+99 by unfold x;omega,show ((100:ℕ)-600:ℤ) = -500 by norm_num] at hm
    change _ ≤ _ + payable x j
    rw [payable,hu,Finset.sum_union hd,he,←hm]
    have hf := discount_eq b j
    unfold standard100 x at *
    omega

end Wits.Gaussian.V14.FitPath

end
end

-- V14ChainAffine 76d32792d13da79cdab700d9f4f82db373d20768015a0e9ed8821b7c3c3bb7d4
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false

def potential (v : Vertex) : ℤ :=
  match v.kind with
  | .fine l r => greenBill v.coord.val l.val r.val
  | .coarse j => redBill v.coord.val j.val

theorem affine_green (i : Fin 1201) (l r : Fin 51) :
    potential (greenAt i l r) = greenBill i.val l.val r.val := rfl

theorem affine_red (i : Fin 1201) (j : Fin 19) :
    potential (redAt i j) = redBill i.val j.val := rfl

def GD := ∀ u v, legal u v → coord v - coord u < 200 → green u → ¬green v → smallTest potential u v

def DG := ∀ u v, legal u v → coord v - coord u < 200 → ¬green u → green v → smallTest potential u v

def DD := ∀ u v, legal u v → coord v - coord u < 200 → ¬green u → ¬green v → smallTest potential u v

def GG := ∀ u v, legal u v → coord v - coord u < 200 → green u → green v → smallTest potential u v

def Single := ∀ v, singleTest potential v

def Far := ∀ u v, 200 ≤ coord v - coord u → bigTest potential u v

theorem complete (ha : Single) (hb : Far) (h1 : GG) (h2 : GD) (h3 : DG) (h4 : DD) :
    IntegerChecks potential := by
  apply checks_equivalent.mpr
  apply integer_criterion.mpr
  refine ⟨ha,hb,?_⟩
  intro u v he hs
  by_cases hu : green u
  · by_cases hv : green v
    · exact h1 u v he hs hu hv
    exact h2 u v he hs hu hv
  by_cases hv : green v
  · exact h3 u v he hs hu hv
  exact h4 u v he hs hu hv

end Wits.Gaussian.V14.FitPath.Affine

end

-- V14GeoAffine 7988e32d89e17da0ee4f3f6698799fafd8aaf32fcc149268a980e88095b3334d
section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
open Trace Packet Location Marked
variable {T : ℝ → ℝ} {p : Parameters} {D : Route.Vertex → ℤ} {F : ℤ → ℤ → ℕ → ℝ}

theorem located_by_integer (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hh : Chain.IntegerChecks D) :
    Located (R (p.fit T)) ∧ Count (R (p.fit T)) ∧ Locations (R (p.fit T)) := by
  obtain ⟨hl,_,S,hs,hn,_,hr⟩ := Chain.clustered_checked ht hp
    (by rw [hk]; norm_num) hh (Wits.Gaussian.V14.Red.classical_upper hk hp)
  exact ⟨hl,count hs hn,location hl hs hr⟩

theorem branches_by_integer (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hh : Chain.IntegerChecks D) (hn : RealTables p F) :
    Count (R (p.fit T)) ∧ Side (R (p.fit T)) T ∧
    ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧ Side (fun x => R (p.fit T) (-x)) U :=
  ⟨(located_by_integer ht hk hp hh).2.1,both ht (by rw [hk]; norm_num)
    (fun _ hu => (located_by_integer hu hk hp hh).2.2)
    (fun _ hu => numerical_from_tables hu hk hp hn)⟩

theorem regular_by_integer (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hh : Chain.IntegerChecks D) (hn : RealTables p F) :
    PacketEstimate.MainAndOuter (R (p.fit T)) T ∧
      ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧
        PacketEstimate.MainAndOuter (R (p.fit U)) U := by
  obtain ⟨C,hC,_⟩ := (located_by_integer ht hk hp hh).2.1
  exact PacketEstimate.of_locations ht hp (by rw [hk];norm_num) ⟨C,hC⟩
    (fun _ hu => (located_by_integer hu hk hp hh).2.2)
    (fun _ hu => numerical_from_tables hu hk hp hn)
end Wits.Gaussian.V14.Geo

end
end

