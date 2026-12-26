/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWVerify
public import WitsBenchmark.BWInl
public import WitsBenchmark.V14NewRapidRows60Direct
public import WitsBenchmark.V14CP46BackCore

@[expose] public section

/-! Fast exact forms of the fee sums `sumFee`, `score`, `tally` (families CP46 - CP87). The nested form of `ar`, the table of
`ar ((t+1)^2)` and the raw form of `barLo` follow the ideas in `BAr.lean` of the folder b-rapid. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
namespace BW.Fee
open Wits.Gaussian.V14 Wits.Gaussian.V14.Geo.OuterTrial
open Wits.Gaussian.V14.Outer.Gap (ar recur raw step unit)
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
open BW BW.Debit BW.Verify
noncomputable section
def sq (a : Nat) : Nat := Nat.div (Nat.pow a 2) 1000000000000000
def arF (x : Nat) : Nat := Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.pow (Nat.div (Nat.mul 1000000000000000 (Nat.sub 5242880000 x)) 5242880000) 2) 1000000000000000) 2) 1000000000000000) 2) 1000000000000000) 2) 1000000000000000) 2) 1000000000000000) 2) 1000000000000000) 2) 1000000000000000) 2) 1000000000000000) 2) 1000000000000000) 2) 1000000000000000) 2) 1000000000000000) 2) 1000000000000000) 2) 1000000000000000) 2) 1000000000000000) 2) 1000000000000000) 2) 1000000000000000) 2) 1000000000000000) 2) 1000000000000000
theorem step_eq (a : Nat) : step a = Nat.div (Nat.pow a 2) 1000000000000000 := by
  have h : unit = 1000000000000000 := by decide +kernel
  unfold step
  rw [h,←Nat.pow_two]; exact Eq.refl _
theorem raw_eq (x : Nat) : raw x = Nat.div (Nat.mul 1000000000000000 (Nat.sub 5242880000 x)) 5242880000 := by
  have h : unit = 1000000000000000 := by decide +kernel
  have h' : 20000*2^18 = 5242880000 := by decide +kernel
  unfold raw
  rw [h,h']; exact Eq.refl _
theorem ar_eq (x : Nat) : ar x = arF x := by
  unfold ar arF
  simp only [recur,step_eq,raw_eq]
def gauT : Nat := 0x23cfcd8000000983837000000286f3d0000000abd5ab0000002da2c3c000000c1e653000000337c4bc000000dab5e90000003a0fd68000000f698f80000004173b7400000115edd400000049c0d6c000001391db40000005312fac000001609de40000005d8918c0000018cf11b0000006945ae4000001bea8f3000000766f244000001f6678500000085303c400000234e13c00000095b88880000027adec7000000a83cf1c000002c93f4b000000bcf848400000320facc000000d42be740000038324ce000000ee20654000003f0ef440000010b265840000046badc40000012b972d8000004f4d90f0000014fd61640000058e12f200000178510c4000006392a8d000001a581f08000006f820ff000001d7efc44000007cd2e90000002103003c000008bac8510000024ee81f0000009c3a65200000294cf1a800000aeaca6d000002e2af55400000c3387b100000339687ac00000da18a8e00000399f1a5800000f38e1bc000004055bb3c000010fe08020000047cd3d48000012f5eedd00000501a6520000015260a2a00000595419d4000017945ce90000063939a2c00001a478720000006ef4b6c400001d46d50e000007b96117c0000209a4fb600000899962a40000244acef1000009923c458000028620d1700000aa5e04a000002ceabc6b00000bd74fee4000031f09e6e00000d299fd18000037809d3a00000ea0321b400003da8e71e0000103ebdaa4000044790c920000120955e5400004c0220cb000014047335400005456dd1500001634fc3c800005d8bc730000018a04fd2c000067b75aea00001b4c4fd84000072f2373900001e3f6cf4800007f574f1300002180b34a000008d041e5800002517d839c00009c18e3100000290d494500000acb8db5800002d6a3c2780000bf0a885200003238c03b40000d337f67500003783d143c0000e96f0bb000003d576bb84000101e1dbac000043c0a2a5c00011cc702c000004acdb749400013a5a07f30000528e3283000015adbc6a200005b13003cc00017e92e0380000646e8ce9c0001a5cc36a600006eb4e54840001d0db700c000079fbd88400002001b84560000865b1ce80000233ef555d000093ec7749c00026cc2523e0000a2cbe55a40002ab0926ca0000b317cb0d80002ef4277820000c4f1234c4000339f7ab4c0000d87bb420c00038bbdc37c0000edde469e80003e536432600010542e2b400004471026b700011ed70f3400004b208ecbd00013acc16448000526edb0f1000159574e7fc0005a69c5a9f00017ab2691f400063204df8200019f1bc54a00006ca2a9c220001c6d6c913800077025c34a0001f22c4041000082524e5560002216ac15340008ea6e916b000254e7190c00009c16310ff00028cfcbce90000aab7e40130002ca0e44c7c000baa59831f00030c85ec5a4000cbfaddc3a000354d61c5bc000ded5621600003a379fc920000f355154f20003f8f60e490001099c5231e000455d8d062400121d0084790004babb6d0880013c17e8964000528427184c001589e94e5a00059f1e90c100017791d1c1b0006200d711ac0019922bb5d50006abda859f4001bd85fd61d0007435ff36d0001e4f40ddee0007e787840900020fa96b7420008994ba47140023de6decf0000959b8722d80026ff1bfbad000a29ecd6938002a6143dbc1000b0b1bb0c44002e09dac6a7000bfe8d0edf40031fe2d3d80000d059f776e8003643e44d31000e21c942e00003ae10b1683000f549a06354003fdc149c4000109fbc0ee6000453be1d698001204f5f177c004b07c811360013862c29e240051479794bb00152562cf9fc005803a29ca50016e4bf5d65c005f44c49d830018c68a8c90c00671469de3b001acd3245958006f7c9760a6001cfb4ba54ac007887f325b3001f539518710008241ccc1390021d8f88b680008cb6264cb100248e8db2ffc0097f1bdb05e0027779c68fc800a4021648e8002a979f2236c00b0f582ea50002df245798b400bedb303f1e00318b76d56c000cdc32f871b003567552116800ddbe81b29f00398a3fa161000eedf22e2e5003df8d5df63c0101381641290042b7faab7780114dd72409e0047ccd7372d00129e46d3123004d3cde48be80140636a3c1900530dcf84a8001587206bb63005945bacd88801722927e572005feb03bd77c018da308dc94006704653205801aafb4910ee006e98f4f035001ca4efaf75c0076b0275da8801ebbcb31009007f51d34bc08020f6497450900888635d75c80235686e8925009255f65afe0025debb0b96d009cca2a7048002891396dcbe00a7ec5a02f9802b7072b675500b3c6836eab402e7ef5af27200c0631faeeec031bf704f71800cdcd2692d0803534b0cb13400dc1012fd378038e1a6a465400eb37e72eb6803cc963bdc7b00fb51310b48c040ef1d6bf48010c690e6be88045562d8b200011e8d31666ec04a02138f4a50131cbe49c78004ef67597f830146340f751d805437217e425015bd53a5f2b4059c80de25b20172bf92f621405fad5b34747018b03f0245b0065eb54b957701a4b3d62685006c86718a49e01bfe17a7e5f807383558b95501dc9fc7c5a5007ae6d260bda01fb026162ff0082b5e852cb9021b1da717c0c08af5c73045f023d06b86c2f4093abcf219f70260d377de16c09cdd916e5ba02869a8df05d00a690d13d0f002ae736bf76780b0cb8439c9102d8764e9cfb40bb93d3347c40304bc4045b2c0c6f01aac83103335f1af9e900d2e6eb4538a0364798a35be80df7f0a2d2a10398270c3ef140ecbf716b2d903ce83f333b2c0faaf50107e00407ad65b0548109560a604e00443c15f20118118bb39ca4b70482deaf83840128e6acd596004c524faea528139e066ee260050ab4b8469bc14bb0a00c31b0553af2ffb6a815e5fc443f9805a03679a95d8171f6732a3d005f06d799a4a01867d7f1eda8064477dd99b5819bfdec65dda069c7a1914c501b280f02ade906f89960ad41c1ca0fef474f60758fba54d8301e2b47cf693307bdc78e510d01fc7859458e1082724732239c217656f6e35208953a543df5c23385d3f2633090831d327814250e3c29380a0980342a251f826f899c1112409fd6b2296ea428f81e3c24040a80010b1a3c02b0d73cecdd30b0820ac70be42d39467edc9f0b95f53ddcd142f7c43f44c440c29aa589f61c31d71b438c980cc36bea8c850344a7cb859570d636627b3bac36d719994a4e0e09c57b82db0397da3eb186a0eb6b678df4ac3c3ece2e60de0f6a65c9040743f1b4b1bc5481025001a51d3c4213cd5a9b1b10e6b20d78c6845290735d1dd11afa82254de0485baa4d5e2712800ea38f7844bac6741e05a13581191db4304f1bed61abe91437dc8de013052aaea4dd520151f9ac1b46e8565a099dfc33160f76c9684905a29f482fc8e17079a9af4ff05e1b51624cb718082f6ccb3f0622ec371d0ea19115d9d16af46664ea50ed571a234c9684ce46abe619b94e01b3e22b5b48346f3bc07fa87c1c62052de1ecc73dd994c7b1d1d8f17ec630e078a478fff7af1ec57d7bf08807d90e6d68474200556e80daa482a363d091c2214ec39ef1e5c87dc6a42136222a1e153d39e48d3c6d542e5523fecbe104ecc92c3d88f3cec25659d28ac7cc98730f60406f26d66cf764acc9e4a6c9d7dec285150e40b1d0a44a420c26b429d65c328102caa72d7e3e3be2b659fb3816ccb0c46c5699002cff29a734bd8b73f3312b4942ea3059d92158bde354ce818830513c599f21cc4b0eecbd83a3209d3b2314b8cba812626dc433ccce7557e2cd2c8c48f9f13359a2c4be4e74da12fd7e7d323771e99bfbb74e186a81be0973953ff6f1f384e923a1a99b0b3b406355d5e68f0e9b95233623d37074f36e00f8d8afc8bdcc3f37d9af1967500f036e512c94142c50738131092ff14384af4357b00fd28fd119771f4fe3845767d92d70c51a263c2549e5479f0c57ee1cd22dbc2d181a749d13711b34ed2bb7688071d84c0cd44c8293934b87f01a90c4e51b66080a913dde4734fb97509fab626671d4727f0d5d93352f67d17cd8cd50949a5214745555f0ef7af015a2350a08a5457bdc7f653c0163d30f2f84795a2dbed345f8d6da2bfc5c6735ca58dc36a73977913a8253e45f24e89860561819d45d1d85161ab7eb7b57758bc5967bdf596438fb2027b7d9608cfaf3a2366cd046c64401a065831efb9a69673cdd7801daada3125667b6c0742628002db56548f271386eacaea732045c00528c23580715717223c9adcab81e1c284174060d26e3831d57c6628fb8076b91df9765ade0502dfce5e5796fd2e7d9c35eb31930476147c29b15f75b3df61ea366b2417ee63b0d22f5601155e7b9fa281a4edfa90c6e0c13b553f573846544ad9040617178b3cd4d58726b64fdf442221eb65225b289e8b6d13c1fa2d27002466098caab71360f4e382e265c15d28f6c2512feb424331db66d7cd922c6c17b04d24e2fc73dd20594eaf4e144b0a5925881df45797a725dbd79766410b35c725f9a606353c72966eeed63c4bd29d160fabe5c0e79bd76c5ac789fc78b92ab09a847a14ad87c9a2743643cc45e8f222a49fd54a51b6dbce3f4299b32d6f7410a7bc8efd17262a42a908c161baa56f6485491eae85c38c38b5ace9ff61f395ab8c234de223faf7505d1eeb8ac2dd5294ccf0b1f76526ce70eccd48b594a16b470793acc26ad6a54f946e4fb6df9e7595cdae04d126ae616b94432161c78ae9c94aea02b3bb9d9273a400ef31775106ac3bdeb1f49f1406fc3512f5af42c02c39f91cf5b051faddd73a6c26045d2babdb0dd4d7425bcac486a85ac341716522a177f56c69ec98ffbf7b1e954bacc21fc8a81433bbaaf269becf2047ccaa1f60b12baf2e63cb6d1d3bcc8be022ab7f335eab24935afce6547179a0f73d2e7b7866a3d02da353c9daf442d109b130ed1e4714e7a14b4ae46c13b87ed38931cfc1f97515299f7b25fd51b6a2a638775775b8fb101cd69aa4766f2bf5d4bfb6d6ffcd8066fcf0bc3f62d3a80c9f92d95e60852ef57680b1adaed5edaa21058de26b6cf0c6051e1cdbd11ea7f7947718332863d19dceb30a2120ab75c100feabb4ddeff1725cb4b79a8ea57d3eddedf126ac418b7d39c065b2b2dfb84b2fa4a8380726e8ee665e07b59d5f86f38351fa3cb092e12803075364385d7837e3a5ce1be1223e78038802454c78a0e23d59565bbbb89d196206bb2e2a5b1afa99ff8b44e81f6c43e2f6fb39875d78c5bc981d9dbe3311d07e72e78d15e4b70503e3540541e395f8d73009d8c59
def gauP (t : Nat) : Nat := raw% (gauT >>> (50*t)) &&& 1125899906842623
theorem gau_all : all (fun t => Nat.beq (arF (Nat.pow (Nat.add t 1) 2)) (gauP t)) 0 608 = true := by decide +kernel
def gz (t : Nat) : Nat := pick (Nat.ble 608 t) (arF (Nat.pow (Nat.add t 1) 2)) (gauP t)
theorem gz_eq (t : Nat) : gz t = ar ((t+1)^2) := by
  rw [ar_eq]; unfold gz; rw [pick_ble]
  split
  · exact Eq.refl _
  · have h := (all_iff _ _ _).mp gau_all t (by omega)
    rw [Nat.zero_add] at h
    exact (Nat.eq_of_beq_eq_true h).symm
def U : Nat := 1000000000000000
theorem U_eq : U = unit := by decide +kernel
def U6 : Nat := raw% 1000000*10^15
def U7 : Nat := raw% 1000000*(10^15)^2
theorem U6_eq : U6 = 1000000*unit := by decide +kernel
theorem U7_eq : U7 = 1000000*unit^2 := by decide +kernel
/-- `share` from the argument of `ar` -/
def sh (z X : Nat) : Nat := inl% let o := z*arF X/1000; o*U/(U+o)
theorem dvv (a b : Nat) : Nat.div a b = a/b := rfl
theorem sh_eq (z X : Nat) : sh z X = z*ar X/1000*unit/(unit+z*ar X/1000) := by
  unfold sh; rw [U_eq,ar_eq]; simp only [Nat.mul_eq,Nat.add_eq,dvv]
def fee (z l n : Nat) : Nat := force (inl% 5*(l-10+12)) fun q => Nat.rec (motive := fun _ => Nat) 0
  (fun t v => inl% v+(3989*gz t*sh z ((q*(q-4*t)+3)/4)/U6)) n
def cnt (l : Nat) : Nat := inl% let c := (5*l-415)/2; pick (Nat.ble 520 c) 520 c
theorem cnt_eq (l : Nat) : cnt l = min 520 ((5*l-415)/2) := by
  unfold cnt; rw [pick_ble]; simp only [Nat.mul_eq,Nat.sub_eq,dvv]; split <;> omega
theorem block_congr {f g : Nat → Nat} (h : ∀ i, f i = g i) (n : Nat) : GateCount.block f n = GateCount.block g n := by
  have : f = g := funext h
  rw [this]
theorem fee_eq (z l n : Nat) : fee z l n = GateCount.block (fun t => 3989*ar ((t+1)^2)*(z*ar ((5*(l-10+12)*(5*(l-10+12)-4*t)+3)/4)/1000*unit/(unit+z*ar ((5*(l-10+12)*(5*(l-10+12)-4*t)+3)/4)/1000))/(1000000*unit)) n := by
  unfold fee; rw [fe]
  refine Eq.trans ?_ (block_congr (f := fun t => Nat.div (Nat.mul (Nat.mul 3989 (gz t)) (sh z (Nat.div (Nat.add (Nat.mul (Nat.mul 5 (Nat.add (Nat.sub l 10) 12)) (Nat.sub (Nat.mul 5 (Nat.add (Nat.sub l 10) 12)) (Nat.mul 4 t))) 3) 4))) U6) (fun t => ?_) n)
  · exact Eq.refl _
  · beta_reduce; rw [gz_eq,sh_eq,U6_eq]; simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,dvv]
def sumF (z b l u : Nat) : Nat := fee z (raw% u+b) (raw% 80+cnt (l+b))
theorem sumF_eq' (z b l u : Nat) : sumF z b l u = Calc.BackProof.sumFee z b l u := by
  unfold sumF; rw [fee_eq,cnt_eq]; rfl
/-! the tighter sums -/
def q32 : Nat := raw% 10^32
def q34 : Nat := raw% 200*10^32
def u40 : Nat := raw% 40*10^15
theorem qs : (q32 = Saving.Hard.Price.Acc.Q ∧ q34 = 200*Saving.Hard.Price.Acc.Q) ∧ u40 = 40*unit := by decide +kernel
def bar (f a : Nat) : Nat := inl% f-((5*Nat.pow (q34-a*f) 2)/(734*a*q32)+1)
theorem bar_eq (f a : Nat) : bar f a = Saving.Hard.Price.Acc.barLo f a := by
  have h : Saving.Hard.Price.Acc.barLo f a = f-(5*(200*Saving.Hard.Price.Acc.Q-a*f)*(200*Saving.Hard.Price.Acc.Q-a*f)/(734*a*Saving.Hard.Price.Acc.Q)+1) := Eq.refl _
  rw [h,Nat.mul_assoc 5,←Nat.pow_two]
  unfold bar; rw [qs.1.1,qs.1.2]
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,dvv]; exact Eq.refl _
def adj (x h t : Nat) : Nat := inl% (u40*bar ((x*h*q32)/u40) (2*t))/(x*q32)
theorem adj_eq (x h t : Nat) : adj x h t = Rows60Fine.adjusted x h t := by
  unfold adj Rows60Fine.adjusted Rows60Fine.inside
  rw [bar_eq,qs.1.1,qs.2]; simp only [Nat.mul_eq,dvv]
def fee2 (g r : Nat) : Nat := inl% (3989*g*Nat.pow r 2)/U7
theorem fee2_eq (g r : Nat) : fee2 g r = 3989*g*r*r/(1000000*unit^2) := by
  rw [Nat.mul_assoc (3989*g),←Nat.pow_two]
  unfold fee2; rw [U7_eq]; simp only [Nat.mul_eq,dvv]; exact Eq.refl _
/-- the sum with the arguments of `ar` given by `X` -/
def sm2 (z x : Nat) (X : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0
  (fun u v => inl% let t := 80+u; v+fee2 (gz t) (adj x (sh z (X t)) t)) n
theorem sm2_eq (z x : Nat) (X : Nat → Nat) (n : Nat) : sm2 z x X n = GateCount.block (fun u => 3989*ar ((80+u+1)^2)*
    Rows60Fine.adjusted x (z*ar (X (80+u))/1000*unit/(unit+z*ar (X (80+u))/1000)) (80+u)*
    Rows60Fine.adjusted x (z*ar (X (80+u))/1000*unit/(unit+z*ar (X (80+u))/1000)) (80+u)/(1000000*unit^2)) n := by
  refine Eq.trans ?_ (block_congr (f := fun u => fee2 (gz (Nat.add 80 u)) (adj x (sh z (X (Nat.add 80 u))) (Nat.add 80 u))) (fun t => ?_) n)
  · exact Eq.refl _
  · beta_reduce; rw [fee2_eq,gz_eq,adj_eq,sh_eq]; simp only [Nat.add_eq]
/-! the odds -/
def cert (i l z : Nat) : Bool := fr (raw% 1000+z) 1000 fun a => hM l fun b => ml a b fun a => hH i fun b => ml a b fun a => fal i l fun b => ml a b fun a =>
  Nat.ble (Nat.succ (raw% a.1*1)) (raw% 25*a.2)
theorem cert_ok' {i l z : Nat} (h : cert i l z = true) : Calc.BackProof.Certified i l z := by
  unfold cert at h; rw [fr_eq,hM_eq,ml_eq,hH_eq,ml_eq,fal_eq,ml_eq,ble_iff] at h; exact h
/-! the predicates -/
def org (a : Nat) : Nat := raw% 400+10*a
def leafT (a x b t l u h z d g : Nat) : Bool := force (Calc.BackProof.width b) fun w => both (both (Nat.ble (Nat.succ w) (org a)) (Nat.ble 1 z))
  (both (cert (raw% 25*(org a-w)) (raw% 25*(org a+x)) z) (force (Calc.BackProof.bonus h) fun B => force (sumF z b l u) fun C => force (raw% 4*(Nat.pow t 2+250000)) fun H =>
    both (both (Nat.ble (raw% d+g+20) (raw% 40*l+B)) (Nat.ble (raw% g+10*(h+1)) (raw% 50*l+B)))
      (pick (Nat.ble (raw% H*(U+C)) (raw% 25*C*Nat.pow (d+g) 2)) true (both (Nat.ble (raw% U*d) (raw% C*g)) (Nat.ble (raw% U*H) (raw% 25*(U*Nat.pow d 2+C*Nat.pow g 2)))))))
theorem leaf_core {a x b t l u h z d g : Nat} (h' : leafT a x b t l u h z d g = true) :
    (Calc.BackProof.width b < 400+10*a ∧ 0 < z) ∧ cert (25*(400+10*a-Calc.BackProof.width b)) (25*(400+10*a+x)) z = true ∧
    (d+g+20 ≤ 40*l+Calc.BackProof.bonus h ∧ g+10*(h+1) ≤ 50*l+Calc.BackProof.bonus h) ∧
    (4*(t^2+250000)*(unit+sumF z b l u) ≤ 25*sumF z b l u*(d+g)^2 ∨ unit*d ≤ sumF z b l u*g ∧ unit*(4*(t^2+250000)) ≤ 25*(unit*d^2+sumF z b l u*g^2)) := by
  unfold leafT at h'
  rw [fe,fe,fe,fe] at h'
  simp only [both_iff,ble_iff] at h'
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h'
  refine ⟨h₁,h₂,h₃,?_⟩
  rcases pick_or h₄ with h | h
  · left; rw [ble_iff,U_eq] at h; exact h
  · right; rw [both_iff,ble_iff,ble_iff,U_eq] at h; exact h
theorem section_of' {a x b t l u h z d g : Nat} (h' : leafT a x b t l u h z d g = true) : Calc.BackProof.Section a x b t l u h z d g := by
  obtain ⟨⟨h₁,h₂⟩,h₃,⟨h₄,h₅⟩,h₆⟩ := leaf_core h'
  rw [sumF_eq'] at h₆
  exact ⟨h₁,h₂,cert_ok' h₃,h₄,h₅,h₆⟩
end
end BW.Fee
