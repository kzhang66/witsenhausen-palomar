/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GeoNormal

@[expose] public section

/-! ### V14GeoArrow -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

theorem sine_floor (hx : 0 ≤ x) :
    x-x^3/6+x^5/120-x^7/5040 ≤ sin x := by
  have h (t : ℝ) := hasDerivAt_id' t
  have a (z : ℝ) (hz : 0 ≤ z) : 0 ≤ z-sin z := sub_nonneg.mpr (Real.sin_le hz)
  have b (z : ℝ) (hz : 0 ≤ z) : 0 ≤ cos z-1+z^2/2 := by
    apply raise_zero (f:=fun t => cos t-1+t^2/2) (d:=fun t => t-sin t) _ (by norm_num) a hz
    intro t
    convert (((Real.hasDerivAt_cos t).sub_const 1).add (((h t).pow 2).div_const 2)) using 1
    ring
  have c (z : ℝ) (hz : 0 ≤ z) : 0 ≤ sin z-z+z^3/6 := by
    apply raise_zero (f:=fun t => sin t-t+t^3/6) (d:=fun t => cos t-1+t^2/2) _ (by norm_num) b hz
    intro t
    convert (((Real.hasDerivAt_sin t).sub (h t)).add (((h t).pow 3).div_const 6)) using 1
    ring
  have d (z : ℝ) (hz : 0 ≤ z) : 0 ≤ 1-z^2/2+z^4/24-cos z := by
    apply raise_zero (f:=fun t => 1-t^2/2+t^4/24-cos t) (d:=fun t => sin t-t+t^3/6)
      _ (by norm_num) c hz
    intro t
    convert ((((((h t).pow 2).div_const 2).const_sub 1).add
      (((h t).pow 4).div_const 24)).sub (Real.hasDerivAt_cos t)) using 1
    ring
  have e (z : ℝ) (hz : 0 ≤ z) : 0 ≤ z-z^3/6+z^5/120-sin z := by
    apply raise_zero (f:=fun t => t-t^3/6+t^5/120-sin t) (d:=fun t => 1-t^2/2+t^4/24-cos t)
      _ (by norm_num) d hz
    intro t
    convert ((((h t).sub (((h t).pow 3).div_const 6)).add
      (((h t).pow 5).div_const 120)).sub (Real.hasDerivAt_sin t)) using 1
    ring
  have f (z : ℝ) (hz : 0 ≤ z) : 0 ≤ cos z-1+z^2/2-z^4/24+z^6/720 := by
    apply raise_zero (f:=fun t => cos t-1+t^2/2-t^4/24+t^6/720)
      (d:=fun t => t-t^3/6+t^5/120-sin t) _ (by norm_num) e hz
    intro t
    convert (((((Real.hasDerivAt_cos t).sub_const 1).add (((h t).pow 2).div_const 2)).sub
      (((h t).pow 4).div_const 24)).add (((h t).pow 6).div_const 720)) using 1
    ring
  apply sub_nonneg.mp
  apply raise_zero (f:=fun t => sin t-(t-t^3/6+t^5/120-t^7/5040))
    (d:=fun t => cos t-1+t^2/2-t^4/24+t^6/720) _ (by norm_num) f hx
  intro t
  convert ((Real.hasDerivAt_sin t).sub ((((h t).sub (((h t).pow 3).div_const 6)).add
    (((h t).pow 5).div_const 120)).sub (((h t).pow 7).div_const 5040))) using 1
  ring

def deltaPoly (x : ℝ) :=
  x + (19/8)*((400/153)*x-(400/153)^2*x^3/6+(400/153)^3*x^5/120-(400/153)^4*x^7/5040)

theorem poly_disp (hx : 0 ≤ x) : deltaPoly x ≤ disp x := by
  have hh : (400/153:ℝ) = freq^2 := by rw [freq_sq];norm_num
  rw [disp,deltaPoly,hh]
  have ht := mul_le_mul_of_nonneg_left (sine_floor (mul_nonneg freq_pos.le hx)) freq_pos.le
  ring_nf at ht ⊢
  linarith only [ht]

theorem inv_cover {s : ℝ} (hs : s ∈ Icc (0:ℝ) 4.2) (hx : x ∈ Icc (0:ℝ) 0.72)
    (he : s ≤ deltaPoly x) : gamma s ≤ x := by
  obtain ⟨⟨h1,h2⟩,h3⟩ := gamma_spec hs
  exact (disp_mono.le_iff_le ⟨h1,by linarith⟩ ⟨hx.1,by linarith [hx.2]⟩).mp
    (h3.le.trans (he.trans (poly_disp hx.1)))

end Wits.Gaussian.V14.Geo
end
end

/-! ### V14GeoPressExit -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
variable {p : Parameters} {i j k n X Y I : ℕ}

def tailBound (D : ℕ) := natUp (40*bellUpper (2500*(D-40))) (D-40)

theorem exit_tail {D : ℕ} {x : ℝ} (hd : 126 ≤ D) (hx : (D:ℝ)/40 ≤ x) :
    (prec:ℝ)*TableBound.Q (x-1) ≤ tailBound D := by
  have prec_pos_real : 0 ≤ (prec:ℝ) := Nat.cast_nonneg _
  have hk : 0 < D-40 := by omega
  have hr : 0 < ((D-40:ℕ):ℝ) := by exact_mod_cast hk
  let a := ((D-40:ℕ):ℝ)/40
  have ha : 0 < a := by unfold a;positivity
  have hx' : a ≤ x-1 := by
    unfold a
    rw [Nat.cast_sub (by omega : 40 ≤ D)]
    push_cast
    linarith
  have hm : TableBound.Q a ≤ bell a / a := by
    rw [le_div_iff₀ ha,← moment_tail,TableBound.Q,
      ← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on (integrable_const _) Remote.centered_noise.1.integrableOn
      measurableSet_Ici (fun _ h => h)
  have hq : TableBound.Q (x-1) ≤ TableBound.Q a := measureReal_mono (Ici_subset_Ici.mpr hx')
  have hb := (bell_bounds (2500*(D-40))).2
  rw [show point (2500*(D-40)) = a by
    unfold point unit a
    rw [Nat.cast_mul]
    norm_num
    ring] at hb
  refine le_trans (mul_le_mul_of_nonneg_left (hq.trans hm) prec_pos_real) ?_
  rw [← mul_div_assoc,div_le_iff₀ ha]
  have hu := up_bound (40*bellUpper (2500*(D-40))) hk
  rw [Nat.cast_mul,Nat.cast_ofNat] at hu
  unfold a tailBound
  linarith only [hb,hu]

end Wits.Gaussian.V14.Geo
end

/-! ### V14GeoSourceData -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

def inspectAll (test : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => test n && inspectAll test n

theorem inspect_spec (test : ℕ → Bool) (h : inspectAll test n = true) (hi : i < n) :
    test i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [inspectAll,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | ht
    · exact h.1
    exact ih h.2 ht

def qLower40 (n : ℕ) : ℕ := (0xd289cf5a49003588f6b934000d9cc5f9595003760e45fbb400e149a5539d003947b41a16000e90348b541003b3dd135d9800f0fafc124d003d43a9945cc00f9327c29d1003f59adb6db40101ab9052dc00418050cab40010a680aada90043b808b5c04011369c8553b0046014e22c68011cb2b1915300485c9c8e078012644ba08d3004aca7251df8013021e0f47c004d4b50b3844013a4c315209004fdfbbefd480144c5c2179f0052883b4840c014f90b66797005545590fc60015aaf3dc490005817a2b7fd80166239445d5005affa8de3d00171f002cbff005dfdff58cb0017e16df35e70061133d441f8018a9a8c95c800643ffd1035801977d7b669f006784dc8dea801a4c229c1c1006ae27cfc67801b26b23949b006e59831697c01c07b02d6960071ea9720a6801cef46fbf2900759664f585401ddda20fbf600795d9c1478001ed2edbe70f007d40efaea7c01fcf574bd3c00814116b4b54020d30ced45100855ecbe44f8021de3dcd18600899acdd5c88022f11a0dfc8008df5df09a880240bd2ce5fc009270c5f63dc0252e9a2bd3600970c4d1525002659a3466cb009bc942f0cb40278d224424800a0a87a31e64028c94c5433800a5aac9ace0002a0e57b26bd00aad10c6f34c02b5c7baa8e900b01c21ccc2c02cb3f09b9d500b58ced6d04c02e14effb26800bb2457583b002f7fb4588ce00c0e34c047c0030f4796048800c6cabc62ad0032737bdf21b00ccdb9deb5f4033fcf9c564a00d316eaab8e403591322a0d100d97da15140003730654dea000e010c538010038dad49eb7f00e6d15e753a803a90c2ba32100edc079e462403c52737118700f4df2932ff003e202bca2bc00fc2e82ec7fc03ffa32051d40103afa285e2c041e0cd9d722010b63a8692a0043d4474d5a101134bba0099c045d4e910781011b6901c1bf4047e2fe269c50123bcaf383b0049fed3166fa012c47f7104cc04c28b5b00de01350c13211f804e60f50f90d013e0a4276cdc050a7e19f885014743c95c22c052fdcd1b6110150b9f1640cc055630a91b7f015a6e0972c38057d7ee6699701646165c69e805a5cce55acb016e95600094805cf2017448a01790b572c65805f97e0337350183c4afc86a40624ec461c9f018ec2d3cd03406517092d50b019a0732b3a90067f10b252a201a593417d95406add283b34f01b1687aba06c06ddbbfc58f001bd885e8c160070ed327ffd401c9f472b01dc07411e28d37801d6ae4280b000774a337816f01e3b75efb15407a968a34a6c01f1115ec351407df74d2116701febdde27ad40816ce4068bb020cbe7f23c00084f7b819d47021b14e962f2c0889833fbf710229c2ca427d408c4ec3baa090238c9d4d2dac0901bd4d06f702482bc1d8ab4093ffd6251aa0257ea4fcd080097fb380d73a02680742dd3f809c0e6c4b42602788464e9f9c0a039e60cfb60289638585bfc0a47e19ed4d3029aa679f2e380a8db7df286a02ac4f1d20c500ad52898dd2e02be5f4fa870c0b1e3b59a4bf02d0d8f7c89280b68f7c5be2502e3be0160bd40bb56597e18502f7105debff80c038ca12913030ad2047ac700c5374c8f72e031f04f1ac0900ca5260cd9950333ab27a5b300cf8a88069a70348c6ae0c5c80d4e044d29b0035e5991fa3700da541b25f1f037465e5f53bc0dfe6904e9b0038aedc1e48f80e5982af176d03a1f343051f40eb69730758103b9788bdd6d40f15af1d9dd003d17fc4308ec0f76d320014b03ea0b18f05780fda0bf5aef404031cbc2eae0103f6271177b041cb6e50e08c10a6df78cd850436dbcfb10fc11108c07427404518dbd29614117c712a7fb8046ccef36574011ea9803dc9b0488a1bd1d9ac125b09c7b08304a50869c01f012cdcfbd019104c2054d5c7881342f33d2fab04df9ac08d99013ba7db39bd904fdcb20634d41434789d4bf2051c98ce4ab2814b0ed888a8e053c062ff5bbc152fe614833e055c15af41c6015b16bf0daff057cc9ba1d3bc163588dd44d9059e24c26c44816bc46a912b705c0293dec7e41745af32c26105e2d9a617c1017d1cc67869f0606387805ec41860a842cc79062a48344dbb018f24ccdbc97064f0b5ee49d81986c41eb8b70674847efd9b81a1e1858d53c069ab61ee73941ab853ab4ed406c1a2cbe86441b558050fc2a06e94d161c6201bf5a88fbbb40711b7904dc501c98d6b7dd8b073ae4cfd06601d3f152389580764d76c5a6101de86e362056078f91ffdc1901e94ec5b9b6707bb1726573e41f449a07e53c07e7697db4de01ff781b630a108148ba59a76420adade84ad80842803f3e12c21672925ea21087149ed397202223fdfbf85f08a0eb535c35022e436fbd9f208d167167d19c23a7debab0b50902bfdc4a44c246effd09b440934f84b189682539a4d7f07209681309b21542607d86c7715099c12bf2366c26d9a52a9a1b09d0fa128862c27af15ae98fa0a06cbaad7ba828883493b48a0a3d8a2eadbc829650c7358480a753844163642a45a7e440230aadd890557502b2a11799abe0ae76db7b06c82c1253c2285d0b21fa5d340342cfe7947566b0b5d81227b8b02dee8c8c57b20b9a04a7766842ee2980d39640bd7878a2ceb82fdaa63df4e70c160c668463430d6c1897e920c5595d60268431d6f450d1610c96266f8f6a032db48e9f7a80cd7c0c73881c33e3c99f10f50d1a676df08d034f080ad55140d5e1cf1509943601784414640da2e3db57a3c3716ba83b5860de8beb229b203830517cb07e0e2faff7ce4b8394e472e87650e77ba29ee58c3a70a586bcb20ec0dfc1916ec3b97765fc74f0f0b2332da8b03cc2c38004750f5686ecc44983df29698a7800fa30d58dc9a83f26f944a7ce0ff0b8dafffc8405ff507acc0103f8bd114458419d934cf800108f8892c2ff442dfdd664e2b10e0b171336004426dc8addf2113308b6c3e68457299d625de118690a6c3a0846c31e46d8cd11db4b7d2b24c481872bdc14b12313b6e5547049729ffca3e6128862a6b79184ad1aea5209f12e0c34a9a8684c35a73793a1133a5f75d1b884d9e9211f5491395393b73be84f0c776eb9c813f152a5920c4507f5f63b055144eadb4f0bb051f751e0e23f14ad4c60be484537456af71e3150d30964b55454f6757079ba156e5c38c271c567db59beba215d0d120dff78580a1e7f70851634911caa054599bb73d488e16999def289f05b3286cb2c0516fff9501dff05cce93f12cfe1767a4ebbf2105e6fe5489a0f17d0a2626c9146016813ae222183af3486b8a061c26e00799518a699259f6986373b19fc0d619139575438b8652a51ebec951981e9a5a58c466e65483efc419f19717e007068a7bed167871a629f1f95d386a6e9607893f1ad50302adcf86c3adf2212db1b48c3f90f3fc6e0c9ee43d951bbde32c5ed206fe3d9d7b34a1c3461b7bc49471c0944b86991cac40a780e1c73a2d2532de91d2580f8fe750758a97c5818c1da0239a3f68c7777e83bbd251e1c2969c7754796ac71084761e9993365549c7b63375eebc91f1861bea51ec7d613c01841e1f9895b1343c87f64d7916b3c201a2fac0580c816e0c655fde209d303c66f28837cdc90da20212197deb865c859149e3285221a766fe3344487ab55e69060222e9df4b37c089cb01df75f222b73d0a81a448bf04ecb8579234144761e5f08e1b3d60e44123ccb45c0f048904bce0d65bc24598cceaba04928200f5c62924e7cdcdee49894bdd5f4eac72577774743e4496ff4c9b27a4260889155e4f89946642d8b50269b0300080dc9b931ba5307c272ee4bbf97089de571ae95bb27c42deaaf500a03d64a8fb84285ade1a4356ca29af2a5c89e28f2f4c545ebca4fe1967f510298c715299c58a766d6637bc22a27531551294a9d526bcd2ef2ac3994c8ce48ac4907486b832b6143235d064aec2748a378b2c004fb0a360cb1416ab537db2ca0bdf6f7dacb3c5e5ab10ff2d428ce48e994b64fe0fba79c2de5bb5320088b8df57e4c45f2e8a4807d2cbcbb744551bf902f3031b327998be0ea3db346c2fd776f0e70d8c0ae6dc6bc5f3080164811744c3539d06b230312a0e2ad0988c5fe2b39fd4031d55cf66b970c8ae11abe4f4328200f33cbf8cb634953ec5a332ff854a9888ce1dcad5b61f33df41391c980d0dd8e80f0f1348fd9aa01eccd3a28c514c5c3541bf9bc5244d66cbbee762e35f4f0edd1e88d93c14ac207d36a96b6a9685cdc108d8a105c375f2cc788af0deea1d343540381632a52c704e1c8ba02c93d38ce7a8f1d570e4ac59fa7a09398801fc19cf0e794f2cc9ae33a42c64e10b9cea8279d75f633afec4d2313d8ed74e4261f383bbbfac0fcd5cf06c2671a2d83c7a653e5b9dcf368352079323d3a0159b2dc4f669044756583dfacc0dfdcf0f96e87a97b343ebcc241e8b74fc78b2b926333f7fe0c7ee268ff8778980cff4044245e768ad029acc17df2f410989aff9fd505b29fbad1fe41d00d53244d508cee5b434f54297abcafb4a10bef8fe90f8d436061870748d0f148ff0c7b7442a2ae37de49123dd715d15144f504296ef59156b5656666a45c0e98ef3bd1189cfe65485d468dd737604491bd2bfaa89a9475bc93376ea91f0c8a446079482abb819e199224a4e0801d648faaa0e18275258bfa82856649cb90b33d54d28d17ef9d1ab4a9d6b39b7ecd2c1aca6d90ac4b703558c27992f67cb982cfc4c43eab6680d132b870efd6f44d1886e7c6989360ca8a7921d4dee057153471396460b04aa64ec461c720db93cbf86b9f2cc4f9b974d28059401e0834a8185073a15791a9d437fd251e058514c7b2b0314146e4d2059e3352261ffcec0cd4a4cf407ad3753008af3d6c914db824d4e53e53dbb727b9ab1512650b0750d54b79fa24acdd549763a5340355943f5f554fd580b4986fab75671914d105595b81edf40262574f904c77b655efb3c564add582e3731a650162771fe50725590d80c431f0165f583a6102359ed67bf88cc56976526f5d9a5acde6d3507f16cf976e8850f5baef8a3c67b9707edb8c3e775c9097ca21ee974066aa9ee855d72bed4f700577900e6736645e5568489b6dd7b1bb0c188b05f388e9f8c6897ea93b8fc37c601c2c4ad5b6582389883cf2f61003bb279ff185c9b12c421661e4b735dc405895c6ef6085c62c9992c2a56d8cf0bb2e105263aedbe4c893190867f02fab8649479a7be47d941da386cee8657a6cb6234b597b611b0b2996660af4a8e5699b4fb25ea51367473b99843a19eea6e573d8e682e0bd1e7d89a2862e4b6c9669151a1d6ad71a622dad8402669fc60a0fef95a9c05c88aa576ae3d97d48171ad5e9bd74a516bcb7ecf0e9e5b0fd813037606cb34aafb294db49cf4f2cdd66d9b37359f07db83cdf737d9c6e833e74bddd1bbdd28fd9a1a6f6b5a7eebf51bf7db9d52b55705385646d921c31e7a38bff3713bb93462f19c6bf52633ffb >>> (50*n))%1125899906842624
def qUpper40 (n : ℕ) := qLower40 n + 10

def tailTest (n : ℕ) := decide (
  0 < qLower40 n ∧ qUpper40 n ≤ prec ∧
  (qLower40 n:ℤ) ≤ leftQ (500*n) ∧ rightQ (500*n) ≤ (qUpper40 n:ℤ))

theorem tail_first : inspectAll tailTest 25 = true := by decide +kernel

end Wits.Gaussian.V14.Geo
end
end

/-! ### V14GeoStripe -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

def blockBase : ℕ := 2^128
def stripe (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => stripe f j + (f j <<< (128*j))

def wordAt (w j : ℕ) := (w >>> (128*j)) % blockBase

theorem blockBase_pos : 0 < blockBase := by decide

theorem stripe_sum (f : ℕ → ℕ) (n : ℕ) :
    stripe f n = ∑ k ∈ Finset.range n, f k*blockBase^k := by
  induction n with
  | zero => simp [stripe]
  | succ n ih =>
    rw [stripe,ih,Finset.sum_range_succ,blockBase,Nat.shiftLeft_eq,pow_mul]

theorem word_eq (w j : ℕ) : wordAt w j = w / blockBase^j % blockBase := by
  rw [wordAt,Nat.shiftRight_eq_div_pow,blockBase,pow_mul]

def obsScale (j : ℕ) := 150000 + 1000*j
def oldPrice (j : ℕ) := bellUpper (obsScale j + 559000)
def bandPrice (g j : ℕ) := bellUpper (obsScale j - g)

end Wits.Gaussian.V14.Geo
end
end

/-! ### V14InlineE6Exp -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.V14.InlineE6
open Parameters Local Local.Low TableBound Real Geo
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

def scale : ℕ := 1000000*2^repeats
def lowerPow (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k+1 => let m := lowerPow n k; m*m/scale

def low (b : ℕ) := lowerPow (scale-b*b) repeats

theorem scale_pos : 0 < (scale:ℝ) := by unfold scale;positivity

theorem lowerPow_le (n k : ℕ) :
    (lowerPow n k:ℝ)/scale ≤ ((n:ℝ)/scale)^(2^k:ℕ) := by
  induction k with
  | zero => simp [lowerPow]
  | succ k ih =>
    rw [pow_succ,pow_mul,sq]
    refine le_trans ?_ (mul_self_le_mul_self (by positivity) ih)
    rw [lowerPow,div_le_iff₀ scale_pos]
    exact (down_ratio _ _ (by decide : 0 < scale)).trans_eq
      (by push_cast;field_simp [scale_pos.ne'])

theorem low_le (b : ℕ) : (low b:ℝ)/scale ≤ exp (-((b:ℝ)/1000)^2) := by
  apply le_trans (lowerPow_le ..)
  rcases le_total (b*b) scale with h|h
  · apply repeated_exp (by positivity)
    rw [Nat.cast_sub h,Nat.cast_mul,sub_div,div_self scale_pos.ne']
    unfold scale repeats
    norm_num
    ring
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,zero_pow (by positivity)]
  exact (exp_pos _).le

theorem high_ge {b : ℕ} {s : ℝ} (hs : |s| ≤ (b:ℝ)/1000) :
    (low b:ℝ)*exp (s^2) ≤ scale := by
  have hl := low_le b
  rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ scale_pos (exp_pos _),one_mul] at hl
  refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)) hl
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs 2

end Wits.Gaussian.V14.InlineE6
end
