/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP98Proof003_T
public import WitsBenchmark.PracLocationWeights

@[expose] public section

/- V14FitPathPoolFinish -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Pool
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2400000
set_option Elab.async false

theorem farthest : ∀ j : Fin 19, upto j ≤ 813 := by decide +kernel

theorem open_gate (i : Fin 1201) (j : Fin 19) :
    Envelope.loss (coord (redAt i j)-200) ≤ (strike i : ℤ) := by
  unfold Envelope.loss strike
  apply le_trans _ (Int.ofNat_le.mpr (le_max_left _ _))
  exact Int.ofNat_le.mpr (cap_mono (by simp only [coord,redAt];omega) (by omega))

theorem closed {i : Fin 1201} {j : Fin 19}
    (ha : required j ≤ i.val) (hb : i.val < upto j)
    (h : ∀ u : Vertex, u.coord.val < i.val →
      -100*Envelope.loss (coord u) ≤ left100 label u) :
    -100*Envelope.loss (coord (redAt i j)) ≤ left100 label (redAt i j) := by
  have hh := red_debit ha hb
  have hv := optimal (redAt i j)
  unfold left100
  generalize label (redAt i j) = z at hv ⊢
  cases hv with
  | start =>
    have ho := open_gate i j
    change _ ≤ 100*((vertexPay (redAt i j):ℤ) +
      (opening (redAt i j)/100-Envelope.loss (coord (redAt i j)-200))) + _ - _
    omega
  | @step u _ z hz hl =>
    have hu := h u (goes_up hl.1)
    have ht := short_gate hl.1 hl.2
    have hg : label u ≤ z := csInf_le (prefix_bounded _) hz
    unfold left100 at hu
    change _ ≤ 100*((vertexPay (redAt i j):ℤ)+(z+shortFee u (redAt i j))) + _ - _
    omega

def lastRed := ∀ j : Fin 19, ∀ i : Fin 1201, i.val < 1190 → upto j ≤ i.val →
    -100*Envelope.loss ((i.val:ℤ)-600) ≤ left100 label (redAt i j)

theorem packed_coarse : (∑ j : Fin 19, (1190 - upto j)) = 9103 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Finset.sum_empty]
  decide +kernel

end Wits.Gaussian.V14.FitPath.Pool
end
end

/- V14FitPathRamp -/
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath.Ramp
open Local Local.Numbers Local.Table
set_option maxHeartbeats 2300000
set_option maxRecDepth 2800
set_option Elab.async false

variable {a b s i t : ℕ}

theorem increasing (b : ℕ) : Monotone (fun n => up n b) := by
  intro n m h
  unfold up
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h _) _)

theorem hmono (b k : ℕ) (h : a ≤ s) : horner a b k ≤ horner s b k := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    rw [horner,horner]
    exact Nat.add_le_add_left (increasing _ (Nat.mul_le_mul ih h)) _

theorem pmono (k : ℕ) (h : a ≤ s) : power a k ≤ power s k := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [power,power]
    exact increasing _ (Nat.mul_le_mul ih ih)

theorem emono (b : ℕ) (h : a ≤ s) : expUpper a b ≤ expUpper s b :=
  pmono 6 (hmono _ _ h)

theorem epos (a : ℕ) : 0 < expUpper a (1250*512*512) :=
  lt_of_lt_of_le (by decide +kernel : 0 < expUpper 0 (1250*512*512)) (emono _ (Nat.zero_le _))

theorem four {u v x y : ℕ} (hu : u ≤ x) (hv : v ≤ y) : u*u*v*v ≤ x*x*y*y :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hu hu) hv) hv

theorem node_le (hs : s ≤ b) (hi : i ≤ t) : node s 512 i ≤ node b 512 t :=
  emono _ (four hs hi)

theorem pair_le (hs : s ≤ b) (hi : i < t) : valueAt s 512 i ≤ 2*node b 512 t := by
  rw [valueAt,two_mul]
  exact Nat.add_le_add (node_le hs hi.le) (node_le hs hi)

def left (a b t : ℕ) :=
  up (2*node b 512 (4*t+4)*50) (hundred a 512 (4*t))

def right (b t : ℕ) :=
  up (2*node b 512 (512-4*t)) 2

theorem charge_le (ha : a ≤ s) (hb : s ≤ b) (hl : 4*t ≤ i) (hr : i < 4*t+4) :
    Table.charged s 512 i ≤ left a b t := by
  have he : hundred a 512 (4*t) ≤ hundred s 512 i := by
    have hh : 4*(a-1)*(4*t) ≤ 4*(s-1)*i :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right ha _)) hl
    unfold hundred
    split_ifs <;> omega
  unfold Table.charged left
  apply (Location.up_anti _ (hundred_pos _ _ _) he).trans
  exact increasing _ (Nat.mul_le_mul_right _ (pair_le hb hr))

theorem right_le (hb : s ≤ b) (hl : 4*t ≤ i) (hi : i < 512) :
    denB true s 512 i ≤ right b t := by
  simp only [denB,if_true,unweighted,right]
  exact increasing 2 (pair_le hb (show 512-1-i < 512-4*t by omega))

def wide (t : ℕ) := max (4*t+4) (512-4*t)
def lowerFactor (a b t : ℕ) :=
  min (unit*(a-1)^3/b^3)
    (unit*unit*(a+1)^3/(expUpper ((2*b+1)*wide t*wide t) (exponentD 512)*b^3))

theorem quot {n m u v : ℕ} (h : n ≤ m) (hk : 0 < u) (hl : u ≤ v) : n/v ≤ m/u :=
  (Nat.div_le_div_right h).trans (Nat.div_le_div_left hl hk)

theorem factor_le (ha : a ≤ s) (hb : s ≤ b) (hs : 0 < s) (hl : 4*t ≤ i) (hr : i < 4*t+4) :
    lowerFactor a b t ≤ factorM s 512 i := by
  have ht : top 512 i ≤ wide t := max_le
    (le_trans hr (le_max_left _ _))
    (le_trans (Nat.sub_le_sub_left hl _) (le_max_right _ _))
  have hp : s^3 ≤ b^3 := Nat.pow_le_pow_left hb 3
  have hz := pow_pos hs 3
  apply min_le_min
  · exact quot (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le_sub_right ha _) _)) hz hp
  refine quot (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right ha _) _))
    (Nat.mul_pos (epos _) hz) (Nat.mul_le_mul (emono _ ?_) hp)
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) ht) ht

def amountAt (a b j t : ℕ) := cell (left a b t) (right b t) 64 j (lowerFactor a b t)

theorem charge_cell (ha : a ≤ s) (hb : s ≤ b) (hs : 0 < s) (hS : s ≤ 200)
    (hl : 4*t ≤ i) (hr : i < 4*t+4) (hi : i < 512) {j : ℕ} (hj : 0 < j) :
    amountAt a b j t ≤ cellPay true s 64 j 512 i (factorM s 512 i) := by
  have hp := Location.charge_positive hS hi
  unfold amountAt cellPay cell
  exact quot (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (factor_le ha hb hs hl hr)))
    (by positivity)
    (Nat.add_le_add (Nat.mul_le_mul_right _ (charge_le ha hb hl hr))
      (Nat.mul_le_mul_left _ (right_le hb hl hi)))

end Wits.Gaussian.V14.FitPath.Ramp
end
end

/- V14FitPathRampLower -/
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath.Ramp
open Local Local.Numbers Local.Table
set_option maxHeartbeats 2800000
set_option maxRecDepth 2000
set_option Elab.async false

variable {a b s i t j : ℕ}

theorem run4 {f g : ℕ → ℕ} (h : ∀ t i, 4*t ≤ i → i < 4*t+4 → i < 512 → f t ≤ g i)
    {n : ℕ} (hn : n ≤ 128) : 4*run f n ≤ run g (4*n) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    specialize ih (by omega)
    have h0 := h n (4*n) (by omega) (by omega) (by omega)
    have h1 := h n (4*n+1) (by omega) (by omega) (by omega)
    have h2 := h n (4*n+2) (by omega) (by omega) (by omega)
    have h3 := h n (4*n+3) (by omega) (by omega) (by omega)
    rw [show 4*(n+1)=4*n+4 by omega,run,run,run,run,run]
    omega

def passes (a b j : ℕ) :=
  1450000*(100*64*64*denominator 512) + denominator 512*10^8*35*j*j ≤
    pref a*(4*run (amountAt a b j) 128)*(100*64*64)

end Wits.Gaussian.V14.FitPath.Ramp
end
end

/- V14FitPathRampBands -/
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath.Ramp
open Local Local.Table
set_option maxHeartbeats 15000000
set_option maxRecDepth 3400
set_option Elab.async false

theorem r0 : passes 102 112 14 := by unfold passes;decide +kernel
theorem r1 : passes 113 120 16 := by unfold passes;decide +kernel
theorem r2 : passes 121 125 16 := by unfold passes;decide +kernel
theorem r3 : passes 126 128 16 := by unfold passes;decide +kernel
theorem r4 : passes 129 130 15 := by unfold passes;decide +kernel
theorem r5 : passes 131 131 16 := by unfold passes;decide +kernel

end Wits.Gaussian.V14.FitPath.Ramp
end
end

/- V14FitPathRampData -/
section
noncomputable section
namespace Wits.Gaussian.V14.FitPath.Pool
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 40000000
set_option maxRecDepth 4800
set_option Elab.async false

def bound (i : ℕ) := (0x449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc455d449cc29f9449cbfa1f449cbb990449cb931c449cb25a3449caa51d449ca1c8b449c9617b449c89d0b449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c891dd449c89172449c85bb2449c83b5f449c7d0d0449c75a63449c6ef84449c6a5fc449c69a5c449c67a10449c6427d449c5cece449c53ff2449c4c360449c3f496449c320a8449c28112449c1dd15449c12a09449c0421e449bf33e3449be313e449bced32449bbb413449ba39d7449b8b1c6449b71fa5449b595a4449b42068449b2c7d5449b1308a449b076f6449afc6ec449aeedd1449ae0c15449ad6365449acb204449abe728449ab0923449aa1d10449a8e478449a79d71449a64269449a4c9fa449a3473f449a1f5c4449a07d514499ee8704499da6804499d04b94499c20514499b54504499a502c4499901234499838374499763f8449967bc9449954bfb44994203444992abb9449913b5d4498fa1e04498dcf354498c1b474498a5b2f44988877244986567e449842c2d44981d67f4497f384b4497c75e2449799178449768cb4449741a634497182b44496edfa34496c1dd744968fe6e44965e0b14496279494495ee7f54495b2fee449577b8d44953693b4494f2c794494acfaa449462802449415dfe4493c54c7449371028449318e4f4492be0e544925c9504491fc82b4491a685844914a87d4490ea02a4490882314490217c0448fb7fb1448f4d286448edb93e448e6856a448dfba79448d8ce04448d1fbc9448cac66e448c33c43448bb8068448b35341448aaeaaa448a2200844899062d4488fded44488682f74487ce51d4487319b444868d9f74485e67f4448534a8644848172b4483d14a844831ab73448261b3b44819f66b4480d8062448009c39447f3347a447e593d0447d74408447c8c901447b99b1a447aa51814479ac8654478b8cdc4477bcd6b4476b7f234475aa2fb44749444b447385be84472728fa447153a3444702cddc446efb21a446dbe120446c78645446b25e5c4469ca8774468649ff4466f239e446577c1b4463ef5c544625c7c64460bd765445f11a32445d6140f445bacc564459f3468445830156445662a664454848fc44529a02a4450a142b444e997b0444c83397444a5f01f44482a8c14445e735f444395914444132229443ec0a48443c3db404439ab4d144370646b4434530dc44318c415442eb3e04442bcb8a44428d4a944425d19134422bbd93441f93162441c559dd44190435a4415a173d441227b47440e9a5d7440af7b6e44074037144037231243ff8c79343fb9326343f7818b143f359ef343ef193e643eac232a43e652ef643e1ce46d43dd33d9643d88309543d3b759e43cee0bc143c9f20cf43c4e8c5543bfc23af43ba804b343b5232e243afab86d43aa17a4e43a464986439e9358c4398a3e6c43929751d438c6c67c43862842e437fc2b7043793d12843729756e436bd6c7d4364fee3d435e0699c4356ec17d434fac9c7434849de44340c3fb2433917f384331475a543294fa794321340a04318f2ae743108918b4307fbaef42ff4942b42f66da6c42ed6741f42e438a5742dae040442d15ba1b42c7ac82f42bdd3ad042b3cdddd42a99b8d8429f3e5114294b397e4289f8d74427f10a704273f983b4268b0c6f425d3a2ce425194bd14245bc1a04239b16ac422d760a542210662642146446842078e44b41fa82de041ed4347141dfcde2a41d220f6b41c43f80d41b625e7f41a7d2b4c41994aea9418a88876417b8eebd416c5d2e1415cef6e2414d487dc413d71117412d5f3ff411d168d5410c8fe1d40fbcac7b40eac9ba640d987f1640c8086cd40b648b0d40a448c3340920b448407f8b1aa406ccbc044059cbf35404689d2d4033055c9401f3af10400b2f1313ff6dd31d3fe247d103fcd6c90b3fb84b1b43fa2e46503f7ecf1e53f5832eb73f31314ca3f09cfaf53ee20b6f43eb9e2aa23e915a2f33e686deb43e3f1f2053e15709b43deb5f3193dc0ee40b3d961c1063d6ae9bd43d3f65fcc3d13897c73ce74f46b3cbab85453c8dc26f03c607070b3c32c1d303c04b8eed3bd8b79e63badee3ea3b82c52483b573f86a3b2b5a4673aff162a63ad27773d3aa579f0a3a781f4123a4a6adba3a1c590d739edef85639bf2be0e39900c7f33960967153930c5e5b39009c60238d01cef2389f44a9f386e172f9383c93098380ab995e37d899cb937a62c99837736d4b537405d1b0370cfa13436d9474ec36a54487b3670f457a363c53d1e36076510f35d229774359ca067b3566cd7a43530ad6db34fa458ab34c393a11348c99caa34555a2f3341dd2b4333e60715f33aebe2df3378f67323342e964a330c9514a32d5fc462329f1f4603267ff21e32309cf3b31f8f8b3f31c1153e9318902f903150b66c831182a3aa30df62e5c30a65da8b306d1fb9a3033a5c222ff9f55f52fc00aeed2f85f23b52f4baa2702f112e6402ed67e4042e9b9c5742e60881102e25442552de9d05c72dae2f01a2d72605a82d36663212cfa416b22cbdf326c2c817d1172c44df6c92c081cc852bcb348232b8e2a3eb2b50fc3092b13af2212ad6407c62a98b53992a5b0b4472a1d4844229df7394129a183dbf29637d3db29255dfa628e72a4a628a8e0a80286a841a1282c1510027ed949fa27af053e62770662862731bbb2226f303b8026b4421ee2675769542636a280425f7c865b25b8e71be257a0305e253b1a68424fc33b9824bd520c2247e6f552243f8eb542400b0a4c23c1d5c30238301422234431f1b23056af0022c6ac8702287f763d22494eba3220ab161021cc2223c218da1e6d214f309bb2110d20c920d284c6e20944afca20562a5c0201821e6e1fda2f97a1f9c564861f5e951771f20ee2cb1ee362e8c1ea5f326a1e68a19bd1e2b6e66d1dee5a0651db167a101d74964a01d37e75bc1cfb5d4021cbef749b1c82b73dc1c46a0a671c0ab60341bcef37a81b935b6501b57ede201b1cab7161ae1967d31aa6aedd01a6bf52db1a316bd2d19f71286419bceab7a1982f7753194937dd2190fab67b18d653172189d31187186444cdf182b8f60b17f314f5117bad2e091782c9b14174afb202171367dc116dc10b4116a4f574b166e17b11163777c5e160115e9c15caf33ee159510d72155f6e850152a0cf4514f4edfbe14c011007148b76a43145721def14231227e13ef473ec13bbc12e21388808d2135586d9a1322d395012f06742e12be42e1f128c66e69125ad349712298881511f887d8e11c7d0f1d11976422c1167427ec11376d6001107e43b510d8a92db10a9b9edb107b16fa1104cc1199101eb7f990ff0fbe770fc38d7480f966d1090f699a8670f3d15ee60f10dfe440ee4f86600eb96032c0e8e174e70e631d4710e38728710e0e1760f0de40b9360dba4f42b0d90e2cea0d67c66cf0d3ef9db80d167d33b0cee50c0e0cc674b120c9ee8ba10c77ace460c50c165c0c2a2671d0c03dbacb0bdde11580bb846c860b92ff05d0b6e07d000b49603880b25082e50b00ff5b50add45a1c0ab9daf040a96bf3510a73f25700a51743e30a2f44cf10a0d63eab09ebd16f209ca8d3ac09a99725a0988ef078096894b5f09488802d0928c8bf4090956b7708ea31b8908cb598bb08accdf6e088e8ebfc08709ba930852f4738083598de7081888a4f07fbc383607df4931407c31965f07a733d6d078b9836507704636407553d869073a7dd4a072006cd30705d81a706ebf165906d25257406b8fa943069fe9c1d06871f830066e9b78f06565d449063e648e30626b119e060f4251905f817d1f05e13135505ca8e14f05b42e08a059e10d76058835e6705729ce45055d455f505482ee090533590ea051ec3598050a6d51004f65684e04e27e85b04cee4e0304bb8921604a86ad8d0495899180482e4d7a04707c36e045e4f38d044c5d689043aa650404292978a0417e68870406dcf4403f60c39703e573e0303d51371103c4ea73303b4f86ce03a53ce710395b766a03866773403774c9320368664d00359b4276034b35a88033cea577032ed1b8a0320eb55003133751d0305b4d3302f8631f002eb41ba602de502c802d18dfe802c4fab5b02b8964e902ac6112a02a05924402947e0c70288cf52e027d4c83f0271f527b0266c8c95025bc6f380250ef3080246410ca023bbc13c02315fd1102272bd17021d1fa3102133ad2902097cef201ffe585901f67425d01ed285fd01e401c2501daffdf901d22247901c9688c801c0d240e01b85ef7e01b00e44501a7dfba7019fd2f000197e779401901ced2018872e210180e8ef901797ead9017233b49016b079fb0163fa06e015d0a867015638b99014f843cc0148ecad2014271a8a013c12cdf0135cfbb5012fa811f01299dfab0123ae7a2011dd934401181dcba01127be52010cf31b2010782dd101022ad3e00fceaab300f7c20cc00f2b0a5200edb620900e8d22d000e40477400df4caed00daaa83300d61da4400d1a5c2b00cd4290600c8f3c0100c4b904200c09211100bc7e9af00b87e57300b490fbe00b0b640000aceddb600a93785a00a592f8e00a1ffeda009e7e1f9009b0d49e0097ad27c00945d76a00911df48008dee5ee008ace7540087bdf780084bca540081ca415007ee68c8007c114a300794a3d80076912b10073e5d6f00714807a006eb7838006c341120069bd79100675382d0064f5f8d0062a4a3b00605f4f5005e25c64005bf7d4d0059d54780057bdebe0055b19060053b002d0051b9136004fcc925004dea4f9004c121d3004a43cd700487f31b0046c41ef004512683004369e2c0041ca638004033bfb003ea5ceb003d2067b003ba3616003a2e9520038c1dbc00375d0d90036000630034aa9f600335cb450032162180030d6c2d002f9e750002e6d15e002d4282d002c1e9b5002b013e10029ea4a50028d9a0b0027cf21c0026caaec0025cc28c0024d372d0023e06ed0022f300600220b0b700212873100204b1cb001f72ed3001e9fca1001dd1993001d0840f001c43a89001b83b71001ac853e001a1167a00195edaa0018b09620018068330017608bd0016be9a50016209900015867300014f013f00145d6700013ce590001342d580012bac9e00123623d0011b4d05001136bd50010bbd8f00104411f000fcf573000f5d982000eeec41000e82caf000e199cc000db32aa000d4f647000cee3c4000c8fa26000c33897000bd9c7f000b8243a000b2cf0d000ad9c42000a88b2e000a39b1a0009ecb630009a1b57000958a570009117bf0008cc2f2000888b5300084704b0008071420007c8da000078c4e000075166f0007181c00006e064e0006aa39500067590c00064263f000610aa50005e05c80005b1730000583e6a000557afe00052cd000005036da0004db3930004b42c700048e3350004692ca000445132000421e1f0003ff9400003de2470003bd8ea00039dcdc00037edd6000360b900003435c3000326c2c00030a9340002ef4320002d4dab0002bb2560002a21f5000289c4900027211b00025b02c00024494800022ec350002198be000204eae0001f0dcf0001dd5f20001ca6e10001b80700001a626c000194ca8000183ef700017392d000163b1e00015449e000145588000136db0000128cef00011b31f00010e01b0001013bd0000f4db50000e8e390000dd4fb0000d21d80000c74b00000bcd630000b2bd10000a8fde00009f96a00009685900008dc8f0000855f000007d4620000757c900006e00d000066d1400005fec600005950c000052fcd00004cef500004726c000041a1d00003c5f40000375dc0000329c100002e18f000029d35000025c9e000021fbb00001e67900001b0c6000017e94000014fd100001246e00000fc5b00000d78a00000b5ec000009774000007c130000063bb000004e61000003bf7000002c71000001fc30000015e2000000ec1000000a5700000089800000089800000089800000089800000089800000089800000089800000089800000089800000089800000089800000089800000089800000034500000003800000003700000003600000003600000003500000003500000003400000003400000003300000003300000003300000003200000003200000003100000003100000003100000003000000002f00000002f00000002f00000002e00000002e00000002e00000002d00000002d00000002d00000002d000000000 >>> (36*i)) % 68719476736
def budget (i : ℕ) :=
  max (cap (i+1-102)) (max (over (i+1-132)) (bound (i+1-88)))

def offset (i : ℕ) (j : Fin 19) := read (pack (redRow j) 201 * tape) (i+100) / 100000000
def latest : Fin 19 → ℕ := ![681, 697, 712, 726, 740, 752, 764, 775, 785, 795, 804, 812, 820, 827, 833, 839, 844, 849, 853]
def thresholds : Fin 19 → ℕ := ![601, 601, 601, 601, 601, 601, 601, 601, 601, 601, 539, 515, 495, 479, 466, 455, 445, 437, 430]

theorem stable : ∀ i : Fin 1201, bound i.val ≤ bound (i.val+1) ∧ bound (i.val+1) ≤ cap (i.val+1) ∧
    (cap (i.val+1) ≤ bound (i.val+1) ∨
     budget i.val + offset i.val 0 + 2200 ≤ bound (i.val+1)) := by decide +kernel

theorem bands : ∀ j : Fin 19, upto j ≤ latest j ∧ latest j ≤ upto j + 132 ∧
    latest j ≤ 855 ∧ 430 ≤ thresholds j ∧ thresholds j ≤ 601 := by decide +kernel

theorem selected : ∀ j : Fin 19, ∀ d : Fin 132,
    upto j+d.val < latest j →
      budget (upto j+d.val) + offset (upto j+d.val) j + 2200 ≤ cap (upto j+d.val+1) := by
  decide +kernel

theorem active : ∀ j : Fin 19, ∀ d : Fin 171, thresholds j+d.val ≤ 600 →
    budget (thresholds j+d.val) + budget (1200-(thresholds j+d.val)) +
    offset (thresholds j+d.val) j + 16696364328 + 2200 ≤ 34997819917 := by
  decide +kernel

end Wits.Gaussian.V14.FitPath.Pool
end
end

/- V14FitPathRampFee -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Pool
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2800000
set_option maxRecDepth 2400
set_option Elab.async false

variable {i : Fin 1201} {j : Fin 19} {u v : Vertex}

theorem ordered : ∀ j : Fin 19, ∀ k : Fin 201, redRow j k.val ≤ redRow 0 k.val := by
  decide +kernel

theorem exact_offset (i : Fin 1201) (j : Fin 19) :
    valueAt (coord (redAt i j)) (redRow j) / 100000000 = offset i.val j := by
  rw [valueAt,tape_eq,show (coord (redAt i j)+700).toNat=i.val+100 from
    by simp only [redAt,coord];omega]
  rfl

theorem offset_upper (i : Fin 1201) (j : Fin 19) : offset i.val j ≤ offset i.val 0 := by
  rw [← exact_offset i j,← exact_offset i 0]
  apply Nat.div_le_div_right
  let x := coord (redAt i j)
  change valueAt x (redRow j) ≤ valueAt x (redRow 0)
  have hx := lower_coord (redAt i j)
  have hy := upper_coord (redAt i j)
  rw [packed hx hy (red_max j),packed hx hy (red_max 0)]
  apply Finset.sum_le_sum
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hm : (coord (redAt i j)+100-k).toNat < 201 := by omega
  exact Nat.mul_le_mul_right _ (ordered j ⟨_,hm⟩)

theorem monotone_bound {a b : ℕ} (h : a ≤ b) (hb : b ≤ 1201) : bound a ≤ bound b := by
  induction b,h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact le_trans (ih (by omega)) (stable ⟨k,by omega⟩).1

def subsidy (u : Vertex) :=
  match u.kind with
  | .fine _ _ => cap (u.coord.val+1)
  | .coarse _ => bound (u.coord.val+1)
def Safe (u : Vertex) := -100*(subsidy u:ℤ) ≤ left100 label u

theorem normal (h : Safe u) : -100*Envelope.loss (coord u) ≤ left100 label u := by
  rw [Envelope.loss,show (coord u+601).toNat=u.coord.val+1 by unfold coord;omega]
  unfold Safe subsidy at h
  have hh := (stable u.coord).2.1
  split at h <;> omega

theorem angle {a b : Fin 51} (hu : u.kind = .fine a b) (i : Fin 1201) (j : Fin 19) :
    Collar.overlapBill u (redAt i j) ≤ ∑ k ∈ betweenSet u (redAt i j),
      lowNat (coord (redAt i j)) (16+j.val) k := by
  apply Finset.sum_le_sum
  intro k _
  simp only [Collar.piece,redAt,hu]
  exact min_le_right _ _

end Wits.Gaussian.V14.FitPath.Pool
end
end

/- V14FitPathRampEnd -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Pool
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2600000
set_option maxRecDepth 2400
set_option Elab.async false

variable {i : Fin 1201} {j : Fin 19} {u v : Vertex}

def shorter (i : Fin 1201) := ∀ u : Vertex, u.coord.val < i.val → Safe u

def strictRed := ∀ j : Fin 19, ∀ i : Fin 1201, i.val < 1190 → latest j ≤ i.val →
    -100*Envelope.loss ((i.val:ℤ)-600) ≤ left100 label (redAt i j)

end Wits.Gaussian.V14.FitPath.Pool
end
end

/- V14FitPathRampMarks -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Pool
open Local Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 2600000
set_option maxRecDepth 2400
set_option Elab.async false

variable {i : Fin 1201} {j : Fin 19} {v : Vertex}

theorem ceiling (v : Vertex) : vertexTarget v ≤ 16696364328 := by
  unfold vertexTarget mark
  split_ifs <;> omega

def startIndex (j : Fin 19) := if j.val = 0 then 315 else if j.val < 6 then 305 else 277

theorem designated (hv : 0 < vertexTarget v) :
    ∃ j : Fin 19, v.kind = .coarse j ∧ startIndex j ≤ v.coord.val := by
  have h : (|coord v| ≤ 285 ∧ bandD v 16) ∨ (|coord v| ≤ 295 ∧ bandD v 17) ∨
      (|coord v| ≤ 323 ∧ bandD v 22) := by
    by_contra! hh
    have ha : ¬(|coord v| ≤ 285 ∧ bandD v 16) := fun z => hh.1 z.1 z.2
    have hb : ¬(|coord v| ≤ 295 ∧ bandD v 17) := fun z => hh.2.1 z.1 z.2
    have hc : ¬(|coord v| ≤ 323 ∧ bandD v 22) := fun z => hh.2.2 z.1 z.2
    simp [vertexTarget,mark,ha,hb,hc] at hv
  rcases h with ⟨hx,j,hj,hl⟩|⟨hx,j,hj,hl⟩|⟨hx,j,hj,hl⟩ <;>
    refine ⟨j,hj,?_⟩ <;> rw [abs_le,coord] at hx <;> unfold startIndex <;> split_ifs <;> omega

def innerMarks := ∀ j : Fin 19, ∀ i : Fin 1201, startIndex j ≤ i.val → i.val < thresholds j →
    vertexTarget (redAt i j) + (vertexPay (redAt i j):ℤ) ≤
      label (redAt i j)+label (mirror (redAt i j))

theorem remaining_marks : (∑ j : Fin 19, (thresholds j - startIndex j)) = 4830 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Finset.sum_empty]
  decide +kernel

theorem remaining_coarse : (∑ j : Fin 19, (1190 - latest j)) = 7702 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Finset.sum_empty]
  decide +kernel

end Wits.Gaussian.V14.FitPath.Pool
end
end

/- V14ChainShieldCode -/
section

noncomputable section
namespace Wits.Gaussian.V14.FitPath.Pool.Shield
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Chain.Envelope Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 4800
set_option Elab.async false
variable {u : Vertex} {i : Fin 1201} {j : Fin 19} {k : Fin 27} {g : Fin 5}


def tier (r : Fin 19) : Fin 5 :=
  if r.val=0 then 0 else if r.val < 4 then 1 else if r.val < 8 then 2 else
  if r.val < 13 then 3 else 4

def highest : Fin 5 → ℕ := ![0,3,7,12,18]
def lowest : Fin 5 → Fin 19 := ![0,1,4,8,13]

def starts : Fin 27 → ℕ :=
  ![102,109,114,118,121,124,127,129,131,132,134,136,138,140,142,
    144,146,148,150,153,156,159,162,165,169,174,181]

def stops : Fin 27 → ℕ :=
  ![108,113,117,120,123,126,128,130,131,133,135,137,139,141,143,
    145,147,149,152,155,158,161,164,168,173,180,199]

theorem covers : ∀ d : Fin 98, ∃ t : Fin 27, starts t ≤ 102 + d.val ∧ 102+d.val ≤ stops t := by
  decide +kernel

theorem profile_order : ∀ t : Fin 19, ∀ n : Fin 201,
    redRow t n.val ≤ redRow (lowest (tier t)) n.val ∧
    profileInt 16 n.val ≤ profileInt (16+t.val) n.val := by decide +kernel

theorem tier_top : ∀ t : Fin 19, t.val ≤ highest (tier t) := by decide +kernel

def credit (w : ℕ × ℕ) (r : ℕ) :=
  (w.2 - 10^8*(17+r)*w.1*w.1)/(100*64*64)

def score (t : Fin 27) (w : ℕ × ℕ) := 0 < w.1 ∧ w.1 ≤ 128 ∧
  w.2*denominator 512 ≤ pref (starts t)*(4*run (Ramp.amountAt (starts t) (stops t) w.1) 128)*(100*64*64)

end Wits.Gaussian.V14.FitPath.Pool.Shield
end
end

/- V14ChainDuplexExact -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Duplex
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {j t : Fin 19} {u v : Vertex}

theorem tranche :
    (∑ k ∈ Finset.Icc (-500 : ℤ) (-466), lowNat (-465) 16 k) = 1184268 := by
  let f := fun d => pay (pw (100+d)) (min (profileInt 16 ((d:ℤ)-35).natAbs) 35000000)
  change (∑ k ∈ Finset.Icc (↑(100:ℕ)-(600:ℤ)) (↑(134:ℕ)-(600:ℤ)), lowNat (-465) 16 k) = 1184268
  rw [shift_sum 100 134 (lowNat (-465) 16) f (fun d => by
    unfold lowNat dUnit f
    rw [at_site (i:=100+d) (by omega),
        show ↑(100:ℕ)-(600:ℤ)+d-(-465)=(d:ℤ)-35 by omega])]
  unfold f
  decide +kernel

theorem open_exception : 118426800 ≤ opening (redAt 135 0) := by
  let E := Finset.Icc (-500 : ℤ) (-466)
  let g := bill (-465) 0
  change 118426800 ≤ ∑ k ∈ untilFirst (redAt 135 0), g k
  have he : E ⊆ untilFirst (redAt 135 0) := by
    intro k hk
    rw [untilFirst,Finset.mem_Ico]
    change -800 ≤ k ∧ k < -465
    rw [Finset.mem_Icc] at hk
    omega
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg he (fun k _ _ => by
    unfold g bill;split <;> omega))
  have hh : (∑ k ∈ E, g k) = 100 * ((∑ k ∈ E, lowNat (-465) 16 k:ℕ):ℤ) := by
    rw [Nat.cast_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_Icc] at hk
    unfold g bill
    rw [if_pos (by rw [abs_le];omega)]
    rfl
  unfold E at hh ⊢
  rw [hh,tranche]
  norm_num

theorem close_exception : 118426800 ≤ closing (redAt 1065 0) := by
  rw [←end_reflect]
  exact open_exception

end Duplex
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainDuplexOutgoing -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Duplex
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {j t : Fin 19} {u v : Vertex}

theorem money (i : Fin 1201) (j : Fin 19) :
    potential (redAt i j) = (coarseRaw i.val j : ℤ) - (bias:ℤ) := rfl

theorem reflected (i : Fin 1201) (j : Fin 19) :
    potential (mirror (redAt i j)) = (coarseRaw (1200-i.val) j : ℤ) - (bias:ℤ) := rfl

theorem final_mark (i : Fin 1201) (j : Fin 19) :
    finalTarget (redAt i j) =
    ((if i.val ≤ 730 then 16698930006 else 16579826864 : ℕ):ℤ) := by
  unfold finalTarget
  change (if (i.val:ℤ)-600 ≤ 130 then 16698930006 else 16579826864) = _
  split_ifs <;> omega

theorem due_out (hs : site i.val j) :
    -(Ends.capLeft i.val:ℤ) ≤ left100 potential (redAt i j) ∧
    100*(finalTarget (redAt i j) - potential (redAt i j)) ≤ closing (redAt i j) ∧
    -(credit (outIndex i.val j):ℤ)-180000 ≤ left100 potential (redAt i j) ∧
    (¬(i.val = 1065 ∧ j.val = 0) →
      -(credit (outIndex i.val j):ℤ)-10000 ≤ left100 potential (redAt i j)) := by
  rw [left100,final_mark]
  rcases hs.1 with h | h
  · have hi : i = 1065 := Fin.ext h.1
    have hj : j = 0 := Fin.ext h.2
    subst i j
    rw [show potential (redAt 1065 0) = 16578642597 by decide +kernel,
      show Ends.capLeft (1065:Fin 1201).val = 1841799305320 by decide +kernel,
      show credit (outIndex (1065:Fin 1201).val 0) = 1841799194420 by decide +kernel,
      if_neg (by decide)]
    have ht := close_exception
    norm_num
    omega
  rw [money]
  unfold outgoing at h
  have h1 := close_bound i j
  have h2 : 3499781991720 ≤ allowance i.val j + remain i.val j := by
    unfold remain;omega
  omega

theorem due_in (hs : site i.val j) :
    (Ends.capRight i.val : ℤ) ≤ right100 potential (redAt i j) ∧
    (¬(i.val = 135 ∧ j.val = 0) → 115 ≤ i.val+shift j →
        (credit (inIndex i.val j):ℤ)+30000 ≤ right100 potential (redAt i j)) := by
  rw [right100,redCost,price]
  rcases hs.2.1 with h | h
  · have hi : i = 135 := Fin.ext h.1
    have hj : j = 0 := Fin.ext h.2
    subst i j
    rw [show potential (redAt 135 0) = 1234754 by decide +kernel,
        show own (135:Fin 1201).val 0 = 50486 by decide +kernel,
        show Ends.capRight (135:Fin 1201).val = 0 by decide +kernel]
    have ht := open_exception
    norm_num
    omega
  rw [money]
  unfold incoming at h
  dsimp only at h
  have ht := opening_bound i j
  omega

theorem due_reverse (hs : site i.val j) :
    (credit (inIndex i.val j):ℤ)+200000 ≤ reverse100 potential (redAt i j) ∧
    (470 ≤ i.val → (credit (min (inIndex i.val j) 744):ℤ)+1680030799200+200000 ≤
      reverse100 potential (redAt i j)) := by
  rw [reverse100,reflected]
  have h := hs.2.2.1
  unfold backward at h
  dsimp only at h
  have ht := opening_bound i j
  omega

end Duplex
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainDuplexIncoming -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Duplex
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {j t : Fin 19} {u v : Vertex}

theorem vertex_mark (i : Fin 1201) (j : Fin 19) :
    vertexTarget (redAt i j) =
    ((if 315 ≤ i.val ∧ i.val ≤ 885 then 16696364328 else
      if 277 ≤ i.val ∧ i.val ≤ 923 ∧ 6 ≤ j.val then 16695573463 else
      if 305 ≤ i.val ∧ i.val ≤ 895 ∧ 1 ≤ j.val then 16695139711 else 0:ℕ):ℤ) := by
  have h (r : ℕ) : bandD (redAt i j) r ↔ r ≤ 16+j.val := by
    simp [bandD,redAt]
  simp only [vertexTarget,mark,h,abs_le,show coord (redAt i j)=(i.val:ℤ)-600 from rfl]
  split_ifs <;> omega

theorem marked_bill (hs : site i.val j) :
    vertexTarget (redAt i j) + redCost potential (redAt i j) ≤ potential (mirror (redAt i j)) := by
  rw [vertex_mark,redCost,price,money,reflected]
  have hh := hs.2.2.2.1
  omega

theorem grey (hu : ¬green u) : ∃ i j, u = redAt i j := by
  rcases u with ⟨i,a⟩
  cases a with
  | fine l r => exact False.elim (hu ⟨l,r,rfl⟩)
  | coarse j => exact ⟨i,j,rfl⟩

theorem marked_levels (i : Fin 1201) (j : Fin 19) (k : Fin 1201) (t : Fin 19) :
    edgeTarget (redAt i j) (redAt k t) ≤
      if i.val ≤ 730 ∧ 470 ≤ k.val then 16800307992 else 0 := by
  have h : ¬green (redAt i j) := by simp [green,redAt]
  simp only [edgeTarget,gate,central,extended,outerA,outerB,h,false_and,
    if_false,show coord (redAt i j)=(i.val:ℤ)-600 from rfl,
    show coord (redAt k t)=(k.val:ℤ)-600 from rfl]
  split_ifs <;> omega

end Duplex
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainDuplexPay00 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 42000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Duplex
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {j t : Fin 19} {u v : Vertex}

theorem pass0 : passes 0 := by unfold passes;decide +kernel

end Duplex
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainDuplexPay02 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 42000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Duplex
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {j t : Fin 19} {u v : Vertex}

theorem pass1 : passes 1 := by unfold passes;decide +kernel

theorem pass2 : passes 2 := by unfold passes;decide +kernel

end Duplex
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainDuplexPay04 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 42000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Duplex
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {j t : Fin 19} {u v : Vertex}

theorem pass3 : passes 3 := by unfold passes;decide +kernel

theorem pass4 : passes 4 := by unfold passes;decide +kernel

end Duplex
end Wits.Gaussian.V14.FitPath.Affine
end

/- V14ChainDuplexPay06 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine
open Local Local.Numbers Local.Route Local.Table Local.Chain Local.Location Local.Marked
set_option maxHeartbeats 42000000
set_option maxRecDepth 7000
set_option Elab.async false
namespace Duplex
open Local.Chain.Envelope Pool
variable {i k : Fin 1201} {j t : Fin 19} {u v : Vertex}

theorem pass5 : passes 5 := by unfold passes;decide +kernel

theorem pass6 : passes 6 := by unfold passes;decide +kernel

end Duplex
end Wits.Gaussian.V14.FitPath.Affine
end

