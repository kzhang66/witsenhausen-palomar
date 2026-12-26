/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.FW0

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000
namespace Wits.Gaussian.V14.Geo.Bare.Fast
variable {A k K j e c H m q w a b : Nat} {P : Nat → Nat}

theorem ble_iff {a b : Nat} : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]
theorem beq_iff {a b : Nat} : Nat.beq a b = true ↔ a = b := by rw [Nat.beq_eq]
/-! ### Definitions -/
noncomputable section
def both (a b : Bool) : Bool := Bool.rec false b a
def lowF (a : Nat) : Nat := Nat.shiftRight (selD (Nat.mod (Nat.sub 3000 a) 20)) (Nat.mul 128 (Nat.div (Nat.sub 3000 a) 20))
def highF (a : Nat) : Nat := Nat.shiftRight (selA (Nat.mod (Nat.sub 3000 a) 20)) (Nat.mul 128 (Nat.div (Nat.sub 3000 a) 20))
def fits (inv a b c : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.add inv (Nat.add (Nat.add (lowF a) (highF b))
    (Nat.mul c onesN))) gateN) gateN
def revF (A k u c : Nat) : Bool :=
  Nat.ble (Nat.add c (Nat.mul (Nat.mul 4 u) (Nat.add (Nat.mul 5 A) u))) (Nat.add (Nat.mul 10000 k) (Nat.mul 2380 u))
def ctgF (n : Nat) : Nat := Nat.land (Nat.shiftRight 0x47d00055db0010d520022ad7003ae5500597b4007e6d200a9b8900db5a801134fc0151948019624a01e0fb90232143028969302e6f4b034ab0603b495a04249d6049ac010516f5d0599365062178d06afb450743df207ddef7087ddaf092396e09cf1830a805360b373ca0bf3c7a0cb5e7d0d7d9030e4ab360f1d43b0ff532f10d272c11b4f45129ca8713897fa147b6a01572577166e376176ef9018748b1197edc01a8dda31ba17341cb994f1dd62c71ef726a201c7052145f5b2273a3023a564024db2432614cee27524f128938f829d87ab2b20fad2c6cfa12dbc6202f0f1c6306512631be2d3331a55b347974a35db726374037638a7abb3a11b753b7e41f3ced3333e5e7293fd1e75414778942bf0d444388c645b3dca4730e4948af8ac4a2fb584bb14b34d343204eb84ff503d8b251c3c98534af0f54d2e74565b92357e4d78596e9ce5af8c7f5c833e55e0de595f98a3661235d362adf8c64385b865c26b2674c0d468d52786a5d9f96be55b46d6c4036ef234670771db71fae20737d67774fe941767e4e377fc7c279790437af3cd17c6cbd47de3bba7f58af180cb7ea823c11783aa4ed85161e6867f67a87e6127894a06e8aab2d18c096d58d64b048ebcdea9011e169163a1b92b209093fd00e954473396884a197c86fc9904ced9a3d5239b71e4e9ca27249dcee5e9ef72bca01b2ffa13adf0a256259a36cf0ca47f2dea58ccaaa695b4ea799db0a8992b8a993955aa8907bab79723ac64c4cad4aef9ae2be35af0790eafdde99b0aedf1b17a636b24068db300e23b3bbc2ab470fdab520870b5ca531b66e566b70c861b7a4d77b837406b8c3b71b94a322b9caa87ba45119bab9653bb279babb8fad7bbf193abc4d47cbca2c39bcf2017bd3afbfbd7dae5bdba141bdf0292be1fe9ebe49532be6c622be89148be9f686beaf5c2beb8eeebebc1fe (Nat.mul 28 n)) 268435455
def stgF (n : Nat) : Nat := Nat.land (Nat.shiftRight 0x48749013c92b02309ba03247f104182ca050b94105fea5106f14f507e382b08d52ed09c643b0ab6b110ba666e0c955510d836bb0e709ad0f5cd28104802f11321c8121b0f61302cc213e943114ce64f15b222516946bf177532b18546791931fba1a0ddff1ae805f1bc05ee1c96dc61d6b7011e3e0ba1f0ea121fdd22820a981e2173b1b223ba4623014c923c49cf2485889254402625fffdc26b96e1277046f28247c128d60172984cb22a30cd82ad9fcf2b804e42c23b642cc42a02d619ec2dfc0a02e936162f279ac2fb8ac330468c030d130c315891131dca3f325d60832dabe33354b4933cb3b7343e4af34addb63519e53358261435e7488364894436a63df37003f4375692537a931337f816738433cc388a9f138ce38b390e0513949ffe398225239b671139e6e043a136f63a3c1b73a60e1d3a81bff3a9eb3a3ab7bb03accd463addfe43aeb37a3af47f73af9d543afb3893af8a953af227c3ae7b443ad94f83ac6fa73ab0b663a9684c3a786753a566023a307163a069dc39d8e7e39a752e3971e22393899338fb7bd38ba8e33875d49382d53a37e110337910f6373d56936e5eb4368ad36362c15035c9b683563be734fa33b348d1d3341c82633a86ab3330ddf32b5e42323785831b5ca73130bbc30a8624301cc712f8df392efbf152e66ca22dce87e2d3334d2c94db52bf38602b4f3fb2aa813529fe0c1295135628a19ad27ef482273a4932682aa325c8775250bbd2244c884238ae5722c6e1b22008a12137ebe206d1491fa011b1ed0f101dffc041d2c8da1c576711b805af1aa777b19cccbb18f065b18125471732a6b16516b9156eb20148a89413a500912be27511d60cf10ecc0f10025300f16d2c0e2a5000d3cda80c4e8240b5f5720a6f693097ec86088d84f079baf006a956b05b68c304c35fe03cfe1e02dc22a01e832600f42170000002 (Nat.mul 28 n)) 268435455
def rateF (k : Nat) : Nat := Nat.land (Nat.shiftRight 0xf50b595ceb2b8235f79af774e5570044b43c6d5c37caa544bae1e01db60c5495409d0ee6b28002a00afda07665296014dba05503acb15900a5b947701d3225b00524bc5200e7f8d3c028ddf1f007331a1c0144b3f80039341e400a13e24001c680dc0050121e000e1b3200027c3110007014440013bec600037a8280009ce20 (Nat.mul 34 k)) 17179869183
def pairF (p K j e c : Nat) : Bool :=
  both (Nat.beq (Nat.land p 1023) (Nat.succ e))
    (Nat.ble (Nat.add (Nat.mul (Nat.mul c (rateF (Nat.land (Nat.shiftRight p 10) 31))) 10000) (Nat.mul (Nat.succ K) 100000000000000000))
      (Nat.mul (Nat.mul j j) (Nat.shiftRight p 15)))
/-- `x ≤ 5*pairPrice k z` -/
def priceF (x k z : Nat) : Bool :=
  Nat.ble x (Nat.mul 5 (Nat.sub (Nat.add (Nat.mul k z) 20000000000) (Nat.add (Nat.mul k 100000000) (Nat.mul 35 z))))
def sineF (j J : Nat) : Nat :=
  Bool.rec (Bool.rec 61847000 (stgF j) (Nat.ble 98 j)) (stgF (Nat.succ J)) (Nat.ble J 96)
def fourF (k K x p q : Nat) : Bool :=
  both (both (priceF x k p) (priceF x (Nat.succ K) p)) (both (priceF x k q) (priceF x (Nat.succ K) q))
def angleF (A k K j J c : Nat) : Bool :=
  fourF k K (Nat.add (Nat.add 65000000000 (Nat.mul 50000 c)) (Nat.mul (Nat.sub A 119) (sineF j J))) (ctgF (Nat.succ J)) (Nat.add (ctgF j) 5)
def riskF (P : Nat → Nat) (A k K j e c tag : Nat) : Bool :=
  Nat.rec (Nat.beq c 0) (fun t _ => Nat.rec (both (revF A k j c) (revF A k (Nat.succ e) c)) (fun u _ =>
    Nat.rec (both (Nat.ble (Nat.succ e) 194) (angleF A k K j e c)) (fun v _ => pairF (P v) K j e c) u) t) tag
def stepF (P : Nat → Nat) (inv H A k K j q : Nat) : Bool :=
  both (riskF P A k K j (Nat.land q 511) (Nat.land (Nat.shiftRight q 9) 1048575) (Nat.land (Nat.shiftRight q 29) 8191))
    (both (Nat.ble (Nat.succ (Nat.land q 511)) 500)
      (fits inv (Nat.add (Nat.mul 5 H) (Nat.mul 2 j)) (Nat.add (Nat.mul 5 A) (Nat.add (Nat.mul 2 (Nat.land q 511)) 7))
        (Nat.land (Nat.shiftRight q 9) 1048575)))
def walkF (P : Nat → Nat) (inv H A k K m : Nat) : Nat → Nat → Bool :=
  Nat.rec (fun j _ => Nat.ble 500 j) (fun _ ih j q => both (stepF P inv H A k K j q)
    (ih (Nat.succ (Nat.land q 511)) (Nat.shiftRight q 42))) m
/-- The whole row: `w` the packed nodes. -/
def verifyF (P : Nat → Nat) (w H A k K m q : Nat) : Bool :=
  both (both (both (Nat.ble H 319) (Nat.ble A 319)) (both (Nat.ble K 95)
    (both (Nat.beq (Nat.shiftRight w 10368) 0) (Nat.beq (Nat.land w gateN) 0))))
  (both (Nat.beq (Nat.land (Nat.add (Nat.sub gateN w) (lowF (Nat.add (Nat.mul 5 H) 1000))) gateN) gateN)
    (walkF P (Nat.sub gateN w) H A k K m 0 q))
def rowF (P : Nat → Nat) (r : Record) : Bool :=
  Record.rec (fun head nodes proof => verifyF P nodes (Nat.land head 511) (Nat.land (Nat.shiftRight head 9) 511)
    (Nat.land (Nat.shiftRight head 18) 127) (Nat.land (Nat.shiftRight head 25) 127) (Nat.shiftRight head 32) proof) r
def ringF (v : Nat) : Nat := Nat.land (Nat.shiftRight tabJ (Nat.mul 65 (Nat.mod v 4241))) 36893488147419103231
/-- Test of `n` consecutive items, from above. -/
def allF (f : Nat → Bool) (n : Nat) : Bool := Nat.rec true (fun i b => both (f i) b) n

end
/-! ### Equality with the old forms -/
theorem both_eq (a b : Bool) : both a b = (a && b) := by cases a <;> rfl
theorem all_eq (f : Nat → Bool) (n : Nat) : allF f n = inspectAll f n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (both_eq _ _).trans (congrArg (f n && ·) ih)
theorem land_mask (x n : Nat) : x &&& (2^n-1) = x % 2^n := Nat.and_two_pow_sub_one_eq_mod x n
theorem gate_eq : gate = gateN := by decide +kernel
theorem ones_eq : ones = onesN := by decide +kernel
theorem base_eq : blockBase^81 = 2^10368 := by unfold blockBase; rw [← Nat.pow_mul]
theorem gate_lt : gateN < 2^10368 := by decide +kernel
theorem land_mod {x g N : Nat} (h : g < 2^N) : (x % 2^N) &&& g = x &&& g := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_mod_two_pow]
  by_cases hi : i < N
  · simp [hi]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))]
    simp
theorem inner {t s L N : Nat} (h : s+N ≤ L) : ((t % 2^L) >>> s) % 2^N = (t >>> s) % 2^N := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.testBit_mod_two_pow]
  by_cases hi : i < N
  · have : s+i < L := by omega
    simp [hi,this]
  · simp [hi]
theorem desc_tab : ∀ r, r < 20 → selD r = descWord r := by decide +kernel
theorem asc_tab : ∀ r, r < 20 → selA r = ascWord r := by decide +kernel
theorem low_eq (a : Nat) : lowWord a = lowF a % 2^10368 := by
  unfold lowWord window lowF
  rw [show selD (Nat.mod (Nat.sub 3000 a) 20) = descWord ((3000-a)%20) from desc_tab _ (Nat.mod_lt _ (by decide)),base_eq]; rfl
theorem high_eq (a : Nat) : highWord a = highF a % 2^10368 := by
  unfold highWord window highF
  rw [show selA (Nat.mod (Nat.sub 3000 a) 20) = ascWord ((3000-a)%20) from asc_tab _ (Nat.mod_lt _ (by decide)),base_eq]; rfl

theorem fits_eq : fits (gateN-w) a b c = decide (admitsNodes w (floorWord a b c)) := by
  have e : ((gateN-w)+(lowF a+highF b+c*onesN)) &&& gateN =
      (inverted w+floorWord a b c) &&& gate := by
    rw [gate_eq,← land_mod gate_lt,← land_mod (x := inverted w+_) gate_lt]
    congr 1
    unfold floorWord inverted
    rw [show signBit*ones = gateN from gate_eq,low_eq,high_eq,ones_eq]
    simp [Nat.add_mod]
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  unfold admitsNodes
  rw [← e,gate_eq]
  exact beq_iff
theorem end_eq (q : Nat) : Nat.land q 511 = endStep q := land_mask q 9
theorem fee_eq (q : Nat) : Nat.land (Nat.shiftRight q 9) 1048575 = stepFee q := land_mask (q>>>9) 20
theorem mark_eq (q : Nat) : Nat.land (Nat.shiftRight q 29) 8191 = stepMark q := land_mask (q>>>29) 13
theorem rev_eq : revF A k a c = decide (boundReverse A k a c) := by
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  refine Iff.trans ble_iff ?_
  show c+4*a*(5*A+a) ≤ 10000*k+2380*a ↔ c+4*a*(5*A+a) ≤ 10000*k+4*a*595
  omega
theorem rate_eq (k : Nat) : rateF k = rateN k := land_mask _ 34
theorem ctg_eq (k : Nat) : ctgF k = ctg k := land_mask _ 28
theorem stg_eq (k : Nat) : stgF k = stg k := land_mask _ 28
theorem price_eq (x k z : Nat) : priceF x k z = decide (x ≤ 5*pairPrice k z) := by
  rw [Bool.eq_iff_iff,decide_eq_true_eq]; exact ble_iff
theorem sine_eq (j J : Nat) : sineF j J = sineCost j J := by
  unfold sineF sineCost
  rw [stg_eq,stg_eq]
  by_cases h : J < 97
  · rw [if_pos h,show Nat.ble J 96 = true from ble_iff.mpr (by omega)]
  · rw [if_neg h,show Nat.ble J 96 = false from by rw [Bool.eq_false_iff]; exact fun k => h (by have := ble_iff.mp k; omega)]
    by_cases h' : 98 ≤ j
    · rw [if_pos h',show Nat.ble 98 j = true from ble_iff.mpr h']
    · rw [if_neg h',show Nat.ble 98 j = false from by rw [Bool.eq_false_iff]; exact fun k => h' (ble_iff.mp k)]
theorem angle_eq : angleF A k K j e c = decide (testAngle A k K j e c) := by
  unfold angleF fourF
  rw [sine_eq,ctg_eq,ctg_eq]
  simp only [both_eq,price_eq]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  unfold testAngle cosineCost
  show (65000000000 + 50000*c + (A-119)*sineCost j e ≤ 5*pairPrice k (ctg (e+1)) ∧
      65000000000 + 50000*c + (A-119)*sineCost j e ≤ 5*pairPrice (K+1) (ctg (e+1))) ∧
    (65000000000 + 50000*c + (A-119)*sineCost j e ≤ 5*pairPrice k (ctg j+5) ∧
      65000000000 + 50000*c + (A-119)*sineCost j e ≤ 5*pairPrice (K+1) (ctg j+5)) ↔ _
  (try dsimp only)
  omega
theorem pair_eq (p : Nat) : pairF p K j e c = boundPair p K j e c := by
  unfold pairF boundPair
  rw [both_eq,Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_eq]
  refine and_congr ?_ ?_
  · rw [show Nat.land p 1023 = spanD p from land_mask p 10]
    exact beq_iff
  · rw [show Nat.land (Nat.shiftRight p 10) 31 = spanK p from land_mask (p>>>10) 5,rate_eq]
    exact ble_iff
theorem risk_eq (tag : Nat) : riskF P A k K j e c tag = boundRisk P A k K j e c tag := by
  match tag with
  | 0 =>
    unfold boundRisk
    rw [if_pos rfl,Bool.eq_iff_iff,decide_eq_true_eq]
    exact beq_iff
  | 1 =>
    unfold boundRisk
    rw [if_neg (by decide),if_pos rfl]
    refine (both_eq _ _).trans ?_
    rw [rev_eq,rev_eq,Bool.decide_and]
  | 2 =>
    unfold boundRisk
    rw [if_neg (by decide),if_neg (by decide),if_pos rfl]
    refine (both_eq _ _).trans ?_
    rw [angle_eq,Bool.decide_and]
    refine congrArg (· && _) ?_
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    exact ble_iff
  | v+3 =>
    unfold boundRisk
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel]
    exact pair_eq _
theorem step_eq : stepF P (gateN-w) H A k K j q = stepTest P w H A k K j q := by
  unfold stepF stepTest
  rw [both_eq,both_eq,end_eq,fee_eq,mark_eq,risk_eq]
  congr 1
  rw [Bool.decide_and]
  congr 1
  all_goals first | exact fits_eq | (rw [Bool.eq_iff_iff,decide_eq_true_eq]; exact ble_iff)
theorem walk_eq (m : Nat) : ∀ j q, walkF P (gateN-w) H A k K m j q = walk P w H A k K m j q := by
  induction m with
  | zero =>
    intro j q
    unfold walk
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    exact ble_iff
  | succ m ih =>
    intro j q
    unfold walk
    refine (both_eq _ _).trans ?_
    rw [step_eq,end_eq]
    exact congrArg _ (ih _ _)
theorem lt_shift {n : Nat} : w >>> n = 0 ↔ w < 2^n := by
  have h : 0 < 2^n := Nat.pow_pos (by decide)
  rw [Nat.shiftRight_eq_div_pow]
  constructor
  · intro e
    rcases Nat.lt_or_ge w (2^n) with hw | hw
    · exact hw
    · exact absurd (Nat.div_pos hw h) (by omega)
  · exact Nat.div_eq_of_lt
theorem valid_eq : (Nat.beq (Nat.shiftRight w 10368) 0 && Nat.beq (Nat.land w gateN) 0) = decide (ValidNodes w) := by
  rw [Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_eq]
  unfold ValidNodes
  rw [base_eq,gate_eq]
  exact and_congr (beq_iff.trans lt_shift) beq_iff
theorem first_eq : Nat.beq (Nat.land (Nat.add (Nat.sub gateN w) (lowF a)) gateN) gateN =
    decide (admitsNodes w (lowWord a)) := by
  have e : ((gateN-w)+lowF a) &&& gateN = (inverted w+lowWord a) &&& gate := by
    rw [gate_eq,← land_mod gate_lt,← land_mod (x := inverted w+_) gate_lt]
    congr 1
    unfold inverted
    rw [show signBit*ones = gateN from gate_eq,low_eq]
    simp [Nat.add_mod]
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  unfold admitsNodes
  rw [← e,gate_eq]
  exact beq_iff
theorem ble_dec (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff,decide_eq_true_eq]; exact ble_iff
theorem verify_eq : verifyF P w H A k K m q = (decide (H ≤ 319 ∧ A ≤ 319 ∧ K ≤ 95 ∧
    ValidNodes w ∧ admitsNodes w (lowWord (5*H+1000))) && walk P w H A k K m 0 q) := by
  unfold verifyF
  simp only [both_eq,Bool.decide_and,ble_dec]
  rw [valid_eq,first_eq,show Nat.sub gateN w = gateN-w from rfl,walk_eq]
  simp only [Bool.and_assoc]
  rfl
theorem row_eq (r : Record) : rowF P r = rowTest P r := by
  obtain ⟨h,w,q⟩ := r
  refine Eq.trans ?_ verify_eq
  show verifyF P w (Nat.land h 511) (Nat.land (Nat.shiftRight h 9) 511) (Nat.land (Nat.shiftRight h 18) 127)
    (Nat.land (Nat.shiftRight h 25) 127) (Nat.shiftRight h 32) q = _
  rw [show Nat.land h 511 = h%512 from land_mask h 9,show Nat.land (Nat.shiftRight h 9) 511 = (h>>>9)%512 from land_mask _ 9,
    show Nat.land (Nat.shiftRight h 18) 127 = (h>>>18)%128 from land_mask _ 7,
    show Nat.land (Nat.shiftRight h 25) 127 = (h>>>25)%128 from land_mask _ 7]
  rfl
theorem jewel_tab : ∀ r, r < 17 → jewel r = (tabJ >>> (16640*r)) % 2^16640 := by decide +kernel
theorem ring_eq (v : Nat) : ringF v = ringAt v := by
  unfold ringAt lockAt ringF
  generalize hv : v%4241 = i
  have hi : i < 4241 := hv ▸ Nat.mod_lt _ (by decide)
  refine (land_mask _ 65).trans ?_
  rw [jewel_tab _ (by omega),show (36893488147419103232:Nat) = 2^65 from rfl,inner (by omega),← Nat.shiftRight_add]
  show (tabJ >>> (65*(v%4241))) % 2^65 = _
  rw [hv,show 65*i = 16640*(i/256)+65*(i%256) by omega]
/-- The old form of a batch of rows from the fast one. -/
theorem rows_of {f : Nat → Record} {n : Nat} (h : allF (fun i => rowF ringF (f i)) n = true) :
    inspectAll (fun i => rowTest ringAt (f i)) n = true := by
  rw [all_eq] at h
  rw [← h]
  congr 1
  funext i
  rw [row_eq,show ringF = ringAt from funext ring_eq]
end Wits.Gaussian.V14.Geo.Bare.Fast
