/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.N17Def
public import WitsBenchmark.K17Ctx_T

@[expose] public section

/-! Fast E.17: the meaning of the natural numbers of `N17Def`: survival function, exponentials, far-field tables. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Col (seqN seqN_eq BT colV clip)
open Red (pB mB kapE extE farE capE kapS extS farS capS kapS_eq tabs tabs_ok blt_iff ble_iff)
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000

/-! ### Natural numbers as reals -/
def rn (n : ℕ) : ℝ := (n:ℝ)/2097152000
theorem rn_rd (n : ℕ) : rd (n:ℤ) = rn n := by unfold rd rn;rw [Int.cast_natCast]
theorem rn_nn (n : ℕ) : 0 ≤ rn n := by unfold rn;positivity
theorem rn_mono {a b : ℕ} (h : a ≤ b) : rn a ≤ rn b := by
  have : (a:ℝ) ≤ b := by exact_mod_cast h
  unfold rn;linarith
theorem rn_add (a b : ℕ) : rn (a+b) = rn a+rn b := by unfold rn;push_cast;ring
theorem rn_pos {a : ℕ} (h : 0 < a) : 0 < rn a := by
  have : (0:ℝ) < a := by exact_mod_cast h
  unfold rn;positivity
theorem nmax (a b : ℕ) : a+(b-a) = max a b := by omega
theorem nmin (a b : ℕ) : a-(a-b) = min a b := by omega
theorem rn_max (a b : ℕ) : rn (max a b) = max (rn a) (rn b) := by
  rw [←rn_rd,←rn_rd,←rn_rd,Nat.cast_max,rd_max]
theorem rn_min (a b : ℕ) : rn (min a b) = min (rn a) (rn b) := by
  rw [←rn_rd,←rn_rd,←rn_rd,Nat.cast_min,rd_min]
theorem sub_ge (a b : ℕ) : (a:ℝ)-b ≤ ((a-b:ℕ):ℝ) := Red.sub_real
theorem rn_sub_ge (a b : ℕ) : rn a-rn b ≤ rn (a-b) := by have := sub_ge a b;unfold rn;linarith
theorem rn_sub {a b : ℕ} (h : b ≤ a) : rn (a-b) = rn a-rn b := by unfold rn;rw [Nat.cast_sub h];ring
theorem div_dn (n d : ℕ) : ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d := Nat.cast_div_le
theorem div_up {n d : ℕ} (h : 0 < d) : (n:ℝ)/d ≤ (((n+(d-1))/d:ℕ):ℝ) := by
  have h' : (0:ℝ) < d := by exact_mod_cast h
  rw [div_le_iff₀ h']
  have := Nat.lt_div_mul_add h (a:=n+(d-1))
  have : n ≤ (n+(d-1))/d*d := by omega
  exact_mod_cast this
theorem div_lt {n d : ℕ} (h : 0 < d) : (n:ℝ)/d ≤ ((n/d:ℕ):ℝ)+1 := by
  have h' : (0:ℝ) < d := by exact_mod_cast h
  rw [div_le_iff₀ h']
  have := Nat.lt_div_mul_add h (a:=n)
  have : n ≤ (n/d+1)*d := by rw [Nat.add_mul];omega
  exact_mod_cast this

/-! ### Survival function -/
theorem two_mod (x k : ℕ) : Nat.land x (2^k-1) = x%2^k := Nat.and_two_pow_sub_one_eq_mod x k
theorem shr (x k : ℕ) : Nat.shiftRight x k = x/2^k := Nat.shiftRight_eq_div_pow x k
theorem entW_eq (k : ℕ) : entW k = (Nat.shiftRight (Src.chunk (k/128)) (228*(k%128)))%2^228 := by
  unfold entW
  rw [seqN_eq,show 431359146674410236714672241392314090778194310760649159697657763987455 = 2^228-1 by norm_num,two_mod]
  rfl
theorem jO_eq (k : ℕ) : jO (entW k) = Src.jt k := by
  unfold jO Src.jt
  rw [entW_eq,show (0xfffffffffffffffffffffffffffff:ℕ) = 2^116-1 by norm_num,two_mod,shr]
  have : Nat.shiftRight (Src.chunk (Nat.div k 128)) (Nat.add 112 (Nat.mul 228 (Nat.mod k 128))) =
      Nat.shiftRight (Src.chunk (k/128)) (228*(k%128))/2^112 := by
    rw [shr,shr,Nat.div_div_eq_div_mul,←pow_add,Nat.add_comm];rfl
  rw [this,show (2:ℕ)^228 = 2^112*2^116 by norm_num,Nat.mod_mul_right_div_self]
theorem wO_eq (k : ℕ) : wO (entW k) = Src.wt k := by
  unfold wO Src.wt
  rw [entW_eq,show (5192296858534827628530496329220095:ℕ) = 2^112-1 by norm_num,two_mod,two_mod,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num))]
  rfl
theorem upF_zero (w n : ℕ) : Src.upF w (Src.turnF n 0) = (w+w/67108864)+1 := by
  unfold Src.upF Src.turnF
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
  change (w*80000000000000000+79999999999999999)/80000000000000000+w/67108864+1 = w+w/67108864+1
  rw [show (w*80000000000000000+79999999999999999)/80000000000000000 = w by omega]
theorem tlN_eq (m : ℕ) : tlN m = Src.tlF m := by
  unfold tlN tl₁ Src.tlF Src.fhN
  rw [show Nat.shiftRight (entW (Nat.div m 5)) 112 = jO (entW (m/5)) from rfl,jO_eq]
  rw [show Nat.land (entW (Nat.div m 5)) 5192296858534827628530496329220095 = wO (entW (m/5)) from rfl,wO_eq]
  change tl₂ (Src.gapF (m/5)) _ (m%5) = cond (Nat.beq (m%5) 0) (Src.tlG (Src.gapF (m/5)) 0 0) (Src.tlG (Src.gapF (m/5)) (Src.upF (Src.wt (m/5)) (Src.turnF (m/5) 0)) (m%5))
  rw [upF_zero]
  cases h : Nat.beq (m%5) 0
  · rfl
  rw [Nat.eq_of_beq_eq_true h]
  unfold tl₂ Src.tlG
  simp only [Nat.mul_eq,Nat.zero_mul,Bool.cond_true]
theorem thN_eq (m : ℕ) : thN m = Src.thF m := by
  unfold thN th₁ Src.thF Src.flN
  rw [show Nat.shiftRight (entW (Nat.div m 5)) 112 = jO (entW (m/5)) from rfl,jO_eq]
  rw [show Nat.land (entW (Nat.div m 5)) 5192296858534827628530496329220095 = wO (entW (m/5)) from rfl,wO_eq]
  change th₂ (Src.gapF (m/5)) _ (m%5) _ = cond (Nat.beq (m%5) 0) (Src.thG (Src.gapF (m/5)) 0 0) (Src.thG (Src.gapF (m/5)) _ (m%5))
  cases h : Nat.beq (m%5) 0
  · rfl
  rw [Nat.eq_of_beq_eq_true h]
  unfold th₂ th₃ Src.thG
  simp only [Nat.mul_eq,Nat.zero_mul,Bool.cond_true]
theorem rec_cond {b : Bool} {X Y X' Y' : ℕ} (h : X = X') (h' : Y = Y') : (Bool.rec (motive := fun _ => ℕ) X Y b : ℕ) = cond b Y' X' := by
  subst h h';cases b <;> rfl
theorem qlP_eq (m : ℕ) : qlP m = Src.tlP m := rec_cond rfl (tlN_eq m)
theorem qhP_eq (m : ℕ) : qhP m = Src.thP m := rec_cond (thN_eq _) (thN_eq m)
theorem br₁ {c k X Y : ℕ} (h : c ≤ k) : (Bool.rec (motive := fun _ => ℕ) X Y (Nat.ble c k) : ℕ) = Y := by rw [ble_iff.mpr h]
theorem br₀ {c k X Y : ℕ} (h : k < c) : (Bool.rec (motive := fun _ => ℕ) X Y (Nat.ble c k) : ℕ) = X := by
  rw [show Nat.ble c k = false by rw [Bool.eq_false_iff];exact fun hh => absurd (ble_iff.mp hh) (not_le.mpr h)]
theorem qlo_of (m : ℕ) : Src.qlo (Int.ofNat m) = ((Src.tlP m:ℕ):ℤ) := by simp only [Src.qlo,Int.ofNat_eq_coe]
theorem qlo_neg (m : ℕ) : Src.qlo (Int.negSucc m) = ((Nat.sub 16268947644851398842265889446024042 (Src.thP (Nat.succ m)):ℕ):ℤ) := by
  simp only [Src.qlo,Int.ofNat_eq_coe]
theorem qhi_of (m : ℕ) : Src.qhi (Int.ofNat m) = ((Src.thP m:ℕ):ℤ) := by simp only [Src.qhi,Int.ofNat_eq_coe]
theorem qhi_neg (m : ℕ) : Src.qhi (Int.negSucc m) = ((Nat.sub 16268947644851398842291782391998185 (Src.tlP (Nat.succ m)):ℕ):ℤ) := by
  simp only [Src.qhi,Int.ofNat_eq_coe]
theorem qlB_a {k m : ℕ} (h : k = m+131072) : qlB k = qlP m := (br₁ (by omega)).trans (congrArg qlP (by rw [Nat.sub_eq];omega))
theorem qhB_a {k m : ℕ} (h : k = m+131072) : qhB k = qhP m := (br₁ (by omega)).trans (congrArg qhP (by rw [Nat.sub_eq];omega))
theorem qlB_b {k m : ℕ} (h : k+(m+1) = 131072) : qlB k = Nat.sub 16268947644851398842265889446024042 (qhP (m+1)) :=
  (br₀ (by omega)).trans (congrArg (fun a => Nat.sub 16268947644851398842265889446024042 (qhP a)) (by rw [Nat.sub_eq];omega))
theorem qhB_b {k m : ℕ} (h : k+(m+1) = 131072) : qhB k = Nat.sub 16268947644851398842291782391998185 (qlP (m+1)) :=
  (br₀ (by omega)).trans (congrArg (fun a => Nat.sub 16268947644851398842291782391998185 (qlP a)) (by rw [Nat.sub_eq];omega))
theorem qlB_eq {k : ℕ} {z : ℤ} (h : (k:ℤ) = z+131072) : ((qlB k:ℕ):ℤ) = Src.qlo z := by
  cases z with
  | ofNat m => rw [qlo_of,qlB_a (m:=m) (by rw [Int.ofNat_eq_coe] at h;omega),qlP_eq]
  | negSucc m => rw [qlo_neg,qlB_b (m:=m) (by rw [Int.negSucc_eq] at h;omega),qhP_eq]
theorem qhB_eq {k : ℕ} {z : ℤ} (h : (k:ℤ) = z+131072) : ((qhB k:ℕ):ℤ) = Src.qhi z := by
  cases z with
  | ofNat m => rw [qhi_of,qhB_a (m:=m) (by rw [Int.ofNat_eq_coe] at h;omega),qhP_eq]
  | negSucc m => rw [qhi_neg,qhB_b (m:=m) (by rw [Int.negSucc_eq] at h;omega),qlP_eq]

/-- The scale of the survival table. -/
structure Tail (κ : ℝ) : Prop where
  pos : 0 < κ
  lo : ∀ n : ℕ, (qlP ((n+1048575)/1048576):ℝ) ≤ κ*Q₀ (rn n)
  hi : ∀ n : ℕ, κ*Q₀ (rn n) ≤ qhP (n/1048576)
  loB : ∀ c L : ℕ, L ≤ c+137440002047 → (qlB ((c+137440002047-L)/1048576):ℝ) ≤ κ*Q₀ (rn c-rn L)
  hiB : ∀ c L : ℕ, L ≤ c+137438953472 → κ*Q₀ (rn c-rn L) ≤ qhB ((c+137438953472-L)/1048576)
theorem kup_nat (n : ℕ) : kup n = (((n+1048575)/1048576:ℕ):ℤ) := Red.nc_cup (d:=1048576) (by norm_num) rfl rfl
theorem tail_ok : ∃ κ, Tail κ := by
  obtain ⟨κ,h,_,hk⟩ := Src.src_fast
  have hlo : ∀ z : ℤ, (Src.qlo (kup z):ℝ) ≤ κ*Q₀ (rd z) := fun z =>
    ((hk (kup z)).1.1).trans (mul_le_mul_of_nonneg_left (tail_anti (le_kup z)) h.le)
  have hhi : ∀ z : ℤ, κ*Q₀ (rd z) ≤ (Src.qhi (kdn z):ℝ) := fun z =>
    (mul_le_mul_of_nonneg_left (tail_anti (kdn_le z)) h.le).trans (hk (kdn z)).1.2
  refine ⟨κ,h,?_,?_,?_,?_⟩
  · intro n
    have := hlo n
    rw [kup_nat,rn_rd] at this
    rw [qlP_eq]
    exact this
  · intro n
    have := hhi n
    rw [rn_rd] at this
    rw [qhP_eq]
    exact this
  · intro c L hL
    have := hlo ((c:ℤ)-L)
    rw [rd_sub,rn_rd,rn_rd] at this
    have e : (((c+137440002047-L)/1048576:ℕ):ℤ) = kup ((c:ℤ)-L)+131072 := by
      unfold kup cup
      omega
    have h' := qlB_eq e
    rw [←Int.cast_natCast (R:=ℝ),h']
    exact this
  intro c L hL
  have := hhi ((c:ℤ)-L)
  rw [rd_sub,rn_rd,rn_rd] at this
  have e : (((c+137438953472-L)/1048576:ℕ):ℤ) = kdn ((c:ℤ)-L)+131072 := by
    unfold kdn
    omega
  have h' := qhB_eq e
  rw [←Int.cast_natCast (R:=ℝ),h']
  exact this

/-! ### Exponentials -/
def rh (n : ℕ) : ℝ := (n:ℝ)/2199023255552000
theorem rh_rx (n : ℕ) : rx (n:ℤ) = rh n := by unfold rx rh;rw [Int.cast_natCast]
theorem rh_nn (n : ℕ) : 0 ≤ rh n := by unfold rh;positivity
theorem pp_eq (n w : ℕ) : pp n w = pB n w := rfl
theorem mm_eq (n w : ℕ) : mm n w = mB n w := rfl
theorem pp_up {n w : ℕ} (hn : n < 180) (hw : w ≤ 512) : Real.exp (th n w/2) ≤ rh (Nat.succ (pp n w)) := by
  have := (Red.pB_ok hn hw).1;rwa [rh_rx] at this
theorem pp_dn {n w : ℕ} (hn : n < 180) (hw : w ≤ 512) : rh (Nat.pred (pp n w)) ≤ Real.exp (th n w/2) := by
  have := (Red.pB_ok hn hw).2;rwa [rh_rx] at this
theorem mm_up {n w : ℕ} (hn : n < 180) (hw : w ≤ 512) : Real.exp (-(th n w/2)) ≤ rh (Nat.succ (mm n w)) := by
  have := (Red.mB_ok hn hw).1;rwa [rh_rx] at this
theorem mm_dn {n w : ℕ} (hn : n < 180) (hw : w ≤ 512) : rh (Nat.pred (mm n w)) ≤ Real.exp (-(th n w/2)) := by
  have := (Red.mB_ok hn hw).2;rwa [rh_rx] at this
theorem cx_ge (s P : ℕ) : rn s*rh P ≤ rn (cx s P) := by
  have h : ((s*P:ℕ):ℝ)/(2199023255552000:ℕ) ≤ ((cx s P:ℕ):ℝ) := div_up (by norm_num)
  push_cast at h
  unfold rn rh
  calc _ = (s:ℝ)*P/2199023255552000/2097152000 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h (by norm_num)
theorem fx_le (s P : ℕ) : rn (fx s P) ≤ rn s*rh P := by
  have h : ((fx s P:ℕ):ℝ) ≤ ((s*P:ℕ):ℝ)/(2199023255552000:ℕ) := div_dn _ _
  push_cast at h
  unfold rn rh
  calc _ ≤ (s:ℝ)*P/2199023255552000/2097152000 := div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by ring

/-! ### Far-field tables -/
theorem clip_nat (lo n : ℕ) : clip lo (Int.ofNat n) = if n ≤ lo then lo else if n ≤ 1000 then n else 1000 := by
  unfold clip
  simp only [seqN_eq]
  change cond (Nat.ble n lo) lo (cond (Nat.ble n 1000) n 1000) = _
  by_cases h₁ : n ≤ lo
  · rw [if_pos h₁,Nat.ble_eq_true_of_le h₁];rfl
  rw [if_neg h₁,show Nat.ble n lo = false by rw [Bool.eq_false_iff];exact fun h => h₁ (Nat.le_of_ble_eq_true h)]
  by_cases h₂ : n ≤ 1000
  · rw [if_pos h₂,Nat.ble_eq_true_of_le h₂];rfl
  rw [if_neg h₂,show Nat.ble n 1000 = false by rw [Bool.eq_false_iff];exact fun h => h₂ (Nat.le_of_ble_eq_true h)]
  rfl
theorem clip_ix {lo b n : ℕ} (h : lo+b = 1000) : clip lo (Int.ofNat n)-lo = (n-lo)-((n-lo)-b) := by
  rw [clip_nat];split_ifs <;> omega
theorem kapN_eq (d : ℕ) : kapN d = kapS (Int.ofNat (d/32768000)) := by
  unfold kapN kapS;rw [seqN_eq,show Nat.sub (clip _ (Int.ofNat (d/32768000))) _ = _ from clip_ix (b:=812) (by norm_num)];rfl
theorem extN_eq (d : ℕ) : extN d = extS (Int.ofNat (d/32768000)) := by
  unfold extN extS;rw [seqN_eq,show Nat.sub (clip _ (Int.ofNat (d/32768000))) _ = _ from clip_ix (b:=463) (by norm_num)];rfl
theorem farN_eq (d : ℕ) : farN d = farS (Int.ofNat (d/32768000)) := by
  unfold farN farS;rw [seqN_eq,show Nat.sub (clip _ (Int.ofNat (d/32768000))) _ = _ from clip_ix (b:=463) (by norm_num)];rfl
theorem capN_eq (d : ℕ) : capN d = capS (Int.ofNat (d/32768000)) := by
  unfold capN capS;rw [seqN_eq,show Nat.sub (clip _ (Int.ofNat (d/32768000))) _ = _ from clip_ix (b:=732) (by norm_num)];rfl
theorem ix_rn {d : ℕ} {x : ℝ} (h : rn d ≤ x) : ((Int.ofNat (d/32768000):ℤ):ℝ)/64 ≤ x := by
  refine le_trans ?_ h
  have := div_dn d 32768000
  rw [Int.ofNat_eq_coe,Int.cast_natCast]
  unfold rn
  push_cast at this
  linarith
theorem kap_le {d : ℕ} {x : ℝ} (hx : 2.94 ≤ x) (h : rn d ≤ x) : (x+2/x)*bell x ≤ (kapN d:ℝ)/2^80 := by
  have := Col.kap_tab (Int.ofNat (d/32768000)) x hx (ix_rn h)
  rw [kapN_eq,kapS_eq];exact this
theorem ext_le {d : ℕ} {x : ℝ} (hx : 8.4 ≤ x) (h : rn d ≤ x) : 25*((x-0.131)^2+3)*bell (x-0.131) ≤ (extN d:ℝ)/2^80 := by
  have := Col.ext_tab (Int.ofNat (d/32768000)) x hx (ix_rn h)
  rw [extN_eq,Red.extS_eq];exact this
theorem far_le {d : ℕ} {x : ℝ} (hx : 8.4 ≤ x) (h : rn d ≤ x) : 8.84*Real.exp (-x^2/8)*farPolynomial (x+1) ≤ (farN d:ℝ)/2^80 := by
  have := Col.far_tab (Int.ofNat (d/32768000)) x hx (ix_rn h)
  rw [farN_eq,Red.farS_eq];exact this
theorem cap_le {d : ℕ} {x : ℝ} (hx : 4.2 ≤ x) (h : rn d ≤ x) : capKernel (x-Adjacent.margin x) ≤ (capN d:ℝ)/2^80 := by
  have := Col.cap_tab (Int.ofNat (d/32768000)) x hx (ix_rn h)
  rw [capN_eq,Red.capS_eq];exact this
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
