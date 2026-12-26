/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17ColScal

@[expose] public section

/-! E.17: the four small tail tables `kap ext cap far` of `Tabs`. All four functions decrease, so the value at the
grid point below `x` (not below the start of the range) is a bound. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Real (exp)
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- `bell 0` rounded up, in units `10^-18`. -/
def B0 : ℕ := 398942280401432678
theorem bell_zero_le : bell 0 ≤ (B0:ℝ)/1000000000000000000 := by
  have h := bell_zero_sq
  have p := Real.pi_gt_d20
  have hp := bell_pos 0
  unfold B0
  by_contra hh
  rw [not_le] at hh
  have h₁ := mul_self_lt_mul_self (by positivity) hh
  have h₂ := mul_lt_mul h₁ (show (2*3.14159265358979323846:ℝ) ≤ 2*Real.pi by linarith only [p]) (by norm_num) (by positivity)
  rw [←pow_two (bell 0),h] at h₂
  norm_num at h₂

theorem scale {a b : ℝ} (h₀ : 0 ≤ a) (h : a ≤ b) : bell 0*a ≤ (B0:ℝ)/1000000000000000000*b :=
  mul_le_mul bell_zero_le h h₀ (div_nonneg (Nat.cast_nonneg _) (by norm_num))
theorem ne₀ (x u : ℝ) : 0 ≤ (x^2+3)*exp (-u) := by positivity
theorem ne₁ (u v : ℝ) : 0 ≤ exp (-u)+0.0441*exp (-v) := by positivity
/-- `exp (-u)` from above for `N/32000000 ≤ u`. -/
def nU (N : ℕ) : ℕ := Nat.add (nexp N) eps₀
theorem nU_ok {N : ℕ} (h : N < 4294967296) {u : ℝ} (hu : (N:ℝ)/32000000 ≤ u) : exp (-u) ≤ (nU N:ℝ)/QQ := by
  rw [le_div_iff₀ QQ_pos,mul_comm]
  have a := (nexp_two h).2
  have b : exp (-u) ≤ exp (-((N:ℝ)/32000000)) := Real.exp_le_exp.mpr (by linarith only [hu])
  have c := mul_le_mul_of_nonneg_left b QQ_pos.le
  have d : (nU N:ℝ) = (nexp N:ℝ)+eps₀ := by unfold nU;exact Nat.cast_add _ _
  rw [d]
  exact c.trans a

/-- Grid index: at least `lo`, at most 1000. -/
def clip (lo : ℕ) (i : ℤ) : ℕ :=
  seqN (Int.toNat i) fun n => cond (Nat.ble n lo) lo (cond (Nat.ble n 1000) n 1000)
theorem clip_ok {lo : ℕ} (hl : lo ≤ 1000) {i : ℤ} {x : ℝ} (h₁ : (lo:ℝ)/64 ≤ x) (h₂ : (i:ℝ)/64 ≤ x) :
    lo ≤ clip lo i ∧ clip lo i ≤ 1000 ∧ (clip lo i:ℝ)/64 ≤ x := by
  unfold clip
  rw [seqN_eq]
  have g : ∀ a b : ℕ, Nat.ble a b = false → b < a := by
    intro a b h
    by_contra hh
    rw [Nat.ble_eq_true_of_le (not_lt.mp hh)] at h
    exact absurd h (by decide)
  rcases ha : Nat.ble i.toNat lo with _|_
  · have ha := g _ _ ha
    have hi : ((i.toNat:ℕ):ℤ) = i := Int.toNat_of_nonneg (by omega)
    have hi' : ((i.toNat:ℕ):ℝ) = (i:ℝ) := by exact_mod_cast hi
    rcases hb : Nat.ble i.toNat 1000 with _|_
    · have hb := g _ _ hb
      have hb' : ((1000:ℕ):ℝ) ≤ (i:ℝ) := by rw [←hi'];exact_mod_cast hb.le
      exact ⟨hl,le_rfl,le_trans (div_le_div_of_nonneg_right hb' (by norm_num)) h₂⟩
    exact ⟨ha.le,Nat.le_of_ble_eq_true hb,by rw [_root_.cond_false,_root_.cond_true,hi'];exact h₂⟩
  exact ⟨le_rfl,hl,h₁⟩

theorem tiny_nat (n : ℕ) : tiny (n:ℤ) = (n:ℝ)/2^80 := by unfold tiny;push_cast;rfl

/-- Final rounding: `a/d*(1/2^112)` in units `2^-80`. -/
def fin₀ (a d : ℕ) : ℕ := Nat.succ (Nat.div a (Nat.mul d 5192296858534827628530496329220096))
theorem fin_ok {a d : ℕ} (hd : 0 < d) {x : ℝ} (h : x ≤ (a:ℝ)/(d*QQ)) : x ≤ tiny (fin₀ a d:ℤ) := by
  rw [tiny_nat]
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hp : 0 < d*5192296858534827628530496329220096 := by positivity
  have b := (Nat.lt_div_mul_add (a:=a) hp).le
  have b' : (a:ℝ) ≤ (((a/(d*5192296858534827628530496329220096)+1)*(d*5192296858534827628530496329220096):ℕ):ℝ) := by
    rw [Nat.add_mul,one_mul];exact Nat.cast_le.mpr b
  change x ≤ ((a/(d*5192296858534827628530496329220096)+1:ℕ):ℝ)/2^80
  rw [Nat.cast_mul] at b'
  refine h.trans ?_
  rw [div_le_div_iff₀ (mul_pos hd' QQ_pos) (by norm_num),QQ_eq]
  have := mul_le_mul_of_nonneg_right b' (by norm_num : (0:ℝ) ≤ 2^80)
  refine this.trans (le_of_eq ?_)
  push_cast
  ring

/-- A power against a Gaussian. -/
theorem decay {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (k : ℕ) {u v : ℝ} (hc : c*(b-a) ≤ u-v) (hk : (k:ℝ) ≤ c*a) :
    b^k*exp (-u) ≤ a^k*exp (-v) := by
  have h₁ : b/a ≤ exp ((b-a)/a) := by
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
    field_simp
    ring
  have h₂ : b^k ≤ a^k*exp ((k:ℝ)*((b-a)/a)) := by
    rw [Real.exp_nat_mul,←mul_pow]
    refine pow_le_pow_left₀ (ha.le.trans hab) ?_ k
    have := mul_le_mul_of_nonneg_left h₁ ha.le
    refine le_trans (le_of_eq ?_) this
    field_simp
  refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,←Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg ha.le _)
  have h₃ : (k:ℝ)*((b-a)/a) ≤ c*(b-a) := by
    rw [mul_div_assoc',div_le_iff₀ ha]
    have := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hab)
    linarith only [this]
  linarith only [h₃,hc]

theorem bell_exp (x : ℝ) : bell x = bell 0*exp (-(x^2/2)) := by
  rw [bell_E];unfold E;rw [neg_div]

/-! ### kap -/
def kapT (i : ℤ) : ℕ := seqN (clip 188 i) fun j =>
  fin₀ (Nat.mul (Nat.mul (nU (Nat.div (Nat.mul 15625 (Nat.mul j j)) 4)) B0) (Nat.add (Nat.mul j j) 8192))
    (Nat.mul (Nat.mul 64 j) 1000000000000000000)
theorem kap_tab (i : ℤ) (x : ℝ) (h₁ : 2.94 ≤ x) (h₂ : (i:ℝ)/64 ≤ x) : (x+2/x)*bell x ≤ tiny (kapT i:ℤ) := by
  unfold kapT
  rw [seqN_eq]
  obtain ⟨c₁,c₂,c₃⟩ := clip_ok (lo:=188) (by norm_num) (le_trans (by norm_num) h₁) h₂
  set j := clip 188 i
  have hj : (188:ℝ) ≤ j := by exact_mod_cast c₁
  refine fin_ok (show 0 < 64*j*1000000000000000000 by positivity) ?_
  have hN : (15625*(j*j)/4) < 4294967296 := by
    have := Nat.mul_le_mul c₂ c₂
    omega
  set y : ℝ := (j:ℝ)/64 with hy
  have y₀ : 2.9 ≤ y := by rw [hy];linarith only [hj]
  have x₀ : 0 < x := by linarith only [h₁]
  have e₁ : ((15625*(j*j)/4:ℕ):ℝ)/32000000 ≤ y^2/2 := by
    have : ((15625*(j*j)/4:ℕ):ℝ) ≤ ((15625*(j*j):ℕ):ℝ)/((4:ℕ):ℝ) := Nat.cast_div_le
    push_cast at this
    rw [hy]
    linarith only [this]
  have e₂ := nU_ok hN e₁
  have d := decay (a:=y) (b:=x) (c:=y) (by linarith only [y₀]) c₃ 1 (u:=x^2/2) (v:=y^2/2)
    (by linarith only [sq_nonneg (x-y)]) (by push_cast;nlinarith only [y₀])
  rw [pow_one,pow_one] at d
  have r : x+2/x ≤ (y+2/y)/y*x := by
    have h : 2/x ≤ 2/y/y*x := by
      rw [div_le_iff₀ x₀,div_div,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      have := mul_self_le_mul_self (by linarith only [y₀]) c₃
      linarith only [this]
    have h' : (y+2/y)/y*x = x+2/y/y*x := by
      have : y ≠ 0 := by linarith only [y₀]
      field_simp
      try ring
    linarith only [h,h']
  have hE := Real.exp_pos (-(x^2/2))
  have z₀ : 0 < y+2/y := by positivity
  have s₁ : (x+2/x)*exp (-(x^2/2)) ≤ (y+2/y)*((nU (15625*(j*j)/4):ℝ)/QQ) := by
    refine (mul_le_mul_of_nonneg_right r hE.le).trans ?_
    have d' := d.trans (mul_le_mul_of_nonneg_left e₂ (by linarith only [y₀]))
    have := mul_le_mul_of_nonneg_left d' (show 0 ≤ (y+2/y)/y by positivity)
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq ?_))
    have : y ≠ 0 := by linarith only [y₀]
    have hq := QQ_pos.ne'
    generalize (nU (15625*(j*j)/4):ℝ) = M
    field_simp
    try ring
  rw [bell_exp]
  have s₂ := scale (mul_nonneg (by positivity) hE.le) s₁
  refine le_trans (le_of_eq (by ring)) (s₂.trans (le_of_eq ?_))
  have hq := QQ_pos.ne'
  have hj' : (j:ℝ) ≠ 0 := by linarith only [hj]
  change _ = ((nU (15625*(j*j)/4)*B0*(j*j+8192):ℕ):ℝ)/(((64*j*1000000000000000000:ℕ):ℝ)*QQ)
  rw [hy]
  push_cast
  field_simp
  try ring

/-! ### ext -/
def extT (i : ℤ) : ℕ := seqN (clip 537 i) fun j => seqN (Nat.sub (Nat.mul 125 j) 1048) fun u =>
  fin₀ (Nat.mul (Nat.mul (nU (Nat.div (Nat.mul u u) 4)) B0) (Nat.mul 25 (Nat.add (Nat.mul u u) 192000000)))
    64000000000000000000000000
theorem ext_tab (i : ℤ) (D : ℝ) (h₁ : 8.4 ≤ D) (h₂ : (i:ℝ)/64 ≤ D) :
    25*((D-0.131)^2+3)*bell (D-0.131) ≤ tiny (extT i:ℤ) := by
  unfold extT
  rw [seqN_eq,seqN_eq]
  obtain ⟨c₁,c₂,c₃⟩ := clip_ok (lo:=537) (by norm_num) (le_trans (by norm_num) h₁) h₂
  set j := clip 537 i
  have hj : (537:ℝ) ≤ j := by exact_mod_cast c₁
  refine fin_ok (by norm_num) ?_
  change _ ≤ ((nU ((125*j-1048)*(125*j-1048)/4)*B0*(25*((125*j-1048)*(125*j-1048)+192000000)):ℕ):ℝ)/_
  have hu : ((125*j-1048:ℕ):ℝ) = 125*(j:ℝ)-1048 := by rw [Nat.cast_sub (by omega)];push_cast;ring
  have hu' : 125*j-1048 ≤ 123952 := by omega
  set u := 125*j-1048
  have hN : u*u/4 < 4294967296 := by
    have := Nat.mul_le_mul hu' hu'
    omega
  set y : ℝ := (u:ℝ)/8000 with hy
  have hyj : y = (j:ℝ)/64-0.131 := by rw [hy,hu];ring
  have y₀ : 8 ≤ y := by rw [hyj];linarith only [hj]
  have hx : y ≤ D-0.131 := by rw [hyj];linarith only [c₃]
  generalize D-0.131 = x at hx ⊢
  have e₁ : ((u*u/4:ℕ):ℝ)/32000000 ≤ y^2/2 := by
    have : ((u*u/4:ℕ):ℝ) ≤ ((u*u:ℕ):ℝ)/((4:ℕ):ℝ) := Nat.cast_div_le
    push_cast at this
    rw [hy]
    linarith only [this]
  have e₂ := nU_ok hN e₁
  have d := decay (a:=y) (b:=x) (c:=y) (by linarith only [y₀]) hx 2 (u:=x^2/2) (v:=y^2/2)
    (by linarith only [sq_nonneg (x-y)]) (by push_cast;nlinarith only [y₀])
  have hE := Real.exp_pos (-(x^2/2))
  have m : exp (-(x^2/2)) ≤ exp (-(y^2/2)) := Real.exp_le_exp.mpr (by
    have := mul_self_le_mul_self (by linarith only [y₀]) hx
    linarith only [this])
  have s₁ : (x^2+3)*exp (-(x^2/2)) ≤ (y^2+3)*((nU (u*u/4):ℝ)/QQ) := by
    have := mul_le_mul_of_nonneg_left e₂ (add_nonneg (sq_nonneg y) (by norm_num : (0:ℝ) ≤ 3))
    linarith only [this,d,m]
  rw [bell_exp]
  have s₂ := scale (ne₀ _ _) s₁
  have s₃ := mul_le_mul_of_nonneg_left s₂ (by norm_num : (0:ℝ) ≤ 25)
  refine le_trans (le_of_eq (by ring)) (s₃.trans (le_of_eq ?_))
  have hq := QQ_pos.ne'
  rw [hy]
  push_cast
  field_simp
  try ring

/-! ### far -/
def farT (i : ℤ) : ℕ := seqN (clip 537 i) fun j => seqN (Nat.add j 64) fun b =>
  fin₀ (Nat.mul (Nat.mul (nU (Nat.div (Nat.mul 15625 (Nat.mul j j)) 16)) 884)
    (Nat.add (Nat.mul b (Nat.mul b b)) (Nat.add (Nat.mul 448 (Nat.mul b b)) (Nat.add (Nat.mul 98304 b) 9699328)))) 26214400
theorem far_tab (i : ℤ) (D : ℝ) (h₁ : 8.4 ≤ D) (h₂ : (i:ℝ)/64 ≤ D) :
    8.84*exp (-D^2/8)*farPolynomial (D+1) ≤ tiny (farT i:ℤ) := by
  unfold farT
  rw [seqN_eq,seqN_eq]
  obtain ⟨c₁,c₂,c₃⟩ := clip_ok (lo:=537) (by norm_num) (le_trans (by norm_num) h₁) h₂
  set j := clip 537 i
  have hj : (537:ℝ) ≤ j := by exact_mod_cast c₁
  refine fin_ok (by norm_num) ?_
  change _ ≤ ((nU (15625*(j*j)/16)*884*((j+64)*((j+64)*(j+64))+(448*((j+64)*(j+64))+(98304*(j+64)+9699328))):ℕ):ℝ)/_
  have hN : (15625*(j*j)/16) < 4294967296 := by
    have := Nat.mul_le_mul c₂ c₂
    omega
  set y : ℝ := (j:ℝ)/64 with hy
  have y₀ : 8 ≤ y := by rw [hy];linarith only [hj]
  have e₁ : ((15625*(j*j)/16:ℕ):ℝ)/32000000 ≤ y^2/8 := by
    have : ((15625*(j*j)/16:ℕ):ℝ) ≤ ((15625*(j*j):ℕ):ℝ)/((16:ℕ):ℝ) := Nat.cast_div_le
    push_cast at this
    rw [hy]
    linarith only [this]
  have e₂ := nU_ok hN e₁
  have sq : y/4*(D+1-(y+1)) ≤ D^2/8-y^2/8 := by linarith only [sq_nonneg (D-y)]
  have hD : y+1 ≤ D+1 := by linarith only [c₃]
  have p₀ : 0 < y+1 := by linarith only [y₀]
  have g : 3 ≤ y/4*(y+1) := by nlinarith only [y₀]
  have d₃ := decay (a:=y+1) (b:=D+1) (c:=y/4) p₀ hD 3 sq (by push_cast;exact g)
  have d₂ := decay (a:=y+1) (b:=D+1) (c:=y/4) p₀ hD 2 sq (by push_cast;linarith only [g])
  have d₁ := decay (a:=y+1) (b:=D+1) (c:=y/4) p₀ hD 1 sq (by push_cast;linarith only [g])
  have d₀ := decay (a:=y+1) (b:=D+1) (c:=y/4) p₀ hD 0 sq (by push_cast;linarith only [g])
  unfold farPolynomial
  rw [show -D^2/8 = -(D^2/8) by ring]
  have hP : 0 ≤ (y+1)^3+7*(y+1)^2+24*(y+1)+37 := by positivity
  have m := mul_le_mul_of_nonneg_left e₂ hP
  have t : 8.84*exp (-(D^2/8))*((D+1)^3+7*(D+1)^2+24*(D+1)+37) ≤
      8.84*(((y+1)^3+7*(y+1)^2+24*(y+1)+37)*((nU (15625*(j*j)/16):ℝ)/QQ)) := by
    linarith only [m,d₃,d₂,d₁,d₀]
  refine t.trans (le_of_eq ?_)
  have hq := QQ_pos.ne'
  rw [hy]
  push_cast
  field_simp
  try ring

/-! ### cap -/
def capT' (i : ℤ) : ℕ := seqN (clip 268 i) fun j =>
  seqN (Nat.sub (Nat.mul 1250 j) (Nat.add 40001 (Nat.div 51712000 (Nat.sub (Nat.mul 10 j) 896)))) fun v =>
  fin₀ (Nat.mul (Nat.add (Nat.mul 10000 (nU (Nat.div (Nat.mul v v) 400)))
    (Nat.mul 441 (nU (Nat.div (Nat.mul v (Nat.sub v 80000)) 400)))) B0) 10000000000000000000000
theorem cap_tab (i : ℤ) (g : ℝ) (h₁ : 4.2 ≤ g) (h₂ : (i:ℝ)/64 ≤ g) :
    capKernel (g-Adjacent.margin g) ≤ tiny (capT' i:ℤ) := by
  unfold capT'
  rw [seqN_eq,seqN_eq]
  obtain ⟨c₁,c₂,c₃⟩ := clip_ok (lo:=268) (by norm_num) (le_trans (by norm_num) h₁) h₂
  set j := clip 268 i
  have hj : (268:ℝ) ≤ j := by exact_mod_cast c₁
  refine fin_ok (by norm_num) ?_
  change _ ≤ (((10000*nU ((1250*j-(40001+51712000/(10*j-896)))*(1250*j-(40001+51712000/(10*j-896)))/400)+
    441*nU ((1250*j-(40001+51712000/(10*j-896)))*(1250*j-(40001+51712000/(10*j-896))-80000)/400))*B0:ℕ):ℝ)/_
  have hq : 51712000/(10*j-896) ≤ 29000 :=
    Nat.div_le_of_le_mul (by omega)
  have hv : ((1250*j-(40001+51712000/(10*j-896)):ℕ):ℝ) = 1250*(j:ℝ)-(40001+((51712000/(10*j-896):ℕ):ℝ)) := by
    rw [Nat.cast_sub (by omega)];push_cast;ring
  have hv₂ : 1250*j-(40001+51712000/(10*j-896)) ≤ 1209999 :=
    (Nat.sub_le_sub_left (Nat.le_add_right _ _) _).trans (by omega)
  have hv₁ : 240000 ≤ 1250*j-(40001+51712000/(10*j-896)) :=
    le_trans (by omega) (Nat.sub_le_sub_left (Nat.add_le_add_left hq _) _)
  have hd : (0:ℝ) < 10*(j:ℝ)-896 := by linarith only [hj]
  have hw : (51712000:ℝ)/(10*(j:ℝ)-896) ≤ ((51712000/(10*j-896):ℕ):ℝ)+1 := by
    have b := (Nat.lt_div_mul_add (a:=51712000) (b:=10*j-896) (by omega)).le
    have b' : ((51712000:ℕ):ℝ) ≤ (((51712000/(10*j-896)+1)*(10*j-896):ℕ):ℝ) := by
      rw [Nat.add_mul,one_mul];exact Nat.cast_le.mpr b
    have e : ((10*j-896:ℕ):ℝ) = 10*(j:ℝ)-896 := by rw [Nat.cast_sub (by omega)];push_cast;ring
    rw [Nat.cast_mul,e] at b'
    push_cast at b'
    rw [div_le_iff₀ hd]
    exact b'
  set v := 1250*j-(40001+51712000/(10*j-896))
  set y : ℝ := (v:ℝ)/80000 with hy
  have hv₁' : (240000:ℝ) ≤ v := by exact_mod_cast hv₁
  have y₀ : 3 ≤ y := by rw [hy];linarith only [hv₁']
  have hyg : y ≤ g-Adjacent.margin g := by
    unfold Adjacent.margin
    have a : 1.01/(g-1.4) ≤ 1.01/((j:ℝ)/64-1.4) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith only [hj]) (by linarith only [c₃])
    have b : 1.01/((j:ℝ)/64-1.4) = (51712000:ℝ)/(10*(j:ℝ)-896)/80000 := by
      have : (j:ℝ)/64-1.4 = (10*(j:ℝ)-896)/640 := by ring
      rw [this]
      have := hd.ne'
      field_simp
      try ring
    rw [hy,hv]
    linarith only [a,b,hw,c₃]
  generalize g-Adjacent.margin g = x at hyg ⊢
  have cs : ((v-80000:ℕ):ℝ) = (v:ℝ)-80000 := by rw [Nat.cast_sub (by omega)];push_cast;ring
  have hN : v*v/400 < 4294967296 := by
    have := Nat.mul_le_mul hv₂ hv₂
    omega
  have hN' : v*(v-80000)/400 < 4294967296 := by
    have := Nat.mul_le_mul hv₂ ((Nat.sub_le v 80000).trans hv₂)
    omega
  have e₁ : ((v*v/400:ℕ):ℝ)/32000000 ≤ x^2/2 := by
    have : ((v*v/400:ℕ):ℝ) ≤ ((v*v:ℕ):ℝ)/((400:ℕ):ℝ) := Nat.cast_div_le
    push_cast at this
    have s := mul_self_le_mul_self (by linarith only [y₀]) hyg
    rw [hy] at s
    linarith only [this,s]
  have e₂ : ((v*(v-80000)/400:ℕ):ℝ)/32000000 ≤ x^2/2-x/2 := by
    have : ((v*(v-80000)/400:ℕ):ℝ) ≤ ((v*(v-80000):ℕ):ℝ)/((400:ℕ):ℝ) := Nat.cast_div_le
    rw [Nat.cast_mul,cs] at this
    push_cast at this
    have s := mul_self_le_mul_self (show 0 ≤ y-1/2 by linarith only [y₀]) (sub_le_sub_right hyg (1/2))
    rw [hy] at s
    linarith only [this,s]
  have f₁ := nU_ok hN e₁
  have f₂ := nU_ok hN' e₂
  have hx : capKernel x = bell 0*(exp (-(x^2/2))+0.0441*exp (-(x^2/2-x/2))) := by
    unfold capKernel
    rw [bell_exp,show -(x^2/2-x/2) = -(x^2/2)+x/2 by ring,Real.exp_add]
    ring
  rw [hx]
  have s₁ : exp (-(x^2/2))+0.0441*exp (-(x^2/2-x/2)) ≤ (nU (v*v/400):ℝ)/QQ+0.0441*((nU (v*(v-80000)/400):ℝ)/QQ) := by
    linarith only [f₁,f₂]
  have s₂ := scale (ne₁ _ _) s₁
  refine s₂.trans (le_of_eq ?_)
  have hq := QQ_pos.ne'
  push_cast
  field_simp
  try ring
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
