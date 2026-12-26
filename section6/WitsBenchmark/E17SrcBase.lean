/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! A table of `exp (-x²/50)` and of its integral from 0 on the grid `k/400`, `k ≤ 18561`, in units
`2^(-110)`. `Steps W J` is a finite list of integer inequalities between neighbouring entries. It
implies the relative accuracy `2^(-28)` of every weight and `2^(-24)` of every difference of `J`. -/
open MeasureTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Src
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ### The integer test -/
def stepOK (W₀ J₀ W₁ J₁ k : ℕ) : Bool :=
  (Nat.ble (2^46*(W₁*98304000000000000000000000000+W₀*((2*k+1)*(12288000000000000000000+32000000*(2*k+1)^2))))
      (2^46*(W₀*(98304000000000000000000000000+(2*k+1)^2*(768000000000000+(2*k+1)^2)))+
        W₀*98304000000000000000000000000) &&
    Nat.ble (2^46*(W₀*(98304000000000000000000000000+(2*k+1)^2*(768000000000000+(2*k+1)^2))))
      (2^46*(W₁*98304000000000000000000000000+W₀*((2*k+1)*(12288000000000000000000+32000000*(2*k+1)^2)))+
        W₀*98304000000000000000000000000)) &&
  (Nat.ble (2^30*(J₁*38400000000000000))
      (2^30*(J₀*38400000000000000+W₁*(96000008000000+k*(12000000+k)))+W₁*(96000008000000+k*(12000000+k))) &&
    Nat.ble (2^30*(J₀*38400000000000000+W₁*(96000008000000+k*(12000000+k))))
      (2^30*(J₁*38400000000000000)+W₁*(96000008000000+k*(12000000+k))))

structure Steps (W J : ℕ → ℕ) : Prop where
  w₀ : W 0 = 2^110
  j₀ : J 0 = 0
  step : ∀ k < 18561, stepOK (W k) (J k) (W (k+1)) (J (k+1)) k = true

/-! ### The weight -/
def om (x : ℝ) : ℝ := Real.exp (-x^2/50)
def pt (k : ℕ) : ℝ := (k:ℝ)/400
variable {W J : ℕ → ℕ} {k l : ℕ}

theorem om_pos (x : ℝ) : 0 < om x := Real.exp_pos _
theorem om_diff (x : ℝ) : HasDerivAt om (-(x/25)*om x) x := by
  have h := (((hasDerivAt_id' x).fun_pow 2).fun_neg.div_const 50).exp
  refine h.congr_deriv ?_
  unfold om
  ring
theorem om_cont : Continuous om := continuous_iff_continuousAt.mpr fun x => (om_diff x).continuousAt
theorem om_neg (x : ℝ) : om (-x) = om x := by unfold om;rw [neg_sq]
theorem om_zero : om 0 = 1 := by norm_num [om]
theorem om_step (k : ℕ) : om (pt (k+1)) = om (pt k)*Real.exp (-((2*(k:ℝ)+1)/8000000)) := by
  unfold om pt
  rw [←Real.exp_add]
  congr 1
  push_cast
  ring

theorem exp_five {y : ℝ} (h₀ : 0 ≤ y) (h₁ : y ≤ 0.004641) :
    |Real.exp (-y)-(1-y+y^2/2-y^3/6+y^4/24)| ≤ 1/2^45 := by
  have h := Real.exp_bound (x:=-y) (by rw [abs_neg,abs_of_nonneg h₀];linarith only [h₁]) (n:=5) (by norm_num)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial] at h
  norm_num at h
  have e : Real.exp (-y)-(1-y+y^2/2-y^3/6+y^4/24) =
      Real.exp (-y)-(1+ -y+y^2/2+(-y)^3/6+(-y)^4/24) := by ring
  rw [e]
  refine h.trans ?_
  rw [abs_of_nonneg h₀]
  have := pow_le_pow_left₀ h₀ h₁ 5
  norm_num at this ⊢
  linarith only [this]

theorem weight_step (h : stepOK (W k) (J k) (W (k+1)) (J (k+1)) k = true) (hk : k < 18561) :
    |(W (k+1):ℝ)-W k*Real.exp (-((2*(k:ℝ)+1)/8000000))| ≤
      1/2^44*(W k*Real.exp (-((2*(k:ℝ)+1)/8000000))) := by
  simp only [stepOK,Bool.and_eq_true] at h
  have h₁ : _ ≤ _ := Nat.le_of_ble_eq_true h.1.1
  have h₂ : _ ≤ _ := Nat.le_of_ble_eq_true h.1.2
  clear h
  have c₁ : ((_:ℕ):ℝ) ≤ ((_:ℕ):ℝ) := Nat.cast_le.mpr h₁
  have c₂ : ((_:ℕ):ℝ) ≤ ((_:ℕ):ℝ) := Nat.cast_le.mpr h₂
  clear h₁ h₂
  push_cast at c₁ c₂
  have hk' : (k:ℝ) ≤ 18560 := by exact_mod_cast Nat.le_of_lt_succ hk
  have hk₀ : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hw : (0:ℝ) ≤ W k := Nat.cast_nonneg _
  generalize (W k:ℝ) = w at *
  generalize (W (k+1):ℝ) = z at *
  have hy₀ : 0 ≤ (2*(k:ℝ)+1)/8000000 := by positivity
  have hy₁ : (2*(k:ℝ)+1)/8000000 ≤ 0.004641 := by
    rw [div_le_iff₀ (by norm_num)]
    norm_num
    linarith only [hk']
  have he := exp_five hy₀ hy₁
  have hy : 2*(k:ℝ)+1 = 8000000*((2*(k:ℝ)+1)/8000000) := by ring
  have hx : 0.99 ≤ Real.exp (-((2*(k:ℝ)+1)/8000000)) := by
    have := Real.add_one_le_exp (-((2*(k:ℝ)+1)/8000000))
    norm_num at hy₁ ⊢
    linarith only [this,hy₁]
  generalize (2*(k:ℝ)+1)/8000000 = y at *
  rw [hy] at c₁ c₂
  generalize Real.exp (-y) = e at *
  clear hy hy₀ hy₁ hk hk' hk₀
  have d₁ : z ≤ w*(1-y+y^2/2-y^3/6+y^4/24)+w/2^46 := by
    norm_num at c₁ ⊢
    linarith only [c₁]
  have d₂ : w*(1-y+y^2/2-y^3/6+y^4/24) ≤ z+w/2^46 := by
    norm_num at c₂ ⊢
    linarith only [c₂]
  generalize 1-y+y^2/2-y^3/6+y^4/24 = t at *
  rw [abs_le] at he ⊢
  have m₁ := mul_le_mul_of_nonneg_left he.1 hw
  have m₂ := mul_le_mul_of_nonneg_left he.2 hw
  have m₃ := mul_le_mul_of_nonneg_left hx hw
  norm_num at m₁ m₂ m₃ d₁ d₂ ⊢
  constructor <;> linarith only [m₁,m₂,m₃,d₁,d₂,hw]

theorem weight_run (h : Steps W J) : ∀ k ≤ 18561,
    (1-k/2^44)*(2^110*om (pt k)) ≤ (W k:ℝ) ∧ (W k:ℝ) ≤ (1+2*k/2^44)*(2^110*om (pt k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [h.w₀]
    unfold pt
    norm_num [om_zero]
  | succ k ih =>
    intro hk
    obtain ⟨i₁,i₂⟩ := ih (Nat.le_of_succ_le hk)
    have hs := weight_step (h.step k hk) hk
    have hk' : (k:ℝ) ≤ 18560 := by exact_mod_cast Nat.le_of_lt_succ (Nat.lt_of_succ_le hk)
    have hk₀ : (0:ℝ) ≤ k := Nat.cast_nonneg _
    rw [om_step]
    have he := Real.exp_pos (-((2*(k:ℝ)+1)/8000000))
    have ho := om_pos (pt k)
    generalize Real.exp (-((2*(k:ℝ)+1)/8000000)) = e at *
    generalize (W (k+1):ℝ) = z at *
    generalize (W k:ℝ) = w at *
    have m₁ := mul_le_mul_of_nonneg_right i₁ he.le
    have m₂ := mul_le_mul_of_nonneg_right i₂ he.le
    have hq : 0 < 2^110*om (pt k)*e := by positivity
    have q₁ : (1-k/2^44)*(2^110*om (pt k))*e = (1-(k:ℝ)/2^44)*(2^110*om (pt k)*e) := by ring
    have q₂ : (1+2*k/2^44)*(2^110*om (pt k))*e = (1+2*(k:ℝ)/2^44)*(2^110*om (pt k)*e) := by ring
    rw [q₁] at m₁
    rw [q₂] at m₂
    rw [←mul_assoc (2^110:ℝ) (om (pt k)) e]
    generalize 2^110*om (pt k)*e = r at *
    generalize w*e = v at *
    rw [abs_le] at hs
    push_cast
    have s₁ : (1-1/2^44)*v ≤ z := by linarith only [hs.1]
    have s₂ : z ≤ (1+1/2^44)*v := by linarith only [hs.2]
    constructor
    · refine le_trans ?_ ((mul_le_mul_of_nonneg_left m₁ (by norm_num)).trans s₁)
      rw [←mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hq.le
      have : 0 ≤ (k:ℝ)/2^44*(1/2^44) := by positivity
      linarith only [this]
    refine (s₂.trans (mul_le_mul_of_nonneg_left m₂ (by norm_num))).trans ?_
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hq.le
    have : (k:ℝ)/2^44*(1/2^44) ≤ 1/2*(1/2^44) := mul_le_mul_of_nonneg_right
      (by rw [div_le_iff₀ (by norm_num)];linarith only [hk']) (by norm_num)
    linarith only [this]

theorem weight_ok (h : Steps W J) (hk : k ≤ 18561) :
    (1-1/2^28)*(2^110*om (pt k)) ≤ (W k:ℝ) ∧ (W k:ℝ) ≤ (1+1/2^28)*(2^110*om (pt k)) := by
  obtain ⟨h₁,h₂⟩ := weight_run h k hk
  have hk' : (k:ℝ) ≤ 18561 := by exact_mod_cast hk
  have ho : 0 ≤ 2^110*om (pt k) := by have := om_pos (pt k);positivity
  refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ ho) h₁,h₂.trans (mul_le_mul_of_nonneg_right ?_ ho)⟩ <;>
  · norm_num
    linarith only [hk']

/-! ### The integral -/
def In (a b : ℝ) : ℝ := ∫ x in a..b, om x
theorem in_add (a b c : ℝ) : In a b+In b c = In a c :=
  intervalIntegral.integral_add_adjacent_intervals (om_cont.intervalIntegrable _ _) (om_cont.intervalIntegrable _ _)
theorem in_neg (a b : ℝ) : In (-b) (-a) = In a b := by
  unfold In
  rw [←intervalIntegral.integral_comp_neg]
  simp only [om_neg]
theorem in_pos {a b : ℝ} (h : a < b) : 0 < In a b :=
  intervalIntegral.intervalIntegral_pos_of_pos (om_cont.intervalIntegrable _ _) om_pos h
theorem in_nonneg {a b : ℝ} (h : a ≤ b) : 0 ≤ In a b :=
  intervalIntegral.integral_nonneg h fun _ _ => (om_pos _).le

/-- The integral over one grid cell from a cubic antiderivative. -/
theorem in_step {a h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1/400) (a₀ : 0 ≤ a) (a₁ : a ≤ 46.41) :
    (h+a/50*h^2+(1+a^2/50)/75*h^3)*om (a+h) ≤ In a (a+h) ∧
    (1-1/2^25)*In a (a+h) ≤ (h+a/50*h^2+(1+a^2/50)/75*h^3)*om (a+h) := by
  let P : ℝ → ℝ := fun x => (x-a)+a/50*(x-a)^2+(1+a^2/50)/75*(x-a)^3
  let R : ℝ → ℝ := fun x => (a*(1+a^2/50)/1875+a/1250)*(x-a)^3+(1+a^2/50)/1875*(x-a)^4
  have hF (x : ℝ) : HasDerivAt (fun x => P x*om x) ((1-R x)*om x) x := by
    have k₀ := (hasDerivAt_id' x).sub_const a
    have k₁ : HasDerivAt P _ x := (k₀.add ((k₀.pow 2).const_mul (a/50))).add
      ((k₀.pow 3).const_mul ((1+a^2/50)/75))
    refine (k₁.mul (om_diff x)).congr_deriv ?_
    simp only [P,R,Pi.pow_apply]
    push_cast
    ring
  have cR : Continuous R := by fun_prop
  have cO := om_cont
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=a+h) (fun x _ => hF x)
    (((continuous_const.sub cR).mul cO).intervalIntegrable _ _)
  have hP : P (a+h)*om (a+h)-P a*om a = (h+a/50*h^2+(1+a^2/50)/75*h^3)*om (a+h) := by
    simp only [P]
    ring
  rw [hP] at hi
  rw [←hi]
  have hs : a^2 ≤ 46.41^2 := pow_le_pow_left₀ a₀ a₁ 2
  have hR (x : ℝ) (hx : x ∈ Icc a (a+h)) : 0 ≤ R x ∧ R x ≤ 1/2^25 := by
    have u₀ : 0 ≤ x-a := sub_nonneg.mpr hx.1
    have u₁ : x-a ≤ 1/400 := by linarith only [hx.2,h₁]
    have u₃ := pow_le_pow_left₀ u₀ u₁ 3
    have u₄ := pow_le_pow_left₀ u₀ u₁ 4
    have c₁ : a*(1+a^2/50)/1875+a/1250 ≤ 1.2 := by
      have : a*(1+a^2/50) ≤ 46.41*(1+46.41^2/50) := mul_le_mul a₁ (by linarith only [hs]) (by positivity) (by norm_num)
      norm_num at this ⊢
      linarith only [this,a₁]
    have c₂ : (1+a^2/50)/1875 ≤ 0.03 := by norm_num at hs ⊢;linarith only [hs]
    have c₃ : 0 ≤ a*(1+a^2/50)/1875+a/1250 := by positivity
    have c₄ : 0 ≤ (1+a^2/50)/1875 := by positivity
    refine ⟨by simp only [R];positivity,?_⟩
    refine (add_le_add (mul_le_mul c₁ u₃ (by positivity) (by norm_num))
      (mul_le_mul c₂ u₄ (by positivity) (by norm_num))).trans ?_
    norm_num
  have i₁ : IntervalIntegrable om volume a (a+h) := cO.intervalIntegrable _ _
  have i₂ : IntervalIntegrable (fun x => (1-R x)*om x) volume a (a+h) :=
    ((continuous_const.sub cR).mul cO).intervalIntegrable _ _
  have hl : a ≤ a+h := le_add_of_nonneg_right h₀
  constructor
  · refine intervalIntegral.integral_mono_on hl i₂ i₁ fun x hx => ?_
    exact mul_le_of_le_one_left (om_pos x).le (by linarith only [(hR x hx).1])
  unfold In
  rw [←intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hl (i₁.const_mul _) i₂ fun x hx => ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [(hR x hx).2]) (om_pos x).le

theorem mass_step (h : Steps W J) (hk : k < 18561) :
    (1-1/2^24)*(2^110*In (pt k) (pt (k+1))) ≤ (J (k+1):ℝ)-J k ∧
    (J (k+1):ℝ)-J k ≤ (1+1/2^24)*(2^110*In (pt k) (pt (k+1))) := by
  have hs := h.step k hk
  simp only [stepOK,Bool.and_eq_true] at hs
  have h₁ : _ ≤ _ := Nat.le_of_ble_eq_true hs.2.1
  have h₂ : _ ≤ _ := Nat.le_of_ble_eq_true hs.2.2
  clear hs
  have c₁ : ((_:ℕ):ℝ) ≤ ((_:ℕ):ℝ) := Nat.cast_le.mpr h₁
  have c₂ : ((_:ℕ):ℝ) ≤ ((_:ℕ):ℝ) := Nat.cast_le.mpr h₂
  clear h₁ h₂
  push_cast at c₁ c₂
  have hk' : (k:ℝ) ≤ 18560 := by exact_mod_cast Nat.le_of_lt_succ hk
  have hk₀ : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have e : pt (k+1) = pt k+1/400 := by unfold pt;push_cast;ring
  obtain ⟨w₁,w₂⟩ := weight_ok h (Nat.succ_le_of_lt hk)
  obtain ⟨s₁,s₂⟩ := in_step (a:=pt k) (h:=1/400) (by norm_num) le_rfl
    (by unfold pt;positivity) (by unfold pt;rw [div_le_iff₀ (by norm_num)];push_cast;linarith only [hk'])
  rw [←e] at s₁ s₂
  have hS : 1/400+pt k/50*(1/400)^2+(1+pt k^2/50)/75*(1/400)^3 =
      (96000008000000+(k:ℝ)*(12000000+k))/38400000000000000 := by unfold pt;ring
  rw [hS] at s₁ s₂
  have hN : (0:ℝ) < (96000008000000+(k:ℝ)*(12000000+k))/38400000000000000 := by positivity
  have hO := om_pos (pt (k+1))
  have hI := in_nonneg (a:=pt k) (b:=pt (k+1)) (by rw [e];norm_num)
  have d₁ : (J (k+1):ℝ)-J k ≤ (1+1/2^30)*(W (k+1)*((96000008000000+(k:ℝ)*(12000000+k))/38400000000000000)) := by
    norm_num at c₁ ⊢
    linarith only [c₁]
  have d₂ : (1-1/2^30)*(W (k+1)*((96000008000000+(k:ℝ)*(12000000+k))/38400000000000000)) ≤ (J (k+1):ℝ)-J k := by
    norm_num at c₂ ⊢
    linarith only [c₂]
  generalize (96000008000000+(k:ℝ)*(12000000+k))/38400000000000000 = N at *
  generalize (J (k+1):ℝ)-J k = D at *
  generalize (W (k+1):ℝ) = w at *
  generalize om (pt (k+1)) = o at *
  generalize In (pt k) (pt (k+1)) = I at *
  clear c₁ c₂ hS e
  have n₁ := mul_le_mul_of_nonneg_right w₁ hN.le
  have n₂ := mul_le_mul_of_nonneg_right w₂ hN.le
  constructor
  · have t := mul_le_mul_of_nonneg_left n₁ (by norm_num : (0:ℝ) ≤ 1-1/2^30)
    norm_num at t s₂ d₂ ⊢
    linarith only [t,s₂,d₂,hI]
  have t := mul_le_mul_of_nonneg_left n₂ (by norm_num : (0:ℝ) ≤ 1+1/2^30)
  norm_num at t s₁ d₁ ⊢
  linarith only [t,s₁,d₁,hI]

theorem mass_ok (h : Steps W J) (hl : l ≤ k) (hk : k ≤ 18561) :
    (1-1/2^24)*(2^110*In (pt l) (pt k)) ≤ (J k:ℝ)-J l ∧
    (J k:ℝ)-J l ≤ (1+1/2^24)*(2^110*In (pt l) (pt k)) := by
  induction k, hl using Nat.le_induction with
  | base => simp [In]
  | succ k hl ih =>
    obtain ⟨i₁,i₂⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨s₁,s₂⟩ := mass_step h (Nat.lt_of_succ_le hk)
    have e := in_add (pt l) (pt k) (pt (k+1))
    rw [←e]
    constructor
    · linarith only [i₁,s₁]
    linarith only [i₂,s₂]

/-! ### Both signs -/
def gz (k : ℤ) : ℝ := (k:ℝ)/400
def Wz (W : ℕ → ℕ) (k : ℤ) : ℤ := W k.natAbs
def Jz (J : ℕ → ℕ) (k : ℤ) : ℤ := if 0 ≤ k then J k.natAbs else -(J k.natAbs)

theorem om_abs (k : ℤ) : om (gz k) = om (pt k.natAbs) := by
  have e : pt k.natAbs = |gz k| := by
    have : ((k.natAbs:ℕ):ℝ) = |(k:ℝ)| := by rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rw [pt,this,gz,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 400)]
  rw [e]
  unfold om
  rw [sq_abs]

theorem wz_ok (h : Steps W J) {k : ℤ} (hk : |k| ≤ 18561) :
    (1-1/2^28)*(2^110*om (gz k)) ≤ (Wz W k:ℝ) ∧ (Wz W k:ℝ) ≤ (1+1/2^28)*(2^110*om (gz k)) := by
  rw [om_abs]
  unfold Wz
  rw [Int.cast_natCast]
  refine weight_ok h ?_
  have : ((k.natAbs:ℕ):ℤ) ≤ 18561 := by rwa [Int.natCast_natAbs]
  exact_mod_cast this

theorem jz_ok (h : Steps W J) {k l : ℤ} (hl : l ≤ k) (h₁ : -18561 ≤ l) (h₂ : k ≤ 18561) :
    (1-1/2^24)*(2^110*In (gz l) (gz k)) ≤ ((Jz J k-Jz J l:ℤ):ℝ) ∧
    ((Jz J k-Jz J l:ℤ):ℝ) ≤ (1+1/2^24)*(2^110*In (gz l) (gz k)) := by
  have pos (k : ℤ) (h : 0 ≤ k) : gz k = pt k.natAbs ∧ Jz J k = J k.natAbs := by
    refine ⟨?_,if_pos h⟩
    unfold gz pt
    rw [←Int.cast_natCast,Int.natAbs_of_nonneg h]
  have neg (k : ℤ) (h : k < 0) : gz k = -pt k.natAbs ∧ Jz J k = -(J k.natAbs) := by
    refine ⟨?_,if_neg (not_le.mpr h)⟩
    unfold gz pt
    have : ((k.natAbs:ℕ):ℤ) = -k := by omega
    rw [←Int.cast_natCast,this]
    push_cast
    ring
  have z₀ : pt 0 = 0 := by norm_num [pt]
  rcases lt_or_ge l 0 with n|n
  · obtain ⟨a₁,a₂⟩ := neg l n
    rcases lt_or_ge k 0 with m|m
    · obtain ⟨b₁,b₂⟩ := neg k m
      have := mass_ok h (l:=k.natAbs) (k:=l.natAbs) (by omega) (by omega)
      rw [a₁,a₂,b₁,b₂,in_neg]
      push_cast
      rw [show -(J k.natAbs:ℝ)- -(J l.natAbs:ℝ) = J l.natAbs-J k.natAbs by ring]
      exact this
    obtain ⟨b₁,b₂⟩ := pos k m
    have u := mass_ok h (l:=0) (k:=l.natAbs) (Nat.zero_le _) (by omega)
    have v := mass_ok h (l:=0) (k:=k.natAbs) (Nat.zero_le _) (by omega)
    rw [h.j₀,z₀] at u v
    have e₁ : In (-pt l.natAbs) 0 = In 0 (pt l.natAbs) := by
      have := in_neg 0 (pt l.natAbs)
      rwa [neg_zero] at this
    have e₂ := in_add (-pt l.natAbs) 0 (pt k.natAbs)
    rw [a₁,a₂,b₁,b₂,←e₂,e₁]
    push_cast at u v ⊢
    constructor
    · linarith only [u.1,v.1]
    linarith only [u.2,v.2]
  obtain ⟨a₁,a₂⟩ := pos l n
  obtain ⟨b₁,b₂⟩ := pos k (n.trans hl)
  have := mass_ok h (l:=l.natAbs) (k:=k.natAbs) (by omega) (by omega)
  rw [a₁,a₂,b₁,b₂]
  push_cast
  exact this

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Src
end
