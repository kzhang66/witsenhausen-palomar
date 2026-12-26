/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17ColLit_M
public import WitsBenchmark.E17ColReal_M

@[expose] public section

/-! E.17, force columns: the table of the nodes is right. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
open PacketEstimate Transfer Reference TableBound
open Real (exp)
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option exponentiation.threshold 600

def nodX (n : ℕ) : ℕ := Nat.land (nodE n) M160
def nodL (n : ℕ) : ℕ := Nat.land (Nat.shiftRight (nodE n) 160) M64
def nodH (n : ℕ) : ℕ := Nat.land (Nat.shiftRight (nodE n) 224) M64

/-- Test of `e = exp ((n-20)/10)` at `2^128` with slack `2^28`. -/
def xTest (n : ℕ) : Bool :=
  cond (Nat.ble n 20)
    (Nat.ble (Nat.shiftLeft (nodX n) 64+17280000000) (nexp (3200000*(20-n))+2^92) &&
      Nat.ble (nexp (3200000*(20-n))+17280000000) (Nat.shiftLeft (nodX n) 64+2^92))
    (Nat.ble (2^320) ((nodX n+2^28)*(nexp (3200000*(n-20))-17280000000)) &&
      Nat.ble ((nodX n-2^28)*(nexp (3200000*(n-20))+17280000000)) (2^320))
def pTest (n : ℕ) : Bool :=
  Nat.ble (nodL n*nodL n*(628318530717958647694*(nodX n+2^28))) (10^20*2^248) &&
  (Nat.ble (10^20*2^248) (nodH n*nodH n*(628318530717958647692*(nodX n-2^28))) && Nat.ble (2^28) (nodX n))
def allT (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) true (fun i r => cond (f i) r false) n
theorem allT_ok {f : ℕ → Bool} : ∀ {n : ℕ}, allT n f = true → ∀ i < n, f i = true
  | 0,_,i,hi => absurd hi (Nat.not_lt_zero _)
  | n+1,h,i,hi => by
    have h' : cond (f n) (allT n f) false = true := h
    rcases hf : f n with _|_
    · rw [hf] at h';exact absurd h' (by simp)
    rw [hf] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h₃|rfl
    · exact allT_ok h' i h₃
    exact hf
theorem xTests : allT 180 xTest = true := by decide +kernel
theorem pTests : allT 180 pTest = true := by decide +kernel

theorem nodX_ok {n : ℕ} (hn : n < 180) :
    |(nodX n:ℝ)-340282366920938463463374607431768211456*exp (tn n)| ≤ 268435456 := by
  have t := allT_ok xTests n hn
  unfold xTest at t
  have hp : (2:ℝ)^320 = 340282366920938463463374607431768211456*
    6277101735386680763835789423207666416102355444464034512896 := by norm_num
  rcases hb : Nat.ble n 20 with _|_
  · rw [hb,_root_.cond_false] at t
    obtain ⟨t₁,t₂⟩ := and_split t
    have t₁ := Nat.le_of_ble_eq_true t₁
    have t₂ := Nat.le_of_ble_eq_true t₂
    have h20 : 20 ≤ n := by
      by_contra h
      rw [Nat.ble_eq_true_of_le (not_le.mp h).le] at hb
      exact absurd hb (by decide)
    have x := nexp_ok (N:=3200000*(n-20)) (by omega)
    unfold At at x
    have he : exp (-(((3200000*(n-20):ℕ):ℝ)/32000000)) = (exp (tn n))⁻¹ := by
      rw [←Real.exp_neg,show -(((3200000*(n-20):ℕ):ℝ)/32000000) = -tn n by
        unfold tn;push_cast [Nat.cast_sub h20];ring]
    rw [he] at x
    obtain ⟨x₁,x₂⟩ := abs_le.mp x
    have hE := Real.exp_pos (tn n)
    set T := exp (tn n)
    set X := nexp (3200000*(n-20))
    have s₁ : ((X-17280000000:ℕ):ℝ) ≤ 6277101735386680763835789423207666416102355444464034512896*T⁻¹ := by
      rcases Nat.lt_or_ge X 17280000000 with hh|hh
      · rw [Nat.sub_eq_zero_of_le hh.le,Nat.cast_zero];positivity
      rw [Nat.cast_sub hh];push_cast;linarith only [x₂]
    have a₁ : (2:ℝ)^320 ≤ ((nodX n:ℝ)+268435456)*((X-17280000000:ℕ):ℝ) := by
      have : ((2^320:ℕ):ℝ) ≤ (((nodX n+2^28)*(X-17280000000):ℕ):ℝ) := by exact_mod_cast t₁
      have e₁ : ((2^320:ℕ):ℝ) = (2:ℝ)^320 := by rw [Nat.cast_pow,Nat.cast_ofNat]
      have e₂ : ((2^28:ℕ):ℝ) = 268435456 := by norm_num
      rw [Nat.cast_mul,Nat.cast_add,e₁,e₂] at this
      exact this
    have b₁ := a₁.trans (mul_le_mul_of_nonneg_left s₁ (add_nonneg (Nat.cast_nonneg _) (by norm_num)))
    have b₁' := mul_le_mul_of_nonneg_right b₁ hE.le
    rw [show ((nodX n:ℝ)+268435456)*(6277101735386680763835789423207666416102355444464034512896*T⁻¹)*T =
      ((nodX n:ℝ)+268435456)*6277101735386680763835789423207666416102355444464034512896 by
        rw [mul_assoc,inv_mul_cancel_right₀ hE.ne'],hp] at b₁'
    have lo : 340282366920938463463374607431768211456*T ≤ (nodX n:ℝ)+268435456 := by
      refine le_of_mul_le_mul_right ?_ (by norm_num : (0:ℝ) < 6277101735386680763835789423207666416102355444464034512896)
      linarith only [b₁']
    have s₂ : (6277101735386680763835789423207666416102355444464034512896*T⁻¹:ℝ) ≤ (X:ℝ)+17280000000 := by
      linarith only [x₁]
    have hi : (nodX n:ℝ)-268435456 ≤ 340282366920938463463374607431768211456*T := by
      have a₂ : ((nodX n-2^28:ℕ):ℝ)*((X:ℝ)+17280000000) ≤ (2:ℝ)^320 := by exact_mod_cast t₂
      have b₂ := (mul_le_mul_of_nonneg_left s₂ (Nat.cast_nonneg (nodX n-2^28))).trans a₂
      have b₂' := mul_le_mul_of_nonneg_right b₂ hE.le
      rw [show ((nodX n-2^28:ℕ):ℝ)*(6277101735386680763835789423207666416102355444464034512896*T⁻¹)*T =
        ((nodX n-2^28:ℕ):ℝ)*6277101735386680763835789423207666416102355444464034512896 by
        rw [mul_assoc,inv_mul_cancel_right₀ hE.ne'],hp] at b₂'
      have c₂ : ((nodX n-2^28:ℕ):ℝ) ≤ 340282366920938463463374607431768211456*T := by
        refine le_of_mul_le_mul_right ?_ (by norm_num : (0:ℝ) < 6277101735386680763835789423207666416102355444464034512896)
        linarith only [b₂']
      have d : (nodX n:ℝ) ≤ ((nodX n-2^28:ℕ):ℝ)+268435456 := by
        exact_mod_cast (by omega : nodX n ≤ (nodX n-2^28)+268435456)
      linarith only [c₂,d]
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
  rw [hb,_root_.cond_true] at t
  obtain ⟨t₁,t₂⟩ := and_split t
  have t₁ := Nat.le_of_ble_eq_true t₁
  have t₂ := Nat.le_of_ble_eq_true t₂
  have h20 : n ≤ 20 := Nat.le_of_ble_eq_true hb
  have x := nexp_ok (N:=3200000*(20-n)) (by omega)
  unfold At at x
  have he : exp (-(((3200000*(20-n):ℕ):ℝ)/32000000)) = exp (tn n) := by
    rw [show -(((3200000*(20-n):ℕ):ℝ)/32000000) = tn n by unfold tn;push_cast [Nat.cast_sub h20];ring]
  rw [he] at x
  obtain ⟨x₁,x₂⟩ := abs_le.mp x
  have hsh : Nat.shiftLeft (nodX n) 64 = nodX n*2^64 := Nat.shiftLeft_eq _ _
  rw [hsh] at t₁ t₂
  have r₁ : (nodX n:ℝ)*2^64+17280000000 ≤ (nexp (3200000*(20-n)):ℝ)+2^92 := by exact_mod_cast t₁
  have r₂ : (nexp (3200000*(20-n)):ℝ)+17280000000 ≤ (nodX n:ℝ)*2^64+2^92 := by exact_mod_cast t₂
  norm_num at r₁ r₂
  exact abs_le.mpr ⟨by linarith only [r₂,x₁],by linarith only [r₁,x₂]⟩

theorem bell_zero_sq : bell 0^2*(2*Real.pi) = 1 := by
  have hp := Real.pi_pos
  have h : bell 0 = (√(2*Real.pi))⁻¹ := by
    unfold bell gaussianPDFReal
    simp
  rw [h,inv_pow,Real.sq_sqrt (by positivity)]
  field_simp

theorem front_sq (t : ℝ) : front t^2*(2*Real.pi)*exp t = 1 := by
  unfold front
  have h : exp (-t/2)^2*exp t = 1 := by
    rw [←Real.exp_nat_mul,←Real.exp_add,show ((2:ℕ):ℝ)*(-t/2)+t = 0 by push_cast;ring,Real.exp_zero]
  calc _ = bell 0^2*(2*Real.pi)*(exp (-t/2)^2*exp t) := by ring
    _ = 1 := by rw [h,bell_zero_sq,one_mul]

theorem nodF_ok {n : ℕ} (hn : n < 180) :
    (nodL n:ℝ)/1152921504606846976 ≤ front (tn n) ∧ front (tn n) ≤ (nodH n:ℝ)/1152921504606846976 := by
  obtain ⟨t₁,t₂⟩ := and_split (allT_ok pTests n hn)
  obtain ⟨t₂,t₃⟩ := and_split t₂
  have t₁ := Nat.le_of_ble_eq_true t₁
  have t₂ := Nat.le_of_ble_eq_true t₂
  have t₃ := Nat.le_of_ble_eq_true t₃
  obtain ⟨x₁,x₂⟩ := abs_le.mp (nodX_ok hn)
  have hE := Real.exp_pos (tn n)
  have hF := front_pos (tn n)
  have hs := front_sq (tn n)
  have p₁ := Real.pi_gt_d20
  have p₂ := Real.pi_lt_d20
  have hp := Real.pi_pos
  set T := exp (tn n)
  set F := front (tn n)
  have hq : 0 < 2*Real.pi*(340282366920938463463374607431768211456*T)*10^20 := by positivity
  have r₁ : (nodL n:ℝ)*nodL n*(628318530717958647694*((nodX n:ℝ)+268435456)) ≤ 10^20*2^248 := by
    have : ((nodL n*nodL n*(628318530717958647694*(nodX n+2^28)):ℕ):ℝ) ≤ ((10^20*2^248:ℕ):ℝ) := by exact_mod_cast t₁
    push_cast at this
    norm_num at this ⊢
    exact this
  have r₂ : (10^20*2^248:ℝ) ≤ (nodH n:ℝ)*nodH n*(628318530717958647692*((nodX n:ℝ)-268435456)) := by
    have : ((10^20*2^248:ℕ):ℝ) ≤ ((nodH n*nodH n*(628318530717958647692*(nodX n-2^28)):ℕ):ℝ) := by exact_mod_cast t₂
    rw [Nat.cast_mul _ (628318530717958647692*(nodX n-2^28)),Nat.cast_mul 628318530717958647692,Nat.cast_sub t₃] at this
    push_cast at this
    norm_num at this ⊢
    exact this
  constructor
  · by_contra h
    rw [not_le,lt_div_iff₀ (by norm_num)] at h
    have h₁ : (F*1152921504606846976)^2 < (nodL n:ℝ)^2 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    have h₂ : (2*Real.pi)*(340282366920938463463374607431768211456*T)*10^20 ≤
        628318530717958647694*((nodX n:ℝ)+268435456) := by
      have a := mul_le_mul (show 2*Real.pi*10^20 ≤ 628318530717958647694 by linarith only [p₂])
        (show 340282366920938463463374607431768211456*T ≤ (nodX n:ℝ)+268435456 by linarith only [x₁]) (by positivity) (by norm_num)
      linarith only [a]
    have hz : 0 < 2*Real.pi*(340282366920938463463374607431768211456*T)*10^20 := hq
    have h₃ := mul_lt_mul h₁ h₂ hz (sq_nonneg _)
    have h₄ : (F*1152921504606846976)^2*(2*Real.pi*(340282366920938463463374607431768211456*T)*10^20) = 10^20*2^248 := by
      calc _ = (F^2*(2*Real.pi)*T)*(1152921504606846976^2*340282366920938463463374607431768211456*10^20) := by ring
        _ = _ := by rw [hs];norm_num
    rw [h₄] at h₃
    linarith only [h₃,r₁]
  by_contra h
  rw [not_le,div_lt_iff₀ (by norm_num)] at h
  have h₁ : (nodH n:ℝ)^2 < (F*1152921504606846976)^2 := pow_lt_pow_left₀ h (Nat.cast_nonneg _) (by norm_num)
  have t₃' : (268435456:ℝ) ≤ nodX n := by exact_mod_cast t₃
  have h₂ : 628318530717958647692*((nodX n:ℝ)-268435456) ≤
      (2*Real.pi)*(340282366920938463463374607431768211456*T)*10^20 := by
    have a := mul_le_mul (show 628318530717958647692 ≤ 2*Real.pi*10^20 by linarith only [p₁])
      (show (nodX n:ℝ)-268435456 ≤ 340282366920938463463374607431768211456*T by linarith only [x₂])
      (by linarith only [t₃']) (by positivity)
    linarith only [a]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (nodH n:ℝ))
  have h₅ := mul_lt_mul_of_pos_right h₁
    hq
  have h₄ : (F*1152921504606846976)^2*(2*Real.pi*(340282366920938463463374607431768211456*T)*10^20) = 10^20*2^248 := by
    calc _ = (F^2*(2*Real.pi)*T)*(1152921504606846976^2*340282366920938463463374607431768211456*10^20) := by ring
      _ = _ := by rw [hs];norm_num
  rw [h₄] at h₅
  linarith only [h₃,h₅,r₂]
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
