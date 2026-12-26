/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17RiskExp
public import WitsBenchmark.E17RiskDat
public import WitsBenchmark.E17SharpMoment_M

@[expose] public section

/-! E.17, risk tables, step 5: every entry of the packed tables is a proved bound. Unit of the edge tables:
`2^-28`; of the tail tables: `2^-48` (`2^-44` for the curvature table). Arguments `n/400`. -/
open Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Risk
open Adjacent TableBound
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option exponentiation.threshold 2000
set_option maxRecDepth 100000

def HA (n : ℕ) : ℕ := Nat.land (Nat.shiftRight THA (Nat.mul 40 n)) 1099511627775
def LA (n : ℕ) : ℕ := Nat.land (Nat.shiftRight TLA (Nat.mul 40 n)) 1099511627775
def HB (n : ℕ) : ℕ := Nat.land (Nat.shiftRight THB (Nat.mul 40 n)) 1099511627775
def LBP (n : ℕ) : ℕ := Nat.land (Nat.shiftRight TLBP (Nat.mul 40 n)) 1099511627775
def LBN (n : ℕ) : ℕ := Nat.land (Nat.shiftRight TLBN (Nat.mul 40 n)) 1099511627775
def FR (n : ℕ) : ℕ := Nat.land (Nat.shiftRight TFR (Nat.mul 40 n)) 1099511627775
def GU (n : ℕ) : ℕ := Nat.land (Nat.shiftRight TGU (Nat.mul 48 n)) 281474976710655
def «GL» (n : ℕ) : ℕ := Nat.land (Nat.shiftRight TGL (Nat.mul 48 n)) 281474976710655
def WU (n : ℕ) : ℕ := Nat.land (Nat.shiftRight TWU (Nat.mul 48 n)) 281474976710655

def tHA (n : ℕ) : Bool := also (Nat.ble (Nat.mul (Nat.add n 100) 268435456) (Nat.mul 400 (HA n)))
  (Nat.ble (Nat.mul 536870912 (exHi n 100 800)) (Nat.mul (Nat.add (HA n) 536870912) V160))
def tLA (n : ℕ) : Bool := also (Nat.ble (Nat.mul 400 (LA n)) (Nat.mul (Nat.add n 300) 268435456))
  (Nat.ble (Nat.add (Nat.mul (LA n) V160) (Nat.mul 536870912 (exHi 0 (Nat.add n 100) 800))) (Nat.mul 805306368 V160))
def tHB (n : ℕ) : Bool := also
  (Nat.ble (Nat.mul (Nat.mul (Nat.add n 100) (Nat.add n 100)) 268435456)
    (Nat.add (Nat.mul 320000 (HB n)) (Nat.mul 160000 268435456)))
  (Nat.ble (Nat.mul (Nat.mul 800 268435456) (exHi n 100 800))
    (Nat.mul (Nat.add (Nat.mul 200 (HB n)) (Nat.mul 268435456 (Nat.add n 800))) V160))
def tLB (n : ℕ) : Bool := also
  (Nat.ble (Nat.add (Nat.mul 320000 (LBP n)) (Nat.mul 160000 268435456))
    (Nat.add (Nat.mul 320000 (LBN n)) (Nat.mul 268435456 (Nat.mul (Nat.sub n 100) (Nat.sub n 100)))))
  (Nat.ble (Nat.mul (Nat.add (Nat.mul 200 (LBP n)) (Nat.mul 800 268435456)) V160)
    (Nat.add (Nat.mul (Nat.add (Nat.mul 200 (LBN n)) (Nat.mul 268435456 n)) V160)
      (Nat.mul (Nat.mul 800 268435456) (exLo 0 (Nat.add n 100) 800))))
def tFR (n : ℕ) : Bool := Nat.ble (Nat.mul 268435456 (exHi 0 (Nat.mul 21 n) 2000)) (Nat.mul (FR n) V160)
def tGU (n : ℕ) : Bool := Nat.ble (Nat.add
  (Nat.mul 147183838069560614 (Nat.add (exHi 0 (Nat.mul n n) 320000) (exHi 0 (Nat.mul (Nat.succ n) (Nat.succ n)) 320000)))
  (Nat.mul (Nat.mul (GU (Nat.succ n)) 1048576) V160)) (Nat.mul (Nat.mul (GU n) 1048576) V160)
def tGL (n : ℕ) : Bool := Nat.ble (Nat.mul (Nat.mul («GL» n) 1048576) V160) (Nat.add
  (Nat.mul 294367215600957796 (exLo 0 (Nat.mul (Nat.succ (Nat.mul 2 n)) (Nat.succ (Nat.mul 2 n))) 1280000))
  (Nat.mul (Nat.mul («GL» (Nat.succ n)) 1048576) V160))
def tWU (n : ℕ) : Bool := Nat.ble (Nat.mul (Nat.mul 229974567315827769 (Nat.add n 10))
  (exHi 0 (Nat.mul n n) 320000)) (Nat.mul (Nat.mul (WU (Nat.add n 10)) 1048576) V160)

theorem kHA : allB 4861 tHA = true := by decide +kernel
theorem kLA : allB 4861 tLA = true := by decide +kernel
theorem kHB : allB 4861 tHB = true := by decide +kernel
theorem kLB : allB 4861 tLB = true := by decide +kernel
theorem kFR : allB 5501 tFR = true := by decide +kernel
theorem kGU : allB 3220 tGU = true := by decide +kernel
theorem kGL : allB 3220 tGL = true := by decide +kernel
theorem kWU : allB 3211 tWU = true := by decide +kernel
theorem kTop : Nat.ble (Nat.mul 2 (exHi 0 (Nat.mul 3220 3220) 320000)) (Nat.mul 5 (Nat.div V160 281474976710656)) = true := by decide +kernel
theorem kEnd : «GL» 3220 = 0 ∧ GU 3220 = 1 := by decide +kernel

theorem V_pos : (0:ℝ) < 2^160 := by positivity
theorem leR {a b : ℕ} (h : Nat.ble a b = true) : (a:ℝ) ≤ b := Nat.cast_le.mpr (le_of_ble h)

theorem HA_ok {n : ℕ} (hn : n < 4861) : hiA ((n:ℝ)/400)*268435456 ≤ HA n := by
  obtain ⟨h₁,h₂⟩ := also_true (allB_ok kHA n hn)
  replace h₁ := leR h₁
  replace h₂ := leR h₂
  have h₃ := exHi_ok (a:=n) (b:=100) (q:=800) (by norm_num) (by omega)
  simp only [Nat.mul_eq,Nat.add_eq] at h₁ h₂
  push_cast at h₁ h₂ h₃
  rw [V160_eq] at h₂
  generalize HA n = A at *
  generalize exHi n 100 800 = X at *
  rw [show ((n:ℝ)-100)/800 = (n:ℝ)/400/2-1/8 by ring] at h₃
  rw [hiA,max_mul_of_nonneg _ _ (by norm_num)]
  refine max_le (by linarith only [h₁]) ?_
  refine le_of_mul_le_mul_right ?_ V_pos
  linarith only [h₂,h₃]

theorem LA_ok {n : ℕ} (hn : n < 4861) : (LA n:ℝ) ≤ (loA ((n:ℝ)/400)+1)*268435456 := by
  obtain ⟨h₁,h₂⟩ := also_true (allB_ok kLA n hn)
  replace h₁ := leR h₁
  replace h₂ := leR h₂
  have h₃ := exHi_ok (a:=0) (b:=n+100) (q:=800) (by norm_num) (by omega)
  simp only [Nat.mul_eq,Nat.add_eq] at h₁ h₂
  push_cast at h₁ h₂ h₃
  rw [V160_eq] at h₂
  generalize LA n = A at *
  generalize exHi 0 (n+100) 800 = X at *
  rw [show ((0:ℝ)-(n+100))/800 = -((n:ℝ)/400)/2-1/8 by ring] at h₃
  have h₄ : (A:ℝ)/268435456-1 ≤ loA ((n:ℝ)/400) := by
    refine le_min (by linarith only [h₁]) ?_
    refine le_of_mul_le_mul_right ?_ V_pos
    linarith only [h₂,h₃]
  linarith only [h₄]

theorem HB_ok {n : ℕ} (hn : n < 4861) : hiB ((n:ℝ)/400)*268435456 ≤ HB n := by
  obtain ⟨h₁,h₂⟩ := also_true (allB_ok kHB n hn)
  replace h₁ := leR h₁
  replace h₂ := leR h₂
  have h₃ := exHi_ok (a:=n) (b:=100) (q:=800) (by norm_num) (by omega)
  simp only [Nat.mul_eq,Nat.add_eq] at h₁ h₂
  push_cast at h₁ h₂ h₃
  rw [V160_eq] at h₂
  generalize HB n = A at *
  generalize exHi n 100 800 = X at *
  rw [show ((n:ℝ)-100)/800 = (n:ℝ)/400/2-1/8 by ring] at h₃
  rw [hiB,max_mul_of_nonneg _ _ (by norm_num)]
  refine max_le (by linarith only [h₁]) ?_
  refine le_of_mul_le_mul_right ?_ V_pos
  linarith only [h₂,h₃]

theorem LB_ok {n : ℕ} (hn : n < 4861) : (LBP n:ℝ)-LBN n ≤ loB ((n:ℝ)/400)*268435456 := by
  obtain ⟨h₁,h₂⟩ := also_true (allB_ok kLB n hn)
  replace h₁ := leR h₁
  replace h₂ := leR h₂
  have h₃ := exLo_ok (a:=0) (b:=n+100) (q:=800) (by norm_num) (by omega)
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq] at h₁ h₂
  have h₅ : ((n-100:ℕ):ℝ) = max ((n:ℝ)-100) 0 := by
    rcases le_total 100 n with h|h
    · have h' : (100:ℝ) ≤ n := by exact_mod_cast h
      rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr h')];norm_num
    have h' : (n:ℝ) ≤ 100 := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h,max_eq_right (sub_nonpos.mpr h')];norm_num
  push_cast at h₁ h₂ h₃
  rw [h₅] at h₁
  rw [V160_eq] at h₂
  have h₆ : max ((n:ℝ)/400-1/4) 0 = max ((n:ℝ)-100) 0/400 := by
    rw [show (n:ℝ)/400-1/4 = ((n:ℝ)-100)/400 by ring,show (0:ℝ) = 0/400 by norm_num,
      max_div_div_right (by norm_num),show (0:ℝ)/400 = 0 by norm_num]
  generalize LBP n = A at *
  generalize LBN n = B at *
  generalize exLo 0 (n+100) 800 = X at *
  rw [show ((0:ℝ)-(n+100))/800 = -((n:ℝ)/400)/2-1/8 by ring] at h₃
  have h₄ : ((A:ℝ)-B)/268435456 ≤ loB ((n:ℝ)/400) := by
    refine le_min ?_ ?_
    · rw [h₆]
      linarith only [h₁]
    refine le_of_mul_le_mul_right ?_ V_pos
    linarith only [h₂,h₃]
  linarith only [h₄]

theorem FR_ok {n : ℕ} (hn : n < 5501) : Real.exp (-(21*(n:ℝ)/2000))*268435456 ≤ FR n := by
  have h₁ := leR (allB_ok kFR n hn)
  have h₃ := exHi_ok (a:=0) (b:=21*n) (q:=2000) (by norm_num) (by omega)
  simp only [Nat.mul_eq] at h₁
  push_cast at h₁ h₃
  rw [V160_eq] at h₁
  rw [show ((0:ℝ)-21*n)/2000 = -(21*(n:ℝ)/2000) by ring] at h₃
  refine le_of_mul_le_mul_right ?_ V_pos
  linarith only [h₁,h₃]

/-! ### Tails -/
theorem factor_box : 0.39894228040143 < unitFactor ∧ unitFactor < 0.39894228040144 := by
  unfold unitFactor
  have h₁ := Real.pi_gt_d20
  have h₂ := Real.pi_lt_d20
  constructor
  · rw [lt_inv_comm₀ (by norm_num) (by positivity),Real.sqrt_lt' (by norm_num)]
    norm_num at h₂ ⊢
    linarith only [h₂]
  rw [inv_lt_comm₀ (by positivity) (by norm_num),Real.lt_sqrt (by norm_num)]
  norm_num at h₁ ⊢
  linarith only [h₁]

theorem small_exp : Real.exp ((1/400:ℝ)^2/8) ≤ 1.00000078126 := by
  refine (exp_quad (by norm_num) (by norm_num)).trans (by norm_num)

theorem shape_hi {n : ℕ} (hn : n ≤ 3221) : Quad.shape ((n:ℝ)/400)*2^160 ≤ exHi 0 (n*n) 320000 := by
  have h₃ := exHi_ok (a:=0) (b:=n*n) (q:=320000) (by norm_num) (by omega)
  push_cast at h₃
  unfold Quad.shape
  rwa [show ((0:ℝ)-n*n)/320000 = -(((n:ℝ)/400)^2/2) by ring] at h₃

theorem GU_ok : ∀ (m n : ℕ), n+m = 3220 → TableBound.Q ((n:ℝ)/400)*2^48 ≤ GU n
  | 0,n,h => by
    obtain rfl : n = 3220 := by omega
    rw [kEnd.2]
    have h₁ := Q_far (a:=((3220:ℕ):ℝ)/400) (by norm_num)
    have h₂ := leR kTop
    have h₃ := shape_hi (n:=3220) (by norm_num)
    have h₄ : ((Nat.div V160 281474976710656:ℕ):ℝ) ≤ 2^160/2^48 := by
      refine (div_lo _ _).trans (le_of_eq ?_)
      rw [V160_eq];norm_num
    simp only [Nat.mul_eq] at h₂
    rw [Nat.cast_mul,Nat.cast_mul] at h₂
    rw [bell_eq] at h₁
    have h₆ := factor_box.2
    have h₇ : 0 < Quad.shape (((3220:ℕ):ℝ)/400) := Real.exp_pos _
    generalize Quad.shape (((3220:ℕ):ℝ)/400) = X at *
    generalize TableBound.Q (((3220:ℕ):ℝ)/400) = Y at *
    generalize ((Nat.div V160 281474976710656:ℕ):ℝ) = B at *
    generalize ((exHi 0 (3220*3220) 320000:ℕ):ℝ) = C at *
    push_cast at h₂ ⊢
    have h₈ : X*(2/5)*2^48 ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 2^160/2^48 by positivity)
      calc _ = (2*X/5)*2^160 := by ring
        _ ≤ _ := by linarith only [h₃,h₂,h₄]
    have h₉ : Y ≤ X*(2/5) := h₁.trans (by nlinarith only [h₆,h₇])
    linarith only [h₈,h₉]
  | m+1,n,h => by
    have hr := GU_ok m (n+1) (by omega)
    have h₁ := leR (allB_ok kGU n (by omega))
    have h₂ := shape_hi (n:=n) (by omega)
    have h₃ := shape_hi (n:=n+1) (by omega)
    simp only [Nat.mul_eq,Nat.add_eq,Nat.succ_eq_add_one] at h₁
    have h₄ := cell_above (a:=(n:ℝ)/400) (d:=1/400) (by norm_num)
    have e : (n:ℝ)/400+1/400 = ((n+1:ℕ):ℝ)/400 := by push_cast;ring
    rw [e,bell_eq,bell_eq] at h₄
    have h₅ := factor_box.2
    have h₆ := small_exp
    have h₇ : 0 < Quad.shape ((n:ℝ)/400) := Real.exp_pos _
    have h₈ : 0 < Quad.shape (((n+1:ℕ):ℝ)/400) := Real.exp_pos _
    generalize Quad.shape ((n:ℝ)/400) = X at *
    generalize Quad.shape (((n+1:ℕ):ℝ)/400) = Y at *
    generalize TableBound.Q ((n:ℝ)/400) = R at *
    generalize TableBound.Q (((n+1:ℕ):ℝ)/400) = T at *
    generalize GU n = A at *
    generalize GU (n+1) = B at *
    generalize exHi 0 (n*n) 320000 = x at *
    generalize exHi 0 ((n+1)*(n+1)) 320000 = y at *
    push_cast at h₁
    rw [V160_eq] at h₁
    have k₁ : 1/400*Real.exp ((1/400:ℝ)^2/8)*(unitFactor*X+unitFactor*Y)/2*2^68 ≤ 147183838069560614*(X+Y) := by
      have k₂ : Real.exp ((1/400:ℝ)^2/8)*unitFactor ≤ 1.00000078126*0.39894228040144 :=
        mul_le_mul h₆ h₅.le factor_pos.le (by norm_num)
      have k₃ := mul_le_mul_of_nonneg_right k₂ (show 0 ≤ (X+Y)*(2^68/800) by positivity)
      have k₄ : (1.00000078126*0.39894228040144:ℝ)*((X+Y)*(2^68/800)) ≤ 147183838069560614*(X+Y) := by
        have : (1.00000078126*0.39894228040144*(2^68/800):ℝ) ≤ 147183838069560614 := by norm_num
        have := mul_le_mul_of_nonneg_right this (add_pos h₇ h₈).le
        linarith only [this]
      linarith only [k₃,k₄]
    refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 1048576*2^160 by positivity)
    have k₅ := mul_le_mul_of_nonneg_right k₁ V_pos.le
    have k₆ := mul_le_mul_of_nonneg_right h₄ (show (0:ℝ) ≤ 2^68*2^160 by positivity)
    linarith only [h₁,h₂,h₃,hr,k₅,k₆]

theorem GL_ok : ∀ (m n : ℕ), n+m = 3220 → («GL» n:ℝ) ≤ TableBound.Q ((n:ℝ)/400)*2^48
  | 0,n,h => by
    obtain rfl : n = 3220 := by omega
    rw [kEnd.1]
    have := TableBound.Q_nn (((3220:ℕ):ℝ)/400)
    push_cast at this ⊢
    linarith only [this]
  | m+1,n,h => by
    have hr := GL_ok m (n+1) (by omega)
    have h₁ := leR (allB_ok kGL n (by omega))
    have h₂ := exLo_ok (a:=0) (b:=(2*n+1)*(2*n+1)) (q:=1280000) (by norm_num)
      (by have : 2*n+1 ≤ 6441 := by omega
          nlinarith only [this])
    simp only [Nat.mul_eq,Nat.add_eq,Nat.succ_eq_add_one] at h₁
    have h₄ := cell_below (a:=(n:ℝ)/400) (d:=1/400) (by norm_num)
    have e : (n:ℝ)/400+1/400 = ((n+1:ℕ):ℝ)/400 := by push_cast;ring
    rw [e,bell_eq] at h₄
    have h₅ := factor_box.1
    have e₂ : Quad.shape ((n:ℝ)/400+1/400/2) = Real.exp ((((0:ℕ):ℝ)-((2*n+1)*(2*n+1):ℕ))/((1280000:ℕ):ℝ)) := by
      unfold Quad.shape;push_cast;ring_nf
    rw [e₂] at h₄
    have h₇ := Real.exp_pos ((((0:ℕ):ℝ)-((2*n+1)*(2*n+1):ℕ))/((1280000:ℕ):ℝ))
    generalize Real.exp ((((0:ℕ):ℝ)-((2*n+1)*(2*n+1):ℕ))/((1280000:ℕ):ℝ)) = X at *
    generalize TableBound.Q ((n:ℝ)/400) = R at *
    generalize TableBound.Q (((n+1:ℕ):ℝ)/400) = T at *
    generalize «GL» n = A at *
    generalize «GL» (n+1) = B at *
    generalize exLo 0 ((2*n+1)*(2*n+1)) 1280000 = x at *
    push_cast at h₁
    rw [V160_eq] at h₁
    have k₁ : 294367215600957796*X ≤ unitFactor*X*(1/400)*(1-(1/400)^2/8)*2^68 := by
      have k₂ := mul_le_mul_of_nonneg_right h₅.le (show 0 ≤ X*((1/400)*(1-(1/400)^2/8)*2^68) by
        have : (0:ℝ) ≤ (1/400)*(1-(1/400)^2/8)*2^68 := by norm_num
        positivity)
      have k₃ : (294367215600957796:ℝ) ≤ 0.39894228040143*((1/400)*(1-(1/400)^2/8)*2^68) := by norm_num
      have k₄ := mul_le_mul_of_nonneg_right k₃ h₇.le
      linarith only [k₂,k₄]
    refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 1048576*2^160 by positivity)
    have k₅ := mul_le_mul_of_nonneg_right k₁ V_pos.le
    have k₆ := mul_le_mul_of_nonneg_right h₄ (show (0:ℝ) ≤ 2^68*2^160 by positivity)
    linarith only [h₁,h₂,hr,k₅,k₆]

theorem WU_ok {n : ℕ} (h₀ : 10 ≤ n) (hn : n ≤ 3220) :
    25/2*((n:ℝ)/400*bell (((n:ℝ)-10)/400))*2^44 ≤ WU n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h₀
  have h₁ := leR (allB_ok kWU m (by omega))
  have h₂ := shape_hi (n:=m) (by omega)
  simp only [Nat.mul_eq,Nat.add_eq] at h₁
  rw [bell_eq,show (((m+10:ℕ):ℝ)-10)/400 = (m:ℝ)/400 by push_cast;ring]
  have h₅ := factor_box.2
  have h₇ : 0 < Quad.shape ((m:ℝ)/400) := Real.exp_pos _
  generalize Quad.shape ((m:ℝ)/400) = X at *
  generalize WU (m+10) = A at *
  generalize exHi 0 (m*m) 320000 = x at *
  generalize m+10 = n at *
  push_cast at h₁
  rw [V160_eq] at h₁
  have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have k₁ : 25/2*((n:ℝ)/400*(unitFactor*X))*2^64 ≤ 229974567315827769*n*X := by
    have k₂ := mul_le_mul_of_nonneg_right h₅.le (show 0 ≤ (n:ℝ)*X*(2^64/32) by positivity)
    have k₃ : (0.39894228040144*(2^64/32):ℝ) ≤ 229974567315827769 := by norm_num
    have k₄ := mul_le_mul_of_nonneg_right k₃ (show 0 ≤ (n:ℝ)*X by positivity)
    linarith only [k₂,k₄]
  have k₅ := mul_le_mul_of_nonneg_right k₁ V_pos.le
  have k₆ := mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ 229974567315827769*n by positivity)
  refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 1048576*2^160 by positivity)
  linarith only [h₁,k₅,k₆]

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Risk
end
