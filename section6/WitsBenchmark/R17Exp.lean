/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17Fit

@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 17: the table of `exp (-n/10)` by one accurate value and
products of neighbours. -/
open Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData.Sweep.Light.Risk
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option exponentiation.threshold 100000

/-- `exp (-1/10)` in units of `2^-100`, rounded up. -/
def T1 : ℕ := 1147017696082245476867573514483
theorem T1_ok : Real.exp (-(1/10))*2^100 ≤ T1 ∧ (T1:ℝ) ≤ Real.exp (-(1/10))*2^100+2 := by
  have h := Real.exp_bound (x:=-(1/10)) (by norm_num [abs_of_neg]) (n:=22) (by norm_num)
  rw [abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 1/10)] at h
  simp only [sum_range_succ,sum_range_zero,Nat.factorial] at h
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  unfold T1
  generalize Real.exp (-(1/10)) = E at *
  norm_num at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def stE (T n : ℕ) : Bool := also (Nat.ble (Nat.mul (atE T n) T1) (Nat.shiftLeft (atE T (Nat.succ n)) 100))
  (Nat.ble (Nat.shiftLeft (atE T (Nat.succ n)) 100) (Nat.add (Nat.mul (atE T n) T1) (Nat.mul 2 S100)))
def expT2 (T : ℕ) : Bool := also (Nat.beq (atE T 0) S100) (allB 1001 (stE T))
theorem expT2_ok {T : ℕ} (h : expT2 T = true) : EOK T := by
  obtain ⟨h₀,h₁⟩ := also_true h
  have h₁ := allB_ok h₁
  have k : ∀ n : ℕ, n < 1002 → Real.exp (-((n:ℝ)/10))*2^100 ≤ atE T n ∧ (atE T n:ℝ) ≤ Real.exp (-((n:ℝ)/10))*2^100+5*n := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.eq_of_beq_eq_true h₀,S100_eq,Nat.cast_zero,zero_div,neg_zero,Real.exp_zero]
      constructor <;> linarith only []
    | succ n ih =>
      intro hn
      obtain ⟨a₁,a₂⟩ := ih (by omega)
      obtain ⟨b₁,b₂⟩ := also_true (h₁ n (by omega))
      have b₁ := (Nat.cast_le (α:=ℝ)).mpr (le_of_ble b₁)
      have b₂ := (Nat.cast_le (α:=ℝ)).mpr (le_of_ble b₂)
      rw [shl_eq,Nat.mul_eq,Nat.cast_mul] at b₁
      have w : ((Nat.mul 2 S100:ℕ):ℝ) = 2*2^100 := by rw [Nat.mul_eq,Nat.cast_mul,S100_eq];norm_num
      rw [shl_eq,Nat.add_eq,Nat.cast_add,w,Nat.mul_eq,Nat.cast_mul] at b₂
      obtain ⟨c₁,c₂⟩ := T1_ok
      have e : Real.exp (-(((n+1:ℕ):ℝ)/10)) = Real.exp (-((n:ℝ)/10))*Real.exp (-(1/10)) :=
        (congrArg Real.exp (by push_cast;ring)).trans (Real.exp_add _ _)
      have d₁ := mul_le_mul a₁ c₁ (by positivity) (Nat.cast_nonneg _)
      have u₁ : Real.exp (-((n:ℝ)/10)) ≤ 1 := Real.exp_le_one_iff.mpr (by have := Nat.cast_nonneg (α:=ℝ) n;linarith only [this])
      have u₂ : Real.exp (-(1/10)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have d₂ := mul_le_mul a₂ c₂ (Nat.cast_nonneg _) (by positivity)
      have n₀ : (n:ℝ) ≤ 1001 := by exact_mod_cast (show n ≤ 1001 by omega)
      have n₁ := Nat.cast_nonneg (α:=ℝ) n
      rw [e]
      generalize Real.exp (-((n:ℝ)/10)) = X at *
      generalize Real.exp (-(1/10)) = Y at *
      have p : (0:ℝ) < 2^100 := by positivity
      constructor
      · refine le_of_mul_le_mul_right ?_ p
        linarith only [b₁,d₁]
      refine le_of_mul_le_mul_right ?_ p
      have q₁ : (5*(n:ℝ))*(Y*2^100) ≤ 5*n*2^100 := by
        have := mul_le_mul_of_nonneg_left u₂ (show 0 ≤ 5*(n:ℝ)*2^100 by positivity)
        linarith only [this]
      have q₂ : X*2^100*2 ≤ 2^100*2 := by linarith only [mul_le_mul_of_nonneg_right u₁ (show (0:ℝ) ≤ 2^100*2 by positivity)]
      push_cast at b₂ ⊢
      norm_num at b₂ d₂ q₁ q₂ ⊢
      linarith only [b₂,d₂,q₁,q₂,n₀]
  intro n hn
  obtain ⟨a₁,a₂⟩ := k n hn
  refine ⟨a₁,a₂.trans (add_le_add_right ?_ _)⟩
  have n₀ : (n:ℝ) ≤ 1001 := by exact_mod_cast (show n ≤ 1001 by omega)
  linarith only [n₀]

end Wits.Gaussian.V14.R17
end
