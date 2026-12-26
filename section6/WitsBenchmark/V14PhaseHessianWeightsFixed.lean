/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseHessianAcceptance

@[expose] public section

open Set
noncomputable section
namespace Wits.Gaussian.V14.Phase.Hessian
open V13.FixedPath V11 V13.Flow Ellipse
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000

/-- A signed point encoded with independent positive and negative parts. -/
def exactZ (z : ℤ) : Parts :=
  ⟨z.toNat,(-z).toNat,z.toNat,(-z).toNat⟩

theorem exactZ_captures (z : ℤ) : captures (exactZ z) (z:ℝ) := by
  have h (n : ℤ) : (n.toNat:ℝ) = max (n:ℝ) 0 := by
    by_cases hn : 0 ≤ n
    · rw [← Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg hn,max_eq_left (Int.cast_nonneg hn)]
    rw [Int.toNat_of_nonpos (le_of_not_ge hn),Nat.cast_zero,max_eq_right (Int.cast_nonpos.mpr (le_of_not_ge hn))]
  constructor <;> simp only [exactZ,h,Int.cast_neg] <;> exact le_rfl

def weightNumerator (i : Fin 13) (j : Fin 48) (k : Fin 11) : ℤ :=
  decode64 (word64 (lineMass (phaseLine i j))) *
    atIndex (liftRows i) k.val * lambdaUnit * matrixUnit

def weightDenominator (k : Fin 11) : ℕ := 10000 * d430 * liftScale * lambdaN k

/-- One set of integer enclosures, independent of θ, v and w. Both signs
    of the lift use the correct endpoint when multiplying a positive interval. -/
def fixedQ (i : Fin 13) (j : Fin 48) (k : Fin 11) : Parts :=
  dividePositive (scalePositive (exactZ (weightNumerator i j k)) 9953 10047)
    (weightDenominator k) (weightDenominator k)

theorem weightDenominator_pos (k : Fin 11) : 0 < weightDenominator k := by
  exact Nat.mul_pos (by norm_num [d430,liftScale]) (lam_num_pos k)

theorem fixedQ_captures {θ : ℝ} {v : Fin 14 → ℝ}
    (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) (j : Fin 48) (k : Fin 11) :
    captures (fixedQ i j k) (weights θ v i j * unitLift i k * matrixUnit) := by
  let m := rounded64 (weight430 pinned i j)
  have h : 0.9953*m < weights θ v i j ∧ weights θ v i j < 1.0047*m :=
    moved_mass_bits ht hv i j
  have hm : 0 < m := by linarith only [h.1,h.2]
  let y := 10000 * weights θ v i j / m
  have hl : ((9953:ℕ):ℝ) ≤ y := by
    unfold y
    rw [le_div_iff₀ hm]
    norm_num
    linarith only [h.1]
  have hh : y ≤ ((10047:ℕ):ℝ) := by
    unfold y
    rw [div_le_iff₀ hm]
    norm_num
    linarith only [h.2]
  have hn : (weightNumerator i j k : ℝ) =
      m * d430 * (atIndex (liftRows i) k.val:ℝ) * lambdaUnit * matrixUnit := by
    unfold m rounded64 val430 weightNumerator
    rw [panelM,div_mul_cancel₀ _ d430_pos.ne']
    push_cast
    rfl
  have eq : weights θ v i j * unitLift i k * matrixUnit =
      (weightNumerator i j k : ℝ) * y / weightDenominator k := by
    have hp := d430_pos
    have hq := lift_scale_pos
    have hr := lam_scale_pos
    have hs : (0:ℝ) < lambdaN k := by exact_mod_cast lam_num_pos k
    rw [hn,weightDenominator,unitLift,qLift,lam]
    unfold y
    push_cast
    field_simp
  rw [eq]
  exact captures_divide (captures_scale (exactZ_captures _) hl hh)
    (weightDenominator_pos k) le_rfl le_rfl

end Wits.Gaussian.V14.Phase.Hessian
