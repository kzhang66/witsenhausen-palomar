/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathZCertDisk_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

variable {z τ : ℂ} {r : ℕ}

def phaseOp (a : ℕ → ℤ) (g : ℕ → ℂ) :=
  (∑ j ∈ Finset.range 21, (a j:ℂ)*g j)/(arcScale:ℂ)
def doubleOp (i : Fin 13) (g h : ℕ → ℂ) :=
  ∑ k : Fin 11, phaseOp (indexU i k) g*h k.val
def sArg (τ : ℂ) := (τ-(pinned:ℂ))/(0.004:ℂ)
def phaseT (τ : ℂ) (k : ℕ) := Tdisk k (sArg τ)
def phaseD (τ : ℂ) (k : ℕ) := Ddisk k (sArg τ)*250
def phaseS (τ : ℂ) (k : ℕ) := Sdisk k (sArg τ)*250*250
def rowT (z : ℂ) (k : ℕ) := Tdisk k z
def rowD (z : ℂ) (k : ℕ) := Ddisk k z
def rowS (z : ℂ) (k : ℕ) := Sdisk k z

def boundedZ (g : ℕ → ℂ) (G : ℕ → ℕ) := ∀ k, ‖g k‖ ≤ (G k:ℝ)
variable {g h : ℕ → ℂ} {G H : ℕ → ℕ}

theorem norm_phaseOp (a : ℕ → ℤ) (hg : boundedZ g G) :
    ‖phaseOp a g‖ ≤ (scaleVal G a:ℝ)/arcScale := by
  rw [phaseOp,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ arith_scale.le
  rw [scaleVal,Nat.cast_sum]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul,Nat.cast_mul,Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (hg k) (abs_nonneg _)

theorem norm_doubleOp (i : Fin 13) (hg : boundedZ g G) (hh : boundedZ h H) :
    ‖doubleOp i g h‖ ≤ (scaleU G H i:ℝ)/arcScale := by
  rw [doubleOp,scaleU,Nat.cast_sum,Finset.sum_div]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul,Nat.cast_mul,←div_mul_eq_mul_div]
  exact mul_le_mul (norm_phaseOp _ hg) (hh k.val) (norm_nonneg _)
    (div_nonneg (Nat.cast_nonneg _) arith_scale.le)

theorem normalized_arg (ht : ‖τ-(pinned:ℂ)‖ ≤ 0.004) : ‖sArg τ‖ ≤ (↑(1:ℕ):ℝ) := by
  rw [sArg,norm_div,show ‖(0.004:ℂ)‖ = (0.004:ℝ) by norm_num,Nat.cast_one]
  exact (div_le_one (by norm_num : (0:ℝ)<0.004)).mpr ht

theorem phase_controls (ht : ‖τ-(pinned:ℂ)‖ ≤ 0.004) :
    boundedZ (phaseT τ) tph ∧ boundedZ (phaseD τ) dph ∧ boundedZ (phaseS τ) sph := by
  refine ⟨T_major (normalized_arg ht),?_,?_⟩
  · intro k
    rw [phaseD,dph,norm_mul,show ‖(250:ℂ)‖ = (250:ℝ) by norm_num]
    push_cast
    exact mul_le_mul_of_nonneg_right (D_major (normalized_arg ht) k) (by norm_num)
  · intro k
    rw [phaseS,sph,norm_mul,norm_mul,show ‖(250:ℂ)‖ = (250:ℝ) by norm_num]
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (S_major (normalized_arg ht) k) (by norm_num)) (by norm_num)

theorem real_control (hx : |x| ≤ 1) : boundedZ (rowT x) oneT := by
  intro k
  rw [rowT,Treal,Complex.norm_real,Real.norm_eq_abs,oneT,Nat.cast_one]
  exact cheb_bounded k hx

end Wits.Gaussian.V13.FixedPath
