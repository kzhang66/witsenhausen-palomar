/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAASquare
public import WitsBenchmark.V13EndPathAANormal

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

def start430 (z : ℝ) := prod430 normalizer430 (expa430 (-(z^2/2)))
def ratioArg (z : ℝ) := -z/135-1/(2*135^2)
def ratio430 (z : ℝ) : ℕ → ℤ
  | 0 => expa430 (ratioArg z)
  | n+1 => prod430 (ratio430 z n) (expa430 (-(1/135^2)))
def ray430 (z : ℝ) : ℕ → ℤ
  | 0 => start430 z
  | n+1 => prod430 (ray430 z n) (ratio430 z n)

theorem phaseFactor (hx : x ≤ 0) : Real.exp x ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr hx⟩

theorem start_error (hz : z ∈ Icc (0:ℝ) (1/135)) :
    val430 (start430 z) ∈ Icc (0:ℝ) 1 ∧
    |val430 (start430 z)-gauss z| ≤ 5122*eps430 := by
  have hx : -(z^2/2) ∈ Icc (-100:ℝ) 0 := by
    constructor <;> nlinarith [hz.1,hz.2]
  have he := expa_check hx
  obtain ⟨hp,hq⟩ := prod430_bound phase_constant.1 he.1 unitFactor (phaseFactor hx.2)
  refine ⟨hp,hq.trans ?_⟩
  linarith only [he.2,phase_constant.2]

theorem gaussian_step (z : ℝ) :
    gauss (z+1/135) = gauss z*Real.exp (ratioArg z) := by
  rw [gauss,gauss,mul_assoc,←Real.exp_add,ratioArg]
  congr 2
  ring

theorem ratio_step (z : ℝ) :
    Real.exp (ratioArg (z+1/135)) = Real.exp (ratioArg z)*Real.exp (-(1/135^2)) := by
  rw [←Real.exp_add,ratioArg,ratioArg]
  congr 1
  ring

theorem ratio_unit (hz : 0 ≤ z) : Real.exp (ratioArg z) ∈ Icc (0:ℝ) 1 :=
  phaseFactor (by unfold ratioArg;linarith)

theorem ratio_error (hz : z ∈ Icc (0:ℝ) (1/135)) (n : ℕ) :
    val430 (ratio430 z n) ∈ Icc (0:ℝ) 1 ∧
    |val430 (ratio430 z n)-Real.exp (ratioArg (z+n/135))| ≤
      ((n:ℝ)+1)*5120*eps430 := by
  induction n with
  | zero =>
    have hr := expa_check (show ratioArg z ∈ Icc (-100:ℝ) 0 by
      rw [ratioArg,mem_Icc];constructor <;> linarith [hz.1,hz.2])
    rw [ratio430,Nat.cast_zero,zero_div,add_zero]
    exact ⟨hr.1,hr.2.trans (by linarith only [eps430_pos])⟩
  | succ n ih =>
    have he := expa_check (by norm_num : -(1/135^2:ℝ) ∈ Icc (-100:ℝ) 0)
    obtain ⟨h1,h2⟩ := prod430_bound ih.1 he.1 (Real.exp (ratioArg (z+n/135)))
      (phaseFactor (by norm_num : -(1/135^2:ℝ) ≤ 0))
    rw [ratio430,Nat.cast_succ,add_div,←add_assoc,ratio_step]
    exact ⟨h1,h2.trans (by linarith only [ih.2,he.2])⟩

end Wits.Gaussian.V13.FixedPath
