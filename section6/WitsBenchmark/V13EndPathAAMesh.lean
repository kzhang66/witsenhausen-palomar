/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAALikelihood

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

def grid135 (k : ℤ) := (k:ℝ)/135
def left135 (u : ℤ) := u*135/(d430:ℤ)
def distance135 (u k : ℤ) : ℕ :=
  if k ≤ left135 u then (left135 u-k).toNat else (k-left135 u-1).toNat
def offset135 (u k : ℤ) : ℝ :=
  if k ≤ left135 u then val430 u-grid135 (left135 u)
  else grid135 (left135 u+1)-val430 u
def mesh430 (u k : ℤ) : ℤ :=
  if distance135 u k < 23*135 then ray430 (offset135 u k) (distance135 u k) else 0

theorem phase_left (u : ℤ) :
    grid135 (left135 u) ≤ val430 u ∧ val430 u < grid135 (left135 u+1) := by
  have hf : ⌊val430 u*135⌋ = left135 u := by
    rw [val430,div_mul_eq_mul_div,left135,←floor_divided (by norm_num [d430] : (0:ℤ)<d430)]
    push_cast
    rfl
  have h := Int.floor_eq_iff.mp hf
  rw [grid135,grid135,Int.cast_add,Int.cast_one]
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

theorem phase_indices (u k : ℤ) :
    offset135 u k ∈ Icc (0:ℝ) (1/135) ∧
    |grid135 k-val430 u| = offset135 u k+(distance135 u k:ℝ)/135 := by
  obtain ⟨hl,hr⟩ := phase_left u
  unfold grid135 at hl hr
  rw [Int.cast_add,Int.cast_one] at hr
  unfold offset135 distance135 grid135
  split
  next h =>
    have hn : (k:ℝ) ≤ left135 u := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith only [hn,hl] : (k:ℝ)/135-val430 u ≤ 0)]
    have he : (((left135 u-k).toNat:ℕ):ℝ) = (left135 u:ℝ)-k := by
      have hi := Int.toNat_of_nonneg (show (0:ℤ) ≤ left135 u-k by omega)
      exact_mod_cast hi
    rw [he]
    exact ⟨⟨by linarith only [hl],by linarith only [hr]⟩,by ring⟩
  next h =>
    have hn : (left135 u:ℝ)+1 ≤ k := by exact_mod_cast (show left135 u+1 ≤ k by omega)
    rw [Int.cast_add,Int.cast_one,abs_of_nonneg (by linarith only [hn,hr] : 0 ≤ (k:ℝ)/135-val430 u)]
    have he : (((k-left135 u-1).toNat:ℕ):ℝ) = (k:ℝ)-left135 u-1 := by
      have hi := Int.toNat_of_nonneg (show (0:ℤ) ≤ k-left135 u-1 by omega)
      exact_mod_cast hi
    rw [he]
    exact ⟨⟨by linarith only [hr],by linarith only [hl]⟩,by ring⟩

end Wits.Gaussian.V13.FixedPath
