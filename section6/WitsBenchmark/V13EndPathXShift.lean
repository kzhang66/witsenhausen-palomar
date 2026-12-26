/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathXCoefficients

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}


def coordT (x : ℝ) := (-1/2)*x+1/2
def legP (k : ℕ) (x : ℝ) := ∑ j ∈ Finset.range (k+1), (legZ k j:ℝ)*(coordT x)^j

theorem p_cont (k : ℕ) : Continuous (legP k) := by
  unfold legP coordT;fun_prop

theorem endpoint_one (hk : k < 46) : legP k 1 = 1 := by
  have hh : legZ k 0 = 1 := (leg_data ⟨k,hk⟩).1
  rw [legP,Finset.sum_eq_single_of_mem 0 (by simp)]
  · rw [hh,pow_zero,Int.cast_one,one_mul]
  · intro j _ hj
    rw [show coordT 1 = 0 by norm_num [coordT],zero_pow hj,mul_zero]

theorem mono_integral (m : ℕ) :
    (∫ x in (-1:ℝ)..1, coordT x^m) = 2/((m:ℝ)+1) := by
  unfold coordT
  rw [intervalIntegral.integral_comp_mul_add (fun x : ℝ => x^m)
    (by norm_num : (-1/2:ℝ) ≠ 0) (1/2)]
  norm_num [integral_pow]
  ring

theorem moment_scale (hj : k < 46) (hm : m < 46) :
    ((legBase/(k+m+1):ℕ):ℝ) * ((k:ℝ)+(m:ℝ)+1) = (legBase:ℝ) := by
  exact_mod_cast (leg_data ⟨k,hj⟩).2.2 ⟨m,hm⟩

theorem scaled_moment (hk : k < 46) (hm : m < 46) :
    ((legBase:ℝ) * ∫ x in (-1:ℝ)..1, legP k x*coordT x^m) = 2*(momentZ k m:ℝ) := by
  have hi (j : ℕ) (_ : j ∈ Finset.range (k+1)) :
      IntervalIntegrable (fun x => (legZ k j:ℝ)*coordT x^j*coordT x^m)
        volume (-1:ℝ) 1 := by
    apply Continuous.intervalIntegrable
    unfold coordT;fun_prop
  unfold legP momentZ
  simp only [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum hi,Int.cast_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h₁ := Finset.mem_range.mp hj
  have h₂ := moment_scale (by omega : j<46) hm
  simp only [mul_assoc,←pow_add,intervalIntegral.integral_const_mul,mono_integral,
    Int.cast_mul,Int.cast_natCast,Nat.cast_add]
  rw [←h₂]
  field_simp

end Wits.Gaussian.V13.FixedPath
