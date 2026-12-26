/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapLiftRaw_M
public import WitsBenchmark.V14OuterGapCheck
public import Wits.GaussianRisk

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

variable {z v : ℝ} {g G b j : ℕ} {h : ℝ → ℝ}

theorem bell_floor (hz : |z| ≤ tick (j+1)) :
    0.3989*val (ar ((j+1)^2)) ≤ gaussianPDFReal 0 1 z := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs,tick] at hh
  unfold gaussianPDFReal
  simp only [NNReal.coe_one,sub_zero,mul_one]
  refine mul_le_mul (by simpa only [one_div] using Wits.Cert.normalizer.le)
    ((ar_bound _).trans (Real.exp_le_exp.mpr ?_)) (val_nonneg _) (by positivity)
  rw [Nat.cast_pow]
  linarith only [hh]

theorem scalar_bound {a t q u : ℝ} (hu : 0 < u) (hh : a * (1000000 * u^2) ≤ 3989*q*t*t) :
    100*(a/u) ≤ 0.3989*(q/u)*(t/u)^2 := by
  rw [←mul_div_assoc,←mul_div_assoc,div_pow,div_mul_div_comm]
  rw [div_le_div_iff₀ hu (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh hu.le]

theorem atom_floor (h₁ : |z| ≤ tick (j+1)) (h₂ : 100*unit ≤ j*trace g G b j)
    (h₃ : val (trace g G b j) ≤ v-h (v+z)) :
    100*val (atom g G b j) ≤ gaussianPDFReal 0 1 z*(v-h (v+z))^2 := by
  unfold atom
  simp only [if_pos h₂]
  apply le_trans _ (mul_le_mul (bell_floor h₁)
    (pow_le_pow_left₀ (val_nonneg _) h₃ 2) (sq_nonneg _) (gaussianPDFReal_nonneg ..))
  have hh := lower_div
    (3989*ar ((j+1)^2)*trace g G b j*trace g G b j) (1000000*unit^2)
  push_cast at hh
  exact scalar_bound unit_pos hh

def integrand (h : ℝ → ℝ) (v z : ℝ) := gaussianPDFReal 0 1 z*(v-h (v+z))^2

theorem integral_panel (hc : Continuous h)
    (he : ∀ x ∈ Icc (tick j) (tick (j+1)), 1 ≤ x*val (trace g G b j) →
      val (trace g G b j) ≤ v-h (v-x)) :
    val (atom g G b j) ≤ ∫ z in -tick (j+1)..-tick j, integrand h v z := by
  have hw : -tick j - -tick (j+1) = 1/100 := by unfold tick;push_cast;ring
  have hi : Continuous (integrand h v) := by unfold integrand gaussianPDFReal;fun_prop
  calc
    _ = ∫ _ in -tick (j+1)..-tick j, 100*val (atom g G b j) := by
      rw [intervalIntegral.integral_const,smul_eq_mul,hw]
      ring
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_on (by linarith only [hw])
        (intervalIntegrable_const) (hi.intervalIntegrable _ _) ?_
      intro z hz
      have ht : -z ∈ Icc (tick j) (tick (j+1)) :=
        ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
      by_cases ha : 100*unit ≤ j*trace g G b j
      · have hu := he _ ht (active ha ht.1)
        rw [sub_neg_eq_add] at hu
        exact atom_floor (by
          rw [abs_of_nonpos (by linarith only [ht.1,tick_nonneg j])]
          exact ht.2) ha hu
      · simp only [atom,if_neg ha,val,Nat.cast_zero,zero_div,mul_zero]
        exact mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)

end Gap

end Wits.Gaussian.V14.Outer
