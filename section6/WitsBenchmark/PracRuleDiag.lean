/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleComplex

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {F : ℂ → ℂ} {z : ℂ}
def tseries (F : ℂ → ℂ) (z : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  fun n => (n.factorial:ℂ)⁻¹ • iteratedFDeriv ℂ n F z

theorem line_norm (P : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) :
    ‖P n‖ ≤ ‖P n (fun _ => 1)‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro m
  have he := (P n).map_smul_univ m (fun _ => 1)
  simp only [smul_eq_mul,mul_one] at he
  rw [he,norm_mul,norm_prod,mul_comm]

theorem series_eq {P : FormalMultilinearSeries ℂ ℂ ℂ} {ρ : ENNReal}
    (hp : HasFPowerSeriesOnBall F P z ρ) (hr : 1 < ρ) : P = tseries F z := by
  have hh : (1:ℂ) ∈ Metric.eball (0:ℂ) ρ := by
    simpa only [Metric.mem_eball,edist_dist,dist_zero_right,norm_one,ENNReal.ofReal_one] using hr
  have ht : Summable fun n => ‖tseries F z n (fun _ => 1)‖ := by
    simpa only [tseries,ContinuousMultilinearMap.smul_apply] using
      (hp.hasSum_iteratedFDeriv hh).summable.norm
  have hl : (1:ENNReal) ≤ (tseries F z).radius := by
    have hh' := FormalMultilinearSeries.le_radius_of_summable_norm (tseries F z) (r:=1)
    rw [ENNReal.coe_one] at hh'
    apply hh'
    simp only [NNReal.coe_one,one_pow,mul_one]
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (line_norm _) ht
  have he : HasFPowerSeriesOnBall F (tseries F z) z 1 := by
    refine ⟨hl,zero_lt_one,?_⟩
    intro y hy
    simpa only [tseries,ContinuousMultilinearMap.smul_apply] using
      (hp.hasSum_iteratedFDeriv (Metric.eball_subset_eball hr.le hy))
  exact hp.hasFPowerSeriesAt.eq_formalMultilinearSeries he.hasFPowerSeriesAt

theorem nth_identity {P : FormalMultilinearSeries ℂ ℂ ℂ} {ρ : ENNReal}
    (hp : HasFPowerSeriesOnBall F P z ρ) (hr : 1 < ρ) (n : ℕ) :
    iteratedDeriv n F z = (n.factorial:ℂ) * P n (fun _ => 1) := by
  rw [series_eq hp hr,tseries,ContinuousMultilinearMap.smul_apply,smul_eq_mul,
    ← iteratedDeriv_eq_iteratedFDeriv,mul_inv_cancel_left₀ (by exact_mod_cast (Nat.factorial_pos n).ne' : (n.factorial:ℂ) ≠ 0)]

end Wits.Gaussian.Reference.Rule
