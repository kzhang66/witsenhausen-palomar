/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterTieMass

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


variable {n : ℕ} {D M N G g : ℝ}

theorem dual_sum (hM : 0 < M) (hD : 0 ≤ D) (hN : 0 < N) (n : ℕ) :
    rectangles 0 n (feeRect M D N) ≤
    ∫ z in Ioc (edge (0+n)) (edge 0), dualCost N (baseOdds M D) z := by
  have hp (x : ℝ) : baseOdds M D x + N ≠ 0 := (add_pos (mul_pos hM (exp_pos _)) hN).ne'
  have hc : Continuous (dualCost N (baseOdds M D)) := by
    unfold dualCost
    have ho : Continuous (baseOdds M D) := by unfold baseOdds;fun_prop
    have hφ : Continuous (φ 0) := by unfold φ gaussianPDFReal; fun_prop
    exact hφ.mul ((continuous_const.mul ho).div (ho.add continuous_const) hp)
  exact lower_sum 0 n (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (fun _ _ _ _ hz => fee_cell hM hD hN hz)

theorem risk_sum (hM : 0 < M) (hD : 0 ≤ D) (hg : 0 < G) (hg' : G ≤ g) (n : ℕ) :
    g^2 * rectangles 80 n (rateRect M D G) ≤
    ∫ z in Ioc (edge (80+n)) (edge 80), barrierCost g (baseOdds M D) z := by
  have hc : ContinuousOn (barrierCost g (baseOdds M D)) (Icc (edge (80+n)) (edge 80)) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    have ho : Continuous (baseOdds M D) := by unfold baseOdds;fun_prop
    have hφ : Continuous (φ 0) := by unfold φ gaussianPDFReal;fun_prop
    have hn : 0 < -z := by
      have hh := hz.2
      norm_num [edge] at hh
      linarith
    have hp : 0 < baseOdds M D z := mul_pos hM (exp_pos _)
    unfold barrierCost barrier
    fun_prop (disch:=positivity)
  have h₁ := lower_sum 80 n (w:=fun j => g^2 * rateRect M D G j)
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (fun _ hj _ _ hz => rate_cell hM hD hg hg' (by omega) hz)
  simpa only [rectangles,Finset.mul_sum,mul_div_assoc] using h₁

end Wits.Gaussian.V14.Geo.OuterTrial
