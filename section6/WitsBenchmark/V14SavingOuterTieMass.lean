/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterTieRectangles
public import WitsBenchmark.V14SavingOuterPressPair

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


variable {i j : ℕ} {D M N G g : ℝ}

def rateRect (M D G : ℝ) (i : ℕ) :=
  let P := baseOdds M D (edge i)
  bell (-edge (i+1))*(barrier (G*(P/(1+P))) (-edge i)/G)^2

def feeRect (M D N : ℝ) (i : ℕ) :=
  let P := baseOdds M D (edge i)
  bell (-edge (i+1))*(N*P/(P+N))

theorem fee_cell (hM : 0 < M) (hD : 0 ≤ D) (hN : 0 < N)
    (hz : z ∈ Ioc (edge (i+1)) (edge i)) :
    feeRect M D N i ≤ dualCost N (baseOdds M D) z := by
  have he := odds_order hM hD hz.2
  have hp (x : ℝ) : 0 < baseOdds M D x := mul_pos hM (exp_pos _)
  have hv := hp (edge i)
  have hu := hp z
  unfold feeRect dualCost
  refine mul_le_mul (phi_edge hz) ?_ (by positivity) (phi_pos _ _).le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg N)]

theorem rate_cell (hM : 0 < M) (hD : 0 ≤ D)
    (hG : 0 < G) (h : G ≤ g) (hi : 0 < i)
    (hz : z ∈ Ioc (edge (i+1)) (edge i)) :
    g^2 * rateRect M D G i ≤ barrierCost g (baseOdds M D) z := by
  let P := baseOdds M D (edge i)
  let Q := baseOdds M D z
  have hp : 0 < P := mul_pos hM (exp_pos _)
  have hq : 0 < Q := mul_pos hM (exp_pos _)
  have hg := hG.trans_le h
  have ha : 0 < -edge i := by unfold edge;rw [neg_neg];positivity
  have ho : P ≤ Q := odds_order hM hD hz.2
  have h₁ := relative_barrier (x:=P/(1+P)) hG h (by positivity) ha
  have h₂ : g*(P/(1+P)) ≤ g*Q/(1+Q) := by
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ho hg.le]
  have h₃ := (barrier_mono ha h₂).trans (barrier_A_mono (by positivity) ha (neg_le_neg hz.2))
  have h₄ := ((le_div_iff₀' hg).mp h₁).trans h₃
  have h₅ : 0 ≤ g * (barrier (G*(P/(1+P))) (-edge i)/G) :=
    mul_nonneg hg.le (div_nonneg (le_max_right _ _) hG.le)
  have h₆ := pow_le_pow_left₀ h₅ h₄ 2
  rw [mul_pow] at h₆
  unfold rateRect barrierCost
  dsimp only
  rw [mul_left_comm]
  exact mul_le_mul (phi_edge hz) h₆ (by positivity) (phi_pos _ _).le

end Wits.Gaussian.V14.Geo.OuterTrial
