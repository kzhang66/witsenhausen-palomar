/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracIndexWeights

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 5000
variable {s N i j : ℕ}

def av (k x l r : ℝ) := (exp (k^2*l^2/2)+exp (k^2*r^2/2))/(2*x)
def valueAt (s N i : ℕ) := node s N i+node s N (i+1)
def charged (s N i : ℕ) := up (valueAt s N i*50) (hundred s N i)
def unweighted (s N i : ℕ) := up (valueAt s N i) 2

theorem av_pos (hx : 0 < x) (k l r : ℝ) : 0 < av k x l r := by unfold av;positivity

theorem two_nodes (hs : s ≤ 200) (hi : i < N) :
    exp (gap s^2*point N i^2/2)+exp (gap s^2*point N (i+1)^2/2) ≤ amount (valueAt s N i) := by
  have hn : 0 < N := by omega
  rw [amount,valueAt,Nat.cast_add,add_div]
  exact add_le_add (node_lower hs hn hi.le) (node_lower hs hn hi)

theorem charged_le (hs : s ≤ 200) (hi : i < N) :
    av (gap s) (massW s N i) (point N i) (point N (i+1)) ≤ amount (charged s N i) := by
  have hv := hundred_pos s N i
  have hh : (0:ℝ) < hundred s N i := by exact_mod_cast hv
  have hu := unit_r
  apply le_trans (div_le_div_of_nonneg_right (two_nodes hs hi)
    (mul_nonneg (by norm_num) (massW_pos s N i).le))
  rw [charged,amount,amount,massW]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (up_r (valueAt s N i*50) hv) hu.le)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

theorem unweighted_le (hs : s ≤ 200) (hi : i < N) :
    av (gap s) 1 (point N i) (point N (i+1)) ≤ amount (unweighted s N i) := by
  rw [av,mul_one]
  apply le_trans (div_le_div_of_nonneg_right (two_nodes hs hi) (by norm_num : (0:ℝ) ≤ 2))
  rw [unweighted,amount,amount]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (up_r (valueAt s N i) (show 0 < 2 by decide)) unit_r.le)
  rw [Nat.cast_ofNat];ring

theorem reversed (hi : i < N) (k y : ℝ) :
    av k y (point N (N-1-i)) (point N (N-1-i+1)) =
      av k y (1-point N i) (1-point N (i+1)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hh (j : ℕ) (hj : j ≤ N) : point N (N-j) = 1-point N j := by
    rw [point,point,Nat.cast_sub hj];field_simp
  rw [show N-1-i+1=N-i by omega,show N-1-i=N-(i+1) by omega,hh _ hi,hh _ hi.le,av,av,add_comm]

end Wits.Gaussian.Local.Table
