/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFactorMix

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

set_option maxRecDepth 5500
variable {s N i j d : ℕ}
def value (whole : Bool) (s d j N : ℕ) (f : ℕ → ℕ) :=
  ∑ i ∈ Finset.range N, cellPay whole s d j N i (f i)

def rational (s N v : ℕ) := rho*gap s^3*amount v/N

theorem total_exact (whole : Bool) (s d j N : ℕ) (f : ℕ → ℕ) :
    rational s N (value whole s d j N f) =
      ∑ i ∈ Finset.range N, rho*gap s^3*amount (cellPay whole s d j N i (f i))/N := by
  simp only [rational,value,amount,Nat.cast_sum,Finset.sum_div,Finset.mul_sum]

theorem mix_amount (hs : 1 < s) (hS : s ≤ 200) (hi : i < N) (hd : 0 < d)
    (hj : 0 < j) :
    rho*gap s^3*amount (cellPay true s d j N i (factorM s N i))/N ≤
      mixTerm (gap (s-1)) (gap (s+1)) (gap s) (((j:ℝ)/d)^2) (point N i) (point N (i+1)) := by
  have ht := cell_bound hS hi hd hj true _ (mixed_factor (by omega) hS hi)
  rw [weightB,if_pos rfl,mul_one,weight_exact _ _ (by omega : 0 < N)] at ht
  exact ht

def mixedValue (s j : ℕ) := value true s 64 j 512 (factorM s 512)

theorem mixed_trial (hs : 1 < s) (hS : s ≤ 200) (hj : 0 < j) (z g : ℝ) (h : ℝ → ℝ) :
    rational s 512 (mixedValue s j) - ((j:ℝ)/64)^2*(bin (R h (z+g))+0.01) ≤
      Charge.trial (gap s) g z h j := by
  unfold mixedValue Charge.trial
  rw [total_exact,← step_down hs.le,← step_up]
  simp only [Nat.cast_ofNat]
  apply sub_le_sub_right
  exact Finset.sum_le_sum (fun i hi => mix_amount hs hS (Finset.mem_range.mp hi)
    (show 0 < 64 by decide) hj)

theorem risk_cell (hs : 1 < s) (hS : s ≤ 200) (hj : j ∈ Finset.Icc 1 128)
    (hg : |g-gap s| ≤ 0.04) (hc : Continuous h) (hD : 0 ≤ D)
    (hh : ∀ y, |h y| ≤ 2*|y|+D) (z : ℝ) :
    rational s 512 (mixedValue s j)-((j:ℝ)/64)^2*(bin (R h (z+g))+0.01) ≤
      rightPart h z := by
  have ha : 0.04 < gap s := by
    have he := gap_pos (show 0 < s-1 by omega)
    rw [step_down hs.le] at he
    linarith only [he]
  have hv := mixed_best ha hg hc hD hh z
  exact (mixed_trial hs hS (Finset.mem_Icc.mp hj).1 z g h).trans
    ((Finset.le_sup' (Charge.trial (gap s) g z h) hj).trans ((le_max_right _ _).trans hv))

end Wits.Gaussian.Local.Table
