/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeAreaIntegrate

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Source
open Parameters Reference Central Outer Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000
variable {x a b c u v r : ℝ} {n : ℕ} {p q : Scores} {j : Bin}

/-- The total is a sum, without source or observation integrals.
    The summands depend on real numbers, including exponential values. -/
def total (i : Bool) (j : Bin) :=
  ∑ n ∈ Finset.range 6000, lowerCell j (scoreLow i) (scoreHigh i j) n

theorem area_bound (i : Bool) (j : Bin) : total i j ≤ area i j := by
  let F := weighted j (scoreLow i) (scoreHigh i j)
  have hi : IntegrableOn F (Ioc 49.4 55.4) := payment_int _ _ _
  have hm : Monotone left := fun _ _ h =>
    add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num))
  have h₀ : left 0 = 49.4 := by norm_num [left]
  have h₁ : left 6000 = 55.4 := by norm_num [left]
  have hh : ∀ k < 6000, IntervalIntegrable F volume (left k) (left (k+1)) := by
    intro k hk
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (hm k.le_succ)).mpr
    exact hi.mono_set (Ioc_subset_Ioc (h₀.ge.trans (hm (Nat.zero_le _))) ((hm hk).trans_eq h₁))
  have hs := intervalIntegral.sum_integral_adjacent_intervals hh
  rw [h₀,h₁,intervalIntegral.integral_of_le (by norm_num : (49.4:ℝ) ≤ 55.4)] at hs
  rw [area,payment_eq]
  change total i j ≤ ∫ x in Ioc 49.4 55.4, F x
  rw [←hs]
  exact Finset.sum_le_sum (fun n hn =>
    one_bin j (scoreLow i) (scoreHigh i j) (Finset.mem_range.mp hn) (hh n (Finset.mem_range.mp hn)))

def FiniteTests := (∀ j, 2.1503250588e-23 ≤ total false j) ∧
  (∀ j, 2.1557988283e-23 ≤ total true j)

theorem guarantee (h : FiniteTests) : FloorTests :=
  ⟨fun j => (h.1 j).trans (area_bound _ _),fun j => (h.2 j).trans (area_bound _ _)⟩
end Wits.Gaussian.V14.RayProof.Midpoint.Source
