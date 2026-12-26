/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgePairPrices

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint
open Parameters Reference Allocation SplitTotals Packet Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
variable {i : Bool} {j : Bin} {b : ℝ}
def minimum (N : ℕ) (h : 0 < N) (f : ℕ → ℝ) :=
  (Finset.range N).inf' (Finset.nonempty_range_iff.mpr h.ne') f

theorem minimize {N k : ℕ} (h : 0 < N) (f : ℕ → ℝ) (hk : k < N) :
    minimum N h f ≤ f k := Finset.inf'_le _ (Finset.mem_range.mpr hk)

/-- These scores use true Gaussian density values at observation midpoints.
    All indices, costs and discounts in the definitions are fixed. -/
def scoreLow (i : Bool) (n : ℕ) :=
  min (classical.k^2*(44.49-knot n)^2)
    (minimum 5011 (by decide) (fun k => lowQuote i shareAll (knot n) (node 44.49 k))-0.000031)

def scoreHigh (i : Bool) (j : Bin) (n : ℕ) :=
  min (classical.k^2*(59-knot n)^2)
    (minimum 9500 (by decide) (fun k => budgetQuote j i (knot n) (node 49.5 k))) - 0.000062

def MassCaps := shareLo ≤ shareAll ∧ ∀ j, shareHi j ≤ amount j.val

theorem knot_low (h : MassCaps) (i : Bool) (n : ℕ) :
    LowGrid i shareLo (knot n) (scoreLow i n) := by
  refine ⟨min_le_left ..,?_⟩
  intro k hk
  have hn : node 44.49 k ∈ Icc (44.49:ℝ) 49.5 := by
    have h₁ : (k:ℝ) ≤ 5010 := by exact_mod_cast hk
    unfold node
    exact ⟨le_add_of_nonneg_right (by positivity),by linarith only [h₁]⟩
  exact (le_sub_iff_add_le.mp (min_le_right ..)).trans
    ((minimize (by decide : 0 < 5011) (fun m => lowQuote i shareAll (knot n) (node 44.49 m))
      (show k < 5011 by omega)).trans (lower_quote i _ h.1 hn))

theorem knot_high (h : MassCaps) (i : Bool) (j : Bin) (n : ℕ) :
    HighGrid i (shareHi j) (knot n) (scoreHigh i j n) := by
  unfold HighGrid scoreHigh
  rw [sub_add_cancel]
  refine ⟨min_le_left ..,?_⟩
  intro k hk
  have hn : node 49.5 k ∈ Icc (49.5:ℝ) 59 := by
    have h₁ : (k:ℝ) < 9500 := by exact_mod_cast hk
    unfold node
    exact ⟨le_add_of_nonneg_right (by positivity),by linarith only [h₁]⟩
  exact (min_le_right ..).trans ((minimize (by decide : 0 < 9500)
    (fun m => budgetQuote j i (knot n) (node 49.5 m)) hk).trans (budget_lower i j _ (h.2 j) hn))

def area (i : Bool) (j : Bin) :=
  ∫ x in states true, payable j (scoreLow i) (scoreHigh i j) x ∂classical.source

def FloorTests := (∀ j, 2.1503250588e-23 ≤ area false j) ∧
  (∀ j, 2.1557988283e-23 ≤ area true j)

theorem from_areas (h : MassCaps) (hh : ∀ j, b ≤ area i j) : Grid i b :=
  ⟨scoreLow i,fun n _ => knot_low h i n,
    fun j => ⟨scoreHigh i j,fun n _ => knot_high h i j n,hh j⟩⟩
end Wits.Gaussian.V14.RayProof.Midpoint
