/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracEdgeGuard

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

theorem common_extra (hx : 0 ≤ x) (hxy : x ≤ y) (hc : 0 ≤ c) (hw : c ≤ w)
    (h1 : d ≤ z) (h2 : w < 0.0145 → d+e ≤ z) :
    d+x*c+min e (x*max (0.0145-c) 0) ≤ z+y*w := by
  have hu := mul_le_mul_of_nonneg_left hw hx
  have hv := mul_le_mul_of_nonneg_right hxy (hc.trans hw)
  rcases lt_or_ge w 0.0145 with hh|hh
  · linarith only [hu,hv,h2 hh,min_le_left e (x*max (0.0145-c) 0)]
  have hk : max (0.0145-c) 0 ≤ w-c := max_le (by linarith) (by linarith)
  linarith only [hv,h1,mul_le_mul_of_nonneg_left hk hx,min_le_right e (x*max (0.0145-c) 0)]

def budget (S : Finset ℤ) (q f : ℤ → ℝ) := ∑ j ∈ S, q j * f j

theorem budget_le {S : Finset ℤ} {q u v : ℤ → ℝ} (hq : ∀ j ∈ S, 0 ≤ q j)
    (hu : ∀ j ∈ S, u j ≤ v j) : budget S q u ≤ budget S q v :=
  Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hu j hj) (hq j hj)

def mixed0 (D : ℤ → ℝ) (j : ℤ) := min (D j) 0.35
def mixed1 (D : ℤ → ℝ) (i j : ℤ) :=
  if |j-i| ≤ 89 then min (D j) 0.45 else mixed0 D j

variable {S : Finset ℤ} {q F D : ℤ → ℝ} {i : ℤ}
theorem mixed_sum (hG : R h a < 0.16) (hi : |site i-a| < 0.04)
    (hf : ∀ j ∈ S, Facing h a (site j) w) (hq : ∀ j ∈ S, 0 ≤ q j)
    (hh : ∀ j ∈ S, F j = D j ∨ F j = spare h a z (site j))
    (hx : 0 ≤ x) (hxy : x ≤ y) (hc : 0 ≤ c) (hw : c ≤ w) :
    budget S q (mixed0 D)+x*c+
      min (budget S q (mixed1 D i)-budget S q (mixed0 D)) (x*max (0.0145-c) 0) ≤
      budget S q F+y*w := by
  have h0 (j : ℤ) (hj : j ∈ S) : mixed0 D j ≤ F j := by
    rcases hh j hj with he|he
    · rw [he];exact min_le_left _ _
    rw [he];exact (min_le_right _ _).trans (spare_bounds _ _ _ _).1
  apply common_extra hx hxy hc hw (budget_le hq h0)
  intro hW
  rw [add_sub_cancel]
  refine budget_le hq fun j hj => ?_
  rw [mixed1]
  split
  next hu =>
    rcases hh j hj with he|he
    · rw [he];exact min_le_left _ _
    rw [he,mixed_full hG (hf j hj) hi hu hW]
    exact min_le_right _ _
  exact h0 j hj

end Wits.Gaussian.Local.Sites
