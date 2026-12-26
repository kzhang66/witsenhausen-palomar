/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatrixEdges

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
namespace Signal

abbrev Scores := ℕ → ℝ
def knot (k : ℕ) := (49.4:ℝ) + k * (0.025:ℝ)
def cell (x : ℝ) := min ⌊40*(x-49.4)⌋₊ 239
def part (x : ℝ) := 40*(x-49.4) - cell x
def affine (p : Scores) (x : ℝ) :=
  max 0 (blend (part x) (p (cell x)) (p (cell x+1)) - 0.00000625)

theorem source_cell {x : ℝ} (hx : x ∈ states true) :
    cell x < 240 ∧ part x ∈ Icc (0:ℝ) 1 ∧
    x = blend (part x) (knot (cell x)) (knot (cell x + 1)) := by
  change x ∈ Ioc (49.4:ℝ) 55.4 at hx
  let r := 40*(x-49.4)
  have hr : 0 ≤ r := by unfold r;linarith only [hx.1]
  have hu : r ≤ 240 := by unfold r;linarith only [hx.2]
  have hh : 0 ≤ r - (cell x:ℝ) :=
    sub_nonneg.mpr ((Nat.cast_le.mpr (min_le_left ..)).trans (Nat.floor_le hr))
  have hs : r - (cell x:ℝ) ≤ 1 := by
    by_cases h : ⌊r⌋₊ ≤ 239
    · rw [show cell x = ⌊r⌋₊ from min_eq_left h]
      linarith only [Nat.lt_floor_add_one r]
    rw [show cell x = 239 from min_eq_right (le_of_not_ge h)]
    norm_num;linarith only [hu]
  refine ⟨by unfold cell;omega,⟨hh,hs⟩,?_⟩
  simp only [part,knot,blend,Nat.cast_add,Nat.cast_one]
  ring

theorem interpolate_source {p : Scores} {w : Window} {l x v : ℝ}
    (hx : x ∈ states true) (hn : 0 ≤ testPrice true w l x v)
    (he : ∀ n ≤ 240, p n ≤ testPrice true w l (knot n) v) :
    affine p x ≤ testPrice true w l x v := by
  obtain ⟨hn',ht,heq⟩ := source_cell hx
  let t := part x
  let a := knot (cell x)
  let b := knot (cell x+1)
  have hd : b = a+0.025 := by simp only [b,a,knot,Nat.cast_add,Nat.cast_one];ring
  have hi : blend t (testPrice true w l a v) (testPrice true w l b v) =
      testPrice true w l x v + 0.04 * t * (1-t) * 0.025^2 := by
    have hk : classical.k = 0.2 := by norm_num [classical]
    have hc : x = (1-t)*a + t*b := heq
    rw [hd] at hc
    rw [hc,hd]
    unfold blend testPrice
    rw [hk]
    ring
  have hl := mul_le_mul_of_nonneg_left (he (cell x) hn'.le) (sub_nonneg.mpr ht.2)
  have hr := mul_le_mul_of_nonneg_left (he (cell x + 1) hn') ht.1
  unfold affine
  apply max_le hn
  unfold blend at hi ⊢
  unfold t a b at hi
  linarith only [hl,hr,hi,sq_nonneg (part x-1/2)]
end Signal
end Wits.Gaussian.V14.RayProof
