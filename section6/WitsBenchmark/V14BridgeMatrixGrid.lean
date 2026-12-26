/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatrixOrder
public import WitsBenchmark.V14BridgeBranchHull

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b : ℝ}
open Trace Gain MatrixProof
/-- Index 7 is the chosen switch. The first and last entries are clipping
    boundaries. Other entries follow the genuine switch order. -/
def grid (ht : T ∈ classical.canonical) (r : ℝ) (i : Fin 14) : ℝ :=
  if i = 0 then -49.4 else if i = 13 then 49.4 else walk ht r (i.val-7 : ℤ)

theorem grid_inside (ht : T ∈ classical.canonical) (r : ℝ) (j : Fin 14)
    (h₀ : 0 < j.val) (h₁ : j.val < 13) :
    grid ht r j = walk ht r (j.val-7 : ℤ) := by
  rw [grid,if_neg (show j ≠ 0 by omega),if_neg (show j ≠ 13 by omega)]

theorem grid_anchor (ht : T ∈ classical.canonical) (r : ℝ) : grid ht r 7 = r := by
  rw [grid_inside ht r 7 (by decide) (by decide)]
  rfl

theorem grid_jump (ht : T ∈ classical.canonical) (hr : oriented T θ) (j : Fin 14)
    (h₀ : 0 < j.val) (h₁ : j.val < 13) : grid ht θ j ∈ jumps T := by
  rw [grid_inside ht θ j h₀ h₁]
  exact walk_at ht hr.1.1 _

theorem consecutive (ht : T ∈ classical.canonical) (r : ℝ) (i : Fin 13)
    (hl : 1 ≤ i.val) (hu : i.val ≤ 11) :
    Next T (grid ht r i.castSucc) (grid ht r i.succ) := by
  rw [grid_inside ht r i.castSucc hl (show i.val < 13 by omega),
    grid_inside ht r i.succ (Nat.succ_pos _) (show i.val+1 < 13 by omega)]
  rw [show (i.succ.val:ℤ)-7 = (i.castSucc.val:ℤ)-7+1 by change ((i.val+1:ℕ):ℤ)-7=(i.val:ℤ)-7+1; omega]
  exact walk_next ht r _

theorem neighbor_phase (ht : T ∈ classical.canonical) (hr : oriented T θ) :
    grid ht θ 6 ≤ -θ ∧ 2*θ ≤ grid ht θ 7 - grid ht θ 6 := by
  have he : grid ht θ 6 < grid ht θ 7 := (consecutive ht θ 6 (by decide) (by decide)).1
  rw [grid_anchor] at he ⊢
  have hu := hr.1.2 _ (grid_jump ht hr 6 (by decide) (by decide))
  rw [abs_of_nonneg hr.2.1] at hu
  rcases le_or_gt (grid ht θ 6) 0 with h|h
  · rw [abs_of_nonpos h] at hu
    constructor <;> linarith only [hu]
  rw [abs_of_pos h] at hu
  exact (not_le_of_gt he hu).elim

def sideLaw (s : Bool) (T : ℝ → ℝ) (x : ℝ) :=
  if s then T x else -leftSignal T (-x)

theorem side_valid (ht : T ∈ classical.canonical) (s : Bool) :
    sideLaw s T ∈ classical.canonical ∧ orient s T =ᵐ[classical.source] sideLaw s T := by
  cases s
  · obtain ⟨U,hu,he⟩ := reflect_rep ht
    have hf : sideLaw false T = U := funext fun x => (reflected_value ht hu he x).symm
    rw [hf]
    exact ⟨hu,he⟩
  exact ⟨ht,EventuallyEq.rfl⟩

theorem side_fit (ht : T ∈ classical.canonical) (s : Bool) :
    classical.fit (sideLaw s T) = orient s (classical.fit T) := by
  have hh : classical.fit (sideLaw s T) = classical.fit (orient s T) :=
    congrArg post (Measure.map_congr (side_valid ht s).2.symm)
  rw [hh]
  cases s
  · exact reflect_fit classical ht.1.sig
  rfl

theorem side_le (ht : T ∈ classical.canonical) (s : Bool) (x : ℝ) :
    orient s T x ≤ sideLaw s T x := by
  cases s
  · change -T (-x) ≤ -leftSignal T (-x)
    apply neg_le_neg
    apply csSup_le (Set.Nonempty.image T nonempty_Iio)
    rintro _ ⟨y,hy,rfl⟩
    exact ordered_policy ht (le_of_lt hy)
  exact le_rfl

theorem side_eq (ht : T ∈ classical.canonical) (s : Bool) (hx : x ∉ jumps (sideLaw s T)) :
    orient s T x = sideLaw s T x := by
  cases s
  · change -T (-x) = sideLaw false T x
    rw [←reflected_left ht (side_valid ht false).1 (side_valid ht false).2 x]
    exact le_antisymm (by rw [reflected_left ht (side_valid ht false).1
      (side_valid ht false).2];exact side_le ht false x)
      (not_lt.mp hx)
  rfl
end Wits.Gaussian.V14.Inward.Reach.Joint
