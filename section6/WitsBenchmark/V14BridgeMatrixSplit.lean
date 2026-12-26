/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatrixGroups
public import WitsBenchmark.V14BridgeMatrixNearest

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Remote
/-- Both rays are indexed outwards. The observation point 0 has already
    been assigned in obs. Here 49.5 always belongs to the upper group. -/
def dir (s : Bool) (x : ℝ) := if s then x else -x

def forward (s : Bool) (T : ℝ → ℝ) (w : ℝ) := signed s T (dir s w)

theorem forward_value (s : Bool) (T : ℝ → ℝ) (x : ℝ) :
    forward s T (dir s x) = signed s T x := by cases s <;> simp [forward,dir]

theorem forward_mono (ht : T ∈ classical.canonical) (s : Bool) : Monotone (forward s T) := by
  have hm := mono_choice classical.Kpos (canonical_policy ht).opt
  intro a b ha
  cases s
  · exact neg_le_neg (hm (neg_le_neg ha))
  · exact hm ha

theorem outer_point {s : Bool} (hx : x ∈ states s) : dir s x ∈ Ioc (49.4:ℝ) 55.4 := by
  cases s
  · change x ∈ Ico (-55.4:ℝ) (-49.4) at hx
    change -x ∈ Ioc (49.4:ℝ) 55.4
    constructor <;> linarith only [hx.1,hx.2]
  exact hx

abbrev Bin := Fin 1001
def edge (j : Bin) : ℝ := 49.4 + j.val / (1000:ℝ)

structure Assigned (s : Bool) (T : ℝ → ℝ) (j : Bin) : Prop where
  lo : ∀ x ∈ low s T, j.val < 1000 → dir s x ≤ edge j + 0.001
  hi : ∀ x ∈ high s T, edge j ≤ dir s x

/-- The last index collapses all delayed splits. The first and last
    indices cover the empty lower and empty upper groups respectively. -/
theorem assigned (ht : T ∈ classical.canonical) (s : Bool) : ∃ j, Assigned s T j := by
  classical
  let b := Finset.univ.filter (fun j : Bin => j.val = 0 ∨ forward s T (edge j) < 49.5)
  have ok (k : Bin) : k ∈ b ↔ k.val = 0 ∨ forward s T (edge k) < 49.5 := by
    simp only [b,Finset.mem_filter,Finset.mem_univ,true_and]
  have hb : b.Nonempty := ⟨0,(ok 0).mpr (Or.inl rfl)⟩
  let j := b.max' hb
  have hj : j ∈ b := b.max'_mem hb
  have hm := forward_mono ht s
  refine ⟨j,?_,?_⟩
  · intro x hx hj'
    let k : Bin := ⟨j.val+1,by omega⟩
    have he : edge k = edge j + 0.001 := by
      simp only [edge,k,Nat.cast_add,Nat.cast_one]
      ring
    rw [←he]
    by_contra! hv
    have hl := hm hv.le
    rw [forward_value] at hl
    have hk : k ∈ b := (ok k).mpr (Or.inr (hl.trans_lt hx.2))
    have hl' : k.val ≤ j.val := b.le_max' k hk
    simp only [k] at hl'
    omega
  · intro x hx
    rcases (ok j).mp hj with hz | hz
    · simpa [edge,hz] using (outer_point hx.1).1.le
    by_contra! hv
    have hl := hm hv.le
    rw [forward_value] at hl
    exact (not_lt.mpr (show 49.5 ≤ signed s T x from hx.2)) (hl.trans_lt hz)
end Wits.Gaussian.V14.RayProof
