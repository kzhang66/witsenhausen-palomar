/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatrixNeighbors
public import WitsBenchmark.V14BridgeMatrixNearest

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.MatrixProof
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000
variable {θ a t x y z : ℝ} {v : Fin 14 → ℝ}
open Reference Trace Gain Remote
variable {T : ℝ → ℝ}

def leftN (ht : T ∈ classical.canonical) (x : ℝ) : ℝ :=
  Classical.choose (neighbors ht x).1
def rightN (ht : T ∈ classical.canonical) (x : ℝ) : ℝ :=
  Classical.choose (neighbors ht x).2

theorem leftN_spec (ht : T ∈ classical.canonical) (x : ℝ) :
    leftN ht x ∈ jumps T ∧ Next T (leftN ht x) x :=
  Classical.choose_spec (neighbors ht x).1

theorem rightN_spec (ht : T ∈ classical.canonical) (x : ℝ) :
    rightN ht x ∈ jumps T ∧ Next T x (rightN ht x) :=
  Classical.choose_spec (neighbors ht x).2

def walk (ht : T ∈ classical.canonical) (x : ℝ) : ℤ → ℝ
  | .ofNat n => (rightN ht)^[n] x
  | .negSucc n => (leftN ht)^[n+1] x

theorem walk_next (ht : T ∈ classical.canonical) (x : ℝ) (k : ℤ) :
    Next T (walk ht x k) (walk ht x (k+1)) := by
  cases k with
  | ofNat n =>
    change Next T ((rightN ht)^[n] x) ((rightN ht)^[n+1] x)
    rw [Function.iterate_succ_apply']
    exact (rightN_spec ht _).2
  | negSucc n =>
    cases n with
    | zero => exact (leftN_spec ht x).2
    | succ n =>
      rw [show Int.negSucc (n+1)+1 = Int.negSucc n by omega]
      change Next T ((leftN ht)^[n+2] x) ((leftN ht)^[n+1] x)
      rw [Function.iterate_succ_apply']
      exact (leftN_spec ht _).2

theorem walk_at (ht : T ∈ classical.canonical) {x : ℝ} (hx : x ∈ jumps T) (k : ℤ) :
    walk ht x k ∈ jumps T := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact hx
    | succ n =>
      change (rightN ht)^[n+1] x ∈ jumps T
      rw [Function.iterate_succ_apply']
      exact (rightN_spec ht _).1
  | negSucc n =>
    change (leftN ht)^[n+1] x ∈ jumps T
    rw [Function.iterate_succ_apply']
    exact (leftN_spec ht _).1

theorem walk_strict (ht : T ∈ classical.canonical) (x : ℝ) : StrictMono (walk ht x) :=
  strictMono_int_of_lt_succ fun k => (walk_next ht x k).1

theorem walk_limits (ht : T ∈ classical.canonical) {x : ℝ} (hx : x ∈ jumps T) (z : ℝ) :
    (∃ k, walk ht x k < z) ∧ (∃ k, z < walk ht x k) := by
  have hm := walk_strict ht x
  constructor
  · by_contra! h
    have hi : Function.Injective (fun n : ℕ => walk ht x (-n)) :=
      fun i j he => by
        have := hm.injective he
        omega
    apply (Set.infinite_range_of_injective hi)
    apply (finite_jumps ht z (walk ht x 0)).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨walk_at ht hx _,h _,hm.monotone (by omega)⟩
  by_contra! h
  have hi : Function.Injective (fun n : ℕ => walk ht x n) :=
    fun i j he => by
      have := hm.injective he
      omega
  apply (Set.infinite_range_of_injective hi)
  apply (finite_jumps ht (walk ht x 0) z).subset
  rintro _ ⟨n,rfl⟩
  exact ⟨walk_at ht hx _,hm.monotone (by omega),h _⟩

theorem walk_range (ht : T ∈ classical.canonical) {x : ℝ} (hx : x ∈ jumps T) :
    Set.range (walk ht x) = jumps T := by
  refine Set.Subset.antisymm (by rintro _ ⟨k,rfl⟩; exact walk_at ht hx k) ?_
  intro z hz
  obtain ⟨⟨l,hl⟩,⟨r,hr⟩⟩ := walk_limits ht hx z
  obtain ⟨k,hk,hm⟩ := Int.exists_least_of_bdd (P:=fun k => z ≤ walk ht x k)
    ⟨l,fun j hj => ((walk_strict ht x).lt_iff_lt.mp (hl.trans_le hj)).le⟩ ⟨r,hr.le⟩
  refine ⟨k,le_antisymm ?_ hk⟩
  have hw : walk ht x (k-1) < z := lt_of_not_ge (fun h => by have := hm (k-1) h;omega)
  have hnext := walk_next ht x (k-1)
  rw [sub_add_cancel] at hnext
  exact not_lt.mp fun h => hnext.2 z ⟨hw,h⟩ hz
end Wits.Gaussian.V14.MatrixProof
