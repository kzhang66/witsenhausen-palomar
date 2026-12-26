/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterExpRatio

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows

structure Input (ι : Type) where
  d : ι → ι → ℕ
  w : ι → ℕ
  u : ι → ι → ℕ
  v : ι → ι → ℕ

variable {ι : Type} {A : Input ι} {p : ι → ℝ} {i j : ι}

def Input.D (A : Input ι) (i j : ι) := pick (A.d i j)
def Input.W (A : Input ι) (i : ι) := pick (A.w i)
def Input.B (A : Input ι) (z : ℕ) (i j : ι) :=
  bound (A.u i j) (A.v i j) (deficit (A.d i j) (A.w i) z)

def Input.test (A : Input ι) (i j : ι) : Bool :=
  460 + A.w i ≤ A.d i j && 0 < A.v i j

def Covers (A : Input ι) (p : ι → ℝ) (i : ι) := ∀ j, j ≠ i →
  p j / p i ≤ (A.u i j:ℝ) / (A.v i j:ℝ)

theorem single (ht : A.test i j = true) (hc : Covers A p i) (hj : j ≠ i) {z : ℕ}
    (hz : z ≤ 230) :
    likelihood p A.D A.W (pick z) i j ≤ (A.B z i j:ℝ) / (units:ℝ) := by
  simp only [Input.test,Bool.and_eq_true,decide_eq_true_eq] at ht
  unfold likelihood Input.D Input.W Input.B
  rw [deficit_eq (by omega)]
  exact (mul_le_mul_of_nonneg_right (hc j hj) (Real.exp_pos _).le).trans (quotient_bound ht.2)

variable [Fintype ι] [DecidableEq ι]

def Input.O (A : Input ι) (z : ℕ) (i : ι) :=
  ∑ j ∈ Finset.univ.erase i, A.B z i j

def Input.H (A : Input ι) (z : ℕ) (i : ι) :=
  A.w i * units + ∑ j ∈ Finset.univ.erase i, (A.d i j + A.w i) * A.B z i j

def Input.safe (A : Input ι) (i : ι) : Bool :=
  decide (∀ j, j ≠ i → A.test i j = true)

theorem od_bound (ht : A.safe i = true) (hc : Covers A p i) {z : ℕ}
    (hz : z ≤ 230) :
    odds p A.D A.W (pick z) i ≤ (A.O z i:ℝ)/(units:ℝ) := by
  unfold odds Input.O
  rw [Nat.cast_sum,Finset.sum_div]
  exact Finset.sum_le_sum fun j hj => single (of_decide_eq_true ht j (Finset.mem_erase.mp hj).1)
    hc (Finset.mem_erase.mp hj).1 hz

theorem height_bound (ht : A.safe i = true) (hc : Covers A p i) {z : ℕ}
    (hz : z ≤ 230) :
    height p A.D A.W (pick z) i ≤ (A.H z i:ℝ)/(100*(units:ℝ)) := by
  unfold height Input.H
  have hu : 0 < (units:ℝ) := by norm_num [units]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,add_div,Finset.sum_div]
  refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun j hj => ?_)
  · unfold Input.W pick
    field_simp
  · have hn := (Finset.mem_erase.mp hj).1
    have hh := single (of_decide_eq_true ht j hn) hc hn hz
    apply le_trans (mul_le_mul_of_nonneg_left hh (by unfold Input.D Input.W pick;positivity))
    unfold Input.D Input.W pick
    rw [Nat.cast_mul,Nat.cast_add]
    exact le_of_eq (by ring)

end Rows

end Wits.Gaussian.V14.Outer
