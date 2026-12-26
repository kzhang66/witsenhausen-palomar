/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatrixQuadratic_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
namespace Signal
variable {w : Window} {v M l a b t : ℝ}
theorem between (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 ≤ b-a) :
    blend t a b ≤ b := by
  unfold blend
  linarith only [mul_nonneg (sub_nonneg.mpr ht.2) ha]

theorem low_interpolation (i : Bool) (x : ℝ) (hl : 0 ≤ l)
    (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 ≤ b-a) (hb : b-a ≤ 0.001) (hu : b ≤ 49.5) :
    blend t (testPrice true (lowWindow i) l x a) (testPrice true (lowWindow i) l x b) ≤
      testPrice true (lowWindow i) l x (blend t a b) + 0.00002995322 := by
  have h := interpolate ht ha hb (low_allowed i ((between ht ha).trans hu)) hl x
  rwa [show (0.001:ℝ)^2/4*factor 13.54 = 0.00002995322 by norm_num [factor]] at h

theorem high_interpolation (i : Bool) (x : ℝ) (hl : 0 ≤ l)
    (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 ≤ b-a) (hb : b-a ≤ 0.001) (hu : b ≤ 59) :
    blend t (testPrice true (highWindow i) l x a) (testPrice true (highWindow i) l x b) ≤
      testPrice true (highWindow i) l x (blend t a b) + 0.000033338012 := by
  have h := interpolate ht ha hb (high_allowed i ((between ht ha).trans hu)) hl x
  rwa [show (0.001:ℝ)^2/4*factor 14.388 = 0.000033338012 by norm_num [factor]] at h

def node (a : ℝ) (n : ℕ) := a + n * (0.001:ℝ)

/-- A cell can end at the upper endpoint. Its coefficient t may equal one. -/
theorem locate {n : ℕ} (hn : 0 < n) (hv : v ∈ Icc a (node a n)) :
    ∃ k : ℕ, k < n ∧ ∃ t ∈ Icc (0:ℝ) 1, v = blend t (node a k) (node a (k+1)) := by
  let r := 1000*(v-a)
  have hr : 0 ≤ r := mul_nonneg (by norm_num) (sub_nonneg.mpr hv.1)
  have hr' : r ≤ n := by unfold r;linarith only [show v ≤ a+n*(0.001:ℝ) from hv.2]
  let k := min ⌊r⌋₊ (n-1)
  have hk : k < n := by unfold k;omega
  have hx : (k:ℝ) ≤ r := (Nat.cast_le.mpr (min_le_left ..)).trans (Nat.floor_le hr)
  have hy : r ≤ (k:ℝ)+1 := by
    by_cases hp : ⌊r⌋₊ ≤ n-1
    · rw [show k = ⌊r⌋₊ from min_eq_left hp]
      exact (Nat.lt_floor_add_one _).le
    have he : n = k+1 := by unfold k;omega
    exact hr'.trans_eq (by exact_mod_cast he)
  refine ⟨k,hk,r-k,⟨sub_nonneg.mpr hx,by linarith only [hy]⟩,?_⟩
  simp only [blend,node,Nat.cast_add,Nat.cast_one,r]
  ring

theorem endpoints {F : ℝ → ℝ} {n : ℕ} {d m : ℝ} (hn : 0 < n)
    (hv : v ∈ Icc a (node a n))
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ∀ u w, 0 ≤ w-u → w-u ≤ 0.001 → w ≤ node a n →
      blend t (F u) (F w) ≤ F (blend t u w) + d)
    (he : ∀ k ≤ n, m+d ≤ F (node a k)) : m ≤ F v := by
  obtain ⟨k,hk,t,ht,rfl⟩ := locate hn hv
  have hh : node a (k+1) - node a k = 0.001 := by simp [node]; ring
  have hu : node a (k+1) ≤ node a n :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by norm_num))
  have hm := hc t ht (node a k) (node a (k+1)) (by rw [hh];norm_num) hh.le hu
  unfold blend at hm ⊢
  linarith only [hm,mul_le_mul_of_nonneg_left (he k hk.le) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (he (k+1) hk) ht.1]
end Signal
end Wits.Gaussian.V14.RayProof
