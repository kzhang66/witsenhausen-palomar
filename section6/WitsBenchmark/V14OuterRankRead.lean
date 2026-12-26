/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterRankAdvance_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Ranking
def checked (k n : ℕ) : List Entry → Bool
  | [] => decide (k = n)
  | x::xs => decide (x.index = k) && tested x && progress x && checked (k+1) n xs

variable {a b c i : ℕ} {xs ys : List Entry} {x : State}

theorem join (ha : checked a b xs = true) (hb : checked b c ys = true) :
    checked a c (xs ++ ys) = true := by
  induction xs generalizing a with
  | nil =>
    simp only [checked,decide_eq_true_eq] at ha
    subst a
    exact hb
  | cons e es ih =>
    simp only [checked,Bool.and_eq_true] at ha
    simp only [List.cons_append,checked,Bool.and_eq_true]
    exact ⟨ha.1,ih ha.2⟩

theorem contiguous (ha : checked a b xs = true) (hl : a ≤ i) (hr : i < b) :
    ∃ r ∈ xs, r.index = i := by
  induction xs generalizing a with
  | nil =>
    simp only [checked,decide_eq_true_eq] at ha
    omega
  | cons e es ih =>
    simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ha
    by_cases he : i = a
    · exact ⟨e,by simp,ha.1.1.1.trans he.symm⟩
    obtain ⟨r,hm,hj⟩ := ih ha.2 (by omega)
    exact ⟨r,List.mem_cons_of_mem e hm,hj⟩

theorem size (ha : checked a b xs = true) : a+xs.length=b := by
  induction xs generalizing a with
  | nil => simpa only [checked,decide_eq_true_eq,List.length_nil,add_zero] using ha
  | cons e es ih =>
    simp only [checked,Bool.and_eq_true] at ha
    rw [List.length_cons]
    have he := ih ha.2
    omega

theorem projection (ha : checked a b xs = true) (hx : ∃ r ∈ xs, r.covers x) :
    Placed x ∧ Improved x := by
  induction xs generalizing a with
  | nil => simp at hx
  | cons e es ih =>
    simp only [checked,Bool.and_eq_true] at ha
    obtain ⟨r,hr,ht⟩ := hx
    rcases List.mem_cons.mp hr with rfl|he
    · exact ⟨⟨_,ht,ha.1.1.2⟩,improved ht ha.1.2⟩
    exact ih ha.2 ⟨r,he,ht⟩
end Ranking

end Wits.Gaussian.V14.Outer
