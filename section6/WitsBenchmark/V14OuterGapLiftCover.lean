/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapLiftDebit
public import WitsBenchmark.V14OuterGapLiftCredit

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {l u z t : ℤ} {a : Entry} {d : ℝ} {m : ℝ → ℝ}

def weight (d : ℝ) (m : ℝ → ℝ) (x : ℝ) := gaussianPDFReal 0 1 x*(d-m x)^2

def functional (t : ℤ) (d : ℝ) (m : ℝ → ℝ) (x : ℝ) :=
  if t = 0 then -weight d m x else charge (1000 < t) (q t) d x (m x)

def adverse (t : ℤ) (a : ℝ) := if t = 0 then -a else a

theorem continuous_test (t : ℤ) (d : ℝ) (hc : Continuous m) :
    Continuous (functional t d m) := by
  unfold functional weight charge boosted slope quad gaussianPDFReal
  split_ifs <;> fun_prop

theorem integrated (hl : 0 ≤ l) (ht : 0 ≤ t) (hd : d ∈ Icc (q l) (q u))
    (hc : Continuous m) (hm : ∀ x, Envelope (d+x) (m x)) (hh : check l u t z a = true) :
    (∫ x in q z..q (z+a.len), functional t d m x) ≤
      adverse t (sumAmount (a.price*a.len)) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hh
  have h₀ := (Int.cast_lt (R:=ℝ)).mpr hh.1
  push_cast at h₀
  have ha : q z ≤ q (z+a.len) := by unfold q; push_cast;linarith
  calc
    _ ≤ ∫ _ in q z..q (z+a.len), adverse t (amount a.price) := by
      refine intervalIntegral.integral_mono_on ha
        ((continuous_test _ _ hc).intervalIntegrable _ _) intervalIntegrable_const ?_
      intro x hx
      by_cases he : t = 0
      · rw [if_pos he] at hh
        rw [functional,adverse,if_pos he,if_pos he]
        exact neg_le_neg (credit_ok hd hx (hm x) hh.2)
      · rw [if_neg he] at hh
        rw [functional,adverse,if_neg he,if_neg he]
        exact debit_ok _ hl ht hd hx (hm x) hh.2
    _ = _ := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
      unfold q adverse sumAmount amount
      push_cast
      split <;> ring

theorem admissible (hl : 0 ≤ l) (ht : 0 ≤ t) (hd : d ∈ Icc (q l) (q u))
    (hc : Continuous m) (hm : ∀ x, Envelope (d+x) (m x))
    {L : List Entry} (hh : cover l u t z L = true) :
    (∫ x in q z..5, functional t d m x) ≤ adverse t (sumAmount (total L)) := by
  have hi := continuous_test t d hc
  induction L generalizing z with
  | nil =>
    simp only [cover,beq_iff_eq] at hh
    subst z
    rw [show q 5000 = 5 by norm_num [q]]
    simp [adverse,sumAmount,total]
  | cons a L ih =>
    rw [cover,Bool.and_eq_true] at hh
    rw [←intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable _ (q (z+a.len))) (hi.intervalIntegrable _ _)]
    apply le_trans (add_le_add (integrated hl ht hd hc hm hh.1) (ih hh.2))
    rw [total]
    unfold sumAmount adverse
    push_cast
    exact le_of_eq (by split <;> ring)

end Lift
end Gap

end Wits.Gaussian.V14.Outer
