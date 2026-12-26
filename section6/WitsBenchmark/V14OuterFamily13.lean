/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterMove13
public import WitsBenchmark.V14OuterWindows13
public import WitsBenchmark.V13EndPathSquare_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Thirteen

def free (i : Fin 11) : Cut := if i.val < 6 then ⟨i.val+1,by omega⟩ else ⟨i.val+2,by omega⟩

def shift (c a : Cut → ℝ) := Lift.shift (fun i => c (free i)-a (free i))

theorem shift_cap : ∀ i, displacement (free i) = 10*(Lift.cap i:ℤ) := by decide +kernel
theorem shift_step {c a : Cut → ℝ} (h : Moved c a) (i : Fin 12) :
    |shift c a i.succ-shift c a i.castSucc| < 0.29 := by
  apply Lift.shift_diff
  intro j
  apply (h.2.2 (free j)).trans
  rw [coord,shift_cap]
  push_cast
  exact le_of_eq (by ring)

theorem move_cap : ∀ i, displacement i ≤ 450 := by decide +kernel
theorem move_limit {c a : Cut → ℝ} (h : Moved c a) (i : Cut) : |c i-a i| ≤ 0.45 := by
  apply (h.2.2 i).trans
  have hh : (displacement i:ℝ) ≤ 450 := by exact_mod_cast move_cap i
  unfold coord
  linarith

def localPoly (P : Cell → Polynomial) (t : ℝ) (a : Cut → ℝ) (i : Cell) (x : ℝ) :=
  trial (P i) t (2*(x-a i.castSucc)/(a i.succ-a i.castSucc)-1)

def piecewise (P : Cell → Polynomial) (t : ℝ) (a c : Cut → ℝ) (x : ℝ) :=
  ∑ i : Cell, (Ioc (c i.castSucc) (c i.succ)).indicator
    (fun y => localPoly P t a i y + shift c a i) x

variable {P : Cell → Polynomial} {t : ℝ} {a c : Cut → ℝ}

theorem cheb_cont (n : ℕ) : Continuous (cheb n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_id
  | more n ih ik =>
    rw [show cheb (n+2) = fun x => 2*x*cheb (n+1) x-cheb n x from funext (recur n)]
    fun_prop

theorem trial_cont (C : Polynomial) (t : ℝ) : Continuous (trial C t) := by
  suffices h : ∀ k, Continuous (fun z => evaluate z (evaluate t ordinate 0) k C) from h 0
  induction C with
  | nil => exact fun _ => continuous_const
  | cons c C ih => exact fun k => ((cheb_cont k).mul continuous_const).add (ih (k+1))

theorem trial_measurable (P : Cell → Polynomial) (t : ℝ) (a c : Cut → ℝ) :
    Measurable (piecewise P t a c) := by
  apply Finset.measurable_sum
  intro i _
  apply Measurable.indicator _ measurableSet_Ioc
  apply Measurable.add _ measurable_const
  exact (trial_cont (P i) t).measurable.comp (by fun_prop)

theorem piecewise_eq (hc : Cuts c) {i : Cell} {x : ℝ} (hx : x ∈ Ioc (c i.castSucc) (c i.succ)) :
    piecewise P t a c x = localPoly P t a i x + shift c a i := by
  have hm : Monotone c := Fin.monotone_iff_le_succ.mpr fun j => by linarith [cell_length hc j]
  unfold piecewise
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),indicator_of_mem hx]
  intro j _ hji
  apply indicator_of_notMem
  intro h
  rcases lt_or_gt_of_ne hji with hlt|hlt
  · have he : c j.succ ≤ c i.castSucc := hm (show j.val+1 ≤ i.val from hlt)
    exact not_le_of_gt hx.1 (h.2.trans he)
  · have he : c i.succ ≤ c j.castSucc := hm (show i.val+1 ≤ j.val from hlt)
    exact not_le_of_gt h.1 (hx.2.trans he)

def centers (P : Cell → Polynomial) (t : ℝ) (i : Cell) := center (P i) t

structure Family (P : Cell → Polynomial) (t : ℝ) (a : Cut → ℝ) : Prop where
  cuts : ∀ c, Moved c a → Cuts c
  lengths : ∀ i : Cell, 6.58 < a i.succ-a i.castSucc
  deviation : ∀ (i : Cell) (z : ℝ), |z| ≤ cellB.value →
    |trial (P i) t z - centers P t i| < 0.17
  gaps : ∀ k : Fin 12, 2 ≤ k.val → k.val ≤ 9 →
    pick (adjacent k) + 1.14 < centers P t k.succ - centers P t k.castSucc
  outer : (8.65 < centers P t 1 - centers P t 0 ∧ 8.65 < centers P t 12 - centers P t 11) ∧
    (8.07 < centers P t 2 - centers P t 1 ∧ 8.07 < centers P t 11 - centers P t 10)
  synthetic : 12.73 < a 2 - centers P t 0 ∧ 12.73 < centers P t 12 - a 11

theorem trial_fit (h : Family P t a) (hc : Moved c a) {i : Cell} {x : ℝ}
    (hx : x ∈ Ioc (c i.castSucc) (c i.succ)) :
    |piecewise P t a c x - (centers P t i + shift c a i)| < 0.17 := by
  rw [piecewise_eq (h.cuts c hc) hx,add_sub_add_right_eq_sub]
  apply h.deviation
  have hp := h.lengths i
  rw [show 2*(x-a i.castSucc)/(a i.succ-a i.castSucc)-1 =
      (2*x-a i.succ-a i.castSucc)/(a i.succ-a i.castSucc) by
    have hi : 0 < a i.succ-a i.castSucc := by linarith
    field_simp
    ring]
  exact cell13 hp (by linarith [hx.1,(abs_le.mp (move_limit hc i.castSucc)).1])
    (by linarith [hx.2,(abs_le.mp (move_limit hc i.succ)).2])

end Rows.Thirteen

end Wits.Gaussian.V14.Outer
