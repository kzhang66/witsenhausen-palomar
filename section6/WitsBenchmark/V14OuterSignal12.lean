/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterLift12
public import WitsBenchmark.V14OuterSide12
public import WitsBenchmark.V14OuterFamily13

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Twelve

def piecewise (n : Panel) (c : Cut → ℝ) (x y : ℝ) :=
  ∑ i : Cell, (Ioc (c i.castSucc) (c i.succ)).indicator
    (fun z => localPoly x i z + shift n c x i) y

def interval (n : Panel) (c : Cut → ℝ) (x : ℝ) (l h : Cell → ℝ) (i : Cell) :
    Window :=
  ⟨Arc.value i x + shift n c x i - envelope i,
    Arc.value i x + shift n c x i + envelope i,l i,h i⟩

theorem trial_measurable (n : Panel) (c : Cut → ℝ) (x : ℝ) :
    Measurable (piecewise n c x) := by
  apply Finset.measurable_sum
  intro i _
  apply Measurable.indicator _ measurableSet_Ioc
  apply Measurable.add _ measurable_const
  exact (Thirteen.trial_cont (Arc.cells i) x).measurable.comp (by fun_prop)

variable {c : Cut → ℝ} {x : ℝ} {l h : Cell → ℝ} {p : Parameters} {T : ℝ → ℝ}
    {f : Frame} {s : Bool} {n : Panel}

theorem piecewise_eq (hc : Cuts f c) {i : Cell} {y : ℝ} (hy : y ∈ Ioc (c i.castSucc) (c i.succ)) :
    piecewise n c x y = localPoly x i y + shift n c x i := by
  have hm : Monotone c := Fin.monotone_iff_le_succ.mpr fun j => (hc.sep j).le
  unfold piecewise
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),indicator_of_mem hy]
  intro j _ hji
  apply Set.indicator_of_notMem
  intro h
  rcases lt_or_gt_of_ne hji with hlt|hlt
  · have he : c j.succ ≤ c i.castSucc := hm (show j.val+1 ≤ i.val from hlt)
    exact not_le_of_gt hy.1 (h.2.trans he)
  · have he : c i.succ ≤ c j.castSucc := hm (show i.val+1 ≤ j.val from hlt)
    exact not_le_of_gt h.1 (hy.2.trans he)

theorem first_gap (ht : |x| ≤ phaseA.value) (hs : Side s x) (hf : PhaseTests s f)
    (hc : Moved c x) (n : Panel) (k : Edge) :
    pick (f.gaps k) ≤ (interval n c x l h k.succ).l₀ - (interval n c x l h k.castSucc).h₀ := by
  have he : envelope k.succ = 0.155 := if_neg (by
    intro hk
    have hh := congrArg Fin.val hk
    change k.val+1 = 0 at hh
    omega)
  have hh : envelope k.castSucc ≤ 0.196 := by unfold envelope;split <;> norm_num
  have hd : (96:ℝ) ≤ (debit k:ℝ) := by unfold debit;split <;> norm_num
  simp only [interval,he]
  linarith only [clearance ht hs hf k,hd,hh,
    (abs_lt.mp (moved_shift hc n k.succ)).1,(abs_lt.mp (moved_shift hc n k.castSucc)).2]

theorem narrow (n : Panel) (hc : Candidate p c x l h T) (i : Cell) :
    (interval n c x l h i).short 0.42 := by
  refine ⟨?_,hc.width i⟩
  have he : envelope i ≤ 0.196 := by unfold envelope;split <;> norm_num
  simp only [interval]
  linarith only [he]

end Rows.Twelve

end Wits.Gaussian.V14.Outer
