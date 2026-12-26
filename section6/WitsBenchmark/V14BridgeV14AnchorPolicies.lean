/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeV14AnchorIntegers

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Link
open Parameters Search Reference V13 V13.FixedPath V13.Flow
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

open Rule
theorem basis (hz : x ∈ Icc (-1:ℝ) 1) (j : ℕ) :
    FixedPath.cheb j x = Real.cos (j*Real.arccos x) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [FixedPath.cheb]
  | one => simp [FixedPath.cheb,Real.cos_arccos hz.1 hz.2]
  | more j h₁ h₂ => rw [FixedPath.recur,h₁,h₂,←Rule.cos_rec,Real.cos_arccos hz.1 hz.2]

theorem list_sum (n m : ℕ) (f : Fin n → ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    Reference.cheb m (List.ofFn f) x = ∑ j, f j * FixedPath.cheb (m+j.val) x := by
  induction n generalizing m with
  | zero => simp [Reference.cheb]
  | succ n ih =>
    rw [List.ofFn_succ,Reference.cheb,Fin.sum_univ_succ,ih]
    simp only [Function.comp_apply,Fin.val_zero,Nat.add_zero,Fin.val_succ]
    rw [←basis hx]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show m+1+j.val=m+(j.val+1) by omega]

theorem mem_anchor (i : Fin 13) : Rule.atIndex i.val ∈ cellsD := by
  have hn : i.val < arcRows.length := by rw [arc_data.2.2.1];exact i.isLt
  rw [Rule.atIndex,List.getElem?_eq_getElem hn,Option.getD_some]
  exact List.mem_map_of_mem (List.getElem_mem hn)

theorem policy_agree (i : Fin 13)
    (hx : x ∈ Ioo (phaseCut pinned i.castSucc) (phaseCut pinned i.succ)) :
    realSignal pinned i x = anchorSignal x := by
  obtain ⟨hl,hr,ha⟩ := same_rows i
  have hm := anchor_match _ (mem_anchor i) (show x ∈ Ioo (Rule.atIndex i.val).1
      (Rule.atIndex i.val).2.1 from by rwa [hl,hr])
  have hp := sub_pos.mpr (lt_trans hx.1 hx.2)
  rw [hm,branch,hl,hr,ha]
  let a := phaseCut pinned i.castSucc
  let b := phaseCut pinned i.succ
  have he : localZ pinned i x = (2*x-a-b)/(b-a) := by
    unfold localZ phaseLength a b
    field_simp
    ring
  have hz : (2*x-a-b)/(b-a) ∈ Icc (-1:ℝ) 1 := by
    unfold a b
    rw [mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith only [hx.1,hx.2]
  rw [realSignal,cellSeries,he,list_sum _ _ _ hz]
  simp only [Nat.zero_add]

end Wits.Gaussian.V14.Link
