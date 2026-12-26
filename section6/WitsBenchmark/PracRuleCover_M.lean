/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracRulePartition

@[expose] public section

/-! ### PracRuleCover -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem right_partition : Covers 0 70.5 pieces := by
  rw [show (0:ℝ)=pc0.1 by norm_num [pc0],show (70.5:ℝ)=pc8.2.1 by norm_num [pc8]]
  exact Covers.put valid_ref0 (
    Covers.put valid_ref1 (
    Covers.put valid_ref2 (
    Covers.put valid_ref3 (
    Covers.put valid_ref4 (
    Covers.put valid_ref5 (
    Covers.put valid_ref6 (
    Covers.put valid_ref7 (
    Covers.put valid_ref8 (Covers.empty _)))))))))

theorem backwards {cs : List Piece} (h : Covers a b cs) :
    Covers (-b) (-a) (cs.map negative).reverse := by
  induction h with
  | empty => exact Covers.empty _
  | put hc _ ih =>
    rw [List.map_cons,List.reverse_cons]
    exact covers_join ih (Covers.put (negative_ok hc) (Covers.empty _))

theorem ref_partition : Covers (-70.5) 70.5 (doubled pieces) := by
  have he := backwards right_partition
  rw [neg_zero] at he
  exact covers_join he right_partition

theorem ref_match : Matches I94 (doubled pieces) := by
  intro c hc x hx
  rw [doubled,List.mem_append,List.mem_reverse,List.mem_map] at hc
  have hh := matches_choose right_partition tail
  rcases hc with ⟨d,hd,rfl⟩ | h
  · obtain ⟨hl,_,h1⟩ := fits_in right_partition hd
    change x ∈ Ioo (-d.2.1) (-d.1) at hx
    have hn : x < 0 := by linarith [hx.2]
    have hs : -x ∈ Ioo d.1 d.2.1 := by constructor <;> linarith [hx.1,hx.2]
    have hm := mirror_branch h1 (Ioo_subset_Icc_self hs)
    rw [neg_neg] at hm
    rw [I94,odd,if_neg hn.ne,if_neg (not_lt.mpr hn.le),hh _ hd hs,hm]
  have hp : 0 < x := lt_of_le_of_lt (fits_in right_partition h).1 hx.1
  rw [I94,odd,if_neg hp.ne',if_pos hp,hh _ h hx]

theorem reference_inside (hx : x ∈ Ioo (-70.5:ℝ) 70.5) (hne : x ≠ 0) :
    |I94 x| < 65 := by
  have inside {cs : List Piece} {a b x : ℝ} (h : Covers a b cs) (hx : x ∈ Ico a b) :
      |choose tail cs x| < 65 := by
    induction h with
    | empty => exact False.elim (not_lt.mpr hx.1 hx.2)
    | @put b c cs hc _ ih =>
      rw [choose]
      split
      · exact small_real hc.2.2.2 _
      next hh => exact ih ⟨le_of_not_gt hh,hx.2⟩
  rw [I94,odd,if_neg hne]
  split
  next ht => exact inside right_partition ⟨ht.le,hx.2⟩
  next ht =>
    rw [abs_neg]
    exact inside right_partition ⟨by linarith,by linarith [hx.1]⟩

end Wits.Gaussian.Reference.Rule
end
end

/-! ### PracRuleMarch -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

set_option maxRecDepth 19000
set_option maxHeartbeats 11000000

theorem arc_chain : Covers (-49.4) 49.4 cellsD := by
  have h := all_anchor.2
  have ht : cellsD = [atIndex 0,atIndex 1,atIndex 2,atIndex 3,atIndex 4,atIndex 5,atIndex 6,atIndex 7,atIndex 8,atIndex 9,atIndex 10,atIndex 11,atIndex 12] := by rfl
  rw [ht] at h ⊢
  have h0 : -49.4 = (atIndex 0).1 := anchor_range.1.symm
  have h1 : 49.4 = (atIndex 12).2.1 := anchor_range.2.2.symm
  rw [h0,h1]
  refine Covers.put (h (atIndex 0) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 1) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 2) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 3) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 4) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 5) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 6) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 7) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 8) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 9) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 10) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 11) (by simp only [List.mem_cons];tauto)) ?_
  refine Covers.put (h (atIndex 12) (by simp only [List.mem_cons];tauto)) ?_
  exact Covers.empty _

def anchorSignal := choose 0 cellsD

theorem anchor_match : Matches anchorSignal cellsD := matches_choose arc_chain _

end Wits.Gaussian.Reference.Rule
end
end
