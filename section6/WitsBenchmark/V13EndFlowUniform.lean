/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowMajor

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem slab_norm {c : Cell} {g : ℝ → ℝ → ℝ} {D : ℝ}
    (hl : left c t < right c t) (hw : |right c t-left c t| ≤ R) (hd : 0 ≤ D)
    (hg : ∀ x ∈ Icc (left c t) (right c t), ‖g t x‖ ≤ D) :
    ‖slab c g t‖ ≤ D*R := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw hd)
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  exact hg x (by simpa only [uIcc_of_le hl.le] using uIoc_subset_uIcc hx)

omit [Fintype ι] in
theorem both_bounds (h : Window C f R t) (i : ι) {b : ℝ} (hb : |b| ≤ R) (y : ℝ) :
    ‖slab (C i) (loss (C i) f y b) t‖ ≤ cap R y*R ∧
    ‖slab (C i) (force (C i) f y b) t + traceTerm (C i) (loss (C i) f y b) t‖ ≤
      cap R y*R*3 := by
  have mm := cap_nonneg h.large y
  have h₁ := left_mem_Icc.mpr (h.ordered i).le
  have h₂ := right_mem_Icc.mpr (h.ordered i).le
  have hf (x) (hx : x ∈ Icc (left (C i) t) (right (C i) t)) :=
    point_cap h.large (h.bound i x hx) hb y
  obtain ⟨_,hl,hr,hw,_⟩ := size_fields (h.bound i _ h₁)
  refine ⟨slab_norm (h.ordered i) hw mm (fun x hx => (hf x hx).1),?_⟩
  have he (v w : ℝ) (hv : |v| ≤ R) (hw' : ‖w‖ ≤ cap R y) : ‖v*w‖ ≤ cap R y*R := by
    rw [mul_comm,norm_mul,Real.norm_eq_abs v]
    exact mul_le_mul hw' hv (abs_nonneg _) mm
  have ha := he _ _ hl (hf _ h₁).1
  have hh := he _ _ hr (hf _ h₂).1
  have ht := slab_norm (g:=force (C i) f y b) (h.ordered i) hw mm
    (fun x hx => (hf x hx).2)
  rw [traceTerm]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ht ((norm_sub_le _ _).trans (add_le_add hh ha))).trans_eq ?_
  ring

theorem risk_caps [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (h : Window C f R t) (y : ℝ) :
    ‖best C f t y‖ ≤ (Fintype.card ι:ℝ) * (cap R y*R) ∧
    ‖bestChange C f t y‖ ≤ (Fintype.card ι:ℝ) * (cap R y*R*3) := by
  have hh (i) := both_bounds h i (receiver_bound hf hp h y) y
  constructor
  · unfold best square
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hh i).1)
  · unfold bestChange slopeSquare
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hh i).2)

end Wits.Gaussian.V13.Flow
