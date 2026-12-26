/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKMeasure_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11
namespace Ellipse

variable {a b c x y : ℝ}

theorem cell_peak (hab : a ≤ b) :
    ∃ c ∈ Icc a b, (∀ x ∈ Icc a b, |c| ≤ |x|) ∧
    ∀ x ∈ Icc (a-9.5) (b+9.5), |c| ≤ |x|+9.5 := by
  rcases le_or_gt 0 a with ha|ha
  · refine ⟨a,⟨le_rfl,hab⟩,?_,?_⟩
    · intro x hx
      rw [abs_of_nonneg ha]
      exact hx.1.trans (le_abs_self _)
    intro x hx
    rw [abs_of_nonneg ha]
    linarith only [hx.1,le_abs_self x]
  rcases le_or_gt b 0 with hb|hb
  · refine ⟨b,⟨hab,le_rfl⟩,?_,?_⟩
    · intro x hx
      rw [abs_of_nonpos hb]
      linarith only [hx.2,neg_le_abs x]
    intro x hx
    rw [abs_of_nonpos hb]
    linarith only [hx.2,neg_le_abs x]
  refine ⟨0,⟨ha.le,hb.le⟩,fun _ _ => by simp,fun x _ => ?_⟩
  rw [abs_zero]
  positivity

theorem peak_slice (hab : 0.1 ≤ b-a) (hc : c ∈ Icc a b) :
    ∃ l, a ≤ l ∧ l+0.1 ≤ b ∧ ∀ x ∈ Icc l (l+0.1), |x-c| ≤ 0.1 := by
  refine ⟨max a (c-0.1),le_max_left _ _,?_,?_⟩
  · exact add_le_of_le_sub_right (max_le (by linarith only [hab]) (sub_le_sub_right hc.2 _))
  intro x hx
  have hu : max a (c-0.1) ≤ c := max_le hc.1 (by linarith)
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,hu,le_max_right a (c-0.1)]

theorem peak_max (h : |c| ≤ |x|) : sourcePdf x ≤ sourcePdf c := by
  have hh : c^2 ≤ x^2 := sq_le_sq.mpr h
  unfold sourcePdf sourceShape
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hh]))
    (div_nonneg norm_pos.le (by norm_num))

theorem peak_floor (hc : |c| ≤ 50) (hx : |x| ≤ 50) (hd : |x-c| ≤ 0.1) :
    0.8*sourcePdf c < sourcePdf x := by
  have hh : |(x-c)*(x+c)| ≤ 0.1*(50+50) := by
    rw [abs_mul]
    exact mul_le_mul hd ((abs_add_le _ _).trans (add_le_add hx hc)) (abs_nonneg _) (by norm_num)
  have he : 0.8 < Real.exp (-(x^2/50)- -(c^2/50)) := by
    have h₁ : 0.8 < Real.exp (-0.2) := by
      linarith only [Real.add_one_lt_exp (by norm_num : (-0.2:ℝ) ≠ 0)]
    exact h₁.trans_le (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hh).2]))
  have hb := mul_lt_mul_of_pos_right he (sourcePdf_pos c)
  have eq : Real.exp (-(x^2/50)- -(c^2/50)) * sourcePdf c = sourcePdf x := by
    unfold sourcePdf sourceShape
    rw [Real.exp_sub]
    field_simp
  exact hb.trans_eq eq

theorem slice (ha : -50 ≤ a) (hb : b ≤ 50) (hab : 0.1 ≤ b-a) :
    ∃ c ∈ Icc a b, (∀ x ∈ Icc a b, sourcePdf x ≤ sourcePdf c) ∧
      (∀ x ∈ Icc (a-9.5) (b+9.5), |c| ≤ |x|+9.5) ∧
      ∃ l, a ≤ l ∧ l+0.1 ≤ b ∧ ∀ x ∈ Icc l (l+0.1), 0.8*sourcePdf c < sourcePdf x := by
  obtain ⟨c,hc,h₁,h₂⟩ := cell_peak (by linarith only [hab] : a ≤ b)
  obtain ⟨l,hl,hr,hd⟩ := peak_slice hab hc
  refine ⟨c,hc,fun x hx => peak_max (h₁ x hx),h₂,l,hl,hr,?_⟩
  intro x hx
  exact peak_floor (abs_le.mpr ⟨ha.trans hc.1,hc.2.trans hb⟩)
    (abs_le.mpr ⟨ha.trans (hl.trans hx.1),hx.2.trans (hr.trans hb)⟩) (hd x hx)

end Ellipse

end Wits.Gaussian.V14.Phase
