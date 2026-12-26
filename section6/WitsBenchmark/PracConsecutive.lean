/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracAllocation

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

theorem takes_close (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (ha : Center (R h) a) (hz : Center (R h) z)
    (hne : z ≠ a) (hx : |x-a| ≤ if R h a < 0.16 then (1.60:ℝ) else 0.04) :
    takes h a z x := by
  have ht : bid h a x < 0.35 ∧ bid h a x < bid h z x := by
    split at hx
    next hG =>
      obtain ⟨hu,hv⟩ := g_priority hc hm hb hg ha hz hne hG hx
      exact ⟨hu.trans (by norm_num),hu.trans hv⟩
    next hD =>
      obtain ⟨hu,hv⟩ := d_priority hc hm hb hg ha hz hne (le_of_not_gt hD) hx
      exact ⟨hu,hu.trans hv⟩
  exact ⟨ht.1.le.trans (spare_bounds _ _ _ _).1,ht.2.le,.inr ht.2⟩

theorem takes_distance (hw : 0 ≤ balance h a) (hG : R h a < 0.16)
    (hx : takes h a z x) : |x-a| < 3.45 :=
  g_distance hw hG (hx.1.trans (spare_bounds _ _ _ _).2)

theorem inside_strict (hy : y ∈ uIcc a x) (hne : y ≠ x) : |y-a| < |x-a| := by
  rw [mem_uIcc] at hy
  rcases hy with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h.1),abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
    exact sub_lt_sub_right (lt_of_le_of_ne h.2 hne) _
  rw [abs_of_nonpos (sub_nonpos.mpr h.2),abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
  exact neg_lt_neg (sub_lt_sub_right (lt_of_le_of_ne h.1 (Ne.symm hne)) _)

theorem consecutive (hw : 0 ≤ balance h a) (hw' : 0 ≤ balance h z) (hG : R h a < 0.16)
    (hz : Center (R h) z) (hx : takes h a z x) (hi : x ∈ uIcc a z) (hy : y ∈ uIcc a x) :
    takes h a z y := by
  by_cases he : y=x
  · rwa [he]
  have h1 := g_strict hw hG (hx.1.trans (spare_bounds _ _ _ _).2) (inside_strict hy he)
  have h2 := h1.trans_le (hx.2.1.trans (raw_order hw' hz (opp_geometry hi hy)))
  exact ⟨h1.le.trans (hx.1.trans (spare_decreasing hG (takes_distance hw hG hx).le hy z)),
    h2.le,.inr h2⟩

theorem ray_consecutive (hw : 0 ≤ balance h a) (hG : R h a < 0.16)
    (hx : bid h a x ≤ restraint h a x) (hy : y ∈ uIcc a x) :
    bid h a y ≤ restraint h a y := by
  by_cases he : y=x
  · rwa [he]
  exact (g_strict hw hG (hx.trans (restraint_bounds _ _ _).2) (inside_strict hy he)).le.trans
    (hx.trans (guard_order h hy))

theorem ray_near (hw : balance h a ≤ R h a) (ha : Center (R h) a)
    (hx : |x-a| ≤ if R h a < 0.16 then (1.60:ℝ) else 0.04) :
    bid h a x ≤ restraint h a x := by
  refine le_trans ?_ (restraint_bounds _ _ _).1
  rw [bid]
  split at hx
  next hG =>
    rw [if_pos hG]
    exact (raw_close (hw.trans hG.le) (abs_nonneg _) hx).le.trans (by norm_num)
  next hD =>
    rw [if_neg hD]
    exact (d_near (bin_cap ha.1) (abs_nonneg _) hx).le

end Wits.Gaussian.Local.Sites
