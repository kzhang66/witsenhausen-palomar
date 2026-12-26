/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPrices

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

theorem g_priority (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (ha : Center (R h) a) (hz : Center (R h) z)
    (hne : z ≠ a) (hG : R h a < 0.16) (hx : |x-a| ≤ 1.60) :
    bid h a x < 0.260 ∧ 0.260 < bid h z x := by
  have h1 := ((accounted hc hb hg a).2.1.trans hG.le)
  obtain ⟨_,hd,hd'⟩ := separation hc hm hb hg ha hz hne
  have hi := abs_sub_le z x a
  rw [abs_sub_comm z x] at hi
  rw [bid,bid,if_pos hG]
  refine ⟨raw_close h1 (abs_nonneg _) hx,?_⟩
  split
  next hZ => exact raw_far (accounted hc hb hg z).1 (by linarith [hd' hG hZ])
  next hZ =>
    have hh := d_far (d_bin (le_of_not_gt hZ)) (show 2.4 ≤ |x-z| by linarith [hd hG])
    linarith only [hh]

theorem d_priority (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (ha : Center (R h) a) (hz : Center (R h) z)
    (hne : z ≠ a) (hD : 0.16 ≤ R h a) (hx : |x-a| ≤ 0.04) :
    bid h a x < 0.35 ∧ 0.35 < bid h z x := by
  obtain ⟨hd,hd',_⟩ := separation hc hm hb hg hz ha (Ne.symm hne)
  have hi := abs_sub_le a x z
  rw [abs_sub_comm a x] at hi
  rw [bid,bid,if_neg (not_lt_of_ge hD)]
  refine ⟨d_near (bin_cap ha.1) (abs_nonneg _) hx,?_⟩
  split
  next hZ =>
    have hu : 3.45 ≤ |x-z| := by linarith [hd' hZ]
    rw [rawG,min_eq_right hu]
    exact lt_trans (by norm_num) (endpoint_row (accounted hc hb hg z).1).1
  next hZ => exact d_far (d_bin (le_of_not_gt hZ)) (by linarith)

def spare (h : ℝ → ℝ) (a z x : ℝ) :=
  if R h a < 0.16 ∧ R h z < 0.16 ∧ |z-a| ≤ 8 then (0.45:ℝ)
    else max (restraint h a x) (restraint h z x)

theorem spare_comm (h : ℝ → ℝ) (a z x : ℝ) : spare h a z x = spare h z a x := by
  rw [spare,spare,abs_sub_comm z a,max_comm]
  split_ifs <;> first | rfl | tauto

theorem spare_bounds (h : ℝ → ℝ) (a z x : ℝ) :
    0.35 ≤ spare h a z x ∧ spare h a z x ≤ 0.45 := by
  unfold spare
  split
  · norm_num
  exact ⟨(restraint_bounds _ _ _).1.trans (le_max_left _ _),
    max_le (restraint_bounds _ _ _).2 (restraint_bounds _ _ _).2⟩

theorem spare_agrees (h : ℝ → ℝ) (haz : a ≤ z) (x : ℝ) :
    spare h a z x = profileResidual h a z x := by
  unfold spare profileResidual
  rw [abs_of_nonneg (sub_nonneg.mpr haz)]

end Wits.Gaussian.Local.Sites
