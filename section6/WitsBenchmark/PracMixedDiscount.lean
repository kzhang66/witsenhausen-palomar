/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracKnotFloor
public import WitsBenchmark.PracGGTable

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

theorem floor_core (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hk : k ∈ Icc a b) (hg : g ∈ Icc a b)
    (h1 : t^2 ≤ l) (h2 : (1-t)^2 ≤ l) :
    ratioMin a b k l*core k t x y ≤ core g t x y := by
  have hp := ha.trans_le hk.1
  have hb := hp.trans_le hk.2
  have hu := (core_pos hx hy hp t).le
  have hd := sub_nonpos.mpr (pow_le_pow_left₀ ha.le hk.1 2)
  have hv (z : ℝ) : dc a k (z^2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg _)) (by norm_num)
  have hh (z : ℝ) (hh : z^2 ≤ l) : dc b k (z^2) ≤ dc b k l :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (sub_nonneg.mpr (pow_le_pow_left₀ hp.le hk.2 2))) (by norm_num)
  apply le_trans _ (core_min hx hy ha hg t)
  have hl := endpoint_core hx hy hp ha (hv t) (hv (1-t))
  rw [endpoint,neg_zero,Real.exp_zero,mul_one] at hl
  exact le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) hu).trans hl)
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) hu).trans
      (endpoint_core hx hy hp hb (hh t h1) (hh (1-t) h2)))

def distanceCap (l r : ℝ) := (max r (1-l))^2

theorem cap_sq (hl : 0 ≤ l) (hr : r ≤ 1) (ht : t ∈ Icc l r) :
    t^2 ≤ distanceCap l r ∧ (1-t)^2 ≤ distanceCap l r := by
  exact ⟨pow_le_pow_left₀ (hl.trans ht.1) (ht.2.trans (le_max_left _ _)) _,
    pow_le_pow_left₀ (sub_nonneg.mpr (ht.2.trans hr))
      ((sub_le_sub_left ht.1 _).trans (le_max_right _ _)) _⟩

theorem mix_cell (hx : 0 < x) (hn : 0 < n)
    (ha : 0 < a) (hk : k ∈ Icc a b) (hg : g ∈ Icc a b)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r)
    (hw : ∀ t ∈ Icc l r, x ≤ ladder (g*t))
    (hi : IntervalIntegrable (bill true g 1 n) volume l r) :
    ratioMin a b k (distanceCap l r)*ordinate k x n l r ≤
    ∫ t in l..r, bill true g 1 n t := by
  let C := ratioMin a b k (distanceCap l r)
  have hp := ha.trans_le hk.1
  have hv : 0 ≤ C := endpoint_nonneg ha.le (hp.le.trans hk.2) hp _
  have h1 := (continuous_core hx hn k).intervalIntegrable (μ:=volume) l r
  have hh (t : ℝ) (ht : t ∈ Icc l r) : C*core k t x n ≤ bill true g 1 n t := by
    obtain ⟨ht1,ht2⟩ := cap_sq hl hr ht
    apply le_trans (floor_core hx hn ha hk hg ht1 ht2)
    simp only [bill,weight,if_true,mul_one,one_mul]
    exact core_weaken (ha.le.trans hg.1) hx.le hn.le (hw t ht) le_rfl _
  have h2 := intervalIntegral.integral_mono_on hlr.le (h1.const_mul C) hi hh
  rw [intervalIntegral.integral_const_mul] at h2
  exact (mul_le_mul_of_nonneg_left (trapezoid hx hn hp.le hlr) hv).trans h2

end Wits.Gaussian.Local.Charge
