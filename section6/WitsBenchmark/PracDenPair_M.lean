/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracLogCore

@[expose] public section

/-! ### PracDenPair -/
section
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

theorem convex_exp_sq (hw : w ∈ Icc (0:ℝ) 1) (g u v : ℝ) :
    exp (g^2*((1-w)*u+w*v)^2/2) ≤ (1-w)*exp (g^2*u^2/2)+w*exp (g^2*v^2/2) := by
  have h1 := log_average (sub_nonneg.mpr hw.2) hw.1 (by ring) (g^2*u^2/2) (g^2*v^2/2)
  have hp : 0 < (1-w)*exp (g^2*u^2/2)+w*exp (g^2*v^2/2) := by
    rcases hw.1.eq_or_lt with h|h
    · rw [← h];simpa using Real.exp_pos (g^2*u^2/2)
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hw.2) (Real.exp_pos _).le)
      (mul_pos h (Real.exp_pos _))
  rw [← Real.le_log_iff_exp_le hp]
  have h2 := mul_nonneg (mul_nonneg (sq_nonneg g) (sq_nonneg (u-v)))
    (mul_nonneg hw.1 (sub_nonneg.mpr hw.2))
  linarith only [h1,h2]

theorem den_convex (hx : 0 < x) (hy : 0 < y) (hw : w ∈ Icc (0:ℝ) 1) (g u v : ℝ) :
    den g ((1-w)*u+w*v) x y ≤ (1-w)*den g u x y + w*den g v x y := by
  have h1 := div_le_div_of_nonneg_right (convex_exp_sq hw g u v) hx.le
  have h2 := div_le_div_of_nonneg_right (convex_exp_sq hw g (1-u) (1-v)) hy.le
  rw [show (1-w)*(1-u)+w*(1-v) = 1-((1-w)*u+w*v) by ring] at h2
  exact (add_le_add h1 h2).trans (le_of_eq (by unfold den;ring))

theorem den_pair (hx : 0 < x) (hy : 0 < y) (hab : a < b)
    (ht : t ∈ Icc a b) (g : ℝ) :
    den g t x y + den g (a+b-t) x y ≤ den g a x y + den g b x y := by
  let w := (t-a)/(b-a)
  have he := sub_pos.mpr hab
  have hw : w ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr ht.1) he.le,
    (div_le_one he).mpr (sub_le_sub_right ht.2 _)⟩
  have h1 := den_convex hx hy hw g a b
  have h2 := den_convex hx hy hw g b a
  rw [show (1-w)*a+w*b = t by unfold w;field_simp;ring] at h1
  rw [show (1-w)*b+w*a = a+b-t by unfold w;field_simp;ring] at h2
  linarith only [h1,h2]

theorem reciprocal_bound (hu : 0 < u) (hv : 0 < v) (hw : u+v ≤ w) :
    4/w ≤ 1/u+1/v := by
  refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (add_pos hu hv) hw).trans ?_
  rw [show 1/u+1/v = (v+u)/(u*v) by field_simp,div_le_div_iff₀ (add_pos hu hv) (mul_pos hu hv)]
  linarith only [sq_nonneg (u-v)]

end Wits.Gaussian.Local.Charge
end
end

/-! ### PracLogSlope -/
section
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

open Real (log)
def limit (a b t : ℝ) := max (3/a) (b*(max t (1-t))^2-3/b)

theorem supporting_bounds (hx : 0 < x) (hy : 0 < y) (ha : 0 < a)
    (hg : g ∈ Icc a b) (t : ℝ) : |slope g t x y| ≤ limit a b t := by
  have hp := ha.trans_le hg.1
  have hm := shape_limit hx hy g t
  have h1 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) ha hg.1
  have h2 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) hp hg.2
  rw [slope,limit,abs_le]
  constructor
  · exact neg_le.mpr (le_max_of_le_right (by linarith only [h2,mul_le_mul hg.2 hm.2 hm.1 (hp.le.trans hg.2)]))
  exact le_max_of_le_left (by linarith only [h1,mul_nonneg hp.le hm.1])

theorem slope_cell (hx : 0 < x) (hy : 0 < y) (ha : 0 < a)
    (hs : s ∈ Icc a b) (hg : g ∈ Icc a b) (hsg : s ≤ g) (t : ℝ) :
    |log (core g t x y)-log (core s t x y)| ≤ limit a b t*(g-s) := by
  have h1 := abs_le.mp (supporting_bounds hx hy ha hs t)
  have h2 := abs_le.mp (supporting_bounds hx hy ha hg t)
  have ht := ha.trans_le hs.1
  have hu := ha.trans_le hg.1
  rw [abs_le]
  exact ⟨by linarith only [support_log hx hy hu ht t,
    mul_le_mul_of_nonneg_right h2.1 (sub_nonneg.mpr hsg)],
    by linarith only [support_log hx hy ht hu t,
    mul_le_mul_of_nonneg_right h1.2 (sub_nonneg.mpr hsg)]⟩

theorem log_interpolate (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b)
    (hw : w ∈ Icc (0:ℝ) 1) (he : g = (1-w)*a+w*b) (t : ℝ) :
    (1-w)*log (core a t x y)+w*log (core b t x y) ≤ log (core g t x y) := by
  have hg : 0 < g := by
    rcases hw.1.eq_or_lt with h|h
    · rw [he,← h];simpa using ha
    rw [he];exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hw.2) ha.le) (mul_pos h hb)
  have h1 := mul_le_mul_of_nonneg_left (support_log hx hy hg ha t) (sub_nonneg.mpr hw.2)
  have h2 := mul_le_mul_of_nonneg_left (support_log hx hy hg hb t) hw.1
  have h3 : slope g t x y*g = slope g t x y*((1-w)*a+w*b) := congrArg _ he
  linarith only [h1,h2,h3]

end Wits.Gaussian.Local.Charge
end
end
