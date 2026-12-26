/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTwoPointCap
public import WitsBenchmark.PracDenPair_M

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

def rebate (L : ℝ) := 1-L^2*0.04^2/8

theorem discount_one (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : b=a+0.04) (hw : w ∈ Icc (0:ℝ) 1)
    (he : g=(1-w)*a+w*b) (ht : limit a b t ≤ d) :
    rebate d*((1-w)*core a t x y+w*core b t x y) ≤ core g t x y := by
  have hs : a ≤ b := by linarith only [hb]
  have hv : 0 < g := by linarith only [mul_nonneg hw.1 (sub_nonneg.mpr hs),he,ha]
  have hl := slope_cell hx hy ha (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs t
  rw [show b-a=0.04 by linarith only [hb]] at hl
  have hh := tilted_discount (core_pos hx hy ha t) (core_pos hx hy (ha.trans_le hs) t)
    (core_pos hx hy hv t) hw (hl.trans (mul_le_mul_of_nonneg_right ht (by norm_num)))
    (log_interpolate hx hy ha (ha.trans_le hs) hw he t)
  rw [mul_pow] at hh
  exact hh

theorem discount_all (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 < a) (hb : b=a+0.04) (hw : w ∈ Icc (0:ℝ) 1)
    (he : g=(1-w)*a+w*b) (ht : limit a b t ≤ d) :
    rebate d*((1-w)*core a t x y+w*core b t x y) ≤ core g t x y := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,core,harm]
  rcases hy.eq_or_lt with h'|h'
  · simp [← h',core,harm]
  exact discount_one h h' ha hb hw he ht

theorem rebate_decreases (hd : 0 ≤ d) (he : d ≤ e) : rebate e ≤ rebate d := by
  unfold rebate
  linarith only [pow_le_pow_left₀ hd he 2]

theorem knot_lower (ha : 0 < a) (hxy : 0 ≤ x ∧ 0 ≤ y)
    (h1 : x ≤ u) (h2 : y ≤ v) (hd : 0 ≤ d) (he : d ≤ e) (t : ℝ) :
    rebate e*core a t x y ≤ max (rebate d) 0 * core a t u v := by
  have hh := (rebate_decreases hd he).trans (le_max_left _ 0)
  exact (mul_le_mul_of_nonneg_right hh (core_nonneg ha.le hxy.1 hxy.2 t)).trans
    (mul_le_mul_of_nonneg_left (core_weaken ha.le hxy.1 hxy.2 h1 h2 t) (le_max_right _ _))

theorem frozen_bound (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 < a) (hb : b=a+0.04) (hw : w ∈ Icc (0:ℝ) 1)
    (he : g=(1-w)*a+w*b) (ht : limit a b t ≤ d)
    (h1 : u ≤ rebate d*core a t x y) (h2 : v ≤ rebate d*core b t x y) :
    (1-w)*u+w*v ≤ core g t x y := by
  have hh := discount_all hx hy ha hb hw he ht
  linarith only [hh,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hw.2),
    mul_le_mul_of_nonneg_left h2 hw.1]

end Wits.Gaussian.Local.Charge
