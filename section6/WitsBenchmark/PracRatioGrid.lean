/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracGGAverage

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

def tab (z x y l r : ℝ) := if y=0 then 0 else ordinate z x y l r

theorem tab_cont (hx : 0 < x) (hy : 0 ≤ y) (z : ℝ) :
    Continuous (fun t => core z t x y) := by
  rcases hy.eq_or_lt with h|h
  · simp only [← h,core,harm,zero_mul,mul_zero,zero_div];exact continuous_const
  exact continuous_core hx h _

theorem tab_lower (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hl : l < r) :
    tab z x y l r ≤ ∫ t in l..r, core z t x y := by
  rcases hy.eq_or_lt with h|h
  · simp [← h,tab,core,harm]
  rw [tab,if_neg h.ne']
  exact trapezoid hx h hz hl

theorem Leg.interpolate (F : Leg a b g m n l r) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : w ∈ Icc (0:ℝ) 1)
    (he : F.x=k*x) (he' : F.y=k*((1-w)*u+w*v)*y) (hk : 0 ≤ k)
    (hx : 0 < x) (hy : 0 ≤ y) (hl : l < r) :
    k*((1-w)*(rebate F.D*tab z x (u*y) l r)+w*(rebate F.D*tab z x (v*y) l r)) ≤
      F.exactBill z := by
  let E := rebate F.D
  have h1 := (tab_cont hx (mul_nonneg hu hy) z).intervalIntegrable (μ:=volume) l r
  have h2 := (tab_cont hx (mul_nonneg hv hy) z).intervalIntegrable (μ:=volume) l r
  have h3 := (F.cont z).intervalIntegrable (μ:=volume) l r
  have hh (t : ℝ) : k*((1-w)*(E*core z t x (u*y))+w*(E*core z t x (v*y))) ≤ F.integrand z t := by
    rw [Leg.integrand,he,he']
    exact ratio_price hz hu hv hw hk rfl hx.le hy F.valid t
  have hint := intervalIntegral.integral_mono_on hl.le
    ((((h1.const_mul E).const_mul (1-w)).add ((h2.const_mul E).const_mul w)).const_mul k)
    h3 (fun t _ => hh t)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((h1.const_mul E).const_mul (1-w)) ((h2.const_mul E).const_mul w)] at hint
  simp only [intervalIntegral.integral_const_mul] at hint
  refine le_trans ?_ hint
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (tab_lower hx (mul_nonneg hu hy) hz hl) F.valid) (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (tab_lower hx (mul_nonneg hv hy) hz hl) F.valid) hw.1)) hk

end Wits.Gaussian.Local.Charge
