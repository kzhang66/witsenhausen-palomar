/- Toolchain port of an existing v14 module; statements unchanged. -/
module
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

open Sites
variable {A B : ℕ → ℝ} {N : ℕ}
theorem gap_average (hc : Continuous h) (hD : 0 ≤ D) (hh : ∀ y, |h y| ≤ 2*|y|+D)
    (hg : 4.6 ≤ g) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (ht : Supports 4200 (knot0 g) (knot0 g+0.04) g m n A B)
    (F : ℝ → ℝ) (h1 : F (knot0 g) ≤ ∑ i ∈ Finset.range 4200, A i)
    (h2 : F (knot0 g+0.04) ≤ ∑ i ∈ Finset.range 4200, B i)
    (z : ℝ) :
    (∫ t, F (move (z+g) t-move z t) ∂uniform) ≤
      m*rightPart h z+n*leftPart h (z+g) := by
  obtain ⟨hw,he⟩ := between_knots g
  have ha : 0 < knot0 g := by linarith only [hg,he,hw.2]
  rw [(gap_test _ _ _).2]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left h2 hw.1))
    (gg_table hc hD hh ha rfl hw he hm hn (by decide) ht z)

theorem ratio_price (hg : 0 ≤ g) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : w ∈ Icc (0:ℝ) 1)
    (hm : 0 ≤ m) (hn : n=m*((1-w)*u+w*v)) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hD : 0 ≤ D) (t : ℝ) :
    m*((1-w)*(D*core g t x (u*y))+w*(D*core g t x (v*y))) ≤
      D*core g t (m*x) (n*y) := by
  have hh := core_masses hg hx (mul_nonneg hu hy) hx (mul_nonneg hv hy)
    (sub_nonneg.mpr hw.2) hw.1 t
  rw [show (1-w)*x+w*x=x by ring,show (1-w)*(u*y)+w*(v*y)=((1-w)*u+w*v)*y by ring] at hh
  rw [hn,mul_assoc m _ y,core_scale]
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hm hD)]

theorem interpolated_leg (hg : 0 < g) (hu : 0 < u) (hv : 0 < v) (hw : w ∈ Icc (0:ℝ) 1)
    (hm : 0 < m) (hn : n=m*((1-w)*u+w*v)) (hx : 0 < x) (hy : 0 < y)
    (hD : 0 ≤ D) (hl : l < r) :
    m*((1-w)*(D*ordinate g x (u*y) l r)+w*(D*ordinate g x (v*y) l r)) ≤
      D*∫ t in l..r, core g t (m*x) (n*y) := by
  have hp : 0 < n := by
    rw [hn];apply mul_pos hm
    rcases hw.1.eq_or_lt with h|h
    · rw [← h];simpa using hu
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hw.2) hu.le) (mul_pos h hv)
  have h1 := (continuous_core hx (mul_pos hu hy) g).intervalIntegrable (μ:=volume) l r
  have h2 := (continuous_core hx (mul_pos hv hy) g).intervalIntegrable (μ:=volume) l r
  have h3 := (continuous_core (mul_pos hm hx) (mul_pos hp hy) g).intervalIntegrable (μ:=volume) l r
  have hh := intervalIntegral.integral_mono_on hl.le
    ((((h1.const_mul D).const_mul (1-w)).add ((h2.const_mul D).const_mul w)).const_mul m)
    (h3.const_mul D) (fun t _ => ratio_price hg.le hu.le hv.le hw hm.le hn hx.le hy.le hD t)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((h1.const_mul D).const_mul (1-w)) ((h2.const_mul D).const_mul w)] at hh
  simp only [intervalIntegral.integral_const_mul] at hh
  refine le_trans ?_ hh
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (trapezoid hx (mul_pos hu hy) hg.le hl) hD)
      (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (trapezoid hx (mul_pos hv hy) hg.le hl) hD)
      hw.1)) hm.le

end Wits.Gaussian.Local.Charge
