/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracLongEdge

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

theorem costs (hx : 0 ≤ x) (hy : 0 ≤ y) (u v : ℝ) :
    harm x y * (v-u)^2 ≤ x*u^2+y*v^2 := by
  by_cases hd : 0 < x+y
  · rw [harm,div_mul_eq_mul_div,div_le_iff₀ hd]
    linarith only [sq_nonneg (x*u+y*v)]
  have hz : x=0 := by linarith
  have hv : y=0 := by linarith
  simp [harm,hz,hv]

theorem harmonic_min (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ t : ℝ, harm x y ≤ x*t^2+y*(1-t)^2 := by
  intro t
  have h0 := costs hx hy (-t) (1-t)
  rw [show 1-t- -t=1 by ring,one_pow,mul_one,neg_sq] at h0
  exact h0

theorem harmonic_get (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ t : ℝ, harm x y = x*t^2+y*(1-t)^2 := by
  by_cases hd : 0 < x+y
  · refine ⟨y/(x+y),?_⟩
    rw [harm];field_simp [hd.ne'];ring
  exact ⟨0,by simp [harm,show x=0 by linarith,show y=0 by linarith]⟩

theorem harmonic_mono (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ u) (hv : y ≤ v) :
    harm x y ≤ harm u v := by
  obtain ⟨t,ht⟩ := harmonic_get (hx.trans hu) (hy.trans hv)
  rw [ht]
  exact (harmonic_min hx hy t).trans (add_le_add (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hv (sq_nonneg _)))

theorem harmonic_add (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r*harm x y+s*harm u v ≤ harm (r*x+s*u) (r*y+s*v) := by
  obtain ⟨t,ht⟩ := harmonic_get (show 0 ≤ r*x+s*u by positivity) (show 0 ≤ r*y+s*v by positivity)
  rw [ht]
  linarith only [mul_le_mul_of_nonneg_left (harmonic_min hx hy t) hr,
    mul_le_mul_of_nonneg_left (harmonic_min hu hv t) hs]

theorem harmonic_scale (x y r : ℝ) : harm (r*x) (r*y) = r*harm x y := by
  by_cases hr : r=0
  · simp [hr,harm]
  unfold harm
  rw [← mul_add]
  by_cases hxy : x+y=0
  · simp [hxy]
  field_simp

end Wits.Gaussian.Local.Charge
