/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapPosterior

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

variable {p : Parameters} {s r g G b v u z d : ℝ} {T : ℝ → ℝ}

structure Spread (p : Parameters) (T : ℝ → ℝ) (s r v d : ℝ) : Prop where
  measurable : Measurable T
  finite : Integrable (fun x => T x ^ 2) p.source
  ordered : s ≤ r
  ranges : ∀ᵐ x ∂p.source, (x ≤ r → d ≤ v-T x) ∧
    (s < x → x ≤ r → v-T x ≤ d+0.42) ∧ (r < x → v-T x ≤ 0)

theorem trace_error (h : Spread p T s r v d) (h₀ : 4.2 ≤ g) (h₁ : 7.30 ≤ G)
    (h₂ : g ≤ d) (h₃ : d+0.42 ≤ G) (hb : b ≤ Q p s/Q p r-1)
    (hz : z ≤ 4.25) (ha : 1 ≤ z*u) (hu : 0 ≤ u)
    (hu' : u ≤ g) (hw : g*u ≤ (g-u)*(b*gain G z)) :
    u ≤ v - post (p.source.map T) (v-z) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr inferInstance
  have hg : 0 < g := by linarith
  have he := actual p h.measurable v u z
  have hp : 0 ≤ g*(∫ x, cost T v u z x ∂p.source) := by
    rw [←integral_const_mul]
    apply (lower_nonneg (v:=v) h.ordered (by linarith only [h₁] : 0 ≤ G) hu' hb hw).trans
    refine integral_mono_ae (lower_integrable _ _ _ _ _ _ _ _) (he.1.const_mul _) ?_
    filter_upwards [h.ranges] with x hx
    simp only [cost,lower,indicator,mem_Ioc,mem_Ioi,factor (T x) v z,
      show v-u-T x=v-T x-u by ring]
    rw [←mul_assoc _ (likelihood _ _),←mul_assoc g]
    by_cases hr : x ≤ r
    · rw [if_neg (not_lt.mpr hr),add_zero]
      by_cases hs : s < x
      · rw [if_pos (And.intro hs hr)]
        exact mul_le_mul_of_nonneg_right (middle (h₂.trans (hx.1 hr)) ((hx.2.1 hs hr).trans h₃)
          h₀ h₁ hz hu hu') (Real.exp_pos _).le
      · rw [if_neg (by exact fun hh => hs hh.1)]
        exact mul_nonneg (mul_nonneg hg.le (mul_nonneg
          (sub_nonneg.mpr (hu'.trans (h₂.trans (hx.1 hr)))) (Real.exp_pos _).le)) (Real.exp_pos _).le
    · rw [if_neg (by exact fun hh => hr hh.2),if_pos (lt_of_not_ge hr),zero_add]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (suffix (hx.2.2 (lt_of_not_ge hr)) hu ha) hg.le)
        (Real.exp_pos _).le
  rw [he.2] at hp
  rw [le_sub_comm,post,div_le_iff₀ (Zpos _ _)]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hp hg)

end Gap

end Wits.Gaussian.V14.Outer
