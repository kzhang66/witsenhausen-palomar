/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInNegative
public import WitsBenchmark.PracInLow

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def localH (p : Parameters) (T : ℝ → ℝ) (r z : ℝ) := p.fit T (T r+z)-T r

theorem physical_gap (ht : T ∈ p.canonical) (hg : 0 < g)
    (hj : g ≤ T r - leftSignal T r) :
    Monotone (localH p T r) ∧ Differentiable ℝ (localH p T r) ∧
      ∀ z, 0 ≤ deriv (localH p T r) z + localH p T r z*(localH p T r z+g) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hs := empty_of_jump (mono_choice p.Kpos (Remote.canonical_policy ht).opt) hj
  refine ⟨fun x y h => sub_le_sub (post_mono _ (add_le_add le_rfl h)) le_rfl,?_,gap_ineq ht hg.le hs⟩
  intro z
  have h : DifferentiableAt ℝ (p.fit T) (T r+z) :=
    (posterior_variance _ _).differentiableAt
  exact (h.comp z ((differentiableAt_id (x:=z)).const_add (T r))).sub_const (T r)

theorem low_wall (ht : T ∈ p.canonical) (ha : conditions V g k) (hj : g ≤ T r-leftSignal T r)
    (hr : R (p.fit T) (T r) ≤ V) (hz : -1.72 ≤ z) :
    -g/(1+k*exp (g*(z+1.72))) ≤ localH p T r z := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  obtain ⟨hg,hk,_⟩ := values ha
  obtain ⟨hm,hd,hh⟩ := physical_gap ht hg hj
  have h0 : -g/(1+k) ≤ localH p T r (-1.72) :=
    starts (post_cont _) (post_mono _) (by have := p.hs;positivity) (Remote.canonical_policy ht).recv hr ha
  simpa only [sub_neg_eq_add] using ratio_after_gap hm hd hh hg hk h0 hz

end Wits.Gaussian.Local.Low.Incoming
