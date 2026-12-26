/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Wits.GainInverse
public import WitsBenchmark.V13EndPathMoment

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

open Parameters
variable {K : ℝ} {f T : ℝ → ℝ}

def minimum (K : ℝ) (f : ℝ → ℝ) (x : ℝ) := sInf (Set.range (row K f x))

theorem minimum_achieved {x : ℝ} (h : Opt K f x (T x)) : minimum K f x = row K f x (T x) := by
  exact IsLeast.csInf_eq ⟨⟨T x,rfl⟩,by rintro _ ⟨v,rfl⟩;exact h v⟩

def slopeOf (K : ℝ) (f : ℝ → ℝ) (x y : ℝ) := (minimum K f y-minimum K f x)/(y-x)

theorem minimum_slope (h : ∀ x, Opt K f x (T x)) {x y : ℝ} (he : y ≠ x) :
    let a := K*(x+y-2*T x)
    let b := K*(x+y-2*T y)
    min a b ≤ slopeOf K f x y ∧ slopeOf K f x y ≤ max a b := by
  intro a b
  have hl : (y-x)*b ≤ minimum K f y - minimum K f x := by
    rw [minimum_achieved (h x),minimum_achieved (h y)]
    have ho := h x (T y)
    unfold row at ho ⊢
    unfold b
    linarith only [ho]
  have hr : minimum K f y - minimum K f x ≤ (y-x)*a := by
    rw [minimum_achieved (h x),minimum_achieved (h y)]
    have ho := h y (T x)
    unfold row at ho ⊢
    unfold a
    linarith only [ho]
  unfold slopeOf
  rcases lt_or_gt_of_ne he with hl'|hl'
  · have hn := sub_neg.mpr hl'
    exact ⟨(min_le_left _ _).trans ((le_div_iff_of_neg hn).mpr (by rwa [mul_comm _ (y-x)])),
      ((div_le_iff_of_neg hn).mpr (by rwa [mul_comm _ (y-x)])).trans (le_max_right _ _)⟩
  · have hp := sub_pos.mpr hl'
    exact ⟨(min_le_right _ _).trans ((le_div_iff₀ hp).mpr (by rwa [mul_comm _ (y-x)])),
      ((div_le_iff₀ hp).mpr (by rwa [mul_comm _ (y-x)])).trans (le_max_left _ _)⟩

theorem minimum_derivative (h : ∀ x, Opt K f x (T x)) {x : ℝ} (hc : ContinuousAt T x) :
    HasDerivAt (minimum K f) (2*K*(x-T x)) x := by
  let a := fun y => K*(x+y-2*T x)
  let b := fun y => K*(x+y-2*T y)
  have ha : ContinuousAt a x := by unfold a;fun_prop
  have hb : ContinuousAt b x := by unfold b;fun_prop
  have hv : b x = a x := rfl
  have hl : min (a x) (b x) = 2*K*(x-T x) := by rw [hv,min_self];unfold a;ring
  have hr : max (a x) (b x) = 2*K*(x-T x) := by rw [hv,max_self];unfold a;ring
  have h₁ := (ha.min hb).mono_left (nhdsWithin_le_nhds (s:={x}ᶜ))
  have h₂ := (ha.max hb).mono_left (nhdsWithin_le_nhds (s:={x}ᶜ))
  rw [hl] at h₁
  rw [hr] at h₂
  rw [hasDerivAt_iff_tendsto_slope]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field]
    exact (minimum_slope h (show y ≠ x from hy)).1
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field]
    exact (minimum_slope h (show y ≠ x from hy)).2

theorem minimum_ae {p : Parameters} (h : T ∈ p.canonical) :
    ∀ᵐ x : ℝ, HasDerivAt (minimum (p.k^2) (R (p.fit T))) (2*p.k^2*(x-T x)) x := by
  have hc : ∀ᵐ x : ℝ, ContinuousAt T x :=
    ae_iff.mpr ((Gain.target h).inc.monotone.countable_not_continuousAt.measure_zero volume)
  exact hc.mono fun _ hx => minimum_derivative (Remote.canonical_policy h).opt hx

theorem phase_ceiling {a : ℝ} (h : a < 3.348) : a < 3.29462462351828166+0.060 := by
  linarith

end Wits.Gaussian.V14.Outer
