/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowGaussianBound

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem uniform_row [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ j, left (C j) t < right (C j) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (v q : ℝ) :
    ∃ K δ : ℝ, 0 < δ ∧ ∀ a ∈ Metric.ball t δ,
      (∀ j, left (C j) a < right (C j) a) ∧
      ∀ z, ‖rowI C f v q a z‖ ≤ absorb K z ∧ ‖valueI C f v q a z‖ ≤ absorb K z ∧
      ‖-rowII C f v q a z‖ ≤ absorb K z ∧ ‖-2*valueII C f v q a z‖ ≤ absorb K z := by
  obtain ⟨M,hM,hh⟩ := velocity_local hf hp hs hc q
  let B := max M (|v+t*q|+1)
  have hv : ∀ᶠ a in 𝓝 t, |v+a*q| < |v+t*q|+1 :=
    (isOpen_lt (show Continuous (fun a : ℝ => |v+a*q|) by fun_prop)
      continuous_const).eventually_mem (by change |v+t*q| < |v+t*q|+1;linarith)
  have hb : M ≤ B := le_max_left _ _
  have h₁ : 1 ≤ B := hM.trans hb
  refine ⟨B*(1+B),?_⟩
  apply Metric.eventually_nhds_iff.mp
  filter_upwards [hh,hv] with a ha hv'
  refine ⟨ha.1,?_⟩
  intro z
  have hu : |v+a*q| ≤ B := hv'.le.trans (le_max_right _ _)
  have he : |gap C f v q a z| ≤ B*(1+B) := by
    refine (abs_sub _ _).trans ?_
    nlinarith [(ha.2 (v+z)).1]
  have hd : |H C f (v+z) q a| ≤ B*(1+B)*(1+|z|) := by
    refine (ha.2 (v+z)).2.trans ?_
    have h₃ : |v+z+a*q| ≤ B+|z| := by
      rw [show v+z+a*q = v+a*q+z by ring]
      exact (abs_add_le _ _).trans (add_le_add hu le_rfl)
    refine (mul_le_mul hb (add_le_add le_rfl h₃) (by positivity) (by linarith)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith [abs_nonneg z]
  exact gaussian_bounds (by nlinarith) he hd

theorem column_cont [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (v q : ℝ) :
    Continuous (rowI C f v q t) ∧ Continuous (valueI C f v q t) ∧
    Continuous (rowII C f v q t) ∧ Continuous (valueII C f v q t) := by
  have hr : Continuous (fun y => receiver C f (v+y) q t) := by
    simp_rw [(fun y => (follow C f q (v+y) t).1)]
    exact (posterior_continuous hf hp hs).comp
      (show Continuous (fun z : ℝ => v+z+t*q) by fun_prop)
  have he : Continuous (gap C f v q t) := continuous_const.sub hr
  have hH : Continuous (fun y => H C f (v+y) q t) :=
    (H_cont hf hp hs q).comp (continuous_const.add continuous_id)
  have hg : Continuous gauss := by unfold gauss;fun_prop
  refine ⟨?_,?_,?_,?_⟩
  · unfold rowI;fun_prop
  · unfold valueI;fun_prop
  · unfold rowII;fun_prop
  · unfold valueII;fun_prop

end Wits.Gaussian.V13.Flow
