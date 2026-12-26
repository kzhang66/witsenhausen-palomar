/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowJoint
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem continuous_slope [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (K x v : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => rowSlope K (postAt C f p.1) x p.2) (t,v) := by
  obtain ⟨B,δ,hd,hh⟩ := nearby C hf hs
  let A := B+(|v|+1)
  have ha : 1 ≤ A := le_trans (hh t (Metric.mem_ball_self hd)).large
    (le_add_of_nonneg_right (by positivity))
  have hw : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,v), Window C f B p.1 ∧ |p.2| ≤ |v|+1 := by
    have h₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,v), p.1 ∈ Metric.ball t δ :=
      continuous_fst.continuousAt.eventually (Metric.ball_mem_nhds t hd)
    have h₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,v), |p.2| < |v|+1 :=
      (isOpen_lt continuous_snd.abs continuous_const).mem_nhds (by simp)
    filter_upwards [h₁,h₂] with p h₁ h₂ using ⟨hh _ h₁,h₂.le⟩
  have hi : ContinuousAt (fun p : ℝ × ℝ => ∫ z, rowI C f p.2 0 p.1 z) (t,v) := by
    refine continuousAt_of_dominated (F:=fun p : ℝ × ℝ => rowI C f p.2 0 p.1)
      ?_ ?_ (abs_int A) ?_
    · filter_upwards [hw] with p h
      exact (column_cont hf hp h.1.ordered p.2 0).1.aestronglyMeasurable
    · filter_upwards [hw] with p h
      apply Eventually.of_forall
      intro z
      have he : |gap C f p.2 0 p.1 z| ≤ A := by
        simp only [gap,mul_zero,add_zero]
        rw [show A = |v|+1+B by unfold A;ring]
        exact (abs_sub _ _).trans (add_le_add h.2 (receiver_bound hf hp h.1 _))
      exact (gaussian_bounds (z:=z) (H:=0) ha he
        (by rw [abs_zero];exact mul_nonneg (by linarith) (by positivity))).1
    · apply Eventually.of_forall
      intro z
      have hl : ContinuousAt (fun p : ℝ × ℝ => (p.1,p.2+z)) (t,v) := by fun_prop
      have hu : ContinuousAt (fun p : ℝ × ℝ => postAt C f p.1 (p.2+z)) (t,v) :=
        ContinuousAt.comp (g:=Function.uncurry (postAt C f)) (f:=fun p : ℝ × ℝ => (p.1,p.2+z)) (continuous_posterior hf hp hs (v+z)) hl
      have he : ContinuousAt (fun p : ℝ × ℝ => gap C f p.2 0 p.1 z) (t,v) := by
        simp only [gap,add_zero,mul_zero]
        exact continuous_snd.continuousAt.sub hu
      exact (he.mul (continuousAt_const.add
        ((he.mul continuousAt_const).div_const _))).mul continuousAt_const
  have hz (p : ℝ × ℝ) : rowSlope K (postAt C f p.1) x p.2 =
      K*(p.2-x)+(∫ z, rowI C f p.2 0 p.1 z) := by
    simpa only [mul_zero,add_zero] using row_shift C f p.2 0 p.1 K x
  simp_rw [hz]
  exact (continuousAt_const.mul (continuous_snd.continuousAt.sub continuousAt_const)).add hi

end Wits.Gaussian.V13.Flow
