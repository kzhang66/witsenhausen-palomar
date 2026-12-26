/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowJointSlope

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem along_slab {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {g : X → ℝ → ℝ} {a : X → ℝ} (c : Cell)
    (hc : Continuous (Function.uncurry g)) (ha : Continuous a) :
    Continuous (fun p => ∫ x in left c (a p)..right c (a p), g p x) := by
  have h₁ : Continuous (fun p => left c (a p)) := by unfold left cut;fun_prop
  have h₂ : Continuous (fun p => right c (a p)) := by unfold right cut;fun_prop
  have h (s : X → ℝ) (hs : Continuous s) :
      Continuous (fun p => ∫ x in (0:ℝ)..s p, g p x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hc hs
  refine (h _ h₂).fun_sub (h _ h₁) |>.congr ?_
  intro p
  have cc : Continuous (g p) := hc.comp (continuous_const.prodMk continuous_id)
  have hi (a b : ℝ) := cc.intervalIntegrable (μ:=volume) a b
  change _ - _ = _
  rw [sub_eq_iff_eq_add',intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

theorem velocity_joint [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (q y : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => H C f p.2 q p.1) (t,y) := by
  let P := fun p : ℝ × ℝ => total C f p.2 q p.1
  let N := fun r : (ℝ × ℝ) × ℝ => numerator C f r.1.2 q r.2 r.1.1
  have hr : ContinuousAt (fun p : ℝ × ℝ => receiver C f p.2 q p.1) (t,y) := by
    simp_rw [(fun p : ℝ × ℝ => (follow C f q p.2 p.1).1)]
    exact ContinuousAt.comp (g:=Function.uncurry (postAt C f))
      (f:=fun p : ℝ × ℝ => (p.1,p.2+p.1*q)) (continuous_posterior hf hp hs (y+t*q))
      (by fun_prop)
  have hp' : Continuous P := by
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    have := (C i).hu
    apply continuous_both _ (g:=fun p x => density (C i) f p.2 q p.1 x)
    unfold Function.uncurry density zed gauss val
    fun_prop
  have hn : Continuous N := by
    refine continuous_finsetSum Finset.univ fun i _ =>
      Continuous.add (continuous_const.mul ?_) ?_
    · have := (C i).hu
      apply along_slab (C i) (a:=fun r : (ℝ × ℝ) × ℝ => r.1.1)
        (g:=fun r x => score (C i) f r.1.2 q r.2 r.1.1 x)
      · unfold Function.uncurry score density zed gauss val
        fun_prop
      · fun_prop
    · have := (C i).hu
      unfold traceTerm inside density zed gauss val left right cut
      fun_prop
  exact (hn.continuousAt.comp (f:=fun p : ℝ × ℝ => (p,receiver C f p.2 q p.1))
    (continuousAt_id.prodMk hr)).div hp'.continuousAt (strictly_positive C hf hp y q t hs).ne'

end Wits.Gaussian.V13.Flow
