/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowMeanValue

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem continuous_both {g : ℝ × ℝ → ℝ → ℝ} (c : Cell)
    (hc : Continuous (Function.uncurry g)) :
    Continuous (fun p : ℝ × ℝ => ∫ x in left c p.1..right c p.1, g p x) := by
  have h₁ : Continuous (fun p : ℝ × ℝ => left c p.1) := by unfold left cut;fun_prop
  have h₂ : Continuous (fun p : ℝ × ℝ => right c p.1) := by unfold right cut;fun_prop
  have h (s : ℝ × ℝ → ℝ) (hs : Continuous s) :
      Continuous (fun p => ∫ x in (0:ℝ)..s p, g p x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hc hs
  refine (h _ h₂).fun_sub (h _ h₁) |>.congr ?_
  intro p
  have cc : Continuous (g p) := hc.comp (continuous_const.prodMk continuous_id)
  have hi (a b : ℝ) := cc.intervalIntegrable (μ:=volume) a b
  change _ - _ = _
  rw [sub_eq_iff_eq_add',intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

theorem continuous_posterior [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (y : ℝ) :
    ContinuousAt (Function.uncurry (postAt C f)) (t,y) := by
  have h₁ : Continuous (fun p : ℝ × ℝ => linear C f p.2 0 0 p.1) := by
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    have := (C i).hu
    apply continuous_both (C i) (g:=fun p x => inside (C i) f p.2 0 0 p.1 x)
    unfold Function.uncurry inside density zed gauss val
    fun_prop
  have h₂ : Continuous (fun p : ℝ × ℝ => total C f p.2 0 p.1) := by
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    have := (C i).hu
    apply continuous_both (C i) (g:=fun p x => density (C i) f p.2 0 p.1 x)
    unfold Function.uncurry density zed gauss val
    fun_prop
  exact h₁.continuousAt.div h₂.continuousAt (strictly_positive C hf hp y 0 t hs).ne'

end Wits.Gaussian.V13.Flow
