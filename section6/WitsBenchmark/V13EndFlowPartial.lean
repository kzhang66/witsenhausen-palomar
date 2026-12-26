/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowJointSlope
public import WitsBenchmark.V13EndFlowStationary

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

theorem cut_speed (c s t : ℝ) : HasDerivAt (cut c s) s t := by
  simpa only [one_mul] using! (((hasDerivAt_id' t).mul_const s).const_add c)

theorem polynomial_step (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K x c s : ℝ) (i : Fin (n+1)) :
    let w := cut c s t
    HasDerivAt (fun a => rowPrice K (postAt C f a) x (val (C i) a (cut c s a)))
      (2*bRow C f K t x ((C i).u w) (C i).q +
        deriv (C i).u w*s*(2*rowSlope K (postAt C f t) x (val (C i) t w))) t := by
  let q := (C i).q
  let u := (C i).u
  let w := cut c s t
  have hu : HasDerivAt (fun a => u (cut c s a)) (deriv u w*s) t :=
    (((hc i).differentiable (by simpa [Function.comp_def] using le_rfl) w).hasDerivAt).comp t (cut_speed c s t)
  refine two_changes (G:=fun a v => rowPrice K (postAt C f a) x (v+a*q))
    (D:=fun a v => 2*rowSlope K (postAt C f a) x (v+a*q))
    (moving_gradient h hf hp hs hc K x (u w) q).2 hu ?_ ?_
  · obtain ⟨_,δ,hd,hh⟩ := nearby C hf hs
    filter_upwards [Metric.ball_mem_nhds t hd] with a ha
    intro v
    simpa only [mul_one] using!
      (row_gradient hf hp (hh a ha).ordered K x (v+a*q)).comp v
        ((hasDerivAt_id' v).add_const (a*q))
  · have hl : ContinuousAt (fun p : ℝ × ℝ => (p.1,p.2+p.1*q)) (t,u w) := by fun_prop
    exact continuousAt_const.mul (ContinuousAt.comp
      (g:=fun p : ℝ × ℝ => rowSlope K (postAt C f p.1) x p.2)
      (f:=fun p : ℝ × ℝ => (p.1,p.2+p.1*q))
      (continuous_slope hf hp hs K x (u w+t*q)) hl)

end Wits.Gaussian.V13.Flow
