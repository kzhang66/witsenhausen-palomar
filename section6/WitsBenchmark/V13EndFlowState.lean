/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowPartial

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

theorem state_term {V X : ℝ → ℝ} {w s : ℝ} (hv : HasDerivAt V w t)
    (hx : HasDerivAt X s t) (K : ℝ) :
    HasDerivAt (fun a => K*((V a-X a)^2-(V a-X t)^2)) (-2*K*(V t-X t)*s) t := by
  refine HasDerivAt.congr_deriv ((((hv.fun_sub hx).fun_pow 2).fun_sub ((hv.sub_const (X t)).fun_pow 2)).const_mul K) ?_
  ring

theorem varying_row (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K c s : ℝ) (i : Fin (n+1)) :
    let w := cut c s t
    HasDerivAt (fun a => rowPrice K (postAt C f a) (cut c s a) (val (C i) a (cut c s a)))
      (2*bRow C f K t w ((C i).u w) (C i).q +
        deriv (C i).u w*s*(2*rowSlope K (postAt C f t) w (val (C i) t w)) +
        -2*K*(val (C i) t w-w)*s) t := by
  let X := cut c s
  have hx := cut_speed c s t
  have hu := (((hc i).differentiable (by simpa using le_rfl) (X t)).hasDerivAt).comp t hx
  have hv : HasDerivAt (fun a => val (C i) a (X a))
      (deriv (C i).u (X t)*s+1*(C i).q) t :=
    hu.add ((hasDerivAt_id' t).mul_const (C i).q)
  refine ((polynomial_step h hf hp hs hc K (X t) c s i).add
    (state_term hv hx K)).congr_of_eventuallyEq (.of_forall ?_)
  intro a
  simp only [Pi.add_apply,rowPrice,X]
  ring

end Wits.Gaussian.V13.Flow
