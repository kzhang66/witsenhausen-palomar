/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowVelocity

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def gap (C : ι → Cell) (f : ℝ → ℝ) (v q t z : ℝ) :=
  v+t*q-receiver C f (v+z) q t
def rowI (C : ι → Cell) (f : ℝ → ℝ) (v q t z : ℝ) :=
  gap C f v q t z * (1+gap C f v q t z*z/2)*gauss z
def rowII (C : ι → Cell) (f : ℝ → ℝ) (v q t z : ℝ) :=
  (1+gap C f v q t z*z)*gauss z * H C f (v+z) q t
def valueI (C : ι → Cell) (f : ℝ → ℝ) (v q t z : ℝ) :=
  (gap C f v q t z)^2 * gauss z
def valueII (C : ι → Cell) (f : ℝ → ℝ) (v q t z : ℝ) :=
  gap C f v q t z * gauss z * H C f (v+z) q t

theorem H_cont [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (q : ℝ) :
    Continuous (fun y => H C f y q t) := by
  have hr : Continuous (fun y => receiver C f y q t) := by
    simp_rw [(fun y => (follow C f q y t).1)]
    exact (posterior_continuous hf hp hs).comp (continuous_id.add continuous_const)
  unfold H
  refine Continuous.div₀ ?_ ?_ fun y => (strictly_positive C hf hp y q t hs).ne'
  · refine continuous_finsetSum Finset.univ fun i _ => Continuous.add
      (continuous_const.mul ?_) ?_
    · have := (C i).hu
      apply continuous_slab _ _ (g:=fun y => score (C i) f y q (receiver C f y q t))
      unfold score density zed val gauss
      fun_prop
    · unfold traceTerm inside density zed gauss
      fun_prop
  · refine continuous_finsetSum Finset.univ fun i _ => ?_
    have := (C i).hu
    apply continuous_slab _ _ (g:=fun y => density (C i) f y q)
    unfold density zed gauss val
    fun_prop

theorem gap_deriv [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (v q z : ℝ) :
    HasDerivAt (fun a => gap C f v q a z) (-H C f (v+z) q t) t := by
  have hd := receiver_relative C hf (v+z) q t (strictly_positive C hf hp _ _ _ hs).ne'
  exact (hd.fun_neg.const_add v).congr_of_eventuallyEq
    (.of_forall fun a => by simp only [gap];ring)

theorem integrand_derivs [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (v q z : ℝ) :
    HasDerivAt (fun a => rowI C f v q a z) (-rowII C f v q t z) t ∧
    HasDerivAt (fun a => valueI C f v q a z) (-2*valueII C f v q t z) t := by
  have hd := gap_deriv hf hp hs v q z
  constructor
  · refine HasDerivAt.congr_deriv (by simpa only [] using! (hd.fun_mul (((hd.mul_const z).div_const 2).const_add 1)).mul_const (gauss z)) ?_
    unfold rowII
    ring
  · refine HasDerivAt.congr_deriv ((hd.pow 2).mul_const (gauss z)) ?_
    unfold valueII
    ring

end Wits.Gaussian.V13.Flow
