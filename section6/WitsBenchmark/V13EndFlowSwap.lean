/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowIntegrated

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def obsLoss (C : ι → Cell) (f : ℝ → ℝ) (t : ℝ) (i : ι) (y x : ℝ) :=
  loss (C i) f y (receiver C f y 0 t) t x
def obsForce (C : ι → Cell) (f : ℝ → ℝ) (t : ℝ) (i : ι) (y x : ℝ) :=
  force (C i) f y (receiver C f y 0 t) t x

theorem double_bound {l r K : ℝ} {G : ℝ → ℝ → ℝ}
    (hc : Continuous (Function.uncurry G))
    (hb : ∀ y, ∀ x ∈ Icc l r, ‖G y x‖ ≤ cap K y) :
    Integrable (Function.uncurry G) (volume.prod (volume.restrict (Ioc l r))) := by
  have hi : Integrable (fun _ => (1:ℝ)) (volume.restrict (Ioc l r)) := integrable_const _
  apply ((cap_int K).mul_prod hi).mono' hc.aestronglyMeasurable
  have hh : ∀ᵐ z : ℝ × ℝ ∂volume.prod (volume.restrict (Ioc l r)), z.2 ∈ Ioc l r :=
    (Measure.quasiMeasurePreserving_snd (μ:=(volume:Measure ℝ)) (ν:=volume.restrict (Ioc l r))).ae
      (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hh] with z hz
  rw [mul_one]
  exact hb z.1 z.2 (Ioc_subset_Icc_self hz)

theorem obs_integrals [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (h : Window C f R t) (i : ι) :
    Integrable (Function.uncurry (obsForce C f t i))
      (volume.prod (volume.restrict (Ioc (left (C i) t) (right (C i) t)))) ∧
    ∀ x ∈ Icc (left (C i) t) (right (C i) t),
      Integrable (fun y => obsLoss C f t i y x) := by
  have hh (y x) (hx : x ∈ Icc (left (C i) t) (right (C i) t)) :=
    point_cap h.large (h.bound i x hx) (receiver_bound hf hp h y) y
  have hb := posterior_continuous hf hp h.ordered
  have := (C i).hu
  constructor
  · apply double_bound (G:=obsForce C f t i) (K:=R) _ (fun y x hx => (hh y x hx).2)
    unfold Function.uncurry obsForce force density gauss zed val
    fun_prop
  · intro x hx
    have hc : Continuous (fun y => obsLoss C f t i y x) := by
      unfold obsLoss loss density gauss zed
      fun_prop
    exact (cap_int R).mono' hc.aestronglyMeasurable (.of_forall fun y => (hh y x hx).1)

end Wits.Gaussian.V13.Flow
