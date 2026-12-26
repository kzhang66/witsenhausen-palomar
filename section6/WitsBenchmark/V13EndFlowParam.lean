/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowAtBoundary

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

theorem param_int {F G : ℝ → ℝ → ℝ} {t : ℝ}
    (hu : ∀ᶠ a in 𝓝 t, Continuous (F a) ∧
      (∀ x, ContinuousAt (Function.uncurry G) (a,x)) ∧
      (∀ x, HasDerivAt (fun b => F b x) (G a x) a)) (l r : ℝ) :
    HasDerivAt (fun a => ∫ x in Ioc l r, F a x) (∫ x in Ioc l r, G t x) t := by
  obtain ⟨δ,hd,hh⟩ := Metric.eventually_nhds_iff.mp hu
  have hd' := half_pos hd
  have hco : ContinuousOn (Function.uncurry G) (Metric.closedBall t (δ/2) ×ˢ Icc l r) := by
    rintro ⟨a,x⟩ ha
    have hx : a ∈ Metric.ball t δ := lt_of_le_of_lt ha.1 (half_lt_self hd)
    exact ((hh hx).2.1 x).continuousWithinAt
  obtain ⟨B,hB⟩ := ((isCompact_closedBall t (δ/2)).prod isCompact_Icc).exists_bound_of_continuousOn hco
  have hb : ∀ᵐ x ∂volume.restrict (Ioc l r), ∀ a ∈ Metric.ball t (δ/2), ‖G a x‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx a ha
    exact hB (a,x) ⟨Metric.ball_subset_closedBall ha,Ioc_subset_Icc_self hx⟩
  have hc : Continuous (G t) := by
    exact continuous_iff_continuousAt.mpr fun x =>
      ContinuousAt.comp (g:=Function.uncurry G) (f:=fun z => (t,z))
        (hu.self_of_nhds.2.1 x) (by fun_prop)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound:=fun _ => B) (F:=F) (F':=G) (x₀:=t) (Metric.ball_mem_nhds _ hd')
    (hu.mono fun _ e => e.1.aestronglyMeasurable)
    (hu.self_of_nhds.1.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    hc.aestronglyMeasurable hb (integrable_const B)
    (.of_forall fun x a ha => (hh (Metric.ball_subset_ball (half_le_self hd.le) ha)).2.2 x)).2

abbrev Rows (n : ℕ) := Fin (n+1) → ℝ → ℝ
def pairing (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (t : ℝ) (u v : Rows n) :=
  ∑ i, ∫ x in left (C i) t..right (C i) t, u i x*v i x*f x
def Gfield (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K a : ℝ) (i : Fin (n+1)) (x : ℝ) :=
  rowSlope K (postAt C f a) x (val (C i) a x)
def gfield (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K a : ℝ) (i : Fin (n+1)) (x : ℝ) :=
  gRow C f K a ((C i).u x) (C i).q
def fieldQ (C : Fin (n+1) → Cell) (i : Fin (n+1)) (_ : ℝ) := (C i).q

end Wits.Gaussian.V13.Flow
