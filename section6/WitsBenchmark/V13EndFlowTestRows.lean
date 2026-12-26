/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowParam

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

theorem field_cont (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (K : ℝ) (i : Fin (n+1)) :
    Continuous (Gfield C f K t i) := by
  have hv : Continuous (val (C i) t) := (C i).hu.add continuous_const
  have he (x : ℝ) : Gfield C f K t i x =
      rowSlope K (postAt C f t) 0 (val (C i) t x) - K*x := by
    unfold Gfield rowSlope;ring
  simp_rw [show Gfield C f K t i = _ from funext he]
  refine Continuous.sub (continuous_iff_continuousAt.mpr fun x => ?_) (by fun_prop)
  exact ContinuousAt.comp (g:=fun p : ℝ × ℝ => rowSlope K (postAt C f p.1) 0 p.2)
    (f:=fun y => (t,val (C i) t y)) (continuous_slope hf hp hs K 0 _)
    (continuousAt_const.prodMk hv.continuousAt)

theorem g_joint (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K : ℝ) (i : Fin (n+1)) (x : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => gfield C f K p.1 i p.2) (t,x) := by
  have := (C i).hu
  exact ContinuousAt.comp (g:=fun p : ℝ × ℝ => gRow C f K p.1 p.2 (C i).q)
    (f:=fun p : ℝ × ℝ => (p.1,(C i).u p.2))
    (joint_g h hf hp hs hc K (C i).q _) (by fun_prop)

theorem field_test (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K θ : ℝ) {u : Rows n}
    (hu : ∀ i, Continuous (u i)) :
    HasDerivAt (fun a => pairing C f θ u (Gfield C f K a))
      (pairing C f θ u (gfield C f K t)) t := by
  obtain ⟨_,δ,hd,hh⟩ := nearby C hf hs
  apply HasDerivAt.fun_sum (u:=Finset.univ) (A:=fun i a =>
    ∫ x in left (C i) θ..right (C i) θ, u i x*Gfield C f K a i x*f x)
  intro i _
  let F := fun a x => u i x*Gfield C f K a i x*f x
  let H₁ := fun a x => u i x*gfield C f K a i x*f x
  have hw : ∀ᶠ a in 𝓝 t, Continuous (F a) ∧
      (∀ x, ContinuousAt (Function.uncurry H₁) (a,x)) ∧
      (∀ x, HasDerivAt (fun b => F b x) (H₁ a x) a) := by
    filter_upwards [Metric.ball_mem_nhds t hd] with a ha
    have h₁ := (hh a ha).ordered
    refine ⟨((hu i).mul (field_cont hf hp h₁ K i)).mul hf,fun x => ?_,fun x => ?_⟩
    · exact (((hu i).comp continuous_snd).continuousAt.mul
        (g_joint h hf hp h₁ hc K i x)).mul (hf.comp continuous_snd).continuousAt
    · exact (((moving_gradient h hf hp h₁ hc K x ((C i).u x) (C i).q).1).const_mul
        (u i x)).mul_const (f x)
  exact (param_int hw (left (C i) θ) (right (C i) θ)).sub
    (param_int hw (right (C i) θ) (left (C i) θ))

end Wits.Gaussian.V13.Flow
