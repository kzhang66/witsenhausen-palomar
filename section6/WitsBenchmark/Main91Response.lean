/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main90Contacts

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T U h f : ℝ → ℝ} {a b l r x y : ℝ}

/-- Differentiate stationarity for the actual fitted receiver. The product
identity remains meaningful before obtaining any sign for the curvature. -/
theorem response91 (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (hd : DifferentiableAt ℝ T x) :
    (0.04 + deriv (deriv (R (p.fit T))) (T x)/2) * deriv T x = 0.04 := by
  let f := R (p.fit T)
  have hf : Forced f := actual ht
  have law : deriv f ∘ T = fun y => 0.08 * (y-T y) := by
    funext y
    have h : Wits.Opt (p.k^2) f y (T y) := (extreme_choices ht y).2.1
    rw [hk] at h
    change deriv f (T y) = _
    linarith only [Wits.stationary h (hf.diff (T y)).hasDerivAt]
  have h₁ := (hf.diff₂ _).hasDerivAt.comp x hd.hasDerivAt
  have h₂ := ((hasDerivAt_id' x).sub hd.hasDerivAt).const_mul (0.08:ℝ)
  rw [law] at h₁
  change (0.04 + deriv (deriv f) (T x)/2) * deriv T x = 0.04
  linarith only [h₁.unique h₂]

def Sharp91 (T : ℝ → ℝ) (x : ℝ) : Prop :=
  AnalyticAt ℝ T x ∧ deriv T x ∈ Ioo (0:ℝ) (200/4847)

theorem sharp_gentle91 (g : Sharp91 T x) : Gentle T x :=
  ⟨g.1,g.2.1,g.2.2.trans (by norm_num)⟩

theorem sharp_arc91 (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (w : CentralArc S T (R (p.fit T)) l a r p) (hx : x ∈ Ioo l r) : Sharp91 T x := by
  obtain ⟨e,_,hA,hd,_⟩ := w.interior x hx
  have hc := (w.regular x (Ioo_subset_Icc_self hx)).2.2.1
  rw [← e] at hc
  have g := response91 ht hk hA.differentiableAt
  exact ⟨hA,hd,by linarith only [g,mul_lt_mul_of_pos_right hc hd]⟩

theorem sharp_flip91 (ht : T ∈ p.canonical) (he : U =ᵐ[p.source] Remote.flipLaw T)
    (hg : ∀ y ∈ Ioo l r, Sharp91 U y) (hx : -x ∈ Ioo l r) : Sharp91 T x := by
  have hneg : AnalyticAt ℝ (fun z : ℝ => -z) x := analyticAt_id.neg
  have hr : Remote.flipLaw U =ᵐ[p.source] T := by
    have h₁ := reflected_ae he
    have hh : Remote.flipLaw (Remote.flipLaw T) = T := by
      funext z
      simp only [Remote.flipLaw,neg_neg]
    rwa [hh] at h₁
  have eq : Remote.flipLaw U =ᶠ[𝓝 x] T := by
    filter_upwards [hneg.continuousAt (isOpen_Ioo.mem_nhds hx)] with z hz
    apply continuous_version ht hr
    have hc : ContinuousAt U (-z) := (hg _ hz).1.continuousAt
    have hn : ContinuousAt (fun t : ℝ => -t) z := continuousAt_id.neg
    exact (hc.comp hn).neg
  have hu := hg _ hx
  have ha : AnalyticAt ℝ (Remote.flipLaw U) x := (hu.1.comp hneg).neg
  have hd : HasDerivAt (Remote.flipLaw U) (-(deriv U (-x) * (-1))) x :=
    (hu.1.differentiableAt.hasDerivAt.comp x (hasDerivAt_id' x).neg).neg
  have hd' := (hd.congr_of_eventuallyEq eq.symm).deriv
  rw [mul_neg_one,neg_neg] at hd'
  exact ⟨ha.congr eq,hd'.symm ▸ hu.2⟩

end Wits.Gaussian.V14.Staircase.Central77
