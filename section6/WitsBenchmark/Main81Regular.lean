/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main80Spans

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T U h f : ℝ → ℝ} {a b l r x y : ℝ}

def Gentle (T : ℝ → ℝ) (x : ℝ) : Prop :=
  AnalyticAt ℝ T x ∧ deriv T x ∈ Ioo (0:ℝ) 0.042

theorem gentle_arc (ha : CentralArc S T f l a r p) (hx : x ∈ Ioo l r) : Gentle T x :=
  (ha.interior x hx).2.2

theorem continuous_version (ht : T ∈ p.canonical) (he : U =ᵐ[p.source] T)
    (hc : ContinuousAt U x) : U x = T x :=
  tendsto_nhds_unique_of_frequently_eq (hc.continuousWithinAt (s := Ioi x))
    (ht.2.2 x) (p.freq_right he x)

/-- Reflection of a canonical law need not have the canonical values at
switches. On an open analytic interval equality holds at every point. -/
theorem gentle_flip (ht : T ∈ p.canonical) (he : U =ᵐ[p.source] Remote.flipLaw T)
    (hg : ∀ y ∈ Ioo l r, Gentle U y) (hx : -x ∈ Ioo l r) : Gentle T x := by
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

theorem gentle_wing (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (he : S =ᵐ[p.source] T) (hm : MiddleBounds p S T (R (p.fit T))) :
    ∃ c l r, Wing p S (R (p.fit T)) c l r ∧ (∀ x ∈ Ioo l r, Gentle T x) := by
  obtain ⟨c,a,b,l,r,hc,hj,hb,hs,hd,hD,ha⟩ := hm.2.2
  refine ⟨c,l,r,⟨hj.pair.1,hc,?_,⟨hs.1,hj.left.2⟩,
    ⟨by linarith only [hj.right.2,hb.start.1],by linarith only [hs.2.1,hb.start.2]⟩,
    ⟨by linarith only [hb.start.1,hb.distance.1],by linarith only [hb.start.2,hb.distance.2]⟩,
    ⟨⟨hd,hD⟩,?_,fun z hz => (ha.interior z hz).2.1⟩,?_⟩,fun _ hx => gentle_arc ha hx⟩
  · intro x hx hx'
    apply le_of_not_gt
    intro h
    have hh := hj.pair.2.2.2 x hx h
    exact (not_lt_of_ge ((abs_le.mp hx').2)) (hb.start.1.trans_le hh)
  · intro V hV
    exact ⟨hs.2.2.2.2 V hV,transfer_jump ht (hV.trans he) (by norm_num) (by linarith only [hb.jump])⟩
  intro z hz hi
  exact hz.2.ne (switch_unique ht hk he hj ⟨hz.1,hz.2.le.trans hj.cut.2⟩ hi)

end Wits.Gaussian.V14.Staircase.Central77
