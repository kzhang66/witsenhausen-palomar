/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterTiltPrice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near
variable {L β : ℝ}

theorem incoming_gain (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (hx : x ∈ Ioc r a) :
    a - T x ≤ boundSlope a*(a-x) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hp := Remote.canonical_policy ht
  have hs : 0 ≤ 2*p.σ := by have := p.hs;positivity
  obtain ⟨_,_,_,_,_,_,he,hu,hv,_⟩ := hi.profile
  have hm := hp.opt x
  rw [hk] at hm
  have hu' : inverseBranch (R (p.fit T)) a x=T x := (active_inverse (post_cont _) (post_mono _) hs hp.recv
    ((hu x hx).2 _ hm) hm).1
  rcases hx.2.eq_or_lt with h|h
  · subst x
    rw [←hu',he,sub_self,mul_zero]
  let G := inverseBranch (R (p.fit T)) a
  have hh : Icc x a ⊆ Icc r a := Icc_subset_Icc_left hx.1.le
  have hc : ContinuousOn G (Icc x a) := fun z hz =>
    (hv z (hh hz)).1.continuousAt.continuousWithinAt
  obtain ⟨z,hz,hd⟩ := exists_hasDerivAt_eq_slope G (deriv G) h hc
    (fun z hz => (hv z (hh (Ioo_subset_Icc_self hz))).1.differentiableAt.hasDerivAt)
  have hb := hd.symm.trans_lt (hv z (hh (Ioo_subset_Icc_self hz))).2.2
  unfold G at hb
  rw [hu',he,div_lt_iff₀ (sub_pos.mpr h)] at hb
  exact hb.le

theorem tangent_point (hy : 1 ≤ y) (hb : 0 < β) (hs : 0 < s)
    (hx : x ≤ a) (ht : a - T x ≤ s*(a-x)) (hu : T x ≤ a) :
    bell (y+β) + (deriv bell (y+β)*s)*(a-x-β/s) ≤ φ (T x) (a+y) := by
  have h₁ := bell_tangent (by linarith : 1 ≤ y+β)
    (by linarith only [hy,mul_nonneg hs.le (sub_nonneg.mpr hx)] : 1 ≤ y+s*(a-x))
  have h₂ : (deriv bell (y+β)*s)*(a-x-β/s) =
      deriv bell (y+β)*(y+s*(a-x)-(y+β)) := by
    field_simp
    ring
  rw [h₂]
  have hr : φ (T x) (a+y) = bell (a+y-T x) := by
    unfold φ bell;rw [normalize,normalize];unfold W;ring_nf
  rw [hr]
  apply h₁.trans
  exact bell_order (by linarith only [hu,hy]) (by linarith only [ht])


end Wits.Gaussian.V14.Geo.OuterTrial
