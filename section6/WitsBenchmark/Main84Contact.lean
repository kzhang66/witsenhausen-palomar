/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main83Bilateral_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T U h : ℝ → ℝ} {a b r x y l : ℝ}

def SmoothRise (T : ℝ → ℝ) (x : ℝ) := AnalyticAt ℝ T x ∧ 0 < deriv T x

/-- From the exterior jump up to the next fixed point. The trace at
the jump is the right value, with no claim of continuity there. -/
structure Contact (T : ℝ → ℝ) (r b : ℝ) : Prop where
  fixed_range : b ∈ Ioo (8.60:ℝ) 19.522
  length : b-r ∈ Ioo (0.45:ℝ) 6.15
  drift : b-T r ∈ Ioo (0:ℝ) 0.972
  fixed : T b = b
  rise : ∀ z ∈ Ioo r b, SmoothRise T z
  growth : ∀ z ∈ Ioo r b, T r < T z ∧ T z < b

theorem contact_of_exterior (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (hb : Geo.Exterior (R (p.fit T)) T a b r) : Contact T r b := by
  have hrb : r < b := by linarith only [hb.distance.2,hb.spacing.1]
  let f := R (p.fit T)
  let F := inverseBranch f b
  have eq : EqOn T F (Icc r b) := by
    intro z hz
    rcases hz.1.eq_or_lt with h|h
    · subst z
      exact hb.incoming.first.symm
    have hv := (extreme_choices ht z).2.1
    rw [show p.k^2=0.04 by rw [hk];norm_num] at hv
    exact (physical_branch ht ((hb.incoming.right z ⟨h,hz.2⟩).2 _ hv) hv).1.symm
  have smooth : ∀ z ∈ Ioo r b, SmoothRise T z := by
    intro z hz
    have heq : T =ᶠ[𝓝 z] F := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with t ht' using eq (Ioo_subset_Icc_self ht')
    have h := hb.incoming.smooth z (Ioo_subset_Icc_self hz)
    exact ⟨h.1.congr heq.symm,(heq.deriv_eq.symm ▸ h.2 : 0 < deriv T z)⟩
  have hmono : StrictMonoOn F (Icc r b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc r b)
    · exact fun z hz => (hb.incoming.smooth z hz).1.continuousAt.continuousWithinAt
    exact fun z hz => (hb.incoming.smooth z (interior_subset hz)).2
  have hfix : T b = b := (eq ⟨hrb.le,le_rfl⟩).trans hb.incoming.last
  refine ⟨⟨by linarith only [hb.start.1,hb.spacing.1],by linarith only [hb.start.2,hb.spacing.2]⟩,
    ⟨by linarith only [hb.distance.2,hb.spacing.1],by linarith only [hb.distance.1,hb.spacing.2]⟩,
    hb.incoming.length,hfix,smooth,?_⟩
  intro z hz
  have rmem : r ∈ Icc r b := ⟨le_rfl,hrb.le⟩
  have bmem : b ∈ Icc r b := ⟨hrb.le,le_rfl⟩
  have zmem := Ioo_subset_Icc_self hz
  rw [eq rmem,eq zmem]
  exact ⟨hmono rmem zmem hz.1,(hmono zmem bmem hz.2).trans_eq hb.incoming.last⟩

end Wits.Gaussian.V14.Staircase.Central77
