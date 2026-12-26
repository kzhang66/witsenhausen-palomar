/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingScreened
public import WitsBenchmark.V14GeoTablePrice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

namespace Front
open Geo PacketEstimate
variable {q A F : ℝ}

structure Window (T : ℝ → ℝ) (a q : ℝ) : Prop where
  remote : ∀ x ≤ a+(-4), T x-a ≤ -5.59
  prior : ∀ x ≤ a, T x-a ≤ 0
  split : ∀ x ≤ a, T x-a ≤ -5.843 ∨ -0.175 ≤ T x-a
  near : ∀ x ∈ Icc (a-2.7) a, -0.042*(a-x) ≤ T x-a
  active : ∀ x ∈ Ico a (a+q), 0 ≤ T x-a ∧ T x-a ≤ 0.042*(x-a)

theorem branch_step (hr : Regular f a l r) (hl : l ≤ x) (hu : y ≤ r) (h : x ≤ y) :
    inverseBranch f a y-inverseBranch f a x ≤ 0.042*(y-x) := by
  rcases h.eq_or_lt with h|h
  · rw [h];simp
  let G := inverseBranch f a
  have hd : ∀ t ∈ Icc x y, DifferentiableAt ℝ G t :=
    fun t ht => (hr t (Icc_subset_Icc hl hu ht)).1.differentiableAt
  obtain ⟨z,hz,hh⟩ := exists_hasDerivAt_eq_slope G (deriv G) h
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt)
  have hm : deriv G z < 0.042 := (hr z ⟨hl.trans hz.1.le,hz.2.le.trans hu⟩).2.2.2.2
  rw [hh,div_lt_iff₀ (sub_pos.mpr h)] at hm
  exact hm.le

theorem interior_choice (hj : Junction f b a l)
    (ho : ∀ t, Wits.Opt 0.04 f t (T t)) (hx : x ∈ Ioc l a) :
    T x=inverseBranch f a x := by
  have hh := (hj.higher x (Ioc_subset_Icc_self hx)).1
  have hn : ¬Tie f x := fun h =>
    (ne_of_gt hx.1) ((hj.unique x ⟨hj.cut.1.trans hx.1.le,hx.2⟩).mp h)
  exact le_antisymm (le_of_not_gt (fun h => hn ⟨_,_,h,hh,ho x⟩))
    (le_of_not_gt (fun h => hn ⟨_,_,h,ho x,hh⟩))

theorem window (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hj : Junction (R (p.fit T)) x a l)
    (he : Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r)
    (hs : PacketEstimate.Separated (R (p.fit T)) x a l) : Window T a (r-a) := by
  let f := R (p.fit T)
  have ho : ∀ t, Wits.Opt 0.04 f t (T t) := by
    intro t;rw [← hk];exact (Remote.canonical_policy ht).opt t
  have hy : l ≤ a := hj.cut.2
  have hz : a ≤ r := by linarith only [he.distance.1]
  have hh : T a = a := (interior_choice hj ho ⟨by linarith only [hj.right.1],le_rfl⟩).trans he.fixed
  have h₁ := (hj.lower l ⟨hj.cut.1,le_rfl⟩).1
  have h₂ := (hj.higher l ⟨le_rfl,hy⟩).1
  have h₃ : inverseBranch f a l ≤ a := by
    have hm := ordered (by norm_num) (by linarith only [hj.right.1] : l < a) h₂ (ho a)
    rwa [hh] at hm
  have prior (z) (hu : z < l) : T z-a ≤ -5.843 := by
    have hm := ordered (by norm_num) hu (ho z) h₁
    unfold f at h₃
    linarith only [hs.1,hm,h₃]
  have near (z) (hu : z ∈ Ioc l a) : -0.042*(a-z) ≤ T z-a := by
    have hm := branch_step hr hu.1.le hz hu.2
    rw [he.fixed] at hm
    rw [interior_choice hj ho hu]
    linarith only [hm]
  refine ⟨fun z hu => (prior z (by linarith only [hu,hj.right.2])).trans (by norm_num),?_,?_,?_,?_⟩
  · intro z hu
    have hm := mono_choice (by norm_num) ho hu
    linarith only [hm,hh]
  · intro z hu
    rcases lt_trichotomy z l with h|h|h
    · exact Or.inl (prior z h)
    · subst z
      obtain ⟨u,hu,v,hv,_,hc⟩ := hj.count
      have hl := (physical_branch ht hu ((hc u).mpr (Or.inl rfl))).1
      have hh' := (physical_branch ht hv ((hc v).mpr (Or.inr rfl))).1
      rcases (hc (T l)).mp (ho l) with h|h
      · left
        unfold f at h₃
        linarith only [hs.1,h₃,h,hl]
      right
      rw [h,← hh']
      linarith only [(abs_lt.mp (hr l ⟨le_rfl,hy.trans hz⟩).2.1).1]
    exact Or.inr (by linarith only [near z ⟨h,hu⟩,hj.right.2,h])
  · exact fun z hu => near z ⟨by linarith only [hu.1,hs.2.2],hu.2⟩
  intro z hu
  rw [add_sub_cancel] at hu
  have hm := branch_step hr hy hu.2.le hu.1
  rw [he.fixed] at hm
  have hd := (he.preceding z hu).1.unique (ho z) (he.outgoing z (Ico_subset_Icc_self hu)).1
  exact ⟨by linarith only [mono_choice (by norm_num) ho hu.1,hh],by rwa [hd]⟩

end Front
end Wits.Gaussian.V14.Saving
