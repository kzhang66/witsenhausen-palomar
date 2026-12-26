/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoPoint
public import WitsBenchmark.V14GeoBridge

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}

def Split (T : ℝ → ℝ) (a : ℝ) :=
    ∀ x ≤ a, T x-a ≤ -5.59 ∨ -0.52 ≤ T x-a

theorem split (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hb : Center (R (p.fit T)) b) (ha : Center (R (p.fit T)) a)
    (hm : NearPair (R (p.fit T)) b a) : Split T a := by
  obtain ⟨h1,h2,h3,h4⟩ := hm
  obtain ⟨_,c,_,hcb,hca,⟨u,hu,v,hv,_,ho⟩,_,_,hr⟩ :=
    switch_of_gap_bounds ht hb h1 ha h2 h3.le h4.le
  have hw := (Remote.canonical_policy ht).opt
  rw [hk] at hw
  have hc := (ho u).mpr (Or.inl rfl)
  have h5 := on_both_sides ht hb h1 hc hu
    (by rw [abs_le];constructor <;> linarith [hcb.1,hcb.2] : |c-b| ≤ 4.15)
  have h6 := h5.2.2.1
  rw [(physical_branch ht hu hc).1] at h6
  have h7 : u-a ≤ -5.59 := by linarith [le_abs_self (u-b)]
  have h8 (x) (hx : x ∈ Icc c a) (hi : T x ∈ basin (R (p.fit T)) a) : -0.52 ≤ T x-a := by
    have h9 := (on_both_sides ht ha h2 (hw x) hi
      (by rw [abs_le];constructor <;> linarith [hx.1,hx.2,hca.2])).2.2.1
    rw [(physical_branch ht hi (hw x)).1] at h9
    linarith only [h9,neg_le_abs (T x-a)]
  intro x hx
  rcases lt_trichotomy x c with he|he|he
  · exact Or.inl (by linarith only [ordered (by norm_num) he (hw x) hc,h7])
  · subst x
    rcases (ho (T c)).mp (hw c) with h|h
    · exact Or.inl (by rw [h];exact h7)
    exact Or.inr (h8 c ⟨le_rfl,hx⟩ (by rwa [h]))
  exact Or.inr (h8 x ⟨he.le,hx⟩ ((hr x ⟨he,hx⟩).2 (T x) (hw x)))

theorem deficit_mono (hy : 1.5 ≤ y) :
    AntitoneOn (fun t => t * bell (y+t)) (Ici (5.59:ℝ)) := by
  have hd (x : ℝ) : HasDerivAt (fun t => t * bell (y+t))
      ((1-x*(y+x))*bell (y+x)) x := by
    refine HasDerivAt.congr_deriv (by simpa only [] using! (hasDerivAt_id' x).mul ((bell_diff _).comp x ((hasDerivAt_id' x).const_add y))) (Eq.symm ?_)
    simp only [Function.comp_apply]
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
  intro x hx
  have h : 5.59 ≤ x := interior_subset hx
  rw [(hd x).deriv]
  apply mul_nonpos_of_nonpos_of_nonneg _ (phi_pos 0 _).le
  have hh := mul_le_mul h (add_le_add hy h) (by norm_num) (by linarith)
  linarith

theorem remote_deficit (hy : 1.5 ≤ y) (hu : u-a ≤ -5.59 ∨ -0.52 ≤ u-a) :
    (a-0.62-u)*φ u (a+y) ≤ 5.59*bell (y+5.59) := by
  rcases hu with hu|hu
  · have h1 : 5.59 ≤ a-u := by linarith
    have ht := deficit_mono hy (show (5.59:ℝ) ∈ Ici (5.59:ℝ) from le_refl (5.59:ℝ)) h1 h1
    have he : φ u (a+y) = bell (y+(a-u)) := by
      rw [φ,bell,normalize,normalize]
      unfold W
      ring_nf
    rw [he]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (phi_pos 0 _).le) ht
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (phi_pos _ _).le)
    (mul_nonneg (by norm_num) (phi_pos 0 _).le)

end Wits.Gaussian.V14.Geo
