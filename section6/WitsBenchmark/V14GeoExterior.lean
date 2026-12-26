/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSuccessor
public import WitsBenchmark.V14GeoTests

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

structure Exterior (f T : ℝ → ℝ) (a b r : ℝ) : Prop where
  start : a ∈ Ioo (4:ℝ) 11.222
  incoming : Incoming f a b r (T r)
  spacing : b-a ∈ Ioo (4.60:ℝ) 8.30
  two : ExactlyTwo f a b r
  unique : ∀ x ∈ Icc a b, Tie f x ↔ x=r
  preceding : ∀ x ∈ Ico a r, OneSide f a x
  outgoing : ∀ x ∈ Icc a r, BranchData f a x
  strict : StrictMonoOn (inverseBranch f a) (Icc a r)
  fixed : inverseBranch f a a = a
  left : inverseBranch f a r = leftSignal T r
  distance : r-a ∈ Ioo (2.15:ℝ) 4.15
  displacement : T r-a ∈ Ioo (4.60:ℝ) 8.15
  positive : 0 < T r-r
  risk : f (T r) < 0.32
  jump : 4.20 < T r-leftSignal T r

theorem exterior_at (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a) (hm : R (p.fit T) a < 0.16) (hp : a ∈ Ioo (4:ℝ) 11.222)
    (hx : OutCut (R (p.fit T)) T a r) (hc : ComparisonAt p T a r)
    (hf : FutureAt (p.fit T) T a r) (hn : Comparisons p T a r) :
    ∃ b, Exterior (R (p.fit T)) T a b r := by
  have hu := hx.2.2.2.2.2.2.2.2.2 (genuine hc hp hx hn)
  have ho := hu.2.1
  obtain ⟨h1,h2,h3,h4,h5⟩ := passed hc hp hx hf hn hu
  obtain ⟨b,hb⟩ := immediate ht hk ha hx ho (sub_pos.mp h3) (by linarith)
  have hj : 4.20 < T r-leftSignal T r := by
    linarith only [h5,hx.2.2.2.2.2.2.1]
  have htwo : ExactlyTwo (R (p.fit T)) a b r := by
    refine ⟨leftSignal T r,hx.2.2.2.1,T r,hb.member,by linarith,fun v => ⟨?_,?_⟩⟩
    · intro hv
      rcases hx.2.2.2.2.2.2.2.2.1 v hv with h|h
      · exact Or.inl h
      obtain ⟨_,_,hv1,hv2,_⟩ := passed hc hp hx hf hn h
      obtain ⟨c,hc'⟩ := immediate ht hk ha hx hv (sub_pos.mp hv1) (by linarith)
      have he := next_unique hb.next hc'.next
      subst c
      exact Or.inr (unique_branch (actual ht) hc'.member hb.member hv ho)
    rintro (rfl|rfl)
    · exact hx.2.2.2.2.1
    exact ho
  have hg : b-a < 8.30 := by
    apply lt_of_not_ge
    intro hh
    apply no_far_floor hc hp hx hn
    intro s hs
    exact far (actual ht) hb.next.2.1 (tracked hb.right hb.member ho) hh hs _
  obtain ⟨h6,h7,h8,h9⟩ := outgoing_piece ht ha hm hx h1.2.le
  exact ⟨b,hp,hb,⟨by linarith [hb.length.1,h2.1],hg⟩,htwo,
    continuous_switch hx.2.1 hb.right htwo,hx.2.1,h6,h7,h8,h9,h1,h2,h3,h4,hj⟩

theorem exterior (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a) (hm : R (p.fit T) a < 0.16) (hp : a ∈ Ioo (4:ℝ) 11.222)
    (hn : ∀ r, OutCut (R (p.fit T)) T a r → Comparisons p T a r) :
    ∃ r b, Exterior (R (p.fit T)) T a b r := by
  obtain ⟨r,hx,hc,hf⟩ := actual_comparison ht hk ha hm
  exact ⟨r,exterior_at ht hk ha hm hp hx hc hf (hn r hx)⟩

/-- Equation (E.26) in the canonical right-continuous convention. -/
theorem coordinates (f T : ℝ → ℝ) (a b r : ℝ) :
    let q := r-a
    let u := T r
    let d := u-a
    let D := d-q
    let V := f u
    let L := b-r
    r=a+q ∧ u=a+d ∧ u=r+D ∧ V=f u ∧ L=b-r ∧ D=u-r ∧ L=b-a-q := by
  dsimp only
  exact ⟨by ring,by ring,by ring,rfl,rfl,by ring,by ring⟩

end Wits.Gaussian.V14.Geo
