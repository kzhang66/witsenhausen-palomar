/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main90Contacts
public import WitsBenchmark.Main88Combined_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
open Geo.OuterTrial.FineGate Saving.Near
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
set_option autoImplicit false
set_option Elab.async false
variable {S T f h : ℝ → ℝ} {a b r x l : ℝ}

/-- The first positive center strictly beyond 4, its successor and the tie
    between the two. Minimality is among all centers, independent of labels. -/
def Anchor95 (T f : ℝ → ℝ) (a b r : ℝ) : Prop :=
  Geo.Exterior f T a b r ∧ (∀ y, Center f y → 4 < y → a ≤ y)

theorem anchor95_of_junction (hx : |x| ≤ 4) (hj : Junction f x a l)
    (e : Geo.Exterior f T a b r) : Anchor95 T f a b r :=
  ⟨e, fun y hy hy' => hj.pair.2.2.2 y hy ((abs_le.mp hx).2.trans_lt hy')⟩

theorem anchor95_unique {c d s : ℝ} (u : Anchor95 T f a b r)
    (v : Anchor95 T f c d s) : a=c ∧ b=d ∧ r=s := by
  have hac := le_antisymm (u.2 c v.1.incoming.next.1 v.1.start.1)
    (v.2 a u.1.incoming.next.1 u.1.start.1)
  subst c
  have hbd := Geo.next_unique u.1.incoming.next v.1.incoming.next
  subst d
  have hr : r ∈ Icc a b :=
    ⟨by linarith only [u.1.distance.1], by linarith only [u.1.distance.2,u.1.spacing.1]⟩
  exact ⟨rfl,rfl,(v.1.unique r hr).mp ((u.1.unique r hr).mpr rfl)⟩

def FirstSite95 (S T : ℝ → ℝ) : Prop :=
  ∃! w : ℝ × ℝ × ℝ,
    Anchor95 T (R (classical.fit T)) w.1 w.2.1 w.2.2 ∧
    w.2.1 ∈ Ioo (10.134:ℝ) 19.522 ∧ w.2.2 ∈ Ioo (6.15:ℝ) 15.372 ∧
    Contact T w.2.2 w.2.1 ∧
    ∀ V, V =ᵐ[classical.source] S → EssentialJump V w.2.2 4.2

theorem first_site95 (ht : T ∈ classical.canonical) (he : S =ᵐ[classical.source] T) :
    FirstSite95 S T := by
  have hk : classical.k = 0.2 := by norm_num [classical]
  obtain ⟨x,a,b,_,l,r,hx,hj,e,_⟩ := (canonical_main T ht).2.2
  have u := anchor95_of_junction hx hj e
  have hb := next_center90 (E5.located ht hk (by norm_num [classical])).2.2 e
  have w := contact_of_exterior ht hk e
  have hr : r ∈ Ioo (6.15:ℝ) 15.372 :=
    ⟨by linarith only [e.start.1,e.distance.1],by linarith only [e.start.2,e.distance.2]⟩
  refine ⟨(a,b,r),⟨u,⟨hb,w.fixed_range.2⟩,hr,w,?_⟩,?_⟩
  · intro V hv
    apply transfer_jump ht (hv.trans he) (by norm_num)
    change (4.2 : ℝ) < T r - leftSignal T r
    linarith only [e.jump]
  · rintro ⟨c,d,s⟩ ⟨v,_⟩
    change Anchor95 T (R (classical.fit T)) c d s at v
    obtain ⟨h₁,h₂,h₃⟩ := anchor95_unique v u
    exact Prod.ext h₁ (Prod.ext h₂ h₃)

theorem every_optimal_sites95 (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum) :
    ∃ T ∈ classical.canonical, S =ᵐ[classical.source] T ∧ h =ᵐ[volume] classical.fit T ∧
      FirstSite95 S T ∧ ∃ U ∈ classical.canonical, U =ᵐ[classical.source] Remote.flipLaw T ∧
        FirstSite95 (Remote.flipLaw S) U := by
  obtain ⟨T,ht,he,hh,_,_,_,U,hu,hf,he',_,_⟩ :=
    (every_optimal_central ha ho (by norm_num [classical]) (by norm_num [classical])).1
  exact ⟨T,ht,he,hh,first_site95 ht he,U,hu,hf,first_site95 hu he'⟩

/-- The quantitative entry data suffice. The location of the next center
    and its incoming estimates are consequences, not additional inputs. -/
theorem passage95_of_entry (ht : T ∈ classical.canonical)
    (u : Anchor95 T (R (classical.fit T)) a b r)
    (hen : Saving.Entered (R (classical.fit T)) T a b r)
    (adv : Advances T (R (classical.fit T))) : Passage classical T := by
  obtain ⟨x,c,d,_,l,s,hx,hj,e,_,hr,hsep⟩ := (canonical_main T ht).2.2
  obtain ⟨h₁,h₂,h₃⟩ := anchor95_unique (anchor95_of_junction hx hj e) u
  subst c
  subst d
  subst s
  have hk : classical.k = 0.2 := by norm_num [classical]
  have hb := next_center90 (E5.located ht hk (by norm_num [classical])).2.2 e
  have hd : b < 19.70 := by linarith only [e.start.2,e.spacing.2]
  have hi := base_step hen hb hd
  refine ⟨x,a,b,l,r,hx,hj,e,hr,hsep,hen,⟨hb,hd⟩,hi,reaches_41 adv hi,?_⟩
  intro z hz hc
  rcases hz.1.eq_or_lt with hza|hza
  · subst z
    exact Or.inl ⟨rfl,e.incoming.next,e.two,e.unique⟩
  have hl := e.incoming.next.2.2.2 z hc hza
  exact Or.inr ⟨hl,all_after adv hi hc ⟨hl,hz.2⟩⟩

end Wits.Gaussian.V14.Staircase.Central77
