/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterIndices
public import WitsBenchmark.V14SavingFrontResidual

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open PacketEstimate
set_option maxHeartbeats 3000000
variable {p : Parameters} {T f : ℝ → ℝ} {x l r a b : ℝ}

/-- The start of the induction is obtained from spacing, including the
    boundary cases a=5.20 and a=6.52. -/
theorem successor_above (hm : Locations f) (he : Exterior f T a b r) :
    10.134 < b := by
  obtain ⟨h₁,h₂,_⟩ := hm.bounds a b he.incoming.next
  rcases le_or_gt a 5.20 with ha|ha
  · linarith only [he.start.1,h₁ ⟨he.start.1,ha⟩]
  rcases le_or_gt a 6.52 with hb|hb
  · linarith only [ha,h₂ ⟨ha,hb⟩]
  linarith only [hb,he.spacing.1]

theorem incoming_marks (hn : Location.Located f) : MarkedIncoming T f :=
  fun _ a hi _ => hn.vertex a hi.center

/-- From the original first-cell computation through the center beyond 41.
    The price comparison, two numerical refutations and the two incoming
    estimates are explicit. The proof does not assume an initial bound on b,
    a separate risk bound at every step, a preselected trace, or a jump count. -/
theorem from_first_to_41 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hj : Junction (R (p.fit T)) x a l)
    (he : Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r) (hs : PacketEstimate.Separated (R (p.fit T)) x a l)
    (hm : Locations (R (p.fit T))) (hn : Location.Located (R (p.fit T)))
    (hc : Saving.JoinOne T (R (p.fit T)) r)
    (hd : ∀ z, JoinTwo T (R (p.fit T)) z)
    (h₀ : Opening.Entire p) (h₁ : Refute p false) (h₂ : Refute p true) :
    let f := R (p.fit T)
    Saving.Entered f T a b r ∧ b ∈ Ioo (10.134:ℝ) 19.70 ∧
    IncomingData T f r b ∧
    (∃ n ≤ 8, ∃ v, Chain T f n b v ∧ 41 < v) ∧
    (∀ z ∈ Icc a 41, Center f z →
      (z=a ∧ Next f z b ∧ ExactlyTwo f z b r ∧ (∀ y ∈ Icc z b, Tie f y ↔ y=r)) ∨
      (b ≤ z ∧ ∃! w : ℝ × ℝ, Step T f z w.1 w.2)) := by
  obtain ⟨h,hu⟩ := Saving.Front.initial_advance ht hp hk hj he hr hs hm hn hc h₀
  have hb := successor_above hm he
  have hi := base_step h hb hu
  obtain ⟨hchain,hall⟩ := cover_of_sweeps ht hp hk (incoming_marks hn) hd
    (sweep_of_refute h₁) (sweep_of_refute h₂) hi
  refine ⟨h,⟨hb,hu⟩,hi,hchain,?_⟩
  intro z hz hc'
  rcases hz.1.eq_or_lt with hza|hza
  · subst z
    exact Or.inl ⟨rfl,he.incoming.next,he.two,he.unique⟩
  have hl := he.incoming.next.2.2.2 z hc' hza
  exact Or.inr ⟨hl,hall z ⟨hl,hz.2⟩ hc'⟩

end Wits.Gaussian.V14.Geo.OuterTrial
