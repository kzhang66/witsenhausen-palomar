/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingNearInduction
public import WitsBenchmark.PracIncoming
public import WitsBenchmark.V14BridgeMatrixNeighbors
public import WitsBenchmark.V13StageCurveEqual_T

@[expose] public section

/-! E.16 with the two actual cuts retained. The lower and upper bounds
are precisely the two fields in the definition of OneSided.LaterOnly
in V14SlopeThrough. The proof follows the actual tie along Chain. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Parameters Reference Transfer Central Local Local.Low Trace Gain
open Packet PacketEstimate Saving.Near MatrixProof
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {T : ℝ → ℝ} {p q r x y z b c s : ℝ}

theorem positioned_tie (ht : T ∈ classical.canonical) (hj : q ∈ jumps T) :
    Tie (R (classical.fit T)) q := by
  have hk : classical.k^2 = 0.04 := by norm_num [classical]
  have h₀ := V13.Expansion.left_opt ht q
  have h₁ := (Remote.canonical_policy ht).opt q
  rw [hk] at h₀ h₁
  exact ⟨leftSignal T q,T q,hj,h₀,h₁⟩

/-- Once the right cut has been identified, the trace at the left cut
is forced by uniqueness in the incoming basin and uniqueness of the outgoing tie. -/
theorem positioned_left (ht : T ∈ classical.canonical)
    (hi : IncomingData T (R (classical.fit T)) r x)
    (hs : Step T (R (classical.fit T)) x s y)
    (hp : p ∈ jumps T) (hn : MatrixProof.Next T p (x+s)) : p=r := by
  have hr : r ∈ jumps T := by
    change leftSignal T r < T r
    linarith only [hi.jump]
  have hlt : r < x+s := by linarith only [(limits x).1,hi.length.1,hs.advance.1]
  rcases lt_trichotomy p r with h|h|h
  · exact (hn.2 r ⟨h,hlt⟩ hr).elim
  · exact h
  rcases le_total p x with hpx|hpx
  · obtain ⟨_,hprof⟩ := hi.profile
    obtain ⟨u,v,huv,hu,hv⟩ := positioned_tie ht hp
    have hside := (hprof.2.2.2.2.2.2.1 p ⟨h,hpx⟩).2
    have e₁ := (physical_branch ht (hside _ hu) hu).1
    have e₂ := (physical_branch ht (hside _ hv) hv).1
    exact (huv.ne (e₁.symm.trans e₂)).elim
  have hxy : x+s ≤ y := by linarith only [(limits y).1,hs.incoming.length.1]
  have he := (hs.unique p ⟨hpx,hn.1.le.trans hxy⟩).mp (positioned_tie ht hp)
  exact (hn.1.ne he).elim

/-- Locate the reached step using only Passage, before using any
numerical estimates of curvature. Both endpoints are those of Next. -/
theorem positioned_step (ht : T ∈ classical.canonical)
    {n : ℕ} (H : Chain T (R (classical.fit T)) n b c)
    (hi : IncomingData T (R (classical.fit T)) r b)
    (hl : 6.45 ≤ r) (hv : 41 < c) (hx : b < q) (hw : q ≤ 41)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    ∃ x s y, 6.45 ≤ p ∧ x ≤ 41 ∧ IncomingData T (R (classical.fit T)) p x ∧
      Step T (R (classical.fit T)) x s y ∧ q=x+s := by
  induction H generalizing r with
  | start => exact (not_lt_of_ge (hx.le.trans hw) hv).elim
  | @add n x s y c hs _ ih =>
    rcases le_or_gt q y with h|h
    · have hq' := (hs.unique q ⟨hx.le,h⟩).mp (positioned_tie ht hq)
      subst q
      have hp' := positioned_left ht hi hs hp hn
      subst p
      exact ⟨x,s,y,hl,hx.le.trans hw,hi,hs,rfl⟩
    exact ih hs.incoming (by linarith only [hi.first,hs.advance.1]) hv h

/-- The E.16 condition LaterOnly with arc, LowBound and HighBound
unfolded. No test on arbitrary grid intervals is assumed. -/
def LaterPremise (T : ℝ → ℝ) : Prop :=
  ∀ {ℓ a d z}, 6.45 ≤ ℓ → a ≤ 41 → IncomingData T (R (classical.fit T)) ℓ a →
    Step T (R (classical.fit T)) a d z →
    (∀ t ∈ Icc ℓ (a+d), 23959/26025 < deriv (deriv (R (classical.fit T)))
      (if t=a+d then leftSignal T (a+d) else T t)/2) ∧
    (∀ t ∈ Icc ℓ (a+d), deriv (deriv (R (classical.fit T)))
      (if t=a+d then leftSignal T (a+d) else T t)/2 < 979/525)

theorem positioned_half (ht : T ∈ classical.canonical)
    {n : ℕ} (H : Chain T (R (classical.fit T)) n b c)
    (hi : IncomingData T (R (classical.fit T)) r b)
    (hl : 6.45 ≤ r) (hv : 41 < c) (hc : LaterPremise T)
    (p q : ℝ) (hx : b < q) (hw : q ≤ 41)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hn : MatrixProof.Next T p q) :
    ∀ t ∈ Ioo p q, 0.92 ≤ deriv (deriv (R (classical.fit T))) (T t)/2 := by
  obtain ⟨a,d,y,h₀,h₁,hi',hs,h₂⟩ := positioned_step ht H hi hl hv hx hw hp hq hn
  subst q
  intro t ht'
  have h := (hc h₀ h₁ hi' hs).1 t (Ioo_subset_Icc_self ht')
  rw [if_neg ht'.2.ne] at h
  exact (by norm_num : (0.92:ℝ) ≤ 23959/26025).trans h.le

end Wits.Gaussian.V14.Inward.Reach.Joint
