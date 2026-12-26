/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.Main96Chain_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
open Geo.OuterTrial.FineGate Saving.Near
set_option maxHeartbeats 7000000
set_option maxRecDepth 36000
set_option autoImplicit false
set_option Elab.async false
variable {S T h : ℝ → ℝ} {a b d : ℝ} {n : ℕ}

def Spread131 (S : ℝ → ℝ) (a d : ℝ) : Prop :=
  ∀ x ∈ CutSet classical S a d, ∀ y ∈ CutSet classical S a d, x < y → 4.2 < y-x

/-- All cuts of a continuation chain, including the first and last, have
the stated margins at its two ends. Distinct cuts need not be adjacent. -/
theorem chain_margins131 (ht : T ∈ classical.canonical) (he : S =ᵐ[classical.source] T)
    (w : Saving.Near.Chain T (R (classical.fit T)) n a d)
    (ha : ¬ Irremovable classical S a) :
    (∀ x ∈ CutSet classical S a d, a+2.30 < x ∧ x+1.9 < d) ∧ Spread131 S a d := by
  induction w with
  | start a =>
    have empty (x : ℝ) (hx : x ∈ CutSet classical S a a) : False := by
      have e := le_antisymm hx.1.2 hx.1.1
      exact ha (e ▸ hx.2)
    exact ⟨fun x hx => (empty x hx).elim,fun x hx => (empty x hx).elim⟩
  | @add n a q b d u w ih =>
    have hab := u.next.2.2.1
    have hbd : b ≤ d := by
      have hn : (0:ℝ) ≤ (n:ℝ) := by positivity
      linarith only [chain_gain w,hn]
    have hr : a+q+1.9 < b := by linarith only [u.displacement.1,u.incoming.offset.1]
    have pair := (step_cuts95 ht he u).1
    have hb : ¬ Irremovable classical S b := by
      intro hv
      have j : b ∈ CutSet classical S a b := ⟨⟨hab.le,le_rfl⟩,hv⟩
      rw [pair,Set.mem_singleton_iff] at j
      linarith only [hr,j]
    obtain ⟨ends,sep⟩ := ih hb
    have split (x : ℝ) (hx : x ∈ CutSet classical S a d) :
        x = a+q ∨ x ∈ CutSet classical S b d := by
      rwa [split_cuts95 S hab.le hbd,pair,Set.mem_union,Set.mem_singleton_iff] at hx
    constructor
    · intro x hx
      rcases split x hx with h|h
      · exact ⟨by linarith only [h,u.advance.1],by linarith only [h,hr,hbd]⟩
      exact ⟨by linarith only [(ends x h).1,hab],(ends x h).2⟩
    intro x hx y hy xy
    rcases split y hy with g|g
    · rcases split x hx with t|t
      · linarith only [g,t,xy]
      linarith only [g,(ends x t).1,hr,xy]
    rcases split x hx with t|t
    · linarith only [t,hr,(ends y g).1]
    exact sep x t y g xy


end Wits.Gaussian.V14.Staircase.Central77
