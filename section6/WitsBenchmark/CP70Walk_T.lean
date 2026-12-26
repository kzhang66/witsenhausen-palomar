/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP66Blocks_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Reference Local Local.Low Trace Packet PacketEstimate Saving.Near

set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T f : ℝ → ℝ} {a b r : ℝ}

def LocalStart (T f : ℝ → ℝ) : Prop :=
  ∀ ⦃r a⦄, IncomingData T f r a → a ≤ 41 →
    (∃ q b, Step T f a q b) ∨ Expensive T f r a


theorem walk (hs : LocalStart T f) (n : ℕ) (hi : IncomingData T f r a) :
    ∃ j ≤ n, ∃ b, Chain T f j a b ∧
      (41 < b ∨ j = n ∨ ∃ t, Expensive T f t b) := by
  induction n generalizing r a with
  | zero => exact ⟨0,le_rfl,a,.start a,Or.inr (Or.inl rfl)⟩
  | succ n ih =>
    rcases lt_or_ge 41 a with h|h
    · exact ⟨0,Nat.zero_le _,a,.start a,Or.inl h⟩
    rcases hs hi h with ⟨q,b,hb⟩|hc
    · obtain ⟨j,hj,d,hd,hz⟩ := ih hb.incoming
      refine ⟨j+1,by omega,d,.add hb hd,?_⟩
      rcases hz with he|he|he
      · exact Or.inl he
      · exact Or.inr (Or.inl (by omega))
      exact Or.inr (Or.inr he)
    exact ⟨0,Nat.zero_le _,a,.start a,Or.inr (Or.inr ⟨r,hc⟩)⟩



end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
