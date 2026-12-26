/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBlockUnpack
public import WitsBenchmark.PS0_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1600
variable {a b c d e i j k m n p q r t u v w x y z : ℕ} {dir : Bool}

variable {ps : List Head} {ls rs : List ℕ} {s f : ℕ}

theorem segment_valid (hg : Well ps) (hl : ps.length ≤ 864)
    (hv : Segment ps a ls b rs d s f) :
    a ≤ b ∧ (EastAll ps a ls → EastAll ps b rs) ∧
    (WestAll ps b rs → WestAll ps a ls) ∧
    (EastAll ps a ls → WestAll ps b rs → Answers ps a (b-a) d s f) := by
  induction hv with
  | @single t b d s f ls rs h =>
    rw [Nat.add_sub_cancel_left]
    exact ⟨Nat.le_add_right _ _,block_sound hg hl h⟩
  | @append a b c d e f g k i l m r _ _ h1 h2 =>
    obtain ⟨hab,hl1,hr1,he1⟩ := h1
    obtain ⟨hbc,hl2,hr2,he2⟩ := h2
    refine ⟨hab.trans hbc,hl2 ∘ hl1,hr1 ∘ hr2,?_⟩
    intro hp hq
    have ha := he1 hp (hr2 hq)
    have hb := he2 (hl1 hp) hq
    have hh : Answers ps (a+(b-a)) (c-b) g k i := by rwa [Nat.add_sub_of_le hab]
    rw [show c-a=b-a+(c-b) by omega]
    exact join_answers ha hh

theorem whole_segment (hg : Well ps) (hl : ps.length ≤ 864) (hk : ∀ p ∈ ps, p.1 ≤ b)
    (hv : Segment ps 0 (List.replicate ps.length 0) b (List.replicate ps.length 0) d s f) :
    Answers ps 0 b d s f := by
  simpa only [Nat.sub_zero] using
    (segment_valid hg hl hv).2.2.2 (start_east ps) (final_west hk)

end Wits.Gaussian.Reference.Rule.Block
