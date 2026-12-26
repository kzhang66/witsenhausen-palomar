/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBlockColumn

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1600
variable {a b c d e i j k m n p q r t u v w x y z : ℕ} {dir : Bool}

variable {h : Head} {l r : ℕ}

theorem strip_encoding {x : ℕ} (hs : x * encode v < invalid b) : x < invalid b := by
  have hh : 0 < encode v := by unfold encode;omega
  exact (Nat.le_mul_of_pos_right x hh).trans_lt hs

theorem across_line (hg : Good h) (hs : line b t h l r < invalid b) :
    (East h t l → East h (t+b) r) ∧
    (West h (t+b) r → West h t l) ∧
    (East h t l → West h (t+b) r →
      line b t h l r = intervalCode h t b * encode h.2.1) := by
  simp only [line] at hs ⊢
  have hc := strip_encoding hs
  by_cases hk : h.1 ≤ t
  · rw [if_pos hk] at hc ⊢
    refine ⟨?_,fun _ h' => by omega,?_⟩
    · intro hl _
      rw [in_east hk hl] at hc
      have he := (forward (walk_clean hg.2.2 _) le_rfl hc).1
      rw [← walk_add,show t-h.1+b=t+b-h.1 by omega] at he
      exact he
    intro hl _
    rw [in_east hk hl] at hc ⊢
    rw [(forward (walk_clean hg.2.2 _) le_rfl hc).2,full_east hk]
  rw [if_neg hk] at hc ⊢
  by_cases hu : t+b ≤ h.1
  · rw [if_pos hu] at hc ⊢
    refine ⟨fun _ h' => by omega,?_,?_⟩
    · intro hr _
      rw [in_west hu hr] at hc
      have he := (backward (walk_clean hg.2.1 _) le_rfl hc).1
      rw [← walk_add,show h.1-(t+b)+b=h.1-t by omega] at he
      exact he
    intro _ hr
    rw [in_west hu hr] at hc ⊢
    rw [(backward (walk_clean hg.2.1 _) le_rfl hc).2,full_west hu]
  rw [if_neg hu] at hc ⊢
  have hw := backward hg.2.1 (show h.1-t ≤ b by omega)
    ((Nat.le_add_right _ _).trans_lt hc)
  have he := forward hg.2.2 (show t+b-h.1 ≤ b by omega) ((Nat.le_add_left _ _).trans_lt hc)
  refine ⟨fun _ _ => he.1,fun _ _ => hw.1,fun _ _ => ?_⟩
  rw [hw.2,he.2,two_sides (by omega : t<h.1) (by omega : h.1<t+b)]

end Wits.Gaussian.Reference.Rule.Block
