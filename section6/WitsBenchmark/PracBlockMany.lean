/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBlockLine

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1600
variable {a b c d e i j k m n p q r t u v w x y z : ℕ} {dir : Bool}

variable {ps : List Head} {ls rs : List ℕ}

def Well (ps : List Head) := ∀ h ∈ ps, Good h
def EastAll (ps : List Head) (t : ℕ) (ls : List ℕ) := List.Forall₂ (fun h a => East h t a) ps ls
def WestAll (ps : List Head) (t : ℕ) (ls : List ℕ) := List.Forall₂ (fun h a => West h t a) ps ls
def packet (ps : List Head) (t b : ℕ) :=
  (ps.map (fun h => intervalCode h t b * encode h.2.1)).sum

theorem blocks_agree (hg : Well ps) (hc : collect b t ps ls rs < invalid b) :
    (EastAll ps t ls → EastAll ps (t+b) rs) ∧
    (WestAll ps (t+b) rs → WestAll ps t ls) ∧
    (EastAll ps t ls → WestAll ps (t+b) rs → collect b t ps ls rs = packet ps t b) := by
  induction ps generalizing ls rs with
  | nil =>
    cases ls <;> cases rs <;> simp only [collect,lt_self_iff_false] at hc
    · exact ⟨fun _ => .nil,fun _ => .nil,fun _ _ => rfl⟩
  | cons p ps ih =>
    cases ls with
    | nil => simp [collect] at hc
    | cons l ls =>
      cases rs with
      | nil => simp [collect] at hc
      | cons r rs =>
        rw [collect] at hc
        have hh := across_line (hg p List.mem_cons_self) ((Nat.le_add_right _ _).trans_lt hc)
        have he := ih (fun h hd => hg h (List.mem_cons_of_mem _ hd)) ((Nat.le_add_left _ _).trans_lt hc)
        refine ⟨?_,?_,?_⟩
        · intro hl
          cases hl with
          | cons hp ht => exact .cons (hh.1 hp) (he.1 ht)
        · intro hr
          cases hr with
          | cons hp ht => exact .cons (hh.2.1 hp) (he.2.1 ht)
        intro hl hr
        cases hl with
        | cons ha hb =>
          cases hr with
          | cons hd hf =>
            rw [collect,hh.2.2 ha hd,he.2.2 hb hf]
            simp only [packet,List.map_cons,List.sum_cons]

theorem start_east (ps : List Head) : EastAll ps 0 (List.replicate ps.length 0) := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    rw [List.length_cons,List.replicate_succ]
    exact .cons (fun h => (Nat.not_lt_zero _ h).elim) ih

theorem final_west (hk : ∀ p ∈ ps, p.1 ≤ t) : WestAll ps t (List.replicate ps.length 0) := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    rw [List.length_cons,List.replicate_succ]
    exact .cons (fun h => (not_lt.mpr (hk p List.mem_cons_self) h).elim)
      (ih fun q h => hk q (List.mem_cons_of_mem _ h))

end Wits.Gaussian.Reference.Rule.Block
