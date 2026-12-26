/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBlockAtom
public import WitsBenchmark.PracRuleChargeI
public import WitsBenchmark.PracBlockMom

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1600
variable {a b c d e i j k m n p q r t u v w x y z : ℕ} {dir : Bool}

open Raw
variable {cs : List Piece}

theorem packed_heads (hc : Checked cs) (hi : InRange cs) :
    Well (psOf cs) ∧ ∀ p ∈ psOf cs, p.1 ≤ 174720 := by
  have aux (p : Head) (hp : p ∈ psOf cs) : Good p ∧ p.1 ≤ 174720 := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    obtain ⟨l,hl,ha⟩ := List.mem_flatten.mp ha
    obtain ⟨c,hc',rfl⟩ := List.mem_map.mp hl
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
    obtain ⟨⟨h0,h1⟩,h2,_⟩ := mass_enclosure (hc.2 _ hc') hd
    exact admissible_head _ h0 (h1.trans h2) (inside_signal hi hc' d)
  exact ⟨fun p hp => (aux p hp).1,fun p hp => (aux p hp).2⟩

theorem lev_get (cs : List Piece) (j k : ℕ) :
    (lev (psOf cs) j k:ℤ) = ∑ i : Slot cs,
      (atCol (headAt (sourceI cs i,signalI cs i,massI cs i)) j:ℤ) *
      ((headAt (sourceI cs i,signalI cs i,massI cs i)).2.1:ℤ)^k := by
  let f (a : Atom) := (atCol (headAt a) j:ℤ)*((headAt a).2.1:ℤ)^k
  rw [← total_get cs f]
  simp only [lev,psOf,Nat.cast_list_sum,List.map_map,Function.comp_def,
    Nat.cast_mul,Nat.cast_pow,List.map_flatten,List.sum_flatten,totalI,f]

theorem lev_raw (hc : Checked cs) (hi : InRange cs) (j k : ℕ) :
    (lev (psOf cs) j k:ℤ) =
      ∑ i : Slot cs, computedRows (massI cs) (signalI cs) (j-87360) i *
        (signalI cs i+offset)^k := by
  rw [lev_get]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨⟨h0,h1⟩,h2,_⟩ := mass_enclosure (hc.2 _ (cs.get_mem i.1)) (nodes.get_mem i.2)
  have hu : |cents (signalI cs i)| ≤ 65 := inside_signal hi (cs.get_mem i.1) _
  rw [at_site (M:=massI cs i) _ h0 (h1.trans h2) hu,head_eq]
  dsimp only
  rw [Int.toNat_of_nonneg (offset_limits hu).1]
  rfl

end Wits.Gaussian.Reference.Rule.Block
