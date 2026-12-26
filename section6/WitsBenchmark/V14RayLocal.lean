/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayLocalHard

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}

def LocalTests := ∀ i,
  (∀ n, 310 < n → n < 480 → ¬(i = false ∧ n = 376) → ¬(i = true ∧ n = 384) →
    lowTest i n = true) ∧
  (∀ m ≤ 9, ∀ k ≤ 200, ¬(i = false ∧ m = 3 ∧ k = 35) →
    ¬(i = false ∧ m = 8 ∧ k = 25) → Jet.test i m k = true)

theorem local_high (h : LocalTests) (i : Bool) (hm : m ≤ 9) (hk : k ≤ 200) :
    Jet.test i m k = true := by
  by_cases ha : i = false ∧ m = 3 ∧ k = 35
  · rcases ha with ⟨rfl,rfl,rfl⟩
    exact Jet.closest_price
  by_cases hb : i = false ∧ m = 8 ∧ k = 25
  · rcases hb with ⟨rfl,rfl,rfl⟩
    exact Jet.closest_neighbor
  exact (h i).2 m hm k hk ha hb

theorem bills_of_local (h : LocalTests) (i : Bool) : Bills i := by
  constructor
  · intro n hl hu
    by_cases ha : n ≤ 310
    · exact Box.before_range n hl ha i
    by_cases hb : 630 ≤ n
    · exact Box.low_range n hb (by omega) i
    by_cases hc : 480 ≤ n
    · exact Box.after_range n hc (by omega) i
    apply one_low
    by_cases hx : i = false ∧ n = 376
    · rcases hx with ⟨rfl,rfl⟩
      exact low_tight_false
    by_cases hy : i = true ∧ n = 384
    · rcases hy with ⟨rfl,rfl⟩
      exact low_tight_true
    exact (h i).1 n (by omega) (by omega) hx hy
  intro m hm n hu
  by_cases ha : n ≤ 4200
  · exact Box.head_range n (Nat.zero_le _) ha i m hm
  by_cases hb : 5640 ≤ n
  · exact Box.tail_range n hb hu.le i m hm
  let k := peak (H i m) (49500+n) 200
  have hk : k ≤ 200 := peak_le ..
  have he := Jet.at_site i hm hk (local_high h i hm hk)
    (by omega : 4200 < n) (by omega : n < 5640)
  rw [Jet.price_eq (n:=n) i m k (by omega) (by omega)] at he
  change request (H i m) (49500+n) k + 0.000062 ≤ highBill i m n
  rw [request,node_high]
  linarith only [he]

theorem finite_of_local (h : LocalTests) : FiniteTests :=
  finite_of_knots fun i => knots_of_bills (bills_of_local h i)

theorem exterior_of_local (h : LocalTests) : FloorTests :=
  guarantee (finite_of_local h)

theorem local_count :
    (480-311)*2-2 + (201*20-2) = (4354:ℕ) ∧
    ((480-311)*2-2)*7500 + (201*20-2)*4*600 = (12163200:ℕ) := by decide +kernel

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
