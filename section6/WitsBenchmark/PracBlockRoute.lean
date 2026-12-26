/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBlockSmall
public import WitsBenchmark.PracRuleRawSeed
public import WitsBenchmark.PracNodeIntegers

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1600
variable {a b c d e i j k m n p q r t u v w x y z : ℕ} {dir : Bool}

def couple (p : ℤ × ℤ) := edge p.1.toNat p.2.toNat

theorem advance_code {p : ℤ × ℤ}
    (hw : 0 ≤ p.1) (hr : 0 ≤ p.2) (h : p.1.toNat < unitB) :
    nextB (couple p) = couple (stepI p) := by
  rw [couple,edge_restore h,couple,stepI]
  dsimp only
  have hd : (decay:ℤ) = driftI := by rw [← drift_exact,Raw.decay_computed];rfl
  have eq (x y : ℕ) :
      ((x*y) >>> 226) = ((x:ℤ)*y/(S:ℤ)).toNat := by
    rw [Nat.shiftRight_eq_div_pow,← Nat.cast_mul,← Int.natCast_ediv,Int.toNat_natCast]
    rfl
  rw [eq,eq,Int.toNat_of_nonneg hw,Int.toNat_of_nonneg hr,hd]

theorem walk_coupled {M : ℤ} {x : ℝ} (hm : 0 ≤ cents M) (hm' : cents M ≤ 1)
    (ha : 0 ≤ x) (hb : x ≤ dx) (n : ℕ) :
    walk (couple (initialR M x)) n = couple (cursor M x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨⟨hw,h⟩,⟨hr,_⟩,_⟩ := small_cursor hm hm' ha hb n
    rw [walk,ih,advance_code hw hr h,cursor]

theorem walk_weight {M : ℤ} {x : ℝ} (hm : 0 ≤ cents M) (hm' : cents M ≤ 1)
    (ha : 0 ≤ x) (hb : x ≤ dx) (n : ℕ) :
    (low (walk (couple (initialR M x)) n):ℤ) =
      if n < 18720 then (cursor M x n).1 else 0 := by
  obtain ⟨⟨hw,h⟩,_,hz⟩ := small_cursor hm hm' ha hb n
  rw [walk_coupled hm hm' ha hb,couple,edge_low h,Int.toNat_of_nonneg hw]
  split
  · rfl
  exact hz (by omega)

theorem clean_seed {M : ℤ} {x : ℝ} (hm : 0 ≤ cents M) (hm' : cents M ≤ 1)
    (ha : 0 ≤ x) (hb : x ≤ dx) : Clean (couple (initialR M x)) := by
  obtain ⟨⟨_,hw⟩,⟨_,hr⟩,_⟩ := small_cursor hm hm' ha hb 0
  exact edge_clean hw hr

end Wits.Gaussian.Reference.Rule.Block
