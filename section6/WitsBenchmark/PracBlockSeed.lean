/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleCollect
public import WitsBenchmark.PracBlockCore_M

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
def blockHead (a : Atom) (p : Launch) : Head :=
  ((p.1+87361).toNat,(a.2.1+offset).toNat,
    edge p.2.1.toNat p.2.2.1.toNat,edge p.2.2.2.1.toNat p.2.2.2.2.toNat)

def headAt (a : Atom) := blockHead a (launchR a)
def psOf (cs : List Piece) := (tuples cs).flatten.map headAt

theorem from_starts (cs : List Piece) :
    psOf cs = List.zipWith blockHead (tuples cs).flatten (starts cs).flatten := by
  rw [starts,← List.map_flatten,List.zipWith_map_right,List.zipWith_self]
  rfl

theorem site_limits {U : ℤ} (hu : |cents U| ≤ 65) :
    -67600 ≤ lowerSite U ∧ lowerSite U ≤ 67600 := by
  rw [lower_index]
  have hlo : (-(67600:ℤ):ℤ) ≤ ⌊1040*cents U⌋ := Int.le_floor.mpr (by
    push_cast;linarith only [(abs_le.mp hu).1])
  have hhi : ⌊1040*cents U⌋ < (67601:ℤ) := Int.floor_lt.mpr (by
    push_cast;linarith only [(abs_le.mp hu).2])
  omega

theorem offset_limits {U : ℤ} (hu : |cents U| ≤ 65) :
    0 ≤ U+offset ∧ (U+offset).toNat < 2^234 := by
  rw [cents,abs_div,abs_of_pos positive,div_le_iff₀ positive] at hu
  have hi : |U| ≤ (offset:ℤ) := by
    change |U| ≤ ((65*S:ℕ):ℤ)
    exact_mod_cast hu
  have h := abs_le.mp hi
  have hh : 2*offset < 2^234 := by decide +kernel
  omega

end Wits.Gaussian.Reference.Rule.Block
