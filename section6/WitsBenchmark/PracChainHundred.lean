/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainFullSpan

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

def standard100 (U : Finset ℤ) := ∑ k ∈ U, 35*(pointMass k:ℤ)

def tail100 (U : Finset ℤ) (v : Vertex) : ℤ :=
  match v.kind with
  | .coarse j => ∑ k ∈ U, if |k-coord v| ≤ 99 then 100*(lowNat (coord v) (16+j.val) k:ℤ)
                            else 35*(pointMass k:ℤ)
  | .fine _ _ => standard100 U + 100*(endFee (coord v) (fringe U v) (massKey v):ℤ)

def opening (v : Vertex) := tail100 (untilFirst v) v
def closing (v : Vertex) := tail100 (beyondLast v) v

theorem standard_eq (U : Finset ℤ) :
    (standard100 U:ℝ)=100*(10^11*regular U) := by
  unfold standard100 regular budget cash feeMass
  rw [Int.cast_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  push_cast
  ring

theorem standard_total : standard100 Numbers.window = 3499781991720 := by
  unfold standard100
  rw [← Finset.mul_sum,← Nat.cast_sum,total_mass]
  norm_num

theorem scaled_end (U : Finset ℤ) (v : Vertex) :
    (tail100 U v:ℝ)=100*(10^11*tailCost U v) := by
  unfold tail100 tailCost
  cases v.kind with
  | coarse j =>
    simp only [Int.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold cash feeMass
    split <;> push_cast <;> ring
  | fine l r =>
    simp only [Int.cast_add,standard_eq,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,feeMass]
    ring

theorem floor_hundred {x : ℝ} {a d : ℤ} (he : (a:ℝ)=100*(10^11*x)) :
    d ≤ down x ↔ 100*d ≤ a := by
  rw [down,Int.le_floor]
  have hq : 100*d ≤ a ↔ (100:ℝ)*d ≤ a := by exact_mod_cast Iff.rfl
  rw [hq,he]
  constructor <;> intro h <;> linarith only [h]

theorem start_scaled (v : Vertex) (d : ℤ) :
    d ≤ costs.program.start v ↔ 100*d ≤ opening v := floor_hundred (scaled_end _ _)

theorem finish_scaled (v : Vertex) (d : ℤ) :
    d ≤ costs.program.finish v ↔ 100*d ≤ closing v := floor_hundred (scaled_end _ _)

theorem long_scaled (hh : 200 ≤ coord v-coord u) (d : ℤ) :
    d ≤ costs.program.between u v ↔ 100*d ≤ closing u + opening v - 3499781991720 := by
  change d ≤ (if coord v-coord u < 200 then (shortFee u v:ℤ) else down (longFee u v)) ↔ _
  rw [if_neg (not_lt.mpr hh)]
  apply floor_hundred
  rw [closing,opening,← standard_total,Int.cast_sub,Int.cast_add,scaled_end,scaled_end,
    standard_eq,long_separable hh]
  ring

end Wits.Gaussian.Local.Chain
