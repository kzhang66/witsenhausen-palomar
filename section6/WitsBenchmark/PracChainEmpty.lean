/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainMirrorLong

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

set_option maxRecDepth 30000
set_option maxHeartbeats 32000000

def centered (i : ℕ) := massInt ((i-500)+(500-i))
def prefixMass : ℕ → ℕ
  | 0 => 0
  | i+1 => prefixMass i + centered i

theorem checked_total : prefixMass 1001 = 99993771192 := by decide +kernel

theorem prefix_mass (n : ℕ) : (∑ i ∈ Finset.range n, centered i) = prefixMass n := by
  induction n with
  | zero => simp [prefixMass]
  | succ n ih => rw [Finset.sum_range_succ,ih,prefixMass]

theorem total_mass : ∑ k ∈ Numbers.window, pointMass k = 99993771192 := by
  rw [← checked_total,← prefix_mass]
  symm
  have hh (i : ℕ) (hi : i ∈ Finset.range 1001) : (i:ℤ)-500 ∈ Numbers.window := by
    rw [Numbers.window,Finset.mem_Icc]
    rw [Finset.mem_range] at hi
    omega
  refine Finset.sum_bij (fun i _ => (i:ℤ)-500) hh ?_ ?_ ?_
  · intro i hi j hj he;change (i:ℤ)-500=(j:ℤ)-500 at he;omega
  · intro j hj
    rw [Numbers.window,Finset.mem_Icc] at hj
    refine ⟨(j+500).toNat,Finset.mem_range.mpr (by omega),?_⟩
    change (↑(j+500).toNat:ℤ)-500=j
    omega
  intro i hi
  rw [pointMass,if_pos (hh _ hi),centered,show i-500+(500-i)=((i:ℤ)-500).natAbs by omega]

theorem empty_price : costs.program.empty=34997819917 := by
  change down (regular Numbers.window)=34997819917
  have he : regular Numbers.window = (99993771192:ℝ)/10^11*0.35 := by
    rw [regular,budget,← Finset.sum_mul]
    congr 1
    unfold cash feeMass
    rw [← Finset.sum_div,← Nat.cast_sum,total_mass,Nat.cast_ofNat]
  rw [he,down,Int.floor_eq_iff]
  norm_num

end Wits.Gaussian.Local.Chain
