/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracDelta

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites

def zMass (S : Finset ℤ) (N : ℤ → ℕ) := ∑ i ∈ S, N i
def zLinear (S : Finset ℤ) (N : ℤ → ℕ) := ∑ i ∈ S, i*(N i:ℤ)
def zSquare (S : Finset ℤ) (N : ℤ → ℕ) := ∑ i ∈ S, i.natAbs^2*N i
def computeMass (S : Finset ℤ) (N : ℤ → ℕ) :=
  zMass S N + delta (zMass S N) (zLinear S N).natAbs (zSquare S N)
def weights (N : ℤ → ℕ) (j : ℤ) : ℝ := N j

variable {S U : Finset ℤ} {N : ℤ → ℕ}

theorem zMass_cast (S : Finset ℤ) (N : ℤ → ℕ) :
    (zMass S N:ℝ) = count S (weights N) := by
  rw [zMass,Nat.cast_sum];rfl

theorem zLinear_cast (S : Finset ℤ) (N : ℤ → ℕ) :
    ((zLinear S N).natAbs:ℝ) = |firstMoment S (weights N)| := by
  simp only [zLinear,Nat.cast_natAbs,Int.cast_abs,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    firstMoment,weights]

theorem zSquare_cast (S : Finset ℤ) (N : ℤ → ℕ) :
    (zSquare S N:ℝ) = secondMoment S (weights N) := by
  simp only [zSquare,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs,
    sq_abs,secondMoment,weights]

theorem exact_added (S : Finset ℤ) (N : ℤ → ℕ) :
    minimumQ (zMass S N) (zLinear S N).natAbs (zSquare S N) = added S (weights N) := by
  rw [zMass_cast,zLinear_cast,zSquare_cast,added,minimumQ,minimumQ,abs_abs]

theorem weight_pos_raw (N : ℤ → ℕ) (i : ℤ) : 0 ≤ weights N i := Nat.cast_nonneg _

theorem quad_nonnegative (S : Finset ℤ) (N : ℤ → ℕ) :
    0 ≤ minimumQ (zMass S N) (zLinear S N).natAbs (zSquare S N) := by
  obtain ⟨v,_,hv⟩ := (optimum_shift S (N:=weights N) fun i _ => weight_pos_raw N i).2
  rw [exact_added,hv]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (weight_pos_raw N i)

theorem exact_mass (S : Finset ℤ) (N : ℤ → ℕ) :
    (computeMass S N:ℝ)/10^11 = multiplier S (weights N) := by
  have h0 := delta_formula (quad_nonnegative S N)
  rw [exact_added] at h0
  rw [Sites.multiplier,← h0,Int.cast_natCast,computeMass,Nat.cast_add,zMass_cast]

theorem computed_mono (h : S ⊆ U) (N : ℤ → ℕ) : computeMass S N ≤ computeMass U N := by
  have he := multiplier_mono h (N:=weights N) (fun i _ => weight_pos_raw N i)
  rw [← exact_mass,← exact_mass,div_le_div_iff_of_pos_right (by positivity)] at he
  exact Nat.cast_le.mp he

end Wits.Gaussian.Local.Table
