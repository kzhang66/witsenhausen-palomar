/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMomentCounts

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

def shifted (S : Finset ℤ) (k : ℤ) := S.image (fun i => i-k)
def origin (N : ℤ → ℕ) (k i : ℤ) := N (k+i)
def sumWeight (S : Finset ℤ) (N : ℤ → ℕ) (a : ℝ) :=
  ∑ j ∈ S, (N j:ℝ)/10^11*(1+0.003*(site j-a)^2)
def integerWeight (S : Finset ℤ) (N : ℤ → ℕ) (a t : ℝ) :=
  computeMass (shifted S (index a t)) (origin N (index a t))

theorem same_sum (S : Finset ℤ) (N : ℤ → ℕ) (k : ℤ) (a : ℝ) :
    (∑ j ∈ shifted S k, weights (origin N k) j/10^11*
      (1+0.003*(site (k+j)-a)^2)) = sumWeight S N a := by
  rw [shifted,Finset.sum_image (by intro i _ j _ he;grind)]
  apply Finset.sum_congr rfl
  intro j _
  rw [weights,origin,show k+(j-k)=j by omega]

theorem integer_le_physical (S : Finset ℤ) (N : ℤ → ℕ) (a : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
    (integerWeight S N a t:ℝ)/10^11 ≤ sumWeight S N a := by
  rw [integerWeight,exact_mass,← same_sum S N (index a t)]
  exact Sites.physical (fun i _ => weight_pos_raw _ i) a ht

def pointMass (i : ℤ) := if i ∈ Numbers.window then massInt i.natAbs else 0

def bySites (U V : Finset ℤ) (z g : ℝ) (hl : 4.6 ≤ g) (hu : g < 8) : Facing where
  z := z
  g := g
  m := sumWeight U pointMass z
  n := sumWeight V pointMass (z+g)
  P := integerWeight U pointMass z
  Q := integerWeight V pointMass (z+g)
  low := hl
  high := hu
  small := fun _ ht => integer_le_physical _ _ _ ht
  other := fun _ ht => integer_le_physical _ _ _ ht

end Wits.Gaussian.Local.Table
