/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainConsequences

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

def paired (U W : Finset ℤ) := ∀ i, -i ∈ U ↔ i ∈ W
variable {U W : Finset ℤ}

theorem reverse_sum {α : Type} [AddCommMonoid α] (hs : paired U W)
    (f g : ℤ → α) (hg : ∀ i, f (-i)=g i) :
    ∑ i ∈ U, f i = ∑ i ∈ W, g i := by
  symm
  refine Finset.sum_bij (fun i _ => -i) (fun _ hi => (hs _).mpr hi)
    (fun _ _ _ _ he => neg_injective he) ?_ (fun i _ => (hg i).symm)
  intro j hj
  exact ⟨-j,(hs _).mp (by simpa only [neg_neg] using hj),neg_neg j⟩

theorem paired_range (i j : ℤ) : paired (Finset.Icc (-j) (-i)) (Finset.Icc i j) := by
  intro k;rw [Finset.mem_Icc,Finset.mem_Icc];omega

theorem reversed_weight (i : ℤ) : pointMass (-i) = pointMass i := by
  have he : -i ∈ Numbers.window ↔ i ∈ Numbers.window := by
    simp only [Numbers.window,Finset.mem_Icc];omega
  simp only [pointMass,he,Int.natAbs_neg]

theorem reversed_origin (i j : ℤ) :
    origin pointMass (-i) (-j) = origin pointMass i j := by
  rw [origin,origin,← neg_add,reversed_weight]

theorem state_opposite (i l r : ℤ) :
    stateWeight (-i) r l = stateWeight i l r := by
  have hp : paired (Finset.Icc (-r) l) (Finset.Icc (-l) r) := by
    simpa only [neg_neg] using paired_range (-l) r
  have hm : zMass (Finset.Icc (-r) l) (origin pointMass (-i))=
      zMass (Finset.Icc (-l) r) (origin pointMass i) := reverse_sum hp _ _ (reversed_origin i)
  have hu : zSquare (Finset.Icc (-r) l) (origin pointMass (-i))=
      zSquare (Finset.Icc (-l) r) (origin pointMass i) := by
    unfold zSquare
    exact reverse_sum hp _ _ (fun j => by rw [reversed_origin,Int.natAbs_neg])
  have ht : zLinear (Finset.Icc (-r) l) (origin pointMass (-i))=
      -zLinear (Finset.Icc (-l) r) (origin pointMass i) := by
    unfold zLinear
    rw [← Finset.sum_neg_distrib]
    exact reverse_sum hp _ _ (fun j => by rw [reversed_origin,neg_mul])
  rw [stateWeight,stateWeight,computeMass,computeMass,hm,hu,ht,Int.natAbs_neg]

theorem low_mirror (v : Vertex) : lo (mirror v) = -hi v := by
  rw [lo,hi,mirror_at,show (mirror v).kind=reverseState v.kind by rfl]
  cases v.kind <;> simp [reverseState,spaceR,spaceL]
  omega

theorem high_mirror (v : Vertex) : hi (mirror v) = -lo v := by
  have he := low_mirror (mirror v)
  rw [mirror_twice] at he
  omega

theorem intervals_reverse (u v : Vertex) :
    paired (betweenSet (mirror v) (mirror u)) (betweenSet u v) := by
  intro i
  rw [betweenSet,betweenSet,high_mirror,low_mirror,Finset.mem_Ioo,Finset.mem_Ioo];omega

theorem rays_reverse (v : Vertex) : paired (untilFirst (mirror v)) (beyondLast v) := by
  intro i
  rw [untilFirst,beyondLast,low_mirror,Finset.mem_Ico,Finset.mem_Ioc];omega

end Wits.Gaussian.Local.Chain
