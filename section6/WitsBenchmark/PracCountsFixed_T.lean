/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracRelabel
public import WitsBenchmark.PracCounts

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

variable {S : Finset ℤ} {P : ℝ → Prop} {k L U : ℤ}

def Assigned (S : Finset ℤ) (P : ℝ → Prop) := ∀ j : ℤ, j ∈ S ↔ P (site j)

theorem exists_assignment (hb : Block a P) : ∃ S, Assigned S P := by
  obtain ⟨l,r,hc,_⟩ := hb.counts (index_dist a (show (0:ℝ) ∈ Ico (0:ℝ) 1 from ⟨le_rfl,one_pos⟩))
  refine ⟨Finset.Icc (index a 0-l) (index a 0+r),fun j => ?_⟩
  rw [Finset.mem_Icc,hc.2.2.2.2 j]

theorem exactly_counted (ha : Assigned S P) (hc : Counts P k L U) :
    shifted S k = Finset.Icc (-L) U := by
  ext j
  rw [shifted,Finset.mem_image,Finset.mem_Icc]
  constructor
  · rintro ⟨i,hi,he⟩
    have := (hc.2.2.2.2 i).mp ((ha i).mp hi)
    omega
  · intro hj
    exact ⟨k+j,(ha _).mpr ((hc.2.2.2.2 _).mpr (by omega)),by omega⟩

def stateWeight (k L U : ℤ) := computeMass (Finset.Icc (-L) U) (origin pointMass k)

theorem weight_by_state (ha : Assigned S P) (hc : Counts P (index a t) L U) :
    integerWeight S pointMass a t = stateWeight (index a t) L U := by
  rw [integerWeight,exactly_counted ha hc,stateWeight]

theorem state_mono {l r : ℤ} (hl : l ≤ L) (hr : r ≤ U) (k : ℤ) :
    stateWeight k l r ≤ stateWeight k L U :=
  computed_mono (Finset.Icc_subset_Icc (neg_le_neg hl) hr) _

theorem state_payment (ha : Assigned S P) (hc : Counts P (index a t) L U)
    (ht : t ∈ Ico (0:ℝ) 1) :
    (stateWeight (index a t) L U:ℝ)/10^11 ≤ sumWeight S pointMass a := by
  rw [← weight_by_state ha hc]
  exact integer_le_physical _ _ _ ht

end Wits.Gaussian.Local.Table
