/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMarkedGap

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Marked
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

open Classical
variable {C : ℝ → ℝ} {S : Finset ℝ}

def Consecutive (S : Finset ℝ) (a z : ℝ) :=
  a ∈ S ∧ z ∈ S ∧ a < z ∧ ∀ b ∈ S, a < b → z ≤ b

structure PriceData (S : Finset ℝ) (f C : ℝ → ℝ) : Prop where
  budget : Budget C
  vertex : ∀ a ∈ S, Vertices C f a
  other : ∀ t ∈ Ico (0:ℝ) 1, ((∀ a ∈ S, -130 ≤ index a t) ∨
    (∀ a ∈ S, index a t ≤ 130)) → 16698930006 ≤ C t
  inner : ∀ a z, Consecutive S a z → MarkedCost central f C a z
  wider : ∀ a z, Consecutive S a z → MarkedCost extended f C a z
  outside : ∀ a z, Consecutive S a z → f a < 0.16 → OuterRows C a z

theorem brackets (hn : PriceData S f C) :
    (∃ a ∈ S, a < -5.2) ∧ (∃ z ∈ S, 5.2 < z) := by
  constructor
  · by_contra! ha
    apply no_ray hn.budget extended_valid
    intro t ht
    apply hn.other t ht
    left
    intro a hm
    exact index_low (by norm_num [site];linarith only [ha a hm]) ht
  by_contra! hz
  apply no_ray hn.budget extended_valid
  intro t ht
  apply hn.other t ht
  right
  intro z hm
  exact index_high (by norm_num [site];linarith only [hz z hm]) ht

theorem span_at (hn : PriceData S f C) (hx : |x| ≤ 5.2) :
    ∃ a z, Consecutive S a z ∧ a ≤ x ∧ x < z := by
  obtain ⟨⟨l,hl,h1⟩,⟨u,hu,h2⟩⟩ := brackets hn
  let P := S.filter fun t => t ≤ x
  let Q := S.filter fun t => x < t
  have hp : P.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨hl,h1.le.trans (abs_le.mp hx).1⟩⟩
  have hq : Q.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨hu,(abs_le.mp hx).2.trans_lt h2⟩⟩
  let a := P.max' hp
  let z := Q.min' hq
  obtain ⟨ha,h3⟩ := Finset.mem_filter.mp (show a ∈ P from Finset.max'_mem _ _)
  obtain ⟨hz,h4⟩ := Finset.mem_filter.mp (show z ∈ Q from Finset.min'_mem _ _)
  refine ⟨a,z,⟨ha,hz,h3.trans_lt h4,?_⟩,h3,h4⟩
  intro b hb h
  apply Finset.min'_le Q
  exact Finset.mem_filter.mpr ⟨hb,lt_of_not_ge fun h5 =>
    not_le.mpr h (Finset.le_max' P b (Finset.mem_filter.mpr ⟨hb,h5⟩))⟩

end Wits.Gaussian.Local.Marked
