/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMarkedCount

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
variable {C T : ℝ → ℝ} {S : Finset ℝ}

theorem first_left (hn : PriceData S f C) :
    ∃ a z, Consecutive S a z ∧ a < -4 ∧ -4 ≤ z ∧ -11.222 < a ∧ f a < 0.16 := by
  obtain ⟨⟨l,hl,h1⟩,⟨u,hu,h2⟩⟩ := brackets hn
  let P := S.filter fun t => t < -4
  let Q := S.filter fun t => -4 ≤ t
  have hp : P.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨hl,by linarith⟩⟩
  have hq : Q.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨hu,by linarith⟩⟩
  let a := P.max' hp
  let z := Q.min' hq
  obtain ⟨ha,h3⟩ := Finset.mem_filter.mp (show a ∈ P from Finset.max'_mem _ _)
  obtain ⟨hz,h4⟩ := Finset.mem_filter.mp (show z ∈ Q from Finset.min'_mem _ _)
  have he : Consecutive S a z := by
    refine ⟨ha,hz,h3.trans_le h4,?_⟩
    intro b hb h
    apply Finset.min'_le Q
    exact Finset.mem_filter.mpr ⟨hb,le_of_not_gt fun h5 =>
      not_le.mpr h (Finset.le_max' P b (Finset.mem_filter.mpr ⟨hb,h5⟩))⟩
  obtain ⟨hh,_,_,hm⟩ := crosses_four hn.budget ⟨by linarith,h4⟩ (hn.inner a z he)
  exact ⟨a,z,he,h3,h4,by linarith,hh⟩

theorem first_right (hn : PriceData S f C) :
    ∃ a z, Consecutive S a z ∧ a ≤ 4 ∧ 4 < z ∧ z < 11.222 ∧ f z < 0.16 := by
  obtain ⟨a,z,he,h1,h2⟩ := span_at (x:=4) hn (by norm_num)
  obtain ⟨_,hh,_,hm⟩ := crosses_four hn.budget ⟨h1,by linarith⟩ (hn.inner a z he)
  exact ⟨a,z,he,h1,h2,by linarith,hh⟩

theorem switch_from_prices (ht : T ∈ p.canonical) (hn : PriceData S (R (p.fit T)) C)
    (hS : ∀ a ∈ S, Center (R (p.fit T)) a) (he : Consecutive S a z) (hm : Meets a z 4) :
    let f := R (p.fit T)
    ∃ r ∈ Icc a z, r-a ∈ Ioo (2.5:ℝ) 4 ∧ z-r ∈ Ioo (2.5:ℝ) 4 ∧
      ExactlyTwo f a z r ∧ (∀ y ∈ Icc a z, Tie f y ↔ y=r) ∧
      (∀ x ∈ Icc a r, BranchData f a x) ∧ StrictMonoOn (inverseBranch f a) (Icc a r) ∧
      (∀ x ∈ Icc r z, BranchData f z x) ∧ StrictMonoOn (inverseBranch f z) (Icc r z) := by
  obtain ⟨h1,h2,h3,h4⟩ := crosses_four hn.budget hm (hn.inner a z he)
  exact full_pair ht (hS _ he.1) h1 (hS _ he.2.1) h2 h3.le h4.le

end Wits.Gaussian.Local.Marked
