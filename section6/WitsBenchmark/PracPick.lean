/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracGridDebit
public import WitsBenchmark.PracAcross_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

theorem constant_quote (x : ℝ) (hc : c ≤ m) :
    Quote x m (fun _ => c) := Or.inr (Or.inr ⟨c,hc,rfl⟩)

theorem quote_profile (hc : Continuous h) (hb : 0 ≤ b) (hg : ∀ y, |h y| ≤ 2*|y|+b)
    (hh : profileAt h a x ≤ m) :
    ∃ f, Quote x m f ∧ (f = roundedG (balance h a) a x ∨
      f = roundedD (bin (R h a)) a x ∨ (0.45 ≤ m ∧ f = fun _ => 0.45)) := by
  unfold profileAt at hh
  split at hh
  · rcases le_total 3.45 |x-a| with hx|hx
    · rw [capped (accounted hc hb hg a).1 hx] at hh
      exact ⟨_,constant_quote x hh,.inr (.inr ⟨hh,rfl⟩)⟩
    rw [target,min_eq_left hx] at hh
    rcases min_le_iff.mp hh with hm|hm
    · exact ⟨_,constant_quote x hm,.inr (.inr ⟨hm,rfl⟩)⟩
    exact ⟨_,.inl ⟨_,_,hm,rfl⟩,.inl rfl⟩
  exact ⟨_,.inr (.inl ⟨_,_,hh,rfl⟩),.inr (.inl rfl)⟩

end Wits.Gaussian.Local.Sites
