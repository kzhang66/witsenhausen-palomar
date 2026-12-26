/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRebase
public import WitsBenchmark.PracPairCharge
public import WitsBenchmark.PracOriented

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

open Low
variable {p q : Side}

theorem lemma_S4_2_centered (h : Population μ ν σ τ a m n w b p q) :
    1-2*w^2-(budget p w+budget q w) ≤ deriv (deriv (R (post μ))) 0/2 := by
  have hw := h.inside.pos
  have hc := h.inside.cap
  have ha := ((avg_const (1-2*w^2)).plus h.inside.core_zero).minus h.tail_zero
  have hb := (avg_bend (post_cont μ) (by norm_num : (0:ℝ) ≤ 4) (fun z => (h.growth z).1)).plus
    (avg_debit p q hw hc)
  have he := ha.mono hb fun z => (sub_le_sub_right (h.inside.core_lower z) _).trans (h.pointwise z)
  linarith only [he]

theorem lemma_S4_2 {u : ℝ} (h : Population (rebase μ u) ν σ τ a m n w b p q) :
    IntegrableOn (ell p w) (Ioi 0) noise ∧ IntegrableOn (ell q w) (Ioi 0) noise ∧
    1-2*w^2-((∫ z in Ioi 0, ell p w z ∂noise)+(∫ z in Ioi 0, ell q w z ∂noise)) ≤
      deriv (deriv (R (post μ))) u/2 := by
  rw [← transfer_curvature h]
  exact ⟨ell_int p h.inside.pos h.inside.cap,ell_int q h.inside.pos h.inside.cap,
    lemma_S4_2_centered h⟩

end Wits.Gaussian.Local.Scatter
