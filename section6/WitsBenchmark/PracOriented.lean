/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracEnvelope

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

theorem Population.pointwise (h : Population μ ν σ τ a m n w b p q) (z : ℝ) :
    bend z (post ν z)-edgeD (tail (post μ) (post ν)) (tailRate (post μ) (post ν)) z ≤
    bend z (post μ z)+debit p q w z := by
  obtain ⟨hp,hq,hp',hq'⟩ := h.enclose z
  have ht := h.inside.abs_mean z
  have hv := h.variance z
  have he := h.mix.delta z
  have hh := h.inside.mean z
  have hC : C |z| = C z := by rw [C,C,sq_abs]
  by_cases hz : 0 ≤ z
  · have hi := oriented h.inside.pos h.inside.cap hp hq he (abs_nonneg z) ht
      (by linarith [h.backPos,hh.1]) (hp' hz) hv
    rw [hC] at hi
    rw [debit,if_pos hz]
    rcases lt_or_ge |z| 1 with hr|hr
    · rw [if_pos hr,abs_of_nonneg hz] at hi
      rw [edge_inside hr,abs_of_nonneg hz]
      unfold C at hi
      unfold bend
      linarith only [hi]
    rw [if_neg (not_lt.mpr hr),abs_of_nonneg hz] at hi
    rw [edge_outside hr,abs_of_nonneg hz]
    unfold C at hi
    unfold bend tailRate tail C
    linarith only [hi]
  have hh' : -(post μ z-post ν z)=pull μ ν τ n (-1) z-pull μ ν σ m 1 z := by linarith
  have hr' := hq' (le_of_not_ge hz)
  have hv' : extCoeff q w (-post ν z)*pull μ ν τ n (-1) z+
      extCoeff p w (- -post ν z)*pull μ ν σ m 1 z ≤
      (-(post μ z-post ν z))^2+(deriv (post μ) z-deriv (post ν) z) := by
    rw [neg_neg,neg_sq,add_comm];exact hv
  have hi := oriented h.inside.pos h.inside.cap hq hp hh' (abs_nonneg z)
    (show |-(post ν z)| ≤ 2*w by rwa [abs_neg]) (by linarith [h.backNeg,hh.2]) hr' hv'
  rw [hC] at hi
  rw [debit,if_neg hz]
  rcases lt_or_ge |z| 1 with hr|hr
  · rw [if_pos hr,abs_of_neg (lt_of_not_ge hz)] at hi
    rw [edge_inside hr,abs_of_neg (lt_of_not_ge hz)]
    unfold C at hi
    unfold bend
    linarith only [hi]
  rw [if_neg (not_lt.mpr hr),abs_of_neg (lt_of_not_ge hz)] at hi
  rw [edge_outside hr,abs_of_neg (lt_of_not_ge hz)]
  unfold C at hi
  unfold bend tailRate tail C
  linarith only [hi]

end Wits.Gaussian.Local.Scatter
