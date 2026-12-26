/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBoundRaw
public import WitsBenchmark.PracBoundReal_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {α V : ℝ} {A N H : ℝ → ℝ}
theorem test_from_below (ha : 0 < α) (hc : 0 < c)
    (hfloor : ∀ z, c ≤ A z) (hm : Measurable A) (hn : Measurable N)
    (hg : Avg H t) (hv : 0 < t+α^2*c*V)
    (hh : ∀ z, H z ≤ -(α^2*c)*(N z^2/A z)) :
    ∃ I, SquareTest A N I ∧ I < V := by
  have hp (z : ℝ) : 0 < A z := hc.trans_le (hfloor z)
  have he : 0 < α^2*c := by positivity
  have h1 : ∀ z, N z ^ 2 / A z ≤ (α^2*c)⁻¹*(-1*H z) := by
    intro z
    rw [← div_eq_inv_mul,le_div_iff₀ he]
    linarith only [hh z]
  have h2 := (hg.scale (-1)).scale ((α^2*c)⁻¹)
  have h3 : Integrable (fun z => N z ^ 2 / A z) noise := by
    apply h2.1.mono' ((hn.pow_const 2).div hm).aestronglyMeasurable
    filter_upwards with z
    erw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) (hp z).le)]
    exact h1 z
  refine ⟨_,⟨hp,h3,le_rfl⟩,lt_of_le_of_lt (integral_mono h3 h2.1 h1) ?_⟩
  rw [h2.2,← div_eq_inv_mul,div_lt_iff₀ he]
  linarith only [hv]

theorem scalar_test (a b g h p E A N : ℝ) (α : ℝ) (hc : 0 < c) (hfloor : c ≤ A)
    (he : a+g*E = α*A) (hn : b+h*E = α*N) :
    (α*c*(a*p^2-2*(b*p))-(b-a*p)^2) +
      (α*c*(g*p^2-2*(h*p))-2*((b-a*p)*(h-g*p)))*E -
      (h-g*p)^2*E^2 ≤ -(α^2*c)*(N^2/A) := by
  have hp := hc.trans_le hfloor
  calc
    _ = α*c*((a+g*E)*p^2-2*((b+h*E)*p))-((b+h*E)-(a+g*E)*p)^2 := by ring
    _ = -(α^2*c)*(N^2/A) - α^2*(A-c)*(N-A*p)^2/A := by
      rw [he,hn]
      field_simp
      ring
    _ ≤ _ := sub_le_self _ (div_nonneg (mul_nonneg
        (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hfloor)) (sq_nonneg _)) hp.le)

end Wits.Gaussian.Local.Low.Probe
