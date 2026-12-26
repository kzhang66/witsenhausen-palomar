/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V11RmsTails

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}
namespace RMS
open Transfer Reference TableBound
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {r s t u v w d m : ℝ}
theorem mirror (hf : Measurable F) (hi : Integrable F noise) :
    Integrable (fun z => F (-z)) noise ∧ (∫ z, F (-z) ∂noise) = ∫ z, F z ∂noise := by
  have hf' : Measurable (fun z => F (-z)) := hf.comp measurable_neg
  have ha := shift_iff 0 hf
  have hb := shift_iff 0 hf'
  have hc := shift 0 hf
  have hd := shift 0 hf'
  simp only [zero_add,← show bell = gaussianPDFReal 0 1 from rfl] at ha hb hc hd
  have e : (fun z => F (-z)*bell z) = fun z => F (-z)*bell (-z) := by simp_rw [bell_neg]
  rw [hb,hd,hc,e]
  have p := ha.mp hi
  exact ⟨((Measure.measurePreserving_neg volume).integrable_comp p.aestronglyMeasurable).mpr p,
     integral_neg_eq_self (fun z => F z * bell z) volume⟩

def duo (F : ℝ → ℝ) (z : ℝ) := F z + F (-z)
theorem duo_int (hf : Measurable F) (hi : Integrable F noise) :
    Integrable (duo F) noise ∧ (∫ z, duo F z ∂noise) = 2 * ∫ z, F z ∂noise := by
  obtain ⟨ha,hb⟩ := mirror hf hi
  refine ⟨hi.add ha,?_⟩
  unfold duo
  rw [integral_add hi ha,hb,two_mul]

def right (b z : ℝ) := (Ici (1:ℝ)).indicator
  (fun z => (z^2-1)*b^2 + (z^3-z)*(4*b)) z

theorem right_integral (b : ℝ) :
    Integrable (duo (right b)) noise ∧ (∫ z, duo (right b) z ∂noise) =
      2*bell 1*(b^2+8*b) := by
  have hi : Integrable (fun z => z^2-1) noise := (Transfer.noise_int 2).sub (integrable_const (1:ℝ))
  have hj : Integrable (fun z => z^3-z) noise := (Transfer.noise_int 3).sub Remote.centered_noise.1
  have he := duo_int (F := right b) (by unfold right; exact Measurable.indicator (by fun_prop) measurableSet_Ici)
    (((hi.mul_const (b^2)).add (hj.mul_const (4*b))).indicator measurableSet_Ici)
  refine ⟨he.1,?_⟩
  rw [he.2]
  unfold right
  rw [integral_indicator measurableSet_Ici,integral_add (hi.mul_const _).integrableOn
    (hj.mul_const _).integrableOn,integral_mul_const,integral_mul_const,
    integral_sub (Transfer.noise_int 3).integrableOn Remote.centered_noise.1.integrableOn,
    Resolution.tail_two,tail_three,moment_tail]
  ring
end RMS

end Wits.Gaussian.V11
