/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracWeights
public import Wits.RemoteReflect

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

theorem account_int (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B) (a : ℝ) :
    Integrable (account h a) noise := by
  refine (R_integrable hc hb hg a).mono' (ladder_meas.mul
    (show Continuous (fun z => (h (a+z)-a)^2) by fun_prop).measurable).aestronglyMeasurable ?_
  filter_upwards with z
  have hw := ladder_pos z
  unfold account
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw.1.le (sq_nonneg _)),sub_sq_comm]
  exact mul_le_of_le_one_left (sq_nonneg _) hw.2

theorem accounted (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B) (a : ℝ) :
    0 ≤ balance h a ∧ balance h a ≤ R h a ∧ balance h a = leftPart h a+rightPart h a := by
  have hi := account_int hc hb hg a
  refine ⟨integral_nonneg fun z => mul_nonneg (ladder_pos z).1.le (sq_nonneg _),
    integral_mono hi (R_integrable hc hb hg a) ?_,?_⟩
  · intro z
    unfold account
    rw [sub_sq_comm]
    exact mul_le_of_le_one_left (sq_nonneg _) (ladder_pos z).2
  letI : NullSingletonClass noise := ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero
    (measure_singleton y)⟩
  rw [leftPart,rightPart,← integral_Iic_eq_integral_Iio,← setIntegral_union
    (disjoint_left.mpr (fun _ h k => (not_lt_of_ge (mem_Iic.mp h)) (mem_Ioi.mp k)))
    measurableSet_Ioi hi.integrableOn hi.integrableOn]
  simp [balance]

def turn (h : ℝ → ℝ) (a e z : ℝ) := e*(h (a+e*z)-a)

theorem turn_growth (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (he : |e| = 1) (a : ℝ) :
    Continuous (turn h a e) ∧ 0 ≤ B+3*|a| ∧
    ∀ y, |turn h a e y| ≤ 2*|y|+(B+3*|a|) := by
  refine ⟨by unfold turn;fun_prop,by positivity,fun y => ?_⟩
  have ht := abs_add_le a (e*y)
  rw [abs_mul,he,one_mul] at ht
  rw [turn,abs_mul,he,one_mul]
  linarith only [abs_sub (h (a+e*y)) a,hg (a+e*y),ht]

theorem turn_risk (hc : Continuous h) (he : |e| = 1) (a d : ℝ) :
    R (turn h a e) d = R h (a+e*d) := by
  unfold R turn
  rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp he with h1|h2
  · subst e
    apply integral_congr_ae
    filter_upwards with z
    simp [← add_assoc]
    ring
  subst e
  rw [← Remote.reflect_int 1 (f := fun z => (a + -1*d - h (a + -1*d + z))^2)
    (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with z
  rw [show a + -1*(d+z) = a + -1*d + -z by ring]
  ring

end Wits.Gaussian.Local.Low
