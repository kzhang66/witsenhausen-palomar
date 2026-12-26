/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBridge_M
public import Wits.ResolutionScale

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

open TableBound
def likelihood (d z : ℝ) := exp (d*z-d^2/2)
def score (v : ℝ → ℝ) (z : ℝ) := z*(v z)^2-2*v z

theorem tilt_pdf (d z : ℝ) :
    likelihood d z*bell z = gaussianPDFReal d 1 z := by
  rw [likelihood,bell,normalize,normalize,W,W,mul_left_comm,← Real.exp_add]
  ring_nf

theorem tilt_total (d : ℝ) :
    Integrable (likelihood d) noise ∧ (∫ z, likelihood d z ∂noise) = 1 := by
  rw [(Resolution.unit_pdf _).1,(Resolution.unit_pdf _).2]
  simp_rw [tilt_pdf]
  exact ⟨integrable_gaussianPDFReal _ _,integral_gaussianPDFReal_eq_one _ one_ne_zero⟩

theorem tilt_risk (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (d : ℝ) : Integrable (fun z => (d-h z)^2*likelihood d z) noise ∧
      (∫ z, (d-h z)^2*likelihood d z ∂noise) = R h d := by
  rw [(Resolution.unit_pdf _).1,(Resolution.unit_pdf _).2,translated d hc.measurable]
  simp_rw [mul_assoc,tilt_pdf]
  exact ⟨translated_int d hc.measurable (R_integrable hc hb hg d),trivial⟩

theorem score_integral (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B) :
    Integrable (score h) noise ∧ (∫ z, score h z ∂noise) = deriv (R h) 0 := by
  have he (z : ℝ) : score h z*bell z = unitFactor*riskD h 0 z := by
    rw [bell,normalize,show Gaussian.W z 0 = Gaussian.W 0 z by unfold Gaussian.W;rw [sub_sq_comm]]
    unfold score riskD;ring
  rw [(Resolution.unit_pdf _).1,(Resolution.unit_pdf _).2,(risk_derivative hc hb hg 0).deriv]
  simp_rw [he]
  rw [integral_const_mul]
  refine ⟨Integrable.const_mul ?_ _,rfl⟩
  apply (riskMaj_int B 0).mono' (by apply Continuous.aestronglyMeasurable;unfold riskD Gaussian.W;fun_prop)
  exact .of_forall fun y => riskD_bound hb hg (by simp)

theorem turn_score (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (he : |e| = 1) (ha : deriv (R h) a = 0) : deriv (R (turn h a e)) 0 = 0 := by
  have hh : R (turn h a e) = path (R h) a e := funext (turn_risk hc he a)
  rw [hh,path_deriv (risk_smooth hc hb hg),mul_zero,add_zero,ha,mul_zero]

theorem turn_balance (hc : Continuous h) (he : |e| = 1) (a : ℝ) :
    balance (turn h a e) 0 = balance h a := by
  have hm : Measurable (account h a) := ladder_meas.mul
    (show Continuous (fun z => (h (a+z)-a)^2) by fun_prop).measurable
  unfold balance
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with he'|he'
  · subst e
    simp [account,turn]
  subst e
  refine Eq.trans ?_ (Remote.reflect_int 1 hm)
  apply integral_congr_ae
  filter_upwards with z
  simp [account,turn,ladder,sub_sq_comm a (h (a + -z))]

end Wits.Gaussian.Local.Low
