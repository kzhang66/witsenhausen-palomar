/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracBasis_M

@[expose] public section

/-! ### PracBend -/
section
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

variable {c w : ℝ}

def bendLoss (h : ℝ → ℝ) (d l e z : ℝ) :=
  bend z (h z)+e*score h z+l*((-d-h z)^2*likelihood (-d) z)

theorem avg_bendLoss (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (d l e : ℝ) :
    Avg (bendLoss h d l e)
      (deriv (deriv (R h)) 0/2+e*deriv (R h) 0+l*R h (-d)) := by
  have hi : Avg (fun z => (-d-h z)^2*likelihood (-d) z) (R h (-d)) := tilt_risk hc hb hg _
  exact ((avg_bend hc hb hg).plus ((avg_score hc hb hg).scale e)).plus (hi.scale l)

def rawA (e z : ℝ) := (z^2-1)/2+e*z
def rawB (e d z : ℝ) := z+e+d*rawA e z
def rawC (e d z : ℝ) := 1+2*d*(z+e)+d^2*rawA e z

def baseCap (l e d : ℝ) := (0.7*l)*(1.35-d^2/2)-0.5-(e-0.7*l*d)^2/2

theorem bend_floor (hl : 0 < l) (hd : L ≤ d) (hu : d ≤ U)
    (ha : c ≤ baseCap l e L) (hb : c ≤ baseCap l e U) (z : ℝ) :
    c ≤ rawA e z+l*likelihood (-d) z := by
  have h1 : c ≤ baseCap l e d := by
    have he := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hu)
    have hh := mul_nonneg (by positivity : 0 ≤ (0.7*l+(0.7*l)^2)/2) he
    by_cases h : L = U
    · exact (le_antisymm hd (hu.trans h.ge)) ▸ ha
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ((hd.trans hu).lt_of_ne h))
    unfold baseCap at *
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hd),
      mul_nonneg (sub_nonneg.mpr (hd.trans hu)) hh]
  unfold rawA likelihood
  unfold baseCap at h1
  linarith only [h1,mul_le_mul_of_nonneg_left (exp_tangent (-d*z-(-d)^2/2)) hl.le,
    sq_nonneg (z+(e-0.7*l*d))]

theorem bend_lower (hc : 0 < c) (ha : c ≤ rawA e z + l * likelihood (-d) z) (p : ℝ) :
    val0 c p (rawA e z) (rawB e d z) (rawC e d z) +
      val1 c p (rawA e z) (rawB e d z) l 0 0*likelihood (-d) z -
      val2 c p l 0*likelihood (-d) z^2 ≤ bendLoss h d l e z := by
  refine le_trans (residual hc ha (rawB e d z) (rawC e d z) (h z+d) p 0 0) (le_of_eq ?_)
  unfold rawB rawC rawA bendLoss bend score
  ring

end Wits.Gaussian.Local.Low
end
end

/-! ### PracGrad -/
section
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

def tiltDer (h : ℝ → ℝ) (d z : ℝ) :=
    (2*(d-h z)+(z-d)*(d-h z)^2)*likelihood d z

theorem avg_tiltDer (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (d : ℝ) : Avg (tiltDer h d) (deriv (R h) d) := by
  have he (z : ℝ) : tiltDer h d z*TableBound.bell z = unitFactor*riskD h d z := by
    rw [tiltDer,mul_assoc,tilt_pdf,normalize,
      show Gaussian.W z d = Gaussian.W d z by unfold Gaussian.W;rw [sub_sq_comm]]
    unfold riskD
    ring
  rw [Avg,(Resolution.unit_pdf _).1,(Resolution.unit_pdf _).2,(risk_derivative hc hb hg d).deriv]
  simp_rw [he]
  rw [integral_const_mul]
  refine ⟨Integrable.const_mul ?_ _,rfl⟩
  apply (riskMaj_int B d).mono' (by apply Continuous.aestronglyMeasurable;unfold riskD Gaussian.W;fun_prop)
  exact .of_forall fun y => riskD_bound hb hg (by simp)

def gradLoss (h : ℝ → ℝ) (z : ℝ) :=
  tiltDer h 0.52 z + 1.93*(h z)^2-0.73*score h z

theorem avg_gradLoss (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B) :
    Avg (gradLoss h) (deriv (R h) 0.52 + 1.93*R h 0 - 0.73*deriv (R h) 0) := by
  have hi : Avg (fun z => (h z)^2) (R h 0) := by
    simpa only [zero_add,zero_sub,neg_sq,R,noise,Avg] using And.intro (R_integrable hc hb hg 0)
      (rfl : R h 0=R h 0)
  exact ((avg_tiltDer hc hb hg 0.52).plus (hi.scale 1.93)).minus ((avg_score hc hb hg).scale 0.73)

theorem grad_floor (z : ℝ) : 1.3 ≤ (1.93-0.73*z)+(z-0.52)*likelihood 0.52 z := by
  unfold likelihood
  by_cases h1 : 0.52 ≤ z
  · have h2 := Real.add_one_le_exp (0.52*z-0.52^2/2)
    linarith only [h1,mul_le_mul_of_nonneg_left (show 1 ≤ exp (0.52*z-0.52^2/2) by linarith)
      (sub_nonneg.mpr h1)]
  by_cases h2 : 0.02 ≤ z
  · have ht : exp (0.52*z-0.52^2/2) ≤ 1.15 :=
      le_trans (Real.exp_le_exp.mpr (by linarith : 0.52*z-0.52^2/2 ≤ 0.1352))
        (le_trans (expo_le (by norm_num) (by norm_num)) (by norm_num [expo]))
    linarith only [h2,mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 0.52-z)]
  have hs : exp (0.52*z-0.52^2/2)*(1-(0.52*z-0.52^2/2)) ≤ 1 := by
    rw [sub_eq_add_neg 1,add_comm 1]
    apply le_trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le)
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  by_cases h3 : -0.48 ≤ z
  · have ht : exp (0.52*z-0.52^2/2) ≤ 0.90 := by
      nlinarith only [hs, show 0.52*z-0.52^2/2 ≤ -0.1248 by linarith, Real.exp_pos (0.52*z-0.52^2/2)]
    linarith only [h3,mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 0.52-z)]
  have ht : exp (0.52*z-0.52^2/2) ≤ 0.73 := by
    nlinarith only [hs, show 0.52*z-0.52^2/2 ≤ -0.3848 by linarith, Real.exp_pos (0.52*z-0.52^2/2)]
  linarith only [mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 0.52-z)]

end Wits.Gaussian.Local.Low
end
end
