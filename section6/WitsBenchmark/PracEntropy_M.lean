/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracTwoMass_M

@[expose] public section

/-! ### PracEntropy -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

open Real (log)

theorem log_average (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : a+b=1) (u v : ℝ) :
    a*u+b*v ≤ log (a*exp u+b*exp v) := by
  let t := a*u+b*v
  have hp : 0 < a*exp u+b*exp v := by
    rcases ha.eq_or_lt with h|h
    · rw [← h,zero_mul,zero_add];exact mul_pos (by linarith) (Real.exp_pos _)
    positivity
  rw [Real.le_log_iff_exp_le hp]
  have h1 (w : ℝ) : (w-t+1)*exp t ≤ exp w := by
    have ht := Real.add_one_le_exp (w-t)
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos t)] at ht
    exact ht
  have h2 := add_le_add (mul_le_mul_of_nonneg_left (h1 u) ha)
    (mul_le_mul_of_nonneg_left (h1 v) hb)
  refine le_trans (le_of_eq ?_) h2
  change exp t = _
  rw [← mul_assoc,← mul_assoc,← add_mul]
  have h3 : a*(u-t+1)+b*(v-t+1) = 1 := by
    have h4 : a*u+b*v=t := rfl
    linarith only [h4,hh,congrArg (fun z => z*t) hh]
  rw [h3,one_mul]

def curvature (a b t : ℝ) := a*t^2+b*(1-t)^2
def tilt (g t x y : ℝ) := (exp (g^2*t^2/2)/x)/den g t x y
def shape (g t x y : ℝ) := curvature (tilt g t x y) (1-tilt g t x y) t

theorem den_pos (hx : 0 < x) (hy : 0 < y) (g t : ℝ) :
    0 < den g t x y := by unfold den;positivity

theorem tilt_pair (hx : 0 < x) (hy : 0 < y) (g t : ℝ) :
    0 ≤ tilt g t x y ∧ 0 ≤ 1-tilt g t x y ∧
    1-tilt g t x y = (exp (g^2*(1-t)^2/2)/y)/den g t x y := by
  have hd := den_pos hx hy g t
  have ht : 1-tilt g t x y = (exp (g^2*(1-t)^2/2)/y)/den g t x y := by
    rw [tilt,sub_eq_iff_eq_add,← add_div,add_comm,← den,div_self hd.ne']
  exact ⟨by unfold tilt;positivity,by rw [ht];positivity,ht⟩

theorem shape_limit (hx : 0 < x) (hy : 0 < y) (g t : ℝ) :
    0 ≤ shape g t x y ∧ shape g t x y ≤ (max t (1-t))^2 := by
  obtain ⟨h1,h2,_⟩ := tilt_pair hx hy g t
  unfold shape curvature
  have hh : max t (1-t) = t ∨ max t (1-t) = 1-t := max_choice _ _
  refine ⟨by positivity,?_⟩
  rcases hh with h|h
  · rw [h]
    have ht := le_max_right t (1-t)
    rw [h] at ht
    linarith only [mul_nonneg h2 (show 0 ≤ t^2-(1-t)^2 by linarith)]
  rw [h]
  have ht := le_max_left t (1-t)
  rw [h] at ht
  linarith only [mul_nonneg h1 (show 0 ≤ (1-t)^2-t^2 by linarith)]

end Wits.Gaussian.Local.Charge
end
end

/-! ### PracHalfDensity -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

def transport (f : ℝ → ℝ) (g d t : ℝ) := g*(f (g*(t-d))*bell (g*(t-d)))

theorem push (hg : 0 < g) (hf : Integrable f noise) (d : ℝ) :
    Integrable (transport f g d) ∧ (∫ t, transport f g d t) = ∫ z, f z ∂noise := by
  let F (z : ℝ) := f z*bell z
  have hi : Integrable F := (Resolution.unit_pdf f).1.mp hf
  have hv := (integrable_comp_mul_left_iff F hg.ne').mpr hi
  refine ⟨(hv.comp_sub_right d).const_mul g,?_⟩
  change (∫ t, g*((fun z => F (g*z)) (t-d))) = _
  rw [integral_const_mul,integral_sub_right_eq_self (fun z => F (g*z)) d,Measure.integral_comp_mul_left F,
    abs_of_pos (inv_pos.mpr hg),smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hg.ne',one_mul]
  exact (Resolution.unit_pdf f).2.symm

def fromLeft (h : ℝ → ℝ) (a g : ℝ) :=
  transport ((Ioi 0).indicator (Low.account h a)) g 0

def fromRight (h : ℝ → ℝ) (a g : ℝ) :=
  transport ((Iio 0).indicator (Low.account h (a+g))) g 1

def fromFull (h : ℝ → ℝ) (a g : ℝ) :=
  transport (fun z => (a+g-h (a+g+z))^2) g 1

theorem parts (hc : Continuous h) (hb : 0 ≤ b) (hg : ∀ y, |h y| ≤ 2*|y|+b)
    (ha : 0 < g) (a : ℝ) :
    (Integrable (fromLeft h a g) ∧ (∫ t, fromLeft h a g t) = rightPart h a) ∧
    (Integrable (fromRight h a g) ∧ (∫ t, fromRight h a g t) = leftPart h (a+g)) ∧
    (Integrable (fromFull h a g) ∧ (∫ t, fromFull h a g t) = R h (a+g)) := by
  rw [rightPart,leftPart,← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Iio]
  exact ⟨push ha ((account_int hc hb hg a).indicator measurableSet_Ioi) 0,
    push ha ((account_int hc hb hg (a+g)).indicator measurableSet_Iio) 1,
    push ha (R_integrable hc hb hg (a+g)) 1⟩

theorem transport_pos (hg : 0 ≤ g) (hf : ∀ z, 0 ≤ f z) (d t : ℝ) :
    0 ≤ transport f g d t := mul_nonneg hg (mul_nonneg (hf _) (bell_plus _).le)

theorem transport_dom (hg : 0 ≤ g) (h : ℝ → ℝ) (a t : ℝ) :
    0 ≤ fromLeft h a g t ∧ 0 ≤ fromRight h a g t ∧ 0 ≤ fromFull h a g t := by
  have hx (u z : ℝ) : 0 ≤ Low.account h u z :=
    mul_nonneg (ladder_pos _).1.le (sq_nonneg _)
  exact ⟨transport_pos hg (indicator_nonneg (fun z _ => hx a z)) _ _,
    transport_pos hg (indicator_nonneg (fun z _ => hx (a+g) z)) _ _,
    transport_pos hg (fun _ => sq_nonneg _) _ _⟩

end Wits.Gaussian.Local.Charge
end
end
