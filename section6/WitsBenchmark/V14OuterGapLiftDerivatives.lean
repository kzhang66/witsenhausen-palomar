/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapLiftDebit
public import WitsBenchmark.PracAvg

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

open Local.Low
variable {h : ℝ → ℝ} {B : ℝ}

def shift (h : ℝ → ℝ) (u d z : ℝ) := h (u+d+z)-u
def form (cv : Bool) (d z w : ℝ) := slope cv d z*w-quad cv z*w^2/2

theorem derivative_turn (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (v : ℝ) : deriv (R (turn h v 1)) 0 = deriv (R h) v := by
  have he := ((risk_derivative hc hb hg (v+0)).differentiableAt.hasDerivAt).comp
    (x:=(0:ℝ)) ((hasDerivAt_id' (0:ℝ)).const_add v)
  rw [show R (turn h v 1) = R h ∘ (fun x => v+x) by
    ext x;rw [turn_risk hc (by norm_num)];simp]
  simpa using he.deriv

theorem first_formula (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (u d : ℝ) :
    Avg (fun z => form false d z (shift h u d z)) (d - deriv (R h) (u+d)/2) := by
  obtain ⟨h₁,h₂,h₃⟩ := turn_growth hc hb hg (show |(1:ℝ)|=1 by norm_num) (u+d)
  have he := avg_score h₁ h₂ h₃
  rw [derivative_turn hc hb hg] at he
  have hm : Avg (fun z => z) 0 := Remote.centered_noise
  refine (((avg_const d).plus (hm.scale (d^2/2))).minus (he.scale (1/2))).congr
    (fun z => ?_) (by ring)
  simp only [form,slope,quad,Bool.false_eq_true,if_false,shift,Local.Low.score,turn,one_mul]
  ring

theorem second_formula (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (u d : ℝ) :
    Avg (fun z => form true d z (shift h u d z)) (1 - deriv (deriv (R h)) (u+d)/2) := by
  obtain ⟨hi,he⟩ := Central.second_formula hc hb hg (u+d)
  have ha : Avg (fun z => Central.second h (u+d) (u+d+z)) (deriv (deriv (R h)) (u+d)) :=
    ⟨hi,he.deriv.symm⟩
  have hm : Avg (fun z => z) 0 := Remote.centered_noise
  have hv : Avg (fun z => z^2) 1 := unit_second
  have hw := ((avg_const 1).plus (hm.scale (2*d))).plus
    ((hv.minus (avg_const 1)).scale (d^2/2))
  refine (hw.minus (ha.scale (1/2))).congr (fun z => ?_) (by ring)
  simp only [form,slope,quad,if_true,shift,Central.second,add_sub_cancel_left]
  ring

theorem shifted_budget (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (u d : ℝ) :
    Avg (fun z => (shift h u d z)^2 * Real.exp (-(z*d+d^2/2))) (R h u) := by
  let f := fun z => (shift h u d z)^2
  have hm : Avg (fun z => f (-d+z)) (R h u) := by
    have he : Avg (fun z => (u-h (u+z))^2) (R h u) :=
      ⟨R_integrable hc hb hg u,rfl⟩
    exact he.congr (fun z => by unfold f shift; rw [show u+d+(-d+z)=u+z by ring];ring) rfl
  refine (Avg.tilt (f:=f) (by unfold f shift;fun_prop) hm).congr (fun z => ?_) rfl
  unfold f Local.Low.likelihood
  rw [show -d*z-(-d)^2/2=-(z*d+d^2/2) by ring]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
