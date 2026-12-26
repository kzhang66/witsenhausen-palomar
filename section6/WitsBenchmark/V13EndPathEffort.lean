/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathUnder

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def penalty (μ : Measure Ω) (L V : Ω → ℝ) (K t : ℝ) :=
  avg μ L V (fun p => K*(atTime t p)^2)
def marginal (μ : Measure Ω) (L V : Ω → ℝ) (K t : ℝ) :=
  avg μ L V (fun p => 2*K*atTime t p*p.2)
def paymentCost (μ : Measure Ω) (X U V : Ω → ℝ) (K t : ℝ) :=
  penalty μ (fun x => U x-X x) V K t + mmse μ U V t

theorem penalty_diff (h : Data μ U V M) (K t : ℝ) :
    HasDerivAt (penalty μ U V K) (marginal μ U V K t) t ∧
    HasDerivAt (marginal μ U V K) (2*K*(∫ x, V x^2 ∂μ)) t := by
  constructor
  · refine average_diff h (F:=fun r p => K*atTime r p ^ 2)
      (G:=fun r p => 2*K*atTime r p*p.2) ?_ ?_ ?_ t
    · unfold Function.uncurry atTime;fun_prop
    · unfold Function.uncurry atTime;fun_prop
    · intro a p
      convert ((time_deriv p a).pow 2).const_mul K using 1
      ring
  · rw [←integral_const_mul]
    refine average_diff h (F:=fun r p => 2*K*atTime r p*p.2)
      (G:=fun _ p => 2*K*p.2^2) ?_ ?_ ?_ t
    · unfold Function.uncurry atTime;fun_prop
    · unfold Function.uncurry;fun_prop
    · intro a p
      convert ((time_deriv p a).const_mul (2*K)).mul_const p.2 using 1
      ring

variable {X : Ω → ℝ} {N : ℝ}

theorem segment_cost (h : Data μ U V M) (h' : Data μ (fun x => U x-X x) V N) (K t : ℝ) :
    HasDerivAt (paymentCost μ X U V K)
      (marginal μ (fun x => U x-X x) V K t + mmseD μ U V t) t ∧
    HasDerivAt (deriv (paymentCost μ X U V K))
      (2*K*(∫ x, V x^2 ∂μ) + deriv (deriv (mmse μ U V)) t) t := by
  have h₁ (a) := ((penalty_diff h' K a).1).add (under_integral h a).2.2.2.1
  have h₂ : deriv (paymentCost μ X U V K) = fun a =>
      marginal μ (fun x => U x-X x) V K a + mmseD μ U V a := funext fun a => (h₁ a).deriv
  have h₃ : deriv (mmse μ U V) = mmseD μ U V :=
    funext fun a => (under_integral h a).2.2.2.1.deriv
  refine ⟨h₁ t,?_⟩
  rw [h₂,h₃,(under_integral h t).2.2.2.2.deriv]
  exact (penalty_diff h' K t).2.add (under_integral h t).2.2.2.2

theorem classical_effort (h : Data μ U V M) (h' : Data μ (fun x => U x-X x) V N)
    {W : ℝ} (hw : W^2 = ∫ x, V x^2 ∂μ) (t : ℝ) :
    deriv (deriv (paymentCost μ X U V 0.04)) t =
      0.08*W^2 + deriv (deriv (mmse μ U V)) t := by
  rw [(segment_cost h h' 0.04 t).2.deriv,hw]
  ring

end Wits.Gaussian.V13.FixedPath
