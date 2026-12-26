/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKPopulation

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

variable {X : Ω → ℝ} {N K W : ℝ}

def gradient (μ : Measure Ω) (X U V : Ω → ℝ) (K : ℝ) (x : Ω) :=
  rowSlope K (post μ U V 0) (X x) (U x)

theorem first_pair (h : Data μ U V M) (h' : Data μ (fun x => U x-X x) V N) (K : ℝ) :
    Integrable (fun x => V x*gradient μ X U V K x) μ ∧
    deriv (paymentCost μ X U V K) 0 = 2*∫ x, V x*gradient μ X U V K x ∂μ := by
  let F := fun p : ℝ × ℝ => 2*K*atTime 0 p*p.2
  let f := fun x => F (position (fun x => U x-X x) V x)
  let g := fun x => V x*deriv (fixedRisk (post μ U V 0)) (current U V 0 x)
  have hi : Integrable f μ :=
    average_integrable h' (F:=F) (by unfold F atTime;fun_prop)
  have hj : Integrable g μ := by
    refine (source_integrability h 0).1.integral_prod_right.congr (.of_forall fun x => ?_)
    change (∫ y, atSource μ U V 0 change y x) = _
    rw [show g x = V x*deriv (fixedRisk (post μ U V 0)) (current U V 0 x) from rfl,
      (frozen_first h _ _).2,←integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => by
      simp only [atSource,change,position,current,fixedFirst,bell];ring)
  have he (x : Ω) : f x+g x = 2*(V x*gradient μ X U V K x) := by
    have hd := (frozen_first h 0 (U x)).2
    have hb : (∫ y, fixedFirst (post μ U V 0) (U x) y) =
        2*∫ y, riskBase (post μ U V 0) (U x) y := by
      rw [←integral_const_mul]
      exact integral_congr_ae (.of_forall fun y => by unfold riskBase fixedFirst;ring)
    simp only [f,F,g,position,current,atTime,zero_mul,add_zero,hd,hb,gradient,rowSlope,riskBase]
    ring
  constructor
  · exact ((hi.add hj).div_const (2:ℝ)).congr (.of_forall fun x => by
      change (f x+g x)/2 = _
      rw [he];ring)
  · rw [(segment_cost h h' K 0).1.deriv,first_average h,←integral_const_mul]
    change (∫ x, f x ∂μ)+(∫ x, g x ∂μ) = _
    rw [←integral_add hi hj]
    exact integral_congr_ae (.of_forall he)

omit [IsFiniteMeasure μ] in
theorem measurable_pair {G : Ω → ℝ} (hi : Integrable (fun x => V x^2) μ)
    (hj : Integrable (fun x => G x^2) μ) (hk : Integrable (fun x => V x*G x) μ)
    (hw : 0 ≤ W) (he : W^2 = ∫ x, V x^2 ∂μ) :
    |∫ x, V x*G x ∂μ| ≤ W*Real.sqrt (∫ x, G x^2 ∂μ) := by
  have hc (t : ℝ) : 0 ≤ W^2*(t*t)+2*(∫ x, V x*G x ∂μ)*t+(∫ x, G x^2 ∂μ) := by
    have hu : Integrable (fun x => V x^2*(t*t)+2*(V x*G x*t)) μ :=
      (hi.mul_const (t*t)).add ((hk.mul_const t).const_mul 2)
    rw [he,mul_assoc (2:ℝ) (∫ x, V x*G x ∂μ),←integral_mul_const,
      ←integral_mul_const,←integral_const_mul,←integral_add
      (hi.mul_const _) ((hk.mul_const _).const_mul _),←integral_add
      hu hj]
    exact integral_nonneg fun x => by rw [Pi.zero_apply]; nlinarith only [sq_nonneg (V x*t+G x)]
  have hd := discrim_le_zero hc
  unfold discrim at hd
  apply le_of_sq_le_sq _ (mul_nonneg hw (Real.sqrt_nonneg _))
  rw [sq_abs,mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  linarith

end Wits.Gaussian.V13.FixedPath
