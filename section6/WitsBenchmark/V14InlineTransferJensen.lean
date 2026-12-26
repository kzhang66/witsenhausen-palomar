/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13ActTriangle_T_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open scoped RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {V W : Ω → ℝ}

theorem product_bound (hv : MemLp V 2 ν) (hw : MemLp W 2 ν) :
    |∫ x, V x*W x ∂ν| ≤ sqrt (∫ x, V x^2 ∂ν)*sqrt (∫ x, W x^2 ∂ν) := by
  have he : ⟪hv.toLp V,hw.toLp W⟫ = ∫ x, V x*W x ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp,hw.coeFn_toLp] with x hx hy
    rw [hx,hy,mul_comm]
    exact RCLike.inner_apply _ _
  rw [← he,← Real.norm_eq_abs,← V13.Tail.norm_any hv,← V13.Tail.norm_any hw,
      Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  exact norm_inner_le_norm _ _

variable [IsProbabilityMeasure ν]

theorem mean_sq (hv : MemLp V 2 ν) :
    |∫ x, V x ∂ν| ≤ sqrt (∫ x, V x^2 ∂ν) := by
  simpa using product_bound hv (memLp_const (1:ℝ))

theorem exp_lower (hv : Integrable V ν) (he : Integrable (fun x => exp (V x)) ν) :
    exp (∫ x, V x ∂ν) ≤ ∫ x, exp (V x) ∂ν := by
  let a := ∫ x, V x ∂ν
  have hi : Integrable (fun x => V x-a+1) ν := (hv.sub (integrable_const a)).add (integrable_const 1)
  have hh := integral_mono (hi.const_mul (exp a)) he (fun x => by
    show exp a*(V x-a+1) ≤ exp (V x)
    apply le_trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos a).le)
    rw [← exp_add,add_sub_cancel])
  have hu : Integrable (fun x => V x-a) ν := hv.sub (integrable_const a)
  rw [integral_const_mul,integral_add hu (integrable_const 1),
    integral_sub hv (integrable_const a)] at hh
  simpa [a] using hh

theorem mean_error {e : ℝ} (hv : MemLp V 2 ν) (hw : MemLp W 2 ν)
    (hd : sqrt (∫ x, (V x-W x)^2 ∂ν) ≤ e) :
    |(∫ x, V x ∂ν)-(∫ x, W x ∂ν)| ≤ e ∧
    sqrt (∫ x, V x^2 ∂ν) ≤ sqrt (∫ x, W x^2 ∂ν)+e := by
  constructor
  · rw [← integral_sub (hv.integrable (by norm_num)) (hw.integrable (by norm_num))]
    exact (mean_sq (hv.sub hw)).trans hd
  have h := V13.Tail.rms_triangle (f:=V) (g:=W) (h:=fun _ => 0)
    (hv.sub hw) (hw.sub (memLp_const 0))
  simpa only [sub_zero] using h.trans ((add_le_add hd le_rfl).trans_eq (add_comm ..))

end Wits.Gaussian.V14.InlineTransfer
