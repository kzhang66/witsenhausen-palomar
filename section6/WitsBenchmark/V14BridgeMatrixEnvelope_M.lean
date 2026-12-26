/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14BridgeMatrixKernel

@[expose] public section

/-! ### V14BridgeMatrixEnvelope -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
variable {s : Bool} {p H h : ℝ → ℝ}
structure Window where
  zone : Set ℝ
  density : ℝ → ℝ
  upper : ℝ → ℝ

structure Valid (s : Bool) (T : ℝ → ℝ) (w : Window) : Prop where
  measurable : MeasurableSet w.zone
  side : w.zone ⊆ obs s
  nonneg : ∀ y ∈ w.zone, 0 ≤ w.density y
  lower : ∀ y ∈ w.zone, w.density y ≤ innerObs classical TwoPass.D T y
  mean : ∀ y ∈ w.zone, signed s (innerFit classical TwoPass.D T) y ≤ w.upper y

def testPrice (s : Bool) (w : Window) (u x v : ℝ) :=
  classical.k^2*(v-x)^2 + ∫ y in w.zone, proxy s w.density w.upper u v y

theorem charge_int (ht : T ∈ classical.canonical) (hl : 0 < L) (v : ℝ) :
    Integrable (charge (innerObs classical TwoPass.D T) (innerFit classical TwoPass.D T) L v) := by
  have hm := (compatible ht.1 TwoPass.mass_D).1
  have hd := (translated_int v hm.hm (hm.hi v)).add (hm.integrable.const_mul L⁻¹)
  haveI := cond_isProbabilityMeasure TwoPass.mass_D
  haveI := (Measure.isProbabilityMeasure_map_iff (μ:=cond classical.source TwoPass.D) ht.1.sig.aemeasurable).mpr inferInstance
  have hp : Measurable (innerObs classical TwoPass.D T) :=
    measurable_const.mul (V11.Swap.density_meas _)
  have hh : Measurable (innerFit classical TwoPass.D T) := (post_cont _).measurable
  have hc : Measurable (charge (innerObs classical TwoPass.D T) (innerFit classical TwoPass.D T) L v) := by
    unfold charge φ gaussianPDFReal
    fun_prop
  apply hd.mono' hc.aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (charge_lower hm.pos hl _ _)]
  exact quadratic hm.pos hl v y

theorem price_transfer {w : Window} {u : ℝ} (ht : T ∈ classical.canonical)
    (hw : Valid s T w) (hl : 0 < L) (hu : L ≤ u) (x : ℝ) :
    testPrice s w u x (T x) ≤ tailRate T (obs s) L x := by
  have hm := (compatible ht.1 TwoPass.mass_D).1
  have hi := charge_int ht hl (T x)
  refine add_le_add le_rfl (le_trans ?_ (setIntegral_mono_set hi.integrableOn
    (.of_forall (charge_lower hm.pos hl (T x))) (.of_forall (fun _ hy => hw.side hy))))
  refine integral_mono_of_nonneg ?_ hi.integrableOn ?_
  · filter_upwards [ae_restrict_mem hw.measurable] with y hy
    exact proxy_nonneg (hw.nonneg y hy) (hl.trans_le hu)
  filter_upwards [ae_restrict_mem hw.measurable] with y hy
  exact proxy_le (hm.pos y) (hw.nonneg y hy) (hw.lower y hy) (hw.mean y hy) hl hu
end Wits.Gaussian.V14.RayProof
end
end

/-! ### V14BridgeMatrixHarmonic -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
namespace Signal
variable {p q g l d w M : ℝ}
def rate (p g l : ℝ) := p*g/(g+l*p)
def tangent (p g l : ℝ) := (g/(g+l*p))^2

theorem fraction {p q g l : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hg : 0 < g) (hl : 0 ≤ l) :
    0 ≤ rate p g l ∧ rate p g l ≤ p ∧ 0 ≤ tangent p g l ∧ tangent p g l ≤ 1 ∧
    |rate q g l-rate p g l| ≤ |q-p| ∧
    rate q g l-rate p g l ≤ tangent p g l*(q-p) := by
  have ha := add_pos_of_pos_of_nonneg hg (mul_nonneg hl hp.le)
  have hb := add_pos_of_pos_of_nonneg hg (mul_nonneg hl hq.le)
  have hu : g ≤ g+l*p := le_add_of_nonneg_right (mul_nonneg hl hp.le)
  have hv : g ≤ g+l*q := le_add_of_nonneg_right (mul_nonneg hl hq.le)
  unfold rate tangent
  refine ⟨div_nonneg (mul_nonneg hp.le hg.le) ha.le,?_,sq_nonneg _,?_,?_,?_⟩
  · rw [div_le_iff₀ ha]
    exact mul_le_mul_of_nonneg_left hu hp.le
  · exact pow_le_one₀ (div_nonneg hg.le ha.le) ((div_le_one ha).mpr hu)
  · have he : q*g/(g+l*q)-p*g/(g+l*p) = (q-p)*(g*g/((g+l*q)*(g+l*p))) := by
      field_simp
      ring
    rw [he,abs_mul,abs_of_nonneg (div_nonneg (mul_nonneg hg.le hg.le) (mul_pos hb ha).le)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((div_le_one (mul_pos hb ha)).mpr (mul_le_mul hv hu hg.le hb.le))
  have h := mul_nonneg (mul_nonneg hl (sq_nonneg g)) (sq_nonneg (q-p))
  rw [div_pow,div_mul_eq_mul_div,div_sub_div _ _ hb.ne' ha.ne',div_le_div_iff₀ (mul_pos hb ha) (pow_pos ha 2)]
  linarith only [mul_nonneg h ha.le]

theorem hinge (a h : ℝ) :
    (max 0 (a+h))^2 ≤ (max 0 a)^2 + 2 * max 0 a * h + h^2 := by
  rw [show (max 0 a)^2+2*max 0 a*h+h^2 = (max 0 a+h)^2 by ring,←sq_abs (max 0 a + h)]
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le (abs_nonneg _)
    ((add_le_add_left (le_max_right 0 a) h).trans (le_abs_self _))) _
end Signal
end Wits.Gaussian.V14.RayProof
end
end
