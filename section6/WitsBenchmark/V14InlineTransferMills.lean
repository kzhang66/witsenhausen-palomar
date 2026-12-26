/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14Inline1136Moment

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open TableBound

def rem (n : ℕ) (c : ℝ) := ∫ x in Ioi c, bell x / x^n

theorem rem₀ (c : ℝ) : rem 0 c = TableBound.Q c := by
  have hh := Inline1136.tail_eq 0 c
  simpa [rem,TableBound.Q] using hh.symm

theorem rem_nn (n : ℕ) {c : ℝ} (hc : 0 < c) : 0 ≤ rem n c := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro x hx
  have hp := hc.trans hx
  exact div_nonneg (gaussianPDFReal_nonneg ..) (by positivity)

theorem rem_int (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x => bell x / x^n) (Ioi c) := by
  have hi : Integrable bell := integrable_gaussianPDFReal _ _
  apply (hi.div_const (c^n)).integrableOn.mono'
  · apply Measurable.aestronglyMeasurable
    unfold bell gaussianPDFReal
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp := hc.trans hx
  have hn : 0 ≤ bell x := gaussianPDFReal_nonneg ..
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left hn (by positivity) (pow_le_pow_left₀ hc.le hx.le n)

theorem rem_step (n : ℕ) {c : ℝ} (hc : 0 < c) :
    rem n c = bell c/c^(n+1) - ((n:ℝ)+1)*rem (n+2) c := by
  have hv (z : ℝ) : HasDerivAt bell (-z * bell z) z := by
    have he : bell = (fun x => unitFactor * W x 0) := funext (normalize 0)
    rw [he]
    convert (WD z 0).const_mul unitFactor using 1
    ring
  have hu (z : ℝ) : HasDerivAt (fun x => x^(n+1)) (((n:ℝ)+1)*z^n) z := by
    exact HasDerivAt.congr_deriv ((hasDerivAt_id' z).pow (n+1)) (by simp [])
  have hd (z : ℝ) (hz : z ∈ Ici c) : HasDerivAt (fun x => bell x/x^(n+1))
      (-(bell z/z^n)-((n:ℝ)+1)*(bell z/z^(n+2))) z := by
    have hp := hc.trans_le hz
    convert (hv z).div (hu z) (by positivity) using 1
    rw [pow_succ z n,pow_succ z (n+1),pow_succ z n]
    (simp only [div_pow,mul_pow]; field_simp)
  have h₁ : IntegrableOn (fun z => -(bell z/z^n)) (Ioi c) := (rem_int n hc).neg
  have h₂ := (rem_int (n+2) hc).const_mul ((n:ℝ)+1)
  have hb : Tendsto bell atTop (𝓝 0) := by simpa using Inline1136.tail_vanish 0
  have ht : Tendsto (fun x => bell x/x^(n+1)) atTop (𝓝 0) := by
    simp_rw [div_eq_mul_inv]
    simpa using hb.mul ((tendsto_pow_atTop (by omega : n+1 ≠ 0)).inv_tendsto_atTop)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=c) hd (h₁.sub h₂) ht
  rw [integral_sub h₁ h₂,integral_neg,integral_const_mul] at he
  unfold rem
  linarith only [he]

end Wits.Gaussian.V14.InlineTransfer
