/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracParts
public import WitsBenchmark.PracWayGap
public import Wits.CentralMean

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def rate (g b d z h : ℝ) := (d-(z+g)*b)*h-b*h^2

def credit (β δ H : ℝ → ℝ) (g z : ℝ) :=
  rate g (β z) (δ z) z (H z) * bell z

theorem credit_cont (hb : Continuous β) (hd : Continuous δ) (hh : Continuous H) :
    Continuous (credit β δ H g) := by
  have hc : Continuous bell := by unfold bell gaussianPDFReal;fun_prop
  unfold credit rate
  fun_prop

theorem below_deriv (hc : Continuous G) (hd : ∀ x, HasDerivAt F (δ x) x)
    (hab : a ≤ b) (h : ∀ x ∈ Icc a b, G x ≤ δ x) :
    (∫ z in a..b, G z) ≤ F b-F a := by
  rcases hab.eq_or_lt with h'|h'
  · rw [h',intervalIntegral.integral_same,sub_self]
  let A := fun y => F y-(∫ z in a..y, G z)
  have he (x : ℝ) : HasDerivAt A (δ x-G x) x :=
    (hd x).sub (Central.primitive hc a x)
  have hm : Continuous A := continuous_iff_continuousAt.mpr fun x => (he x).continuousAt
  obtain ⟨x,hx,hy⟩ := exists_hasDerivAt_eq_slope A _ h' hm.continuousOn (fun x _ => he x)
  have h1 := sub_nonneg.mpr (h x (Ioo_subset_Icc_self hx))
  rw [hy] at h1
  dsimp only [A] at h1
  rw [intervalIntegral.integral_same,le_div_iff₀ (sub_pos.mpr h')] at h1
  linarith only [h1]

theorem gap_average (hd : Differentiable ℝ H) (hg : ∀ z, 0 ≤ deriv H z+H z*(H z+g))
    (hb : ∀ z, HasDerivAt β (δ z) z) (hc : Continuous δ)
    (hab : a ≤ b) (hn : ∀ z ∈ Icc a b, 0 ≤ β z) :
    (∫ z in a..b, credit β δ H g z) ≤ β b*H b*bell b - β a*H a*bell a := by
  have he (z : ℝ) := (hb z).mul (hd z).hasDerivAt
  have hf : Continuous β := continuous_iff_continuousAt.mpr fun z => (hb z).continuousAt
  apply below_deriv (credit_cont hf hc hd.continuous) (Scatter.flux_derivative he) hab
  intro z hz
  unfold credit
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ bell z from gaussianPDFReal_nonneg ..)
  simp only [rate,Scatter.fluxD]
  try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply]
  linarith only [mul_nonneg (hn z hz) (hg z)]

end Wits.Gaussian.Local.Low.Incoming
