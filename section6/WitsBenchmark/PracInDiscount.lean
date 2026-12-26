/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInRectangle
public import WitsBenchmark.PracInNegative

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

def factor (t k u z : ℝ) := likelihood t z*weight k u z
def factorD (t k u z : ℝ) := likelihood t z*(wd k u z+t*weight k u z)

theorem factor_d (t k u z : ℝ) : HasDerivAt (factor t k u) (factorD t k u z) z := by
  have he := (((hasDerivAt_id' z).const_mul t).sub_const (t^2/2)).exp
  refine HasDerivAt.congr_deriv (he.mul (weight_D k u z)) ?_
  unfold factorD likelihood;ring

theorem shift_eq (z t : ℝ) : likelihood t z*bell z = bell (z-t) := by
  rw [likelihood,bell_eq,bell_eq,Quad.shape,Quad.shape,mul_left_comm,← Real.exp_add]
  ring_nf

def discount (t k u g : ℝ) (H : ℝ → ℝ) : ℝ → ℝ :=
  (Ioo (-5:ℝ) 0).indicator (credit (factor t k u) (factorD t k u) (negSide H) g)

theorem discount_average (hd : Differentiable ℝ H) (hm : Monotone H)
    (hg : ∀ z, 0 ≤ deriv H z+H z*(H z+g))
    (hk : 0 ≤ k) (hu : 0 ≤ u) (t : ℝ) :
    Integrable (discount t k u g H) ∧ (∫ z, discount t k u g H z) ≤ 0 := by
  have hc : Continuous (factorD t k u) := by unfold factorD likelihood weight wd;fun_prop
  have hb : Continuous (factor t k u) := continuous_iff_continuousAt.mpr
    (fun z => (factor_d t k u z).continuousAt)
  have hh : Continuous (negSide H) := hd.continuous.min continuous_const
  refine ⟨(((credit_cont hb hc hh (g:=g)).integrableOn_Icc (μ:=volume)
    (a:=-5) (b:=0)).mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo,?_⟩
  unfold discount
  rw [integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-5:ℝ) ≤ 0)]
  apply negative_credit hd hm hg (factor_d t k u) hc (by norm_num)
  · intro z hz
    have ha := hz.1
    have hb' := hz.2
    unfold factor likelihood weight
    apply mul_nonneg (Real.exp_pos _).le
    exact mul_nonneg (mul_nonneg (neg_nonneg.mpr hb') (by linarith only [ha]))
      (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hu hb').trans hk))
  · norm_num [factor,weight]
  · norm_num [factor,weight]

theorem discount_node {i : ℤ} (t k u η g : ℝ) (H : ℝ → ℝ)
    (h : patch i = true ↔ z ∈ Ioo (-5:ℝ) 0) :
    nodeDiff t (cutK i (H z) k) (cutK i (H z) u) η g (H z) z =
      discount t k u g H z + η*bell z*(z*H z^2-2*H z) := by
  unfold nodeDiff atNode discount credit negSide rate factorD factor
  by_cases he : patch i = true
  · rw [indicator_of_mem (h.mp he),← shift_eq]
    rcases le_or_gt 0 (H z) with h0|h0
    · simp only [cutK,if_pos h0,min_eq_right h0,extra1,weight,wd]
      ring
    simp only [cutK,if_neg (not_le.mpr h0),if_pos he,min_eq_left h0.le,extra1]
    ring
  rw [indicator_of_notMem (mt h.mpr he)]
  simp only [cutK,if_neg he,ite_self,extra1,weight,wd]
  ring

end Wits.Gaussian.Local.Low.Incoming
