/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRiseTable
public import WitsBenchmark.PracWayTail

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

open Central
theorem incoming_density (hp : p.σ=5) (hx : x ∈ Icc (0:ℝ) 72.1) :
    11*exp (-109) ≤ dens p x := by
  have hl : 0.39 ≤ unitFactor := by
    have hh := TableBound.normal_box.1
    norm_num [TableBound.prec,TableBound.cLow] at hh
    linarith only [hh]
  have hu : x^2/50 ≤ 104 := by linarith only [pow_le_pow_left₀ hx.1 hx.2 2]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (by linarith [Real.exp_one_gt_d9] : 2.7 ≤ exp 1) 5
  rw [← Real.exp_nat_mul] at he
  norm_num at he
  rw [Numbers.source_density hp,le_div_iff₀ (Real.exp_pos _),mul_assoc,← Real.exp_add]
  apply le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [hu] : -109+x^2/50 ≤ -5)) (by norm_num : (0:ℝ) ≤ 11))
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [mul_le_mul hl he (by norm_num) norm_pos.le]

theorem incoming_mass (hp : p.σ=5) (hr : r ∈ Icc (0:ℝ) 72) :
    exp (-109) < p.source.real (Ioo r (r+0.1)) := by
  let S := Ioo r (r+0.1)
  have hi : Integrable (S.indicator (fun _ => (1:ℝ))) p.source :=
    (integrable_const _).indicator measurableSet_Ioo
  obtain ⟨hi',he⟩ := source_integral hi
  rw [integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul,mul_one] at he
  rw [he]
  let F := S.indicator (fun _ => 11*exp (-109))
  have h1 : Integrable F :=
    IntegrableOn.integrable_indicator (integrableOn_const (ne_of_lt (measure_Ioo_lt_top))) measurableSet_Ioo
  have h2 : (∫ s, F s) = 0.1*(11*exp (-109)) := by
    rw [show F = (Ioo r (r+0.1)).indicator (fun _ => 11*exp (-109)) by rfl,
      integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul,
      Real.volume_real_Ioo_of_le (by linarith),add_sub_cancel_left]
  apply lt_of_lt_of_le _ (integral_mono h1 hi' ?_)
  · rw [h2]
    linarith only [Real.exp_pos (-109)]
  intro s
  dsimp only
  by_cases hs : s ∈ S
  · rw [show F s = 11*exp (-109) from indicator_of_mem hs _,indicator_of_mem hs,mul_one]
    exact incoming_density hp ⟨hr.1.trans hs.1.le, by linarith only [hr.2,hs.2]⟩
  rw [show F s = 0 from indicator_of_notMem hs _,indicator_of_notMem hs,mul_zero]

end Wits.Gaussian.Local.Low.Incoming
