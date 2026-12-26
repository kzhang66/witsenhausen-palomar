/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Wits.CentralDensity

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

open Parameters Central
variable {p : Parameters}

def Q (p : Parameters) (x : ℝ) := p.source.real (Ioi x)

theorem Q_pos (p : Parameters) (x : ℝ) : 0 < Q p x := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have h' := gaussianReal_absolutelyContinuous' 0 p.Vpos h
  simp at h'

theorem Q_eq (p : Parameters) (r : ℝ) : Q p r = ∫ x in Ioi r, dens p x := by
  have he : Q p r = ∫ x in Ioi r, (1:ℝ) ∂p.source := by
    rw [setIntegral_const,smul_eq_mul,mul_one];rfl
  rw [he,←integral_indicator measurableSet_Ioi,source,
    integral_gaussianReal_eq_integral_smul p.Vpos,←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul,dens,indicator]
  split <;> simp

theorem Q_shift (p : Parameters) (r d : ℝ) : Q p (r+d) = ∫ x in Ioi r, dens p (x+d) := by
  rw [Q_eq,←integral_indicator measurableSet_Ioi,←integral_add_right_eq_self _ d,
    ←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  simp [indicator,mem_Ioi]

theorem dens_change (hp : p.σ = 5) (x d : ℝ) :
    dens p (x+d) = Real.exp (-(2*x*d+d^2)/50)*dens p x := by
  have hc : ∀ z, dens p z = (Real.sqrt (2*Real.pi*p.σ^2))⁻¹*Real.exp (-(z-0)^2/(2*p.σ^2)) := fun _ => rfl
  rw [hc,hc,hp]
  simp only [sub_zero]
  rw [mul_left_comm (Real.exp _),←Real.exp_add]
  congr 2
  ring

theorem Q_small (hp : p.σ = 5) :
    Q p 49.4 / Q p 40.99 < 0.00001 := by
  have he : Real.exp (-12) < 0.00001 := by
    have hz : (2.7:ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have hn := pow_le_pow_left₀ (by norm_num) hz 12
    rw [←Real.exp_nat_mul,mul_one] at hn
    norm_num at hn
    rw [Real.exp_neg,inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    linarith
  apply lt_of_le_of_lt _ he
  rw [div_le_iff₀ (Q_pos _ _),show (49.4:ℝ) = 40.99+8.41 by norm_num,
    Q_shift,Q_eq,←integral_const_mul]
  have hi : Integrable (dens p) := integrable_gaussianPDFReal _ _
  apply integral_mono_of_nonneg (.of_forall fun _ => gaussianPDFReal_nonneg ..)
    ((hi.const_mul _).integrableOn)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change dens p (x+8.41) ≤ _
  rw [dens_change hp]
  apply mul_le_mul_of_nonneg_right _ (gaussianPDFReal_nonneg ..)
  apply Real.exp_le_exp.mpr
  rw [mem_Ioi] at hx
  linarith

theorem improved_ratio (hp : p.σ = 5) {r m : ℝ} (hr : r ≤ 40.99)
    (hb : m / Q p r < 280000) :
    m / p.source.real (Ioc r 49.4) < 280100 := by
  have h₁ := (div_lt_iff₀ (Q_pos _ _)).mp (Q_small hp)
  have h₂ := (div_lt_iff₀ (Q_pos _ _)).mp hb
  have h₃ : Q p 40.99 ≤ Q p r := measureReal_mono (Ioi_subset_Ioi hr)
  have h₄ := Q_pos p r
  have hs : p.source.real (Ioc r 49.4) = Q p r - Q p 49.4 := by
    rw [←Ioi_diff_Ioi,measureReal_diff (Ioi_subset_Ioi (by linarith)) measurableSet_Ioi]
    rfl
  rw [hs,div_lt_iff₀ (by linarith : 0 < Q p r - Q p 49.4)]
  linarith

end Wits.Gaussian.V14.Outer
