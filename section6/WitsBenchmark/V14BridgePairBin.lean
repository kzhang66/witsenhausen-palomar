/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgePairMean

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint
open Parameters Reference Allocation SplitTotals Packet Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
variable {D : ℝ → ℝ} {c b v l : ℝ}

theorem continuous_harm (hc : Continuous D) (hd : ∀ y, 0 < D y) (hl : 0 ≤ l) (v : ℝ) :
    Continuous (harmonic D l v) := by
  have hv : Continuous (φ v) := by unfold φ gaussianPDFReal;fun_prop
  exact (hv.mul hc).div (hc.add (continuous_const.mul hv))
    (fun y => (add_pos_of_pos_of_nonneg (hd y) (mul_nonneg hl (phi_pos v y).le)).ne')

theorem credit_integral (b : ℝ) :
    (∫ r in (0:ℝ)..b, credit r) = b * (1 - 80*b^2/3) := by
  have hh : Continuous (fun r : ℝ => 80*r^2) := by fun_prop
  unfold credit
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hh.intervalIntegrable ..),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_pow]
  simp only [smul_eq_mul]
  norm_num
  ring

theorem bin_bound (hb : 0 ≤ b) (hw : b ≤ 0.005) (hz : |c-v| ≤ 12) (hl : 0 ≤ l)
    (hc : Continuous D) (hd : ∀ y, 0 < D y)
    (hp : ∀ r ∈ Icc (0:ℝ) b, reciprocalOK D c r) :
    2*b*(1-80*b^2/3)*harmonic D l v c ≤
      ∫ y in (c-b)..(c+b), harmonic D l v y := by
  have hf := continuous_harm hc hd hl v
  have h₁ : Continuous (fun r => harmonic D l v (c+r)) := hf.comp (continuous_const.add continuous_id)
  have h₂ : Continuous (fun r => harmonic D l v (c-r)) := hf.comp (continuous_const.sub continuous_id)
  have h₃ : Continuous (fun r => 2 * harmonic D l v c * credit r) := by unfold credit;fun_prop
  have hh := intervalIntegral.integral_mono_on (μ:=volume) hb (h₃.intervalIntegrable ..)
    ((h₁.add h₂).intervalIntegrable ..) (by
      intro x hx
      exact lower_pair (by rw [abs_of_nonneg hx.1];exact hx.2.trans hw) hz hl hd (hp x hx))
  simp only [Pi.add_apply] at hh
  rw [intervalIntegral.integral_const_mul,credit_integral,
      intervalIntegral.integral_add (h₁.intervalIntegrable ..) (h₂.intervalIntegrable ..),
      intervalIntegral.integral_comp_add_left,intervalIntegral.integral_comp_sub_left,
      add_zero,sub_zero,add_comm,intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)] at hh
  linarith only [hh]

theorem discount_low (a : ℝ) (ha : 0 < a) (hl : 0 ≤ l) (hz : |c-v| ≤ 12) :
    0.002 * 0.99992 * harmonic (fun _ => a) l v c ≤
      ∫ y in (c-0.001)..(c+0.001), harmonic (fun _ => a) l v y := by
  have hh := bin_bound (by norm_num : (0:ℝ) ≤ 0.001) (by norm_num) hz hl
    continuous_const (fun _ => ha) (fun r _ => flat_pair ha c r)
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (harm_pos (fun _ => ha) hl v c).le) hh

theorem discount_high {a u : ℝ} (ha : 0 < a) (hl : 0 ≤ l) (hz : |c-v| ≤ 12)
    (hu : |c-u| ≤ 12) :
    0.01 * 0.99930 * harmonic (fun y => a*φ u y) l v c ≤
      ∫ y in (c-0.005)..(c+0.005), harmonic (fun y => a*φ u y) l v y := by
  have hc : Continuous (fun y => a*φ u y) := by unfold φ gaussianPDFReal;fun_prop
  have hd (y : ℝ) := mul_pos ha (phi_pos u y)
  have hh := bin_bound (by norm_num : (0:ℝ) ≤ 0.005) le_rfl hz hl hc hd
    (fun _ h => scaled_pair ha (by rw [abs_of_nonneg h.1];exact h.2) hu)
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (harm_pos hd hl v c).le) hh
end Wits.Gaussian.V14.RayProof.Midpoint
