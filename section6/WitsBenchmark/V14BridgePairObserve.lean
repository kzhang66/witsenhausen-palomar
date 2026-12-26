/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgePairBounds

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint
open Parameters Reference Allocation SplitTotals Packet Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
variable {v c l z y : ℝ} {i : Bool}
def lowTerm (i : Bool) (l v z : ℝ) :=
  0.002*0.99992 * harmonic (fun _ => floor (rates i) z) l v (z-0.001) *
    (max 0 (v-upperMean (rates i) z))^2

def highTerm (i : Bool) (l v z : ℝ) :=
  0.01*0.99930 * harmonic (highWindow i).density l v (z-0.005) *
    (max 0 (v-(rates i).G))^2

def loss (w : Window) (l v : ℝ) := proxy true w.density w.upper l v

theorem order_low (hl : 0 ≤ l) (hy : 38 ≤ y) (hz : y ∈ Icc (z-0.002) z) (i : Bool) (v : ℝ) :
    harmonic (fun _ => floor (rates i) z) l v y * (max 0 (v-upperMean (rates i) z))^2 ≤
      loss (lowWindow i) l v y := by
  have hd := floor_positive i z
  have hp := floor_lower i hy hz
  have hq := hd.trans_le hp
  have hf := phi_pos v y
  have hc := mul_nonneg hl hf.le
  have he : rate (φ v y) (floor (rates i) z) l ≤ rate (φ v y) (lowerDensity (rates i) y) l := by
    rw [rate,rate,div_le_div_iff₀ (add_pos_of_pos_of_nonneg hd hc) (add_pos_of_pos_of_nonneg hq hc)]
    linarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg hf.le hc)]
  exact mul_le_mul he (pow_le_pow_left₀ (le_max_left _ _)
    (max_le_max le_rfl (sub_le_sub_left (mean_rise i hy hz.2) v)) 2)
    (sq_nonneg _) (fraction hf hf hq hl).1

theorem low_bin (i : Bool) (hl : 0 ≤ l) (hv : v ∈ Icc (44.49:ℝ) 49.5)
    (hz : 38 ≤ z-0.002) (hu : z ≤ 53) :
    lowTerm i l v z ≤ ∫ y in (z-0.002)..z, loss (lowWindow i) l v y := by
  have h₁ : |z-0.001-v| ≤ 12 := abs_le.mpr (by constructor <;> linarith only [hz,hu,hv.1,hv.2])
  have hr := discount_low _ (floor_positive i z) hl h₁
  rw [show z-0.001-0.001 = z-0.002 by ring,sub_add_cancel] at hr
  have he := mul_le_mul_of_nonneg_right hr (sq_nonneg (max 0 (v-upperMean (rates i) z)))
  rw [←intervalIntegral.integral_mul_const] at he
  have hc := continuous_harm continuous_const (fun _ => floor_positive i z) hl v
  have hi := (smooth_integrals (low_allowed i hv.2) hl).1
  have hc' : Continuous (fun y => harmonic (fun _ => floor (rates i) z) l v y *
      (max 0 (v-upperMean (rates i) z))^2) := hc.mul continuous_const
  have ha : z-0.002 ≤ z := by linarith
  apply he.trans
  apply intervalIntegral.integral_mono_on ha (hc'.intervalIntegrable ..)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr (hi.mono_set (Icc_subset_Icc hz hu)))
  intro x hx
  exact order_low hl (hz.trans hx.1) hx i v

theorem high_bin (i : Bool) (hl : 0 ≤ l) (hv : v ∈ Icc (49.5:ℝ) 59)
    (hz : 47 ≤ z-0.01) (hu : z ≤ 53) :
    highTerm i l v z ≤ ∫ y in (z-0.01)..z, loss (highWindow i) l v y := by
  have h₁ : |z-0.005-v| ≤ 12 := abs_le.mpr (by constructor <;> linarith only [hz,hu,hv.1,hv.2])
  have hw : |z-0.005-(rates i).l| ≤ 12 := by
    cases i <;> norm_num [rates,abs_le] <;> constructor <;> linarith only [hz,hu]
  have hr := discount_high (rates_ok i).1 hl h₁ hw
  rw [show z-0.005-0.005 = z-0.01 by ring,sub_add_cancel] at hr
  have he := mul_le_mul_of_nonneg_right hr (sq_nonneg (max 0 (v-(rates i).G)))
  rw [←intervalIntegral.integral_mul_const] at he
  exact he
end Wits.Gaussian.V14.RayProof.Midpoint
