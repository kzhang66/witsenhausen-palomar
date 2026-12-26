/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracWayUpper

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

open Central
theorem moved_source (p : Parameters) {F : ℝ → ℝ} (z : ℝ) :
    (∫ x, (Ioi (25+z)).indicator F x ∂p.source) =
      ∫ s in Ioi z, dens p (s+25)*F (s+25) := by
  rw [source,integral_gaussianReal_eq_integral_smul p.Vpos,
    ← integral_add_right_eq_self _ 25,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with s
  have he : s+25 ∈ Ioi (25+z) ↔ s ∈ Ioi z := by
    rw [mem_Ioi,mem_Ioi,add_comm s,add_lt_add_iff_left]
  simp only [indicator,he,smul_eq_mul,dens]
  split <;> simp

theorem moved_density (hs : p.σ=5) (s : ℝ) :
    dens p (s+25) = dens p 25 * exp (-s-s^2/50) := by
  rw [source_slide hs 25 s,mul_comm]
  congr 2
  ring

theorem offset_mass (p : Parameters) :
    rightQ p 22.5-rightQ p 25 = ∫ s in (0:ℝ)..2.5, dens p (25-s) := by
  have h := (source_integral (p:=p) ((integrable_const (1:ℝ)).indicator
    (measurableSet_Ioc (a:=(22.5:ℝ)) (b:=25)))).2
  rw [integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,mul_one] at h
  rw [← spanQ,h,intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_of_le (by norm_num),show (25:ℝ)-2.5=22.5 by norm_num,sub_zero,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioc (22.5:ℝ) 25 <;> simp [hx]

theorem half_exp_lower {n : ℕ} (hx : 0 ≤ x) :
    ∑ k ∈ Finset.range n, x^k/(k.factorial:ℝ) ≤ exp x :=
  Real.sum_le_exp_of_nonneg hx n

theorem mass_floor (hs : p.σ=5) : 10*dens p 25 ≤ rightQ p 22.5-rightQ p 25 := by
  have hd : 0 ≤ dens p 25 := gaussianPDFReal_nonneg ..
  have he : 10.5 ≤ exp 2.375 := le_trans
    (by norm_num [Finset.sum_range_succ,Nat.factorial])
    (half_exp_lower (n:=7) (x:=2.375) (by norm_num))
  have hi : (10:ℝ) ≤ ∫ s in (0:ℝ)..2.5, exp (0.95*s) := by
    rw [intervalIntegral.integral_comp_mul_left exp (by norm_num : (0.95:ℝ)≠0),integral_exp,
      mul_zero,Real.exp_zero,smul_eq_mul,show (0.95:ℝ)*2.5 = 2.375 by norm_num]
    linarith only [he]
  rw [offset_mass,mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_left hi hd)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold dens gaussianPDFReal;fun_prop) _ _)
  intro s hx
  rw [show (25:ℝ)-s = -s+25 by ring,moved_density hs]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hd
  linarith only [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]

end Wits.Gaussian.Local.Low
