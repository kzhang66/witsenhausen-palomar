/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracFarMass

@[expose] public section

/-! ### PracFarLast -/
section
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
theorem last_mass (hs : p.σ=5) : rightQ p 29.55 ≤ dens p 25 * 0.0071 := by
  have hd : 0 ≤ dens p 25 := gaussianPDFReal_nonneg ..
  have h0 := moved_source (F:=fun _ => (1:ℝ)) p 4.55
  rw [integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul,mul_one,
    show (25:ℝ)+4.55=29.55 by norm_num] at h0
  simp only [mul_one] at h0
  rw [rightQ,h0]
  let f := fun s : ℝ => exp (-s)
  have hg : Integrable f (volume.restrict (Ioi 4.55)) := integrableOn_exp_neg_Ioi _
  apply le_trans (integral_mono_of_nonneg (g:=fun s => dens p 25*exp (-(4.55^2)/50)*f s)
    (.of_forall fun _ => gaussianPDFReal_nonneg ..) (hg.const_mul _) ?_)
  · rw [integral_const_mul,show (∫ x in Ioi 4.55, f x)=exp (-4.55) from integral_exp_neg_Ioi _,
      mul_assoc,← Real.exp_add,show -((4.55:ℝ)^2)/50 + -4.55 = -4.96405 by norm_num,
      Real.exp_neg,inv_eq_one_div]
    apply mul_le_mul_of_nonneg_left _ hd
    rw [div_le_iff₀ (Real.exp_pos _)]
    have hh : 141 ≤ exp 4.96405 :=
      le_trans (by norm_num [Finset.sum_range_succ,Nat.factorial])
      (half_exp_lower (n:=12) (x:=4.96405) (by norm_num))
    linarith only [hh]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hx
  have h1 : 4.55 < s := hx
  change dens p (s+25) ≤ dens p 25*exp (-(4.55^2)/50)*exp (-s)
  rw [moved_density hs,mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [pow_le_pow_left₀ (by norm_num) h1.le 2])) hd

end Wits.Gaussian.Local.Low
end
end

/-! ### PracFarMean -/
section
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
theorem linear_exp (hr : 0 < r) :
    (∫ s in Ioi (0:ℝ), s*exp (-(r*s))) = 1/r^2 := by
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(2:ℕ)) (by norm_num) hr
  have hh : Real.Gamma (2:ℝ) = 1 := by
    simp
  norm_num [hh,Real.rpow_natCast] at he
  convert he using 1
  norm_num [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,div_pow]

theorem first_mean_mass (hs : p.σ=5) (hy : 0 ≤ y) (hu : y ≤ 3.5) :
    rightQ p 25*outMean p y ≤ dens p 25*(0.2/(1-0.2*y)^2) := by
  have hd : 0 ≤ dens p 25 := gaussianPDFReal_nonneg ..
  let r := 1-0.2*y
  have hr : 0 < r := by unfold r;linarith only [hu]
  let f := fun s : ℝ => s*exp (-(r*s))
  have hi : Integrable f (volume.restrict (Ioi 0)) := by
    by_contra hn
    have ha : (∫ s in Ioi (0:ℝ), f s)=1/r^2 := linear_exp hr
    rw [integral_undef hn] at ha
    exact (by positivity : 0 < 1/r^2).ne ha
  have he := moved_source (F:=meanPart y) p 0
  rw [add_zero,mean_integral] at he
  rw [he]
  apply le_trans (integral_mono_of_nonneg (g:=fun s => dens p 25*0.2*f s)
    ?_ (hi.const_mul _) ?_)
  · rw [integral_const_mul,show (∫ s in Ioi (0:ℝ), f s)=1/r^2 from linear_exp hr]
    unfold r
    ring_nf
    exact le_rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hx
    have h1 : 0 < s := hx
    exact mul_nonneg (gaussianPDFReal_nonneg ..) (mean_part_pos _ (by linarith only [h1] : 25 < s+25))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hx
  have h1 : 0 < s := hx
  have h2 : shortRight (s+25) ≤ 0.2*s := by
    unfold shortRight
    rw [add_sub_cancel_right]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  change dens p (s+25)*meanPart y (s+25) ≤ dens p 25*0.2*(s*exp (-(r*s)))
  rw [moved_density hs,meanPart]
  calc
    _ = dens p 25*(shortRight (s+25)*exp (-s-s^2/50+shortRight (s+25)*y)) := by
      rw [Real.exp_add];ring
    _ ≤ dens p 25*(0.2*s*exp (-(r*s))) := by
      apply mul_le_mul_of_nonneg_left _ hd
      exact mul_le_mul h2 (Real.exp_le_exp.mpr (by unfold r; linarith only [mul_le_mul_of_nonneg_right h2 hy,sq_nonneg s])) (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

end Wits.Gaussian.Local.Low
end
end
