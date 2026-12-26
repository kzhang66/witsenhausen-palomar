/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseStripBand
public import WitsBenchmark.V13EndPathYGaussianTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow V13.Discrete
namespace Ellipse

variable {F : ℂ → ℂ} {u A B C : ℝ}

def lattice125 (k : ℤ) := geometric135 (-7125) k + geometric135 7125 k
def realLine125 (F : ℂ → ℂ) (k : ℤ) := (125:ℂ)⁻¹ * F (grid125 k)
def observe (f : ℝ → ℝ) := (∑ k ∈ retained125, f (grid125 k))/125

theorem lattice125_sum : HasSum lattice125 48 := by
  simpa only [show (24:ℝ)+24=48 by norm_num] using!
    (geometric135_sum (-7125)).add (geometric135_sum 7125)

theorem lattice125_tail {k : ℤ} (hk : k ∉ retained125) :
    Real.exp (-(11*(|grid125 k|-57))) ≤ lattice125 k := by
  have hh (n : ℤ) (hn : 57 ≤ grid125 n) :
      Real.exp (-(11*(grid125 n-57))) ≤ geometric135 (-7125) n := by
    unfold grid125 at hn
    have hv : (0:ℝ) ≤ n+(-7125:ℤ) := by push_cast;linarith only [hn]
    have he : -(11*(grid125 n-57)) = ((n+(-7125:ℤ)).natAbs:ℝ)*(-(11/125)) := by
      rw [grid125,Nat.cast_natAbs,Int.cast_abs,Int.cast_add,abs_of_nonneg hv]
      push_cast
      ring
    rw [he,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le tail_base _
  have h₁ := (outside125 hk).le
  unfold lattice125
  rcases le_total 0 (grid125 k) with hs|hs
  · rw [abs_of_nonneg hs] at h₁ ⊢
    exact (hh _ h₁).trans (le_add_of_nonneg_right (geometric135_nonneg _ _))
  rw [abs_of_nonpos hs,←show grid125 (-k) = -grid125 k by simp [grid125,neg_div]] at h₁ ⊢
  have h₂ := hh _ h₁
  rw [geometric135,show -k+ -7125 = -(k+7125) by omega,Int.natAbs_neg] at h₂
  exact h₂.trans (le_add_of_nonneg_left (geometric135_nonneg _ _))

theorem line_sum125 (h : Band F A B C) :
    HasSum (realLine125 F) (periodicSum F 125 0) := by
  have hs := (grid_series h (by norm_num : (0:ℝ)<125) 0).hasSum
  unfold periodicSum
  simpa only [zero_add,V13.Discrete.scale,Complex.ofReal_ofNat,realLine125,grid125] using! hs

theorem finite_sum125 (f : ℤ → ℂ) :
    HasSum (fun k => if k ∈ retained125 then f k else 0) (∑ k ∈ retained125, f k) := by
  have h := hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s:=retained125)
    (f:=fun k => if k ∈ retained125 then f k else (0:ℂ)) (fun _ hk => if_neg hk)
  rwa [Finset.sum_congr (s₂:=retained125) (g:=f) rfl (fun k hk => if_pos hk)] at h

theorem finite_real125 (f : ℝ → ℝ) (hf : ∀ y : ℝ, F y = (f y:ℂ)) :
    ∑ k ∈ retained125, realLine125 F k = (observe f:ℂ) := by
  rw [observe,Complex.ofReal_div,Complex.ofReal_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [realLine125,hf,Complex.ofReal_ofNat,div_eq_mul_inv,mul_comm]

theorem StripBound.omitted (h : StripBound F u) (hu : |u| ≤ 45) :
    ‖periodicSum F 125 0-(∑ k ∈ retained125, realLine125 F k)‖ < 1/10^11 := by
  have hh := (line_sum125 h.band).sub (finite_sum125 (realLine125 F))
  have he := lattice125_sum.mul_left ((1/10^11)/125)
  refine lt_of_le_of_lt (hh.norm_le_of_bounded he ?_) (by norm_num)
  intro k
  by_cases hk : k ∈ retained125
  · rw [if_pos hk,sub_self,norm_zero]
    exact mul_nonneg (by norm_num)
      (add_nonneg (geometric135_nonneg _ _) (geometric135_nonneg _ _))
  rw [if_neg hk,sub_zero,realLine125,norm_mul,norm_inv,Complex.norm_ofNat]
  have h₁ := h.major (grid125 k) (by norm_num)
  rw [Complex.ofReal_re] at h₁
  have ht := h₁.trans ((shifts_tail hu (outside125 hk).le).trans
    (mul_le_mul_of_nonneg_left (lattice125_tail hk) (by norm_num)))
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : 0 ≤ (125:ℝ)⁻¹)).trans
    (le_of_eq (by ring))

theorem StripBound.mesh (h : StripBound F u) :
    ‖periodicSum F 125 0 - ∫ y : ℝ, F y‖ < 1/10^10 :=
  (trapezoid h.band (by norm_num : (0:ℝ)<125) (by norm_num : (0:ℝ)<0.084)
    (by norm_num)).trans_lt mesh_125

theorem StripBound.integral (h : StripBound F u) (hu : |u| ≤ 45)
    {f : ℝ → ℝ} (hf : ∀ y : ℝ, F y = (f y:ℂ)) :
    |observe f - ∫ y, f y| < 1.1/10^10 := by
  have he := h.mesh
  simp_rw [hf] at he
  rw [integral_complex_ofReal] at he
  have hd := h.omitted hu
  rw [norm_sub_rev,finite_real125 _ hf] at hd
  rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub]
  rw [←dist_eq_norm] at hd he ⊢
  exact (dist_triangle _ (periodicSum F 125 0) _).trans_lt
    ((add_lt_add hd he).trans_le (by norm_num))

end Ellipse

end Wits.Gaussian.V14.Phase
