/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipsePosterior_T
public import WitsBenchmark.V13EndFlowKernel
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ y h h' L : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

def drow (y h u : ℝ) := 1+(u-h)*(y-u)

theorem drow_identity (y h u : ℝ) : gauss (y-u)*drow y h u = V13.Flow.D h y u := by
  rw [V13.Flow.D,drow,mul_comm]

theorem drow_conditions (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) (hh : |h| ≤ 45) : conditions θ v (drow y h) (10^4) := by
  refine ⟨?_,fun u : ℂ => 1+(u-h)*(y-u),by fun_prop,?_,?_⟩
  · intro u hu
    rw [drow]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_mul]
    have h₁ := (abs_sub u h).trans (add_le_add hu hh)
    have h₂ := (abs_sub y u).trans (add_le_add hy hu)
    linarith only [mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)]
  · intro x
    simp only [drow,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  intro j t
  have hu := signal_size ht hv j t
  have h₁ := (norm_sub_le _ (h:ℂ)).trans (add_le_add hu
    (show ‖(h:ℂ)‖ ≤ 45 by rwa [Complex.norm_real,Real.norm_eq_abs]))
  have h₂ := (norm_sub_le (y:ℂ) _).trans
    (add_le_add (show ‖(y:ℂ)‖ ≤ 57 by rwa [Complex.norm_real,Real.norm_eq_abs]) hu)
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul]
  linarith only [mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)]

theorem mesh_size (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    {g : ℝ → ℝ} (hg : ∀ u, |u| ≤ 45 → |g u| ≤ L) (hL : 0 ≤ L) (y : ℝ) (i : Fin 13) :
    |meshFiltered θ v i y g| ≤ L*rDensity (moveM θ v) (moveU θ v) y := by
  have hs := moved_strip ht hv
  have hw (j k) := (V13.FixedPath.weight_pos hs y (j,k)).le
  rw [rDensity,Fintype.sum_prod_type]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f:=fun j => ∑ k, rWeight (moveM θ v) (moveU θ v) y (j,k))
      (fun j _ => Finset.sum_nonneg (fun k _ => hw j k)) (Finset.mem_univ i)) hL)
  rw [meshFiltered,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [←mul_assoc,abs_mul]
  change |rWeight (moveM θ v) (moveU θ v) y (i,j)| * _ ≤ _
  rw [abs_of_nonneg (hw i j),mul_comm]
  exact mul_le_mul_of_nonneg_right (hg _ (hs.limits (i,j))) (hw i j)

theorem density_le (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (y : ℝ) (i : Fin 13) : sourceDensity θ v i y ≤ density θ v y :=
  Finset.single_le_sum (f:=fun k => sourceDensity θ v k y)
    (fun k _ => density_nonneg ht hv y k) (Finset.mem_univ i)

theorem drow_change (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) (i : Fin 13) :
    |filtered θ v i y (drow y h)-filtered θ v i y (drow y h')| ≤
    102*|h-h'| * density θ v y := by
  let f := fun x => sourcePdf x*gauss (y-raised θ v i x)
  let b := fun c x => sourcePdf x*(gauss (y-raised θ v i x)*drow y c (raised θ v i x))
  have hc := real_continuous θ v i
  have hb (c) : Continuous (b c) := by unfold b sourcePdf sourceShape gauss drow; fun_prop
  have hf : Continuous f := by unfold f sourcePdf sourceShape gauss;fun_prop
  have h₁ := (proper_interval ht hv i).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (density_le ht hv y i) (by positivity))
  change |(∫ x in _.._, b h x)-(∫ x in _.._, b h' x)| ≤
      102*|h-h'| * ∫ x in _.._, f x
  rw [←intervalIntegral.integral_sub ((hb h).intervalIntegrable _ _) ((hb h').intervalIntegrable _ _),
    ←intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs h₁).trans ?_
  refine intervalIntegral.integral_mono_on h₁
    (((hb h).sub (hb h')).abs.intervalIntegrable _ _)
    ((continuous_const.mul hf).intervalIntegrable _ _) ?_
  intro x hx
  have hu := (displaced_geometry ht hv hx).2.1
  have hh : |y-raised θ v i x| ≤ 102 :=
    (abs_sub _ _).trans (by linarith only [hy,hu])
  have he : b h x-b h' x = (y-raised θ v i x)*(h'-h)*f x := by unfold b drow f;ring
  have hp : 0 < f x := mul_pos (sourcePdf_pos _) (gauss_pos _)
  rw [he,abs_mul,abs_mul,abs_of_pos hp,abs_sub_comm h' h]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (abs_nonneg _)) hp.le

end Ellipse

end Wits.Gaussian.V14.Phase
