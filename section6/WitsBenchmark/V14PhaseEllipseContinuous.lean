/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseColumns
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

variable {θ y c : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

theorem positive_density (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (y : ℝ) : 0 < density θ v y := by
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  have h := proper_interval ht hv i
  have hc := real_continuous θ v i
  have hp (x : ℝ) : 0 < sourcePdf x*gauss (y-raised θ v i x) :=
    mul_pos (sourcePdf_pos x) (gauss_pos _)
  unfold sourceDensity sourceIntegral
  refine intervalIntegral.integral_pos h ?_ (fun x _ => (hp x).le)
    ⟨_,left_mem_Icc.mpr h.le,hp _⟩
  unfold sourcePdf sourceShape gauss
  fun_prop

theorem filtered_size (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    {g : ℝ → ℝ} {L : ℝ} (hg : Continuous g) (h : ∀ u, |u| ≤ 45 → |g u| ≤ L)
    (i : Fin 13) (y : ℝ) :
    |filtered θ v i y g| ≤ L*sourceDensity θ v i y := by
  have hr := real_continuous θ v i
  have h₁ := (proper_interval ht hv i).le
  have hp : Continuous (fun x => sourcePdf x*gauss (y-raised θ v i x)) := by
    unfold sourcePdf sourceShape gauss
    fun_prop
  have hq : Continuous (fun x => sourcePdf x*(gauss (y-raised θ v i x)*g (raised θ v i x))) := by
    unfold sourcePdf sourceShape gauss
    fun_prop
  unfold filtered sourceIntegral sourceDensity
  rw [sourceIntegral,←intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs h₁).trans ?_
  refine intervalIntegral.integral_mono_on h₁ (hq.abs.intervalIntegrable _ _)
    ((continuous_const.mul hp).intervalIntegrable _ _) ?_
  intro x hx
  have hu : |raised θ v i x| ≤ 45 :=
    (displaced_geometry ht hv hx).2.1.le.trans (by norm_num)
  have hy := mul_pos (sourcePdf_pos x) (gauss_pos (y-raised θ v i x))
  rw [←mul_assoc,abs_mul,abs_of_pos hy,mul_comm]
  exact mul_le_mul_of_nonneg_right (h _ hu) hy.le

theorem true_bound (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (y : ℝ) : |fitted θ v y| ≤ 45 := by
  have hp := positive_density ht hv y
  rw [fitted,abs_div,abs_of_pos hp,div_le_iff₀ hp,moment,density,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => filtered_size ht hv continuous_id (fun _ h => h) i y)

theorem source_continuous (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13)
    {g : ℝ → ℝ → ℝ} (hg : Continuous (fun p : ℝ × ℝ => g p.1 p.2)) :
    Continuous (fun y => sourceIntegral θ v i (g y)) := by
  have hr := real_continuous θ v i
  unfold sourceIntegral
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have h : Continuous (fun p : ℝ × ℝ => g p.1 (raised θ v i p.2)) :=
    hg.comp (continuous_fst.prodMk (hr.comp continuous_snd))
  unfold sourcePdf sourceShape
  fun_prop

theorem density_continuous (θ : ℝ) (v : Fin 14 → ℝ) : Continuous (density θ v) := by
  refine continuous_finsetSum Finset.univ fun i _ => ?_
  exact source_continuous θ v i (g:=fun y u => gauss (y-u)) (by unfold gauss;fun_prop)

theorem fitted_continuous (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002) :
    Continuous (fitted θ v) := by
  refine Continuous.div₀ ?_ (density_continuous θ v) fun y => (positive_density ht hv y).ne'
  refine continuous_finsetSum Finset.univ fun i _ => ?_
  exact source_continuous θ v i (g:=fun y u => gauss (y-u)*u) (by unfold gauss;fun_prop)

theorem trueH_continuous (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) (k : Fin 11) : Continuous (fun y => trueH θ v y i k) := by
  have hf := fitted_continuous ht hv
  have hd := density_continuous θ v
  have hp (y) := (positive_density ht hv y).ne'
  have hb (l : Fin 13) : Continuous (fun y => exactBulk θ v y l) := by
    refine Continuous.div₀ ?_ hd hp
    exact source_continuous θ v l (g:=fun y u => gauss (y-u)*drow y (fitted θ v y) u)
      (by unfold gauss drow;fun_prop)
  have he (c : ℝ) (l : Fin 13) : Continuous (fun y => exactEdge θ v y c l) := by
    refine Continuous.div₀ ?_ hd hp
    unfold V13.Flow.E gauss
    fun_prop
  simp only [trueH,column]
  exact Continuous.add (continuous_finsetSum Finset.univ fun l _ =>
    continuous_const.mul (hb l)) (continuous_const.mul ((he _ _).sub (he _ _)))

end Ellipse

end Wits.Gaussian.V14.Phase
