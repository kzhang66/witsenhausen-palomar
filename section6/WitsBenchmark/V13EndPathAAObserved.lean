/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAATruncation

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Wits.Gaussian.V13.Discrete
variable {F : ℂ → ℂ} {A B D M W : ℝ}

variable {q : Bool} {u : ℝ}

def StripRows (θ : ℝ) : Prop := ∀ q : Bool, ∀ u : ℝ, |u| ≤ 45 →
    ∃ (F : ℂ → ℂ) (D : ℝ), Band F (1/0.084) (10^5) D ∧
      ∀ y : ℝ, F y = (rowPart q (gridFit θ) u y:ℂ)

theorem grid135_tail (ht : |θ-pinned| ≤ 0.000000035) (hu : |u| ≤ 45)
    (h : Band F A B D) (hf : ∀ y : ℝ, F y = (rowPart q (gridFit θ) u y:ℂ)) :
    ‖periodicSum F 135 0 -
      (((∑ k ∈ retained135, rowPart q (gridFit θ) u (grid135 k))/135:ℝ):ℂ)‖ < 1/10^42 := by
  rw [←finite_real135 _ hf]
  refine omitted135 h (fun k hk => ?_)
  rw [hf,part_cast]
  exact row_decay (outside135 hk) hu (grid_fit_range ht _) q

theorem grid135_integral (ht : |θ-pinned| ≤ 0.000000035) (hu : |u| ≤ 45)
    (h : Band F (1/0.084) (10^5) D) (hf : ∀ y : ℝ, F y = (rowPart q (gridFit θ) u y:ℂ)) :
    |(∑ k ∈ retained135, rowPart q (gridFit θ) u (grid135 k))/135 -
      ∫ y, rowPart q (gridFit θ) u y| < 3.1/10^26 := by
  have he := (trapezoid h (by norm_num : (0:ℝ)<135) (by norm_num : (0:ℝ)<0.084)
    (by norm_num)).trans_lt mesh_135
  simp_rw [hf] at he
  rw [integral_complex_ofReal] at he
  have hd := grid135_tail ht hu h hf
  rw [norm_sub_rev] at hd
  rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub]
  rw [←dist_eq_norm] at hd he ⊢
  exact (dist_triangle _ (periodicSum F 135 0) _).trans_lt
    ((add_lt_add hd he).trans_le (by norm_num))

theorem observed135_of_strip (ht : |θ-pinned| ≤ 0.000000035) (hs : StripRows θ) :
    Observed135 θ := by
  intro q x u _ hu
  obtain ⟨F,D,h,hf⟩ := hs q u hu
  refine (abs_sub_le _ (row0 q (gridFit θ) x u) _).trans ?_
  have hr := real_trunc (measurable_grid θ) (grid_fit_range ht) hu q x
  refine (add_le_add le_rfl hr.le).trans ?_
  rw [mesh135,real_row,add_sub_add_left_eq_sub]
  exact (add_le_add (grid135_integral ht hu h hf).le le_rfl).trans (by norm_num)

end Wits.Gaussian.V13.FixedPath
