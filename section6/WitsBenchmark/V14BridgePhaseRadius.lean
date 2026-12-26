/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgePhaseDrift
public import WitsBenchmark.V14BridgeSplitPrices

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open Reference ClassicalBounds ClassicalBounds.Strips Central
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
variable {θ : ℝ} {v : Fin 14 → ℝ} {V W : ℝ} {x : ℝ}

def offset (θ : ℝ) (v : Fin 14 → ℝ) (k : Fin 12) :=
  displaced θ v (rank k) - center k

def Vcost (θ : ℝ) (v : Fin 14 → ℝ) := Real.sqrt (∑ k : Fin 12,
  dens classical (phaseCut θ (rank k))*(v (rank k))^2)

theorem budget (i : Fin 6) :
    0 < 0.999 * lowD i ∧ driftCap i < 1e-8 ∧ driftCap i ≤ width i ∧
    (2.344e-12:ℝ)^2 ≤ (0.999 * lowD i) * (width i - driftCap i)^2 := by
  fin_cases i <;> norm_num [lowD,driftCap,width,Matrix.cons_val]

theorem nearby_density {i : Fin 6} (hh : |x| ≤ cut i + 1e-8) :
    0.999 * lowD i ≤ dens classical x := by
  let y := cut i-width i
  have hy : 0 ≤ y := sub_nonneg.mpr (signs i).2.1.le
  have ha : |x| ≤ y + 0.00012 := by unfold y;linarith only [hh,(cut_range i).2.2]
  have hb : y ≤ 41 := by unfold y;linarith only [(cut_range i).2.1,(signs i).1]
  have hs := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hs
  have he : 0.999 ≤ Real.exp ((y^2-x^2)/50) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [show (y+0.00012)^2 = y^2+0.00024*y+0.0000000144 by ring] at hs
    have ht : 0.00024*y+0.0000000144 ≤ (0.05:ℝ) :=
      (add_le_add_left (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 0.00024))
        (0.0000000144:ℝ)).trans (by norm_num)
    rw [add_assoc] at hs
    have hh' := hs.trans (add_le_add_right ht (y^2))
    rw [← sub_le_iff_le_add,le_div_iff₀ (by norm_num : (0:ℝ) < 50),le_sub_iff_add_le]
    linarith only [hh']
  have hi : dens classical x = Real.exp ((y^2-x^2)/50)*dens classical y := by
    rw [density_identity,density_identity,show classical.σ = 5 by rfl,mul_left_comm,←Real.exp_add]
    congr 2
    ring
  rw [hi]
  exact mul_le_mul he (density_checks i).1
    (by have := (budget i).1;linarith) (Real.exp_pos _).le

theorem lower_at_cut (ht : |θ-pinned| ≤ 1.02e-9) (k : Fin 12) :
    0.999 * lowD (level k) ≤ dens classical (phaseCut θ (rank k)) := by
  apply nearby_density
  have h := total_drift ht k
  have hb := abs_sub_abs_le_abs_sub (phaseCut θ (rank k)) (center k)
  have hc : |center k| = cut (level k) := by
    have hp := lt_trans (show (0:ℝ)<3 by norm_num) (cut_range (level k)).1
    rw [Strips.center]; split <;> simp [abs_of_pos hp]
  linarith only [h,hb,hc,(budget (level k)).2.1]

theorem one_cut (θ : ℝ) (v : Fin 14 → ℝ) (k : Fin 12) :
    dens classical (phaseCut θ (rank k))*(v (rank k))^2 ≤ Vcost θ v ^ 2 := by
  unfold Vcost
  rw [Real.sq_sqrt]
  · exact Finset.single_le_sum (f:=fun i => dens classical (phaseCut θ (rank i))*(v (rank i))^2)
      (fun _ _ => mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)) (Finset.mem_univ k)
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)
theorem narrow_for_phase (ht : |θ-pinned| ≤ 1.02e-9)
    (hs : Fine.size (Vcost θ v) W ≤ 2.344e-12) : narrow (offset θ v) := by
  intro k
  obtain ⟨hl,_,hn,hw⟩ := budget (level k)
  have h₁ := mul_le_mul_of_nonneg_right (lower_at_cut ht k) (sq_nonneg (v (rank k)))
  have h₂ : Vcost θ v ^ 2 ≤ (2.344e-12:ℝ)^2 := by
    unfold Fine.size at hs
    exact (le_add_of_nonneg_right (sq_nonneg W)).trans (Real.sqrt_le_iff.mp hs).2
  have h₃ := le_of_mul_le_mul_left (h₁.trans ((one_cut θ v k).trans (h₂.trans hw))) hl
  have h₄ := le_of_sq_le_sq (by rwa [sq_abs] : |v (rank k)|^2 ≤
    (width (level k)-driftCap (level k))^2) (sub_nonneg.mpr hn)
  rw [offset,displaced,add_sub_right_comm]
  exact (abs_add_le _ _).trans (by linarith only [total_drift ht k,h₄])

end Wits.Gaussian.V14.Inward.Arc
