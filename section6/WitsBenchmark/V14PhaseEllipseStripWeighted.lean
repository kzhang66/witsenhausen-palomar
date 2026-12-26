/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseStripCost_M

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

variable {x : ℝ} {z h : ℂ} {u : ℝ}

def cColumn (Q : Fin 13 → ℝ) (B : Fin 13 → ℂ) (s : ℝ) (a b : ℂ) :=
  (∑ l, (Q l:ℂ)*B l) + (s:ℂ)*(a-b)

theorem cColumn_bound {Q : Fin 13 → ℝ} {B : Fin 13 → ℂ} {s : ℝ} {a b : ℂ}
    (hQ : ∀ l, |Q l| ≤ 1.33*10^8) (hB : ∑ l, ‖B l‖ ≤ bulkMax x)
    (hs : |s| ≤ 6*10^7) (ha : ‖a‖ ≤ edgeMax x) (hb : ‖b‖ ≤ edgeMax x) :
    ‖cColumn Q B s a b‖ ≤ columnMax x := by
  refine (norm_add_le _ _).trans (le_trans (add_le_add ?_ ?_) (column_cost x))
  · refine (norm_sum_le _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left hB (by norm_num)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hQ l) (norm_nonneg _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul hs ((norm_sub_le _ _).trans (add_le_add ha hb)) (norm_nonneg _) (by norm_num)

theorem shifted_d_bounds (hh : ‖h‖ ≤ 206) (hz : |z.im| ≤ 0.084)
    (hu : |u| ≤ 45) :
    ‖(u:ℂ)-h‖ ≤ 252 ∧ ‖z-u‖ ≤ |z.re-u|+0.084 ∧ ‖z-u‖ ≤ widthY z.re := by
  have hd : ‖z-u‖ ≤ |z.re-u|+0.084 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
    linarith only [hz]
  refine ⟨(norm_sub_le _ _).trans ?_,hd,?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hu,hh]
  unfold widthY
  linarith only [hd,abs_sub z.re u,hu]

theorem d_bound (hh : ‖h‖ ≤ 206) (hz : |z.im| ≤ 0.084) (hu : |u| ≤ 45) :
    ‖1+((u:ℂ)-h)*(z-u)‖ ≤ 1+252*widthY z.re := by
  obtain ⟨he,_,hd⟩ := shifted_d_bounds hh hz hu
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul]
  exact add_le_add le_rfl (mul_le_mul he hd (norm_nonneg _) (by norm_num))

theorem cBulk_bound {W : Fin 13 → Fin 48 → ℂ} {T : Fin 13 → Fin 48 → ℂ} {p : ℂ}
    (hW : 0.22*(∑ i, ∑ j, ‖W i j‖) < ‖p‖)
    (hT : ∀ i j, ‖T i j‖ ≤ 1+252*widthY x) :
    (∑ i, ‖(∑ j, W i j*T i j)/p‖) ≤ bulkMax x := by
  have hp := lt_of_le_of_lt (by positivity) hW
  have hw : 0 ≤ 1+252*widthY x := by linarith only [width_min x]
  simp_rw [norm_div]
  rw [←Finset.sum_div,div_le_iff₀ hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hW.le
    (div_nonneg hw (by norm_num) : 0 ≤ bulkMax x))
  rw [bulkMax,←mul_assoc,div_mul_cancel₀ _ (by norm_num),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hT i j) (norm_nonneg _)

theorem cEdge_bound {a e p : ℂ} {w : ℝ} (hw : 0 ≤ w) (hp : 0.22*w < ‖p‖)
    (ha : ‖a‖ ≤ 200*damp x*w) (he : ‖e‖ ≤ 252) :
    ‖a*e/p‖ ≤ edgeMax x := by
  have hd := damp_pos x
  have hs := mul_nonneg hd.le hw
  rw [norm_div,norm_mul,div_le_iff₀ (lt_of_le_of_lt (by positivity) hp)]
  refine (mul_le_mul ha he (norm_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp.le
    (show 0 ≤ edgeMax x by unfold edgeMax;positivity))
  rw [edgeMax,←mul_assoc,div_mul_cancel₀ _ (by norm_num)]
  linarith only [hs]

end Ellipse

end Wits.Gaussian.V14.Phase
