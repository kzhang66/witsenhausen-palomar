/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeConcrete61

@[expose] public section

/- Work directly with the displacements after the two-step estimate.
   The original printed ceilings in SixStripDensity are left untouched. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open Reference ClassicalBounds ClassicalBounds.Strips Central
set_option maxHeartbeats 5000000
set_option maxRecDepth 6800
variable {θ : ℝ} {v : Fin 14 → ℝ} {W : ℝ}

theorem speed_at_phase {θ : ℝ} (ht : |θ-pinned| ≤ 9.685e-10) (k : Fin 12) :
    |phaseCut θ (rank k)-cutRef (rank k)| ≤
    (speedCap (level k):ℝ)/100000*9.685e-10 := by
  let c := arcColumns (initial (rank k))
  have hs : (moment2 c:ℝ)*250*100000 ≤ (speedCap (level k):ℝ)*arcScale := by
    exact_mod_cast speed_data k
  have hp : |phaseVar θ| ≤ 250*9.685e-10 := by
    rw [phaseVar,abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.004),div_le_iff₀ (by norm_num : (0:ℝ)<0.004)]
    linarith
  rw [←switch_zero,phaseCut,phaseCut,show phaseVar pinned = 0 by simp [phaseVar]]
  refine (slope_estimate c (hp.trans (by norm_num))).trans ?_
  rw [div_le_iff₀ arith_scale]
  linarith only [hs,mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ moment2 c by positivity)]



def reduced : Fin 6 → ℝ := ![9.8e-10,1.018e-9,1.19e-9,3.98e-9,2.32e-7,1.01e-4]
def driftReduced (i : Fin 6) := driftCap i - 5e-11

theorem phase_saving (i : Fin 6) :
    5e-11 + (speedCap i:ℝ)/100000*9.685e-10 ≤ (speedCap i:ℝ)/100000*1.02e-9 := by
  fin_cases i <;> norm_num [speedCap,Matrix.cons_val]

theorem reduced_drift (ht : |θ-pinned| ≤ 9.685e-10) (k : Fin 12) :
    |phaseCut θ (rank k)-center k| ≤ driftReduced (level k) := by
  apply (abs_sub_le _ (cutRef (rank k)) _).trans
  unfold driftReduced
  linarith only [speed_at_phase ht k,center_data k,phase_saving (level k)]

theorem reduced_budget (i : Fin 6) :
    0 < 0.999 * lowD i ∧ 0 < reduced i ∧ driftReduced i ≤ reduced i ∧
    (2.344e-12:ℝ)^2 ≤ (0.999 * lowD i) * (reduced i - driftReduced i)^2 ∧
    reduced i ≤ width i := by
  fin_cases i <;> norm_num [lowD,driftReduced,driftCap,reduced,width,Matrix.cons_val]

def precise (d : Fin 12 → ℝ) := ∀ i, |d i| ≤ reduced (level i)
theorem precise.narrower {d : Fin 12 → ℝ} (hp : precise d) : narrow d :=
  fun i => (hp i).trans (reduced_budget _).2.2.2.2

theorem reduced_for_phase (ht : |θ-pinned| ≤ 9.685e-10)
    (hs : Fine.size (Vcost θ v) W ≤ 2.344e-12) : precise (offset θ v) := by
  intro k
  obtain ⟨hl,_,hn,hw,_⟩ := reduced_budget (level k)
  have h₁ := mul_le_mul_of_nonneg_right (lower_at_cut (ht.trans (by norm_num : (9.685e-10:ℝ) ≤ 1.02e-9)) k) (sq_nonneg (v (rank k)))
  have h₂ : Vcost θ v ^ 2 ≤ (2.344e-12:ℝ)^2 := by
    unfold Fine.size at hs
    exact (le_add_of_nonneg_right (sq_nonneg W)).trans (Real.sqrt_le_iff.mp hs).2
  have h₃ := le_of_mul_le_mul_left (h₁.trans ((one_cut θ v k).trans (h₂.trans hw))) hl
  have h₄ := le_of_sq_le_sq (by rwa [sq_abs] : |v (rank k)|^2 ≤
    (reduced (level k)-driftReduced (level k))^2) (sub_nonneg.mpr hn)
  rw [offset,displaced,add_sub_right_comm]
  exact (abs_add_le _ _).trans (by linarith only [reduced_drift ht k,h₄])


def reducedBill (j : ℕ) := 2 * ∑ i : Fin 6, highD i * (reduced i)^(j+1)
theorem small_bill :
    reducedBill 0 < 1.497e-10 ∧ reducedBill 1 < 1.478e-19 ∧ reducedBill 2 < 1.313e-27 := by
  norm_num [reducedBill,reduced,highD,Fin.sum_univ_succ,Matrix.cons_val]

end Wits.Gaussian.V14.Inward.Arc
