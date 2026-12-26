/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathABClose_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Complex (I)
variable {ι : Type} [Fintype ι] {m U : ι → ℝ}
variable {x t y u w a b c l r : ℝ} {z : ℂ}
theorem moved_contribution (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) {j : Fin 48} (y B : ℝ) (hb : (y-moveU θ v (i,j))^2/2 ≤ B) :
    Real.exp (-(59+B)) < rWeight (moveM θ v) (moveU θ v) y (i,j) := by
  let x := moveX θ v i j
  have hx : |x| ≤ 50 := (moved_limits ht hv i j).1
  let d := -(x^2/50)-((y-moveU θ v (i,j))^2/2)
  have hg : -(59+B) ≤ -9+d := by
    unfold d
    nlinarith only [hb,(abs_le.mp hx).1,(abs_le.mp hx).2]
  have he : Real.exp (-9) < 0.00657*(unitFactor/5)*unitFactor := by
    have hh : (2.718:ℝ)^9 ≤ Real.exp 9 := by simpa using exp_lower_nat 9
    rw [Real.exp_neg]
    refine (inv_anti₀ (by norm_num) hh).trans_lt ?_
    nlinarith only [normal_hull.1]
  have he' : Real.exp (-9) < ruleCoeff j*(spanW (displaced θ v) i/2)*(unitFactor/5)*unitFactor :=
    he.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (move_lower ht hv i j).le
      (div_nonneg norm_pos.le (by norm_num))) norm_pos.le)
  refine (Real.exp_le_exp.mpr hg).trans_lt ?_
  rw [Real.exp_add]
  refine (mul_lt_mul_of_pos_right he' (Real.exp_pos _)).trans_eq ?_
  rw [rWeight,move_identity,sourcePdf,sourceShape,gauss]
  unfold d x
  rw [sub_eq_add_neg (-(moveX θ v i j ^ 2 / 50)),Real.exp_add]
  ring


theorem moved_strip (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002) :
    StripData (moveM θ v) (moveU θ v) where
  positive := by
    rintro ⟨i,j⟩
    rw [move_identity]
    exact mul_pos (lt_trans (by norm_num) (move_lower ht hv i j)) (sourcePdf_pos _)
  total := moved_mass ht hv
  limits := fun p => (moved_limits ht hv p.1 p.2).2.1
  witness := by
    intro y hy
    obtain ⟨i,j,_,hh⟩ := moved_resolution ht hv hy
    refine ⟨(i,j),?_⟩
    rw [show (-80:ℝ) = -(59+21) by norm_num]
    exact moved_contribution ht hv y 21 (by nlinarith only [(abs_lt.mp hh).1,(abs_lt.mp hh).2])

theorem move_nominal (θ : ℝ) (i : Fin 13) (j : Fin 48) :
    moveM θ 0 (i,j) = nodeWeight θ i j ∧ moveU θ 0 (i,j) = nodeSignal θ i j := by
  have hd : displaced θ 0 = phaseCut θ := by ext k;simp [displaced]
  rw [move_identity]
  simp [nodeSignal,moveU,moveX,raised,nodePoint,hd,nodeWeight,phaseLength,spanW,lifted]

theorem actual_nominal (ht : |θ-pinned| ≤ 0.000000035) :
    StripData (moveM θ 0) (moveU θ 0) := moved_strip ht (by intro j;norm_num)

theorem density_real_line (θ y : ℝ) :
    cDensity (moveM θ 0) (moveU θ 0) y = (gridDensity θ y:ℂ) := by
  rw [cDensity,Fintype.sum_prod_type,gridDensity,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cWeight,(move_nominal _ _ _).1,(move_nominal _ _ _).2,←Complex.ofReal_sub,real_phi,
    singleDensity,Complex.ofReal_mul]

theorem receiver_real_line (θ y : ℝ) :
    cReceiver (moveM θ 0) (moveU θ 0) y = (gridFit θ y:ℂ) := by
  rw [cReceiver,cMoment,density_real_line,gridFit,Complex.ofReal_div,Fintype.sum_prod_type,Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cWeight,(move_nominal _ _ _).1,(move_nominal _ _ _).2,←Complex.ofReal_sub,real_phi,
    singleDensity,Complex.ofReal_mul,Complex.ofReal_mul]

end Wits.Gaussian.V13.FixedPath
