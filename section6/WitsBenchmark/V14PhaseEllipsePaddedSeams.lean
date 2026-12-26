/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipsePadding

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

variable {θ : ℝ} {v w : Fin 14 → ℝ}

def rawSeamB (θ : ℝ) (w : Fin 14 → ℝ) (j : Fin 12) (l : Fin 11) :=
  let x := seamPoint θ w j
  rawB θ w j.castSucc l x (raised θ w j.castSucc x) -
  rawB θ w j.succ l x (raised θ w j.succ x)

def rawSeamDelta (θ : ℝ) (w : Fin 14 → ℝ) (j : Fin 12) :=
  let x := seamPoint θ w j
  let u := raised θ w j.castSucc x
  let U := raised θ w j.succ x
  0.04*(U-u) + (rawSlope θ w x u*deriv (realSignal θ j.castSucc) x -
    rawSlope θ w x U*deriv (realSignal θ j.succ) x)

def rawSeamColumn (θ : ℝ) (w : Fin 14 → ℝ) (k l : Fin 11) :=
  rawSeamB θ w (adjacent k) l + if l=k then rawSeamDelta θ w (adjacent k)/lam k else 0

def seamPad (k l : Fin 11) :=
  2*errorPad + if l=k then 0.13*errorPad / lam k else 0

theorem seam_padding (ht : |θ-pinned| ≤ 0.000000035) (hw : ∀ j, |w j| ≤ 0.002)
    (k l : Fin 11) :
    |seamColumn θ w k l - rawSeamColumn θ w k l| ≤ seamPad k l := by
  let j := adjacent k
  let x := seamPoint θ w j
  have hm : edgeOf θ w j.castSucc x := Or.inr rfl
  have hp : edgeOf θ w j.succ x := Or.inl rfl
  obtain ⟨h₁,h₂,h₃⟩ := endpoint_padding ht hw hm l
  obtain ⟨h₄,h₅,h₆⟩ := endpoint_padding ht hw hp l
  have hB : |seamB θ w j l-rawSeamB θ w j l| ≤ 2*errorPad := by
    simp only [seamB,rawSeamB]
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add h₁ h₄).trans_eq (by ring))
  have hD : |seamDelta θ w j-rawSeamDelta θ w j| ≤ 0.13*errorPad := by
    simp only [seamDelta,rawSeamDelta]
    rw [add_sub_add_left_eq_sub,sub_sub_sub_comm,←sub_mul,←sub_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    have he : 0 ≤ errorPad := by norm_num [errorPad]
    exact (add_le_add (mul_le_mul h₂ h₃ (abs_nonneg _) he)
      (mul_le_mul h₅ h₆ (abs_nonneg _) he)).trans_eq (by ring)
  rw [seamColumn,rawSeamColumn,seamPad,add_sub_add_comm]
  refine (abs_add_le _ _).trans (add_le_add hB ?_)
  by_cases hl : l=k
  · rw [if_pos hl,if_pos hl,if_pos hl,←sub_div,abs_div,abs_of_pos (lam_pos k)]
    exact div_le_div_of_nonneg_right hD (lam_pos k).le
  rw [if_neg hl,if_neg hl,if_neg hl,sub_self,abs_zero]

def rawCross (θ : ℝ) (v w : Fin 14 → ℝ) (k l : Fin 11) :=
  (∑ i, ∑ j, weights θ v i j*(unitLift i k*rawNodes θ v w i j l)) +
  sourcePdf (seamPoint θ v (adjacent k))/lam k*rawSeamColumn θ w k l

def crossPad (θ : ℝ) (v : Fin 14 → ℝ) (k l : Fin 11) :=
  (∑ i, ∑ j, weights θ v i j*(|unitLift i k| * errorPad)) +
  sourcePdf (seamPoint θ v (adjacent k))/lam k*seamPad k l

theorem cross_padding (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hw : ∀ j, |w j| ≤ 0.002) (k l : Fin 11) :
    |sampleMatrix θ v w false k l + seamMatrix θ v w k l - rawCross θ v w k l| ≤
    crossPad θ v k l := by
  rw [samples_cross,seamMatrix,rawCross,crossPad,add_sub_add_comm]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hp : 0 < weights θ v i j := (moved_strip ht hv).positive (i,j)
    rw [←mul_sub,←mul_sub,abs_mul,abs_of_pos hp,abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (raw_node_padding ht hv hw i j l) (abs_nonneg _)) hp.le
  have hp := div_pos (sourcePdf_pos (seamPoint θ v (adjacent k))) (lam_pos k)
  rw [←mul_sub,abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (seam_padding ht hw k l) hp.le

end Ellipse

end Wits.Gaussian.V14.Phase
