/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseEdgeError
public import WitsBenchmark.V14PhaseMovedNodes
public import WitsBenchmark.V13EndPathYSeamMap
public import WitsBenchmark.V13EndPathYMatrix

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

variable {θ y : ℝ} {v : Fin 14 → ℝ}

def exactBulk (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) (i : Fin 13) :=
  filtered θ v i y (drow y (fitted θ v y)) / density θ v y

def meshBulk (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) (i : Fin 13) :=
  meshFiltered θ v i y (drow y (meshFitted θ v y)) / rDensity (moveM θ v) (moveU θ v) y

def adjacent (k : Fin 11) := (6:Fin 12).succAbove k

def column (θ : ℝ) (v : Fin 14 → ℝ) (b : Fin 13 → ℝ) (e : ℝ → Fin 13 → ℝ)
    (i : Fin 13) (k : Fin 11) :=
  let j := adjacent k
  let c := displaced θ v (freeIndex k)
  (∑ l, (qLift l k-qLift i k)/lam k*b l) + (lam k)⁻¹*(e c j.castSucc-e c j.succ)

def trueH (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) :=
  column θ v (exactBulk θ v y) (exactEdge θ v y)
def meshH (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) :=
  column θ v (meshBulk θ v y) (meshEdge θ v y)

theorem incident_pair (θ : ℝ) (v : Fin 14 → ℝ) (k : Fin 11) :
    edgeOf θ v (adjacent k).castSucc (displaced θ v (freeIndex k)) ∧
    edgeOf θ v (adjacent k).succ (displaced θ v (freeIndex k)) := by
  rw [← (free_cover k).2.2]
  exact ⟨Or.inr rfl,Or.inl rfl⟩

theorem bulk_sum_error (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) (i : Fin 13) (k : Fin 11) :
    |(∑ l, (qLift l k-qLift i k)/lam k*meshBulk θ v y l) -
      ∑ l, (qLift l k-qLift i k)/lam k*exactBulk θ v y l| ≤
      13*(1.33*10^8*(1/10^25)) := by
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh (l) :
      |(qLift l k-qLift i k)/lam k*meshBulk θ v y l -
        (qLift l k-qLift i k)/lam k*exactBulk θ v y l| ≤ 1.33*10^8*(1/10^25) := by
    rw [←mul_sub,abs_mul,abs_div,abs_of_pos (lam_pos k)]
    exact mul_le_mul (lift_difference l i k).le (normalized_bulk ht hv hy l).le
      (abs_nonneg _) (by norm_num)
  exact (Finset.sum_le_sum (fun l _ => hh l)).trans
    (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];norm_num)

theorem edge_sum_error (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) (k : Fin 11) :
    let j := adjacent k
    let c := displaced θ v (freeIndex k)
    |(lam k)⁻¹*(meshEdge θ v y c j.castSucc-meshEdge θ v y c j.succ) -
      (lam k)⁻¹*(exactEdge θ v y c j.castSucc-exactEdge θ v y c j.succ)| ≤
      6*10^7*(2/10^27) := by
  obtain ⟨he,hf⟩ := incident_pair θ v k
  dsimp only
  rw [←mul_sub,sub_sub_sub_comm,abs_mul,abs_of_pos (inv_pos.mpr (lam_pos k))]
  refine mul_le_mul (moved_cut_box ht hv k).2.1.le ?_ (abs_nonneg _) (by norm_num)
  exact (abs_sub _ _).trans (by linarith only [edge_error ht hv he hy,edge_error ht hv hf hy])

/-- V14, line 7197. The source approximation is uniform over all 143
scaled columns and all retained observation coordinates. -/
theorem column_error (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) (i : Fin 13) (k : Fin 11) :
    |meshH θ v y i k - trueH θ v y i k| < 1/10^13 := by
  unfold meshH trueH column
  dsimp only
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt ((add_le_add (bulk_sum_error ht hv hy i k)
    (edge_sum_error ht hv hy k)).trans_lt (by norm_num))

end Ellipse

end Wits.Gaussian.V14.Phase
