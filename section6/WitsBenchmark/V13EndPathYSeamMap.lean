/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathYRatios

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


def keyFree (k : Fin 12) : Fin 11 :=
  ⟨if k.val < 6 then k.val else k.val-1, by split <;> omega⟩
def weights12 (k : Fin 12) : ℝ :=
  if k = 6 then 0 else lam (keyFree k)^2
def scaledVel (v : Fin 14 → ℝ) (k : Fin 11) := lam k*v (freeIndex k)
def speedZero (v : Fin 14 → ℝ) := Real.sqrt (∑ k, scaledVel v k^2)

theorem free_keys : ∀ k : Fin 12, k ≠ 6 → freeIndex (keyFree k) = k.succ.castSucc := by
  decide +kernel

theorem free_cover : ∀ j : Fin 11,
    (6:Fin (11+1)).succAbove j ≠ 6 ∧ keyFree ((6:Fin (11+1)).succAbove j) = j ∧
    ((6:Fin (11+1)).succAbove j).succ.castSucc = freeIndex j := by decide +kernel

theorem speed_square (v : Fin 14 → ℝ) :
    (∑ k, scaledVel v k^2) = speedZero v^2 := by
  rw [speedZero,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]

theorem speed_insert (θ : ℝ) (v : Fin 14 → ℝ) :
    velSq (trialCells θ v) weights12 = speedZero v^2 := by
  rw [velSq,Fin.sum_univ_succAbove _ (6:Fin (11+1)),←speed_square]
  have hp : weights12 6 = 0 := if_pos rfl
  rw [hp,zero_mul,zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨h₀,h₁,h₂⟩ := free_cover j
  simp only [weights12,if_neg h₀,h₁,trialCells,h₂,scaledVel,mul_pow]

theorem real_density_ratio (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (h₇ : v 7 = 0)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (k : Fin 12) (hk : (trialCells θ v k.succ).vl ≠ 0) :
    0.99*weights12 k ≤ switchWeight (trialCells θ v) sourcePdf x k ∧
    switchWeight (trialCells θ v) sourcePdf x k ≤ 1.01*weights12 k := by
  have he : k ≠ 6 := by
    intro h
    subst k
    exact hk h₇
  have hh := lam_moved ht (v:=fun j => x*v j) (small_part hv hx) (keyFree k)
  rw [free_keys k he] at hh
  rw [weights12,if_neg he]
  change 0.99*_ ≤ sourcePdf (displaced θ (fun j => x*v j) k.succ.castSucc) ∧
    sourcePdf (displaced θ (fun j => x*v j) k.succ.castSucc) ≤ 1.01*_
  constructor <;> linarith only [hh.1,hh.2,sq_nonneg (lam (keyFree k))]

end Wits.Gaussian.V13.FixedPath
