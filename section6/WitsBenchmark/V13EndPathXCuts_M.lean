/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathXFamily

@[expose] public section

/-! ### V13EndPathXCuts -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

theorem trial_jump (ht : |θ-pinned| ≤ 0.000000035) (v : Fin 14 → ℝ) (k : Fin 12) :
    jump (trialCells θ v) sourcePdf 0.04 0 k = costJump false θ k := by
  have hh : nominalReceiver θ = fitted0 θ := funext (fit_is_physical ht)
  simp only [jump,left,cut,val,trialCells,zero_mul,add_zero,
    costJump,costEnd,seam,row0,Bool.false_eq_true,if_false]
  rw [trial_post θ v,hh]

theorem trial_weight (θ : ℝ) (v : Fin 14 → ℝ) (k : Fin 12) :
    switchWeight (trialCells θ v) sourcePdf 0 k = sourcePdf (seam θ k) := by
  simp only [switchWeight,left,cut,trialCells,zero_mul,add_zero,seam]

theorem pin_included : (⟨6,by decide⟩:Fin 12) ∈ seamSet false ∧
    (⟨6,by decide⟩:Fin 12) ∉ seamSet true := by simp [seamSet]

theorem trial_seams (ht : |θ-pinned| ≤ 0.000000035) (h₇ : v 7 = 0) :
    (∑ k : Fin 12, if (trialCells θ v k.succ).vl = 0 then (0:ℝ) else
      switchWeight (trialCells θ v) sourcePdf 0 k*jump (trialCells θ v) sourcePdf 0.04 0 k ^ 2)
      ≤ totalCostTerm true false θ := by
  rw [totalCostTerm,seamSet,if_pos rfl,Finset.sum_filter]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [trial_weight,trial_jump ht,costTerm,if_pos rfl]
  by_cases he : k.val+1 = 7
  · have hh : k.succ.castSucc = (7:Fin 14) := Fin.ext he
    have hz : (trialCells θ v k.succ).vl = 0 := by
      change v k.succ.castSucc = 0
      rw [hh,h₇]
    rw [if_pos hz,if_neg (not_not.mpr he)]
  · rw [if_pos he]
    split
    · exact mul_nonneg (sourcePdf_pos _).le (sq_nonneg _)
    · exact le_rfl

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathXRows -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

theorem trial_field (θ : ℝ) (v : Fin 14 → ℝ) :
    Gfield (n:=12) (trialCells θ v) sourcePdf 0.04 0 = fixedRow θ := by
  funext i x
  rw [Gfield,trial_post,fixedRow]
  simp only [val,trialCells,zero_mul,add_zero]

theorem trial_pairing (θ x : ℝ) (v : Fin 14 → ℝ) :
    pairing (n:=12) (trialCells θ v) sourcePdf x (fixedRow θ) (fixedRow θ) =
    ∑ i, fixedArea θ (fun j => x*v j) i := by
  unfold pairing fixedArea
  simp only [sq]
  rfl

def rowLimit : ℝ := 1.34/10^15
def seamLimit : ℝ := 0.18/10^15

theorem trial_square (ht : |θ-pinned| ≤ 0.000000035) (v : Fin 14 → ℝ) :
    fieldNorm (n:=12) (trialCells θ v) sourcePdf 0
      (Gfield (n:=12) (trialCells θ v) sourcePdf 0.04 0) ^ 2 = exactBody true θ := by
  have hs (i : Fin 13) : left (trialCells θ v i) 0 < right (trialCells θ v i) 0 := by
    have hh := width_pos ht i
    simpa only [left,right,trialCells,cut,zero_mul,add_zero,phaseLength,sub_pos] using hh
  rw [trial_field,fieldNorm,Real.sq_sqrt (nonnegative_pair sourcePdf_pos hs _),trial_pairing]
  simpa only [zero_mul,Pi.zero_def] using original_area ht

theorem trial_ordinary (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002)
    (h₀ : fieldNorm (n:=12) (trialCells θ v) sourcePdf 0
      (Gfield (n:=12) (trialCells θ v) sourcePdf 0.04 0) ≤ rowLimit)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    fieldNorm (n:=12) (trialCells θ v) sourcePdf x
      (Gfield (n:=12) (trialCells θ v) sourcePdf 0.04 0) ≤ 2.5*rowLimit := by
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) h₀ 2
  have h₁ := trial_square ht v
  unfold fieldNorm at h₁
  rw [h₁] at he
  rw [trial_field,fieldNorm,trial_pairing,Real.sqrt_le_iff]
  refine ⟨by norm_num [rowLimit],(all_moved ht (v:=fun j => x*v j) (small_part hv hx)).trans ?_⟩
  unfold rowLimit at he ⊢
  linarith only [he]

end Wits.Gaussian.V13.FixedPath
end
end
