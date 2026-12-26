/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathYSeamMap

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {n : ℕ} {f : ℝ → ℝ}

theorem tight_weight (C : Fin (n+1) → Cell) (hp : ∀ x, 0 < f x)
    (K θ : ℝ) (w : Fin n → ℝ) {V₀ ζ : ℝ} (hv : 0 ≤ V₀) (hz : 0 ≤ ζ)
    (hv₀ : velSq C w = V₀^2)
    (hl : ∀ k, (C k.succ).vl ≠ 0 →
      0.9958*w k ≤ switchWeight C f 0 k)
    (hu : ∀ k, (C k.succ).vl ≠ 0 →
      switchWeight C f θ k ≤ 1.0042*w k)
    (hj : (∑ k : Fin n, if (C k.succ).vl = 0 then (0:ℝ) else
      switchWeight C f 0 k*jump C f K 0 k^2) ≤ ζ^2) :
    -(1.01*ζ*V₀) ≤ ∑ k : Fin n, atCut C f θ k * jump C f K 0 k := by
  let U := fun k : Fin n => atCut C f θ k/Real.sqrt (switchWeight C f 0 k)
  let J := fun k : Fin n => Real.sqrt (switchWeight C f 0 k)*jump C f K 0 k
  let T := fun k : Fin n => if (C k.succ).vl = 0 then (0:ℝ) else J k
  have h₀ (k : Fin n) : 0 < switchWeight C f 0 k := hp _
  have hi : (∑ k, T k^2) ≤ ζ^2 := by
    refine le_trans (Finset.sum_le_sum (fun k _ => ?_)) hj
    by_cases he : (C k.succ).vl = 0
    · simp [T,he]
    · simp only [T,if_neg he,J,mul_pow,Real.sq_sqrt (h₀ k).le,le_refl]
  have hw : (∑ k, U k^2) ≤ 1.01^2*V₀^2 := by
    rw [←hv₀,velSq,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases he : (C k.succ).vl = 0
    · simp [U,atCut,he]
    have hk := h₀ k
    have hr : 0 < switchWeight C f θ k := hp _
    have h₁ : switchWeight C f θ k ^2 ≤ (1.0042*w k)^2 :=
      pow_le_pow_left₀ hr.le (hu k he) 2
    have h₂ : 0 < w k := by linarith [hu k he]
    have h₃ : switchWeight C f θ k ^2/switchWeight C f 0 k ≤ 1.01^2*w k := by
      rw [div_le_iff₀ hk]
      linarith only [h₁,mul_le_mul_of_nonneg_right (hl k he) h₂.le,sq_nonneg (w k)]
    unfold U atCut
    rw [div_pow,Real.sq_sqrt hk.le,mul_pow,mul_div_right_comm,←mul_assoc]
    exact mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)
  have he : (∑ k, U k*T k) = ∑ k, atCut C f θ k * jump C f K 0 k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : (C k.succ).vl = 0
    · simp [T,h,atCut]
    · simp only [T,if_neg h,U,J,←mul_assoc,
        div_mul_cancel₀ _ (Real.sqrt_pos.2 (h₀ k)).ne']
  have hb := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ U T).trans
    (mul_le_mul hw hi (by positivity) (by positivity))
  rw [he] at hb
  exact (abs_le.mp (le_of_sq_le_sq (by rw [sq_abs];linarith only [hb])
    (by positivity : 0 ≤ 1.01*ζ*V₀))).1


theorem tight_ratio (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (h₇ : v 7 = 0)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (k : Fin 12) (hk : (trialCells θ v k.succ).vl ≠ 0) :
    0.9958*weights12 k ≤ switchWeight (trialCells θ v) sourcePdf x k ∧
    switchWeight (trialCells θ v) sourcePdf x k ≤ 1.0042*weights12 k := by
  have he : k ≠ 6 := by
    intro h
    subst k
    exact hk h₇
  have hh := lam_moved ht (v:=fun j => x*v j) (small_part hv hx) (keyFree k)
  rw [free_keys k he] at hh
  rw [weights12,if_neg he]
  change 0.9958*_ ≤ sourcePdf (displaced θ (fun j => x*v j) k.succ.castSucc) ∧
    sourcePdf (displaced θ (fun j => x*v j) k.succ.castSucc) ≤ 1.0042*_
  exact hh

end Wits.Gaussian.V13.FixedPath
