/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreBudget

@[expose] public section

open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath ClassicalBounds Central
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
variable {θ x w : ℝ} {v : Fin 14 → ℝ} {j : Fin 14}

theorem cutoff_ref (h₀ : j ≠ 0) (h₁ : j ≠ 13) :
    |cutRef j| ≤ 40.372 ∧ ((¬ (j = 1 ∨ j = 12)) → |cutRef j| ≤ 31.973) := by
  have hc : ∀ k : Fin 14, k ≠ 0 → k ≠ 13 →
      (cutZ k).natAbs*1000 ≤ 40372*arcScale ∧
      ((¬ (k = 1 ∨ k = 12)) → (cutZ k).natAbs*1000 ≤ 31973*arcScale) := by decide +kernel
  obtain ⟨h,h'⟩ := hc j h₀ h₁
  rw [cutRef,abs_div,abs_of_pos arith_scale]
  constructor
  · have hh : (|(cutZ j:ℝ)|)*1000 ≤ 40372*(arcScale:ℝ) := by
      rw [←Int.cast_abs,←Int.natCast_natAbs];exact_mod_cast h
    rw [div_le_iff₀ arith_scale]
    linarith only [hh]
  intro ht
  have hh : (|(cutZ j:ℝ)|)*1000 ≤ 31973*(arcScale:ℝ) := by
    rw [←Int.cast_abs,←Int.natCast_natAbs];exact_mod_cast h' ht
  rw [div_le_iff₀ arith_scale]
  linarith only [hh]

theorem cut_bounds (h : budget θ v w) (h₀ : j ≠ 0) (h₁ : j ≠ 13) :
    |v j| ≤ 0.00189 ∧ ((¬ (j=1 ∨ j=12)) → |v j| ≤ 8.15e-6) := by
  obtain ⟨ht,_,hb⟩ := split_budget h
  have hd := cut_drift (θ:=θ) (ht.trans (by norm_num)) j
  have hu := abs_sub_abs_le_abs_sub (phaseCut θ j) (cutRef j)
  obtain ⟨hc,hc'⟩ := cutoff_ref h₀ h₁
  specialize hb j
  rw [charge,weight] at hb
  split at hb
  next he =>
    have hf := lower_density (x:=phaseCut θ j) periphery (by linarith only [hc,hd,hu])
    refine ⟨?_,fun hh => (hh he).elim⟩
    rw [←sq_le_sq₀ (abs_nonneg _) (by norm_num),sq_abs]
    linarith only [hb,mul_le_mul_of_nonneg_right hf (sq_nonneg (v j))]
  next he =>
    have hf := lower_density (x:=phaseCut θ j) inside_density (by linarith only [hc' he,hd,hu])
    have hs : |v j| ≤ 8.15e-6 := by
      rw [←sq_le_sq₀ (abs_nonneg _) (by norm_num),sq_abs]
      linarith only [hb,mul_le_mul_of_nonneg_right hf (sq_nonneg (v j))]
    exact ⟨hs.trans (by norm_num),fun _ => hs⟩

theorem box_of_budget (h : budget θ v w) (ha : v 0 = 0) (hb : v 7 = 0) (hc : v 13 = 0) :
    Box θ v := by
  refine ⟨(split_budget h).1,?_,ha,hb,hc⟩
  intro k
  by_cases h0 : k=0
  · rw [h0,ha];norm_num
  by_cases h1 : k=13
  · rw [h1,hc];norm_num
  exact (cut_bounds h h0 h1).1

theorem Box.endpoints (b : Box θ v) :
    -(hi θ v 0) ∈ Icc (40.36966:ℝ) 40.37367 ∧
    lo θ v 12 ∈ Icc (40.36966:ℝ) 40.37367 := by
  have hh : |cutRef 1+40.371663| ≤ 0.000001 ∧ |cutRef 12-40.371663| ≤ 0.000001 := by
    rw [cutRef,cutRef,show cutZ 1 = -32297330490771480672000 by decide +kernel,
      show cutZ 12 = 32297330490771661380800 by decide +kernel]
    norm_num [arcScale,abs_le]
  change -(phaseCut θ 1 + v 1) ∈ _ ∧ phaseCut θ 12 + v 12 ∈ _
  have hb (k : Fin 14) := abs_le.mp (cut_drift b.small k)
  have hd (k : Fin 14) := abs_le.mp (b.shift k)
  obtain ⟨h1,h2⟩ := abs_le.mp hh.1
  obtain ⟨h3,h4⟩ := abs_le.mp hh.2
  constructor
  · constructor <;> linarith only [h1,h2,(hb 1).1,(hb 1).2,(hd 1).1,(hd 1).2]
  · constructor <;> linarith only [h3,h4,(hb 12).1,(hb 12).2,(hd 12).1,(hd 12).2]

end Wits.Gaussian.V14.Inward.Reach
