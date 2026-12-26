/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeQuadLaw
public import WitsBenchmark.V14BridgeQuadConclude

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
open Real InlineTransfer.Envelope
variable {x y : ℝ}

theorem five (hx : x ∈ Icc 31.972092 31.972102) (hy : y ∈ Icc 40.36984 40.37349) :
    Row5 (group (Ioc x y)) arc5 := by
  have hg : x ∈ Icc (grid (L false)) (grid (A false)) := by
    norm_num [L,A,grid] at hx ⊢; exact hx
  have hh : y ∈ Icc (grid (B false)) (grid (R false)) := by
    norm_num [B,R,grid] at hy ⊢; exact hy
  have hxy : x < y := by linarith only [hx.2,hy.1]
  have h := fun j => group_price hxy (integral_nonpos hg hh j)
  have h₁ := h .lo
  have h₂ := h .hi
  have h₃ := h .sq
  have h₄ := h .n
  have h₅ := h .g
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · simp only [target,eval,signal,Bool.false_eq_true,if_false,integral_neg] at h₁
    norm_num [coord,cap] at h₁ ⊢
    linarith only [h₁]
  · norm_num [target,eval,signal,coord,cap] at h₂ ⊢
    exact h₂
  · norm_num [target,eval,signal,coord,cap] at h₃ ⊢
    exact h₃
  · norm_num [target,eval,signal,level,zone,coord,cap] at h₄ ⊢
    exact h₄
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  norm_num [target,eval,signal,level,zone,coord,cap] at h₅ ⊢
  exact h₅

theorem six (hy : y ∈ Icc 40.36984 40.37349) :
    Row6 (group (Ioc y 49.4)) arc6 := by
  have hg : y ∈ Icc (grid (L true)) (grid (A true)) := by
    norm_num [L,A,grid] at hy ⊢; exact hy
  have hh : (49.4:ℝ) ∈ Icc (grid (B true)) (grid (R true)) := by
    norm_num [B,R,grid,mem_Icc]
  have hxy : y < 49.4 := by linarith only [hy.2]
  have h := fun j => group_price hxy (integral_nonpos hg hh j)
  have h₁ := h .lo
  have h₂ := h .hi
  have h₃ := h .sq
  have h₄ := h .n
  have h₅ := h .n'
  have h₆ := h .g
  have h₇ := h .g'
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · simp only [target,eval,signal,if_true,integral_neg] at h₁
    norm_num [coord,cap] at h₁ ⊢
    linarith only [h₁]
  · norm_num [target,eval,signal,coord,cap] at h₂ ⊢
    exact h₂
  · norm_num [target,eval,signal,coord,cap] at h₃ ⊢
    exact h₃
  · norm_num [target,eval,signal,level,zone,coord,cap] at h₄ ⊢
    exact h₄
  · norm_num [target,eval,signal,level,zone,coord,cap] at h₅ ⊢
    exact h₅
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    norm_num [target,eval,signal,level,zone,coord,cap] at h₆ ⊢
    exact h₆
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  norm_num [target,eval,signal,level,zone,coord,cap] at h₇ ⊢
  exact h₇
end Wits.Gaussian.V14.CheckedQuad
