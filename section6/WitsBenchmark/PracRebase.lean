/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracDrift
public import WitsBenchmark.PracJets

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

open Low
variable {p q : Side}

def rebase (μ : Measure ℝ) (u : ℝ) : Measure ℝ := μ.map (fun v => v-u)

instance rebased (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ) :
    IsProbabilityMeasure (rebase μ u) := (Measure.isProbabilityMeasure_map_iff
      ((measurable_id.sub measurable_const).aemeasurable)).mpr inferInstance

theorem post_rebase (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ) :
    post (rebase μ u) = turn (post μ) u 1 := by
  ext z
  have hm : Measurable (fun v : ℝ => v-u) := measurable_id.sub measurable_const
  have he (v : ℝ) : W z (v-u)=W (u+z) v := by unfold W; ring_nf
  have hZ : Z (rebase μ u) z = Z μ (u+z) := by
    rw [Z,rebase,integral_map hm.aemeasurable (Wcont z).aestronglyMeasurable]
    simp_rw [he];rfl
  have hM : M (rebase μ u) z = M μ (u+z)-u*Z μ (u+z) := by
    rw [M,rebase,integral_map hm.aemeasurable
      (continuous_id'.fun_mul (Wcont z)).aestronglyMeasurable]
    simp_rw [he,sub_mul]
    rw [integral_sub (Mint μ _) ((Zint μ _).const_mul _), integral_const_mul]
    rfl
  rw [turn,one_mul,one_mul,post,hZ,hM,sub_div,mul_div_cancel_right₀ _ (Zpos μ _).ne']
  rfl

theorem transfer_curvature {u : ℝ} (h : Population (rebase μ u) ν σ τ a m n w b p q) :
    deriv (deriv (R (post (rebase μ u)))) 0 = deriv (deriv (R (post μ))) u := by
  have hg (y : ℝ) : |post μ y| ≤ 2*|y|+(4+3*|u|) := by
    have hs := (h.growth (y-u)).1
    rw [post_rebase,turn,one_mul,one_mul,add_sub_cancel] at hs
    have hx : |post μ y| ≤ |post μ y-u|+|u| := by simpa using abs_add_le (post μ y-u) u
    linarith only [hx,hs,abs_sub (y) u]
  have hf := forced (post_cont μ) (post_mono μ) (by positivity) hg
  rw [post_rebase,(turn_jets hf (post_cont μ) abs_one u 0).2,mul_zero,add_zero]

end Wits.Gaussian.Local.Scatter
