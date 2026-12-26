/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowRatio

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem single_density (_hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ j, left (C j) t < right (C j) t) (i : ι) (y : ℝ) :
    slab (C i) (density (C i) f y 0) t ≤ total C f y 0 t := by
  unfold total
  apply Finset.single_le_sum _ (Finset.mem_univ i)
  intro j _
  exact intervalIntegral.integral_nonneg (hs j).le (fun x _ =>
    (mul_pos (mul_pos norm_pos (Real.exp_pos _)) (hp x)).le)

def rateLimit (A L d m : ℝ) := (d * (Real.exp (-(L*A))*m))⁻¹

theorem boundary_likelihood (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (h : Window C f R t) {m d L : ℝ} (hm : 0 < m) (hd : 0 < d)
    (hd' : d ≤ 1) (hl : 0 ≤ L) (i : ι)
    (hw : d ≤ right (C i) t - left (C i) t)
    (hm' : ∀ s ∈ Icc (left (C i) t) (right (C i) t), m ≤ f s)
    {x : ℝ} (he : x = left (C i) t ∨ x = right (C i) t)
    (hlip : ∀ s ∈ Icc (left (C i) t) (right (C i) t),
      |(C i).u x - (C i).u s| ≤ L*|x-s|) (y : ℝ) :
    gauss (y-val (C i) t x) / total C f y 0 t ≤ rateLimit R L d m * (1+|y|) := by
  haveI : Nonempty ι := ⟨i⟩
  have hn := strictly_positive C hf hp y 0 t h.ordered
  have hv : x ∈ Icc (left (C i) t) (right (C i) t) := by
    rcases he with he|he <;> rw [he]
    · exact left_mem_Icc.mpr (h.ordered i).le
    · exact right_mem_Icc.mpr (h.ordered i).le
  have hb : d/(1+|y|)*(gauss (y-val (C i) t x)*Real.exp (-(L*R))*m)
      ≤ slab (C i) (density (C i) f y 0) t := by
    apply edge_integral (continuous_slice (density_cont (C i) hf y 0) t)
      (fun s => (mul_pos (mul_pos norm_pos (Real.exp_pos _)) (hp s)).le)
      (h.ordered i) hd hw he
    intro s hs hd''
    have hk : |val (C i) t x - val (C i) t s| ≤ L/(1+|y|) := by
      rw [val,val,add_sub_add_right_eq_sub]
      refine (hlip s hs).trans ((mul_le_mul_of_nonneg_left hd'' hl).trans ?_)
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hl hd') (by positivity)
    rw [density,zed,mul_zero,add_zero]
    exact mul_le_mul (near_gauss y h.large hl (size_fields (h.bound i x hv)).2.2.2.2.1
      (size_fields (h.bound i s hs)).2.2.2.2.1 hk) (hm' s hs) hm.le
      (mul_pos norm_pos (Real.exp_pos _)).le
  have hz := hb.trans (single_density hf hp h.ordered i y)
  have hv' : 0 < 1+|y| := by positivity
  have hq := Real.exp_pos (-(L*R))
  rw [rateLimit,div_le_iff₀ hn]
  field_simp at hz ⊢
  linarith only [hz]

end Wits.Gaussian.V13.Flow
