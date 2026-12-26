/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowRegular_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem size_fields {c : Cell} {x : ℝ} (h : sizeAt c f t x ≤ R) :
    |c.q| ≤ R ∧ |c.vl| ≤ R ∧ |c.vr| ≤ R ∧ |right c t - left c t| ≤ R ∧
    |val c t x| ≤ R ∧ |f x| ≤ R := by
  unfold sizeAt at h
  have h₁ := abs_nonneg c.q
  have h₂ := abs_nonneg c.vl
  have h₃ := abs_nonneg c.vr
  have h₄ := abs_nonneg (right c t - left c t)
  have h₅ := abs_nonneg (val c t x)
  have h₆ := abs_nonneg (f x)
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

omit [Fintype ι] in
theorem cell_bound (hf : Continuous f) (hp : ∀ x, 0 < f x) (h : Window C f R t)
    (i : ι) (y : ℝ) :
    |slab (C i) (inside (C i) f y 0 0) t| ≤ R*slab (C i) (density (C i) f y 0) t := by
  let c := C i
  have hl : left c t ≤ right c t := (h.ordered i).le
  have hc : Continuous (inside c f y 0 0 t) := by
    have := c.hu
    unfold inside density zed val gauss
    fun_prop
  have hd : Continuous (fun x => R*density c f y 0 t x) :=
    continuous_const.mul (continuous_slice (density_cont c hf y 0) t)
  rw [slab,slab,←intervalIntegral.integral_const_mul]
  have hu : (∫ x in left c t..right c t, ‖inside c f y 0 0 t x‖) ≤
      ∫ x in left c t..right c t, R*density c f y 0 t x := by
    apply intervalIntegral.integral_mono_on hl (hc.norm.intervalIntegrable _ _)
      (hd.intervalIntegrable _ _)
    intro x hx
    have hn : 0 < density c f y 0 t x := mul_pos
      (mul_pos norm_pos (Real.exp_pos _)) (hp _)
    rw [Real.norm_eq_abs,inside,sub_zero,abs_mul,abs_of_pos hn]
    exact mul_le_mul_of_nonneg_right (size_fields (h.bound i x hx)).2.2.2.2.1 hn.le
  refine le_trans ?_ hu
  rw [intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le hl,←Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

theorem receiver_bound [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (h : Window C f R t) (y : ℝ) : |receiver C f y 0 t| ≤ R := by
  have hn := strictly_positive C hf hp y 0 t h.ordered
  rw [receiver,abs_div,abs_of_pos hn,div_le_iff₀ hn,linear,total,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    fun i _ => cell_bound hf hp h i y)

end Wits.Gaussian.V13.Flow
