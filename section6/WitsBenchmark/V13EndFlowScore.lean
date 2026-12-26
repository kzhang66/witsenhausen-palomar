/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowNearby

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def scoreK (R : ℝ) := 1+2*R^2

theorem score_abs {u b : ℝ} (hr : 1 ≤ R) (hu : |u| ≤ R) (hb : |b| ≤ R) (z : ℝ) :
    |1+(u-b)*(z-u)| ≤ scoreK R * (1+|z|) := by
  have hl : |u-b| ≤ 2*R := (abs_sub _ _).trans (by linarith)
  have hz : |z-u| ≤ R*(1+|z|) := (abs_sub _ _).trans (by nlinarith [abs_nonneg z])
  have hp : 0 < R := by linarith
  refine (abs_add_le _ _).trans ?_
  rw [abs_one,abs_mul]
  unfold scoreK
  linarith only [abs_nonneg z,mul_le_mul hl hz (abs_nonneg _) (by positivity)]

theorem score_integral (hf : Continuous f) (hp : ∀ x, 0 < f x) (h : Window C f R t)
    {b : ℝ} (hb : |b| ≤ R) (i : ι) (y q : ℝ) :
    |slab (C i) (score (C i) f y q b) t| ≤
      scoreK R*(1+|y+t*q|)*total C f (y+t*q) 0 t := by
  let c := C i
  let k := scoreK R*(1+|y+t*q|)
  have hk : 0 ≤ k := by unfold k scoreK;positivity
  have hl : left c t ≤ right c t := (h.ordered i).le
  have hd : Continuous (fun x => k*density c f (y+t*q) 0 t x) :=
    continuous_const.mul (continuous_slice (density_cont c hf _ _) _)
  have he : (∫ x in left c t..right c t, ‖score c f y q b t x‖) ≤
      ∫ x in left c t..right c t, k*density c f (y+t*q) 0 t x := by
    apply intervalIntegral.integral_mono_on hl
      ((score_cont c hf y q b t).norm.intervalIntegrable _ _) (hd.intervalIntegrable _ _)
    intro x hx
    have hn : 0 < density c f y q t x := mul_pos
      (mul_pos norm_pos (Real.exp_pos _)) (hp _)
    have hh : density c f (y+t*q) 0 t x = density c f y q t x := by
      simp only [density,zed,mul_zero,add_zero]
    rw [Real.norm_eq_abs,score,abs_mul,abs_of_pos hn,hh]
    exact mul_le_mul_of_nonneg_right (score_abs h.large
      (size_fields (h.bound i x hx)).2.2.2.2.1 hb _) hn.le
  rw [intervalIntegral.integral_const_mul] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_density hf hp h.ordered i (y+t*q)) hk)
  refine le_trans ?_ he
  rw [slab,intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le hl,←Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

theorem end_abs (hf : Continuous f) (hp : ∀ x, 0 < f x) (h : Window C f R t)
    {b B : ℝ} (hb : |b| ≤ R) (i : ι) (hc : AtEnds C f i B t) (y q : ℝ)
    {x : ℝ} (he : x = left (C i) t ∨ x = right (C i) t) :
    |inside (C i) f y q b t x| ≤
      2*R*(B*(1+|y+t*q|)*total C f (y+t*q) 0 t)*R := by
  haveI : Nonempty ι := ⟨i⟩
  have hx : x ∈ Icc (left (C i) t) (right (C i) t) := by
    rcases he with he|he <;> rw [he]
    · exact left_mem_Icc.mpr (h.ordered i).le
    · exact right_mem_Icc.mpr (h.ordered i).le
  obtain ⟨_,_,_,_,hu,hg⟩ := size_fields (h.bound i x hx)
  have ht : |val (C i) t x-b| ≤ 2*R := (abs_sub _ _).trans (by linarith)
  have hk := (div_le_iff₀ (strictly_positive C hf hp (y+t*q) 0 t h.ordered)).mp
    (hc x he (y+t*q))
  have hd : 0 < gauss (y+t*q-val (C i) t x) := mul_pos norm_pos (Real.exp_pos _)
  rw [inside,density,zed,←mul_assoc,abs_mul,abs_mul,abs_of_pos hd]
  have hr : 0 < R := by linarith [h.large]
  exact mul_le_mul (mul_le_mul ht hk hd.le (by positivity)) hg (abs_nonneg _)
    (mul_nonneg (by positivity) (hd.le.trans hk))

end Wits.Gaussian.V13.Flow
