/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathXEndpoint_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}


variable {g f : ℝ → ℝ}

theorem scalar_nonneg (f : ℝ → ℝ) : 0 ≤ scalarW f f :=
  intervalIntegral.integral_nonneg (by norm_num) (fun x _ => mul_self_nonneg (f x))

theorem scalar_sub (hf : Continuous f) (hg : Continuous g) {u : ℝ → ℝ} (hu : Continuous u) :
    scalarW f (fun x => g x-u x) = scalarW f g - scalarW f u := by
  unfold scalarW
  simp only [mul_sub]
  exact intervalIntegral.integral_sub ((hf.mul hg).intervalIntegrable _ _)
    ((hf.mul hu).intervalIntegrable _ _)

theorem scalar_const (f g : ℝ → ℝ) (b : ℝ) :
    scalarW f (fun x => b*g x) = b*scalarW f g := by
  unfold scalarW
  rw [←intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun x _ => mul_left_comm _ _ _)

theorem normal_square (hf : Continuous f) (hg : Continuous g) (b : ℝ) :
    0 ≤ scalarW f f - 2*b*scalarW g f + b^2*scalarW g g := by
  have hh : Continuous (fun x => b*g x) := continuous_const.mul hg
  have he := scalar_nonneg (fun x => f x - b*g x)
  erw [scalar_sub (hf.sub hh) hf hh,scalar_swap _ f,scalar_const,scalar_swap _ g,
    scalar_sub hf hf hh,scalar_sub hg hf hh,scalar_const,scalar_const,scalar_swap f g] at he
  linarith

theorem scalar_eval_bound (hf : Continuous f) (hg : Continuous g)
    {L : ℝ} (hl : 0 < L) (hb : scalarW g g ≤ L) :
    scalarW g f ^ 2 ≤ L*scalarW f f := by
  have h := normal_square hf hg (scalarW g f/L)
  have h' := mul_le_mul_of_nonneg_left hb (sq_nonneg (scalarW g f/L))
  have h'' : 0 ≤ scalarW f f - 2*(scalarW g f/L)*scalarW g f + (scalarW g f/L)^2*L := by
    linarith only [h,h']
  apply sub_nonneg.mp
  calc
    0 ≤ L * (scalarW f f - 2*(scalarW g f/L)*scalarW g f + (scalarW g f/L)^2*L) :=
      mul_nonneg hl.le h''
    _ = _ := by field_simp; ring

end Wits.Gaussian.V13.FixedPath
