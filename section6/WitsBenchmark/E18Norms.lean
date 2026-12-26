/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E18Square
public import WitsBenchmark.E18Bridge

@[expose] public section

/-! Claim E.18. At real phases the squares are the functionals of the evaluator. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
open Bernstein Bernstein.Tables V13.FixedPath
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Trial
variable {m : ℕ} (t : Trial m) {x : ℝ}

/-- The full squared gradient is `etaSq` of the evaluator. -/
theorem square_real : t.shape.squareC x = ((t.family x).etaSq:ℂ) := by
  rw [Shape.squareC,Family.etaSq,Family.exactMaterial,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => cast_interval _ _ _ _ fun z => ?_
  rw [dens_real,row_real,←Complex.ofReal_pow,←Complex.ofReal_mul]
  rfl

/-- The full squared jumps are `zetaSq` of the evaluator. -/
theorem jumps_real (p : Fin m) : t.shape.jumpC p x = ((t.family x).zetaSq p:ℂ) := by
  rw [Shape.jumpC,Family.zetaSq,Family.boundary,Family.freeCuts,Finset.sum_filter,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = p
  · rw [if_pos hk,if_neg (not_not.mpr hk),Complex.ofReal_zero]
  rw [if_neg hk,if_pos hk,mass_real,costRow_real,costRow_real,Family.edgeTerm,if_pos rfl,
    Family.jump]
  push_cast
  rfl

theorem rowT_real (B : ℝ) (i : Fin (m+1)) (z : ℝ) : ∃ r : ℝ, t.shape.rowT B i x z = (r:ℂ) := by
  refine ⟨0.04*((t.family x).r i z-((t.family x).input i z-(t.family x).shift))+
    ∫ y in (-B)..B, (((t.family x).r i z-(t.family x).fit y)*(1+((t.family x).r i z-
      (t.family x).fit y)*(y-(t.family x).r i z)/2)*V13.Flow.gauss (y-(t.family x).r i z)),?_⟩
  rw [Shape.rowT,rowP,cast_interval _ _ _ _ fun y => t.slope_point i y z,signal_real,input_real,
    shift_real]
  push_cast
  norm_num

theorem costT_real (B : ℝ) (i : Fin (m+1)) (z : ℝ) : ∃ r : ℝ, t.shape.costT B i x z = (r:ℂ) := by
  refine ⟨0.04*((t.family x).r i z-((t.family x).input i z-(t.family x).shift))^2+
    ∫ y in (-B)..B, (((t.family x).r i z-(t.family x).fit y)^2*
      V13.Flow.gauss (y-(t.family x).r i z)),?_⟩
  have h : ∀ y : ℝ, Shape.costK (t.shape.signal i x z-t.shape.fit x y) (y-t.shape.signal i x z) =
      ((((t.family x).r i z-(t.family x).fit y)^2*V13.Flow.gauss (y-(t.family x).r i z):ℝ):ℂ) :=
    fun y => t.cost_point i y z
  rw [Shape.costT,costP,cast_interval _ _ _ _ h,signal_real,input_real,shift_real]
  push_cast
  norm_num

/-- The truncated squares are nonnegative real numbers at real phases. -/
theorem squareT_real (B : ℝ) (h : ∀ i : Fin (m+1), cutPos x (t.cuts i.castSucc) ≤
    cutPos x (t.cuts i.succ)) : ∃ r : ℝ, 0 ≤ r ∧ t.shape.squareT B x = (r:ℂ) := by
  choose g hg using t.rowT_real (x := x) B
  refine ⟨∑ i, ∫ z in (-1:ℝ)..1, Bernstein.Tables.density (cutPos x (t.cuts i.castSucc))
    (cutPos x (t.cuts i.succ)) z*g i z^2,?_,?_⟩
  · refine Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg (by norm_num) fun z _ =>
      mul_nonneg ?_ (sq_nonneg _)
    rw [density_dens]
    exact mul_nonneg (by linarith only [h i]) (ProbabilityTheory.gaussianPDFReal_nonneg ..)
  rw [Shape.squareT,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => cast_interval _ _ _ _ fun z => ?_
  rw [dens_real,hg,←Complex.ofReal_pow,←Complex.ofReal_mul]

theorem jumpT_real (B : ℝ) (p : Fin m) : ∃ r : ℝ, 0 ≤ r ∧ t.shape.jumpT B p x = (r:ℂ) := by
  choose g hg using t.costT_real (x := x) B
  refine ⟨∑ k : Fin m, if k = p then 0 else
    (t.family x).cutWeight k*(g k.castSucc 1-g k.succ (-1))^2,?_,?_⟩
  · refine Finset.sum_nonneg fun k _ => ?_
    split
    · exact le_rfl
    refine mul_nonneg ?_ (sq_nonneg _)
    rw [Family.cutWeight,←dens_classical]
    exact ProbabilityTheory.gaussianPDFReal_nonneg ..
  rw [Shape.jumpT,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split
  · rw [Complex.ofReal_zero]
  rw [mass_real,hg,hg]
  push_cast
  rfl

end Trial

/-- Square roots of nearby numbers. -/
theorem root_near {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a-b| ≤ 1e-30) :
    |√a-√b| ≤ 1e-15 := by
  have h₁ : |√a-√b|^2 ≤ |a-b| := by
    have h₂ : |a-b| = |√a-√b| * (√a+√b) := by
      rw [←abs_of_nonneg (show 0 ≤ √a+√b by positivity),←abs_mul]
      congr 1
      rw [show (√a-√b)*(√a+√b) = √a^2-√b^2 by ring,Real.sq_sqrt ha,Real.sq_sqrt hb]
    rw [h₂,sq]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith only [Real.sqrt_nonneg a,Real.sqrt_nonneg b]
  have h₃ : |√a-√b|^2 ≤ (1e-15:ℝ)^2 := h₁.trans (h.trans (by norm_num))
  exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp h₃

end Wits.Gaussian.V14.Interpolation.Extension
