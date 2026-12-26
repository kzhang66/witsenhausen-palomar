/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracSixth
public import Wits.CentralDensity

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

def hat (w a x : ℝ) := max (1-|x-a|/w) 0
def product (w x : ℝ) := (x-left w x)*(right w x-x)
def tabulate (f : ℝ → ℝ) (w x : ℝ) (i : ℤ) := hat w (w*i) x*f (w*i)

theorem hat_nonneg (w a x : ℝ) : 0 ≤ hat w a x := le_max_right _ _
theorem hat_top (hw : 0 < w) (a x : ℝ) : hat w a x ≤ 1 :=
  max_le (sub_le_self _ (div_nonneg (abs_nonneg _) hw.le)) zero_le_one

theorem hat_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (hw : 0 < w) (a : ℝ) :
    Integrable (hat w a) μ := by
  apply (integrable_const (1:ℝ)).mono'
  · apply Measurable.aestronglyMeasurable;unfold hat;fun_prop
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (hat_nonneg _ _ _)]
  exact hat_top hw _ _

theorem product_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (hw : 0 < w) :
    Integrable (product w) μ := by
  apply (integrable_const (w^2)).mono'
  · apply Measurable.aestronglyMeasurable
    have hl : Measurable (left w) := (Wide.floor_real.comp (measurable_id.div_const w)).const_mul _
    exact (measurable_id.sub hl).mul ((hl.add_const _).sub measurable_id)
  filter_upwards with x
  obtain ⟨h1,h2,_⟩ := hat_length hw x
  rw [Real.norm_eq_abs,product,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr h1)
    (sub_nonneg.mpr h2.le))]
  unfold right at *
  nlinarith [sq_nonneg (2*(x-left w x)-w),sq_nonneg w]

theorem edge_weight (hw : 0 < w) (x : ℝ) :
    hat w (left w x) x = (right w x-x)/w ∧ hat w (right w x) x = (x-left w x)/w := by
  obtain ⟨h1,h2,_⟩ := hat_length hw x
  unfold hat
  rw [abs_of_nonneg (sub_nonneg.mpr h1),abs_of_neg (sub_neg.mpr h2)]
  rw [show 1-(x-left w x)/w=(right w x-x)/w by
        unfold right;field_simp [hw.ne'];ring,
    show 1- -(x-right w x)/w = (x-left w x)/w by
        unfold right;field_simp [hw.ne'];ring]
  exact ⟨max_eq_left (div_nonneg (sub_nonneg.mpr h2.le) hw.le),
    max_eq_left (div_nonneg (sub_nonneg.mpr h1) hw.le)⟩

theorem outside_hat (hw : 0 < w) (i : ℤ) (h1 : i ≠ ⌊x/w⌋) (h2 : i ≠ ⌊x/w⌋+1) :
    hat w (w*i) x = 0 := by
  have h : w ≤ |x-w*i| := by
    rw [le_abs]
    by_cases ht : i < ⌊x/w⌋
    · have hu := (Int.le_floor.mp (by omega : i+1 ≤ ⌊x/w⌋))
      rw [le_div_iff₀ hw] at hu
      push_cast at hu
      exact Or.inl (by linarith)
    have hh : ⌊x/w⌋+2 ≤ i := by omega
    have hh' : (⌊x/w⌋:ℝ)+2 ≤ i := by exact_mod_cast hh
    have ht' := Int.lt_floor_add_one (x/w)
    rw [div_lt_iff₀ hw] at ht'
    exact Or.inr (by linarith [mul_le_mul_of_nonneg_right hh' hw.le])
  exact max_eq_right (sub_nonpos.mpr ((one_le_div hw).mpr h))

end Wits.Gaussian.Local.Sites
