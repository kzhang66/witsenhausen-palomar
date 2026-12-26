/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracVol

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

theorem product_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] (w : ℝ) :
    (∫ v : ℝ × ℝ, charge ((v.1-v.2)/w) ∂(μ.prod μ)) ≤ 1/6 := by
  have hp := pair_int μ w
  have hs := sq_int μ w
  have he (v : ℝ × ℝ) : charge ((v.1-v.2)/w) = ∫ t, pairDiff w v t ∂uniform := by
    rw [sub_div]
    exact (wave_distance _ _).symm
  simp_rw [he]
  rw [integral_integral_swap hp]
  have ht := integral_mono hp.integral_prod_right (hs.integral_prod_right.const_mul (2:ℝ))
    (fun t => pair_limit μ w t)
  refine ht.trans ?_
  erw [integral_const_mul,← integral_integral_swap hs]
  have hw (x : ℝ) : (∫ t, sqWave w x t ∂uniform) = 1/12 := wave_area _
  simp_rw [hw]
  rw [integral_const,probReal_univ,one_smul]
  norm_num

theorem gaussian_limit (p : Parameters) (w : ℝ) :
    (∫ x, charge (x/w) ∂p.source) ≤ 1/6 := by
  have hm : Measurable (fun x => charge (x/w)) := by
    have hh := fract_meas.comp (measurable_id.div_const w)
    exact hh.mul (measurable_const.sub hh)
  rw [← difference p,integral_map (by fun_prop) hm.aestronglyMeasurable]
  exact product_limit _ _

def left (h x : ℝ) := h*⌊x/h⌋
def right (h x : ℝ) := left h x+h

theorem hat_length (hw : 0 < w) (x : ℝ) :
    left w x ≤ x ∧ x < right w x ∧
    (x-left w x)*(right w x-x) = w^2*charge (x/w) := by
  have he : w*Int.fract (x/w) = x-left w x := by
    rw [Int.fract,mul_sub,mul_div_cancel₀ _ hw.ne',left]
  have h0 := mul_nonneg hw.le (Int.fract_nonneg (x/w))
  have h1 := mul_lt_mul_of_pos_left (Int.fract_lt_one (x/w)) hw
  unfold right charge
  refine ⟨by linarith,by linarith,?_⟩
  rw [show left w x+w-x=w*(1-Int.fract (x/w)) by linarith,← he]
  ring

theorem interpolation_debit (p : Parameters) (hw : 0 < w) :
    (∫ x, (x-left w x)*(right w x-x) ∂p.source) ≤ w^2/6 := by
  simp_rw [fun x => (hat_length hw x).2.2]
  rw [integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left (gaussian_limit p w) (sq_nonneg w)]

end Wits.Gaussian.Local.Sites
