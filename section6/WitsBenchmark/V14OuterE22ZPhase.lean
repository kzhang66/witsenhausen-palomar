/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterStart
public import WitsBenchmark.V14OuterComparison

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill
open Real (cos sin)
variable {p : Parameters} {x y θ u v w I j : ℝ}

def freq := Real.pi / phase
def pen (θ : ℝ) := 2e-7*(1+cos (freq*θ))

theorem frequency : 0.953 < freq ∧ freq < 1 := by
  unfold freq phase
  rw [lt_div_iff₀ (by norm_num),div_lt_iff₀ (by norm_num)]
  constructor <;> linarith only [Real.pi_gt_d4,Real.pi_lt_d4]

theorem cos_switch (θ : ℝ) : 1+cos (freq*θ) = 1-cos (freq*(θ-phase)) := by
  rw [mul_sub,show freq*phase = Real.pi from div_mul_cancel₀ _ (by norm_num [phase]),
    Real.cos_sub_pi,sub_neg_eq_add]

theorem pen_abs (θ : ℝ) : pen θ = 2e-7*(1-cos (freq*|θ-phase|)) := by
  rw [pen,cos_switch,←Real.cos_abs (freq*(θ-phase)),abs_mul,
    abs_of_pos (show 0 < freq by linarith only [frequency.1])]

theorem small_sin (hx : 0 ≤ x) (hu : x ≤ 0.06) : 0.998*x ≤ sin x := by
  have hh := Real.sin_bound (x:=x) (by rw [abs_of_nonneg hx];linarith only [hu])
  rw [abs_of_nonneg hx] at hh
  linarith only [(abs_le.mp hh).1,hx,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hx hu 2) hx,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hu 4) hx]

theorem pen_lower (hx : 0 ≤ x) (hu : x ≤ 0.12) :
    9e-8*x^2 ≤ 2e-7*(1-cos (freq*x)) := by
  have hl := mul_le_mul_of_nonneg_right frequency.1.le hx
  have ht := mul_le_mul_of_nonneg_right frequency.2.le hx
  have hh := small_sin (show 0 ≤ freq*x/2 by linarith only [hl,hx])
    (by linarith only [ht,hu])
  have hm : 0.998*(0.953*x/2) ≤ sin (freq*x/2) := by linarith only [hh,hl]
  have he := Real.cos_two_mul' (freq*x/2)
  rw [show (2:ℝ)*(freq*x/2) = freq*x by ring] at he
  linarith only [he,Real.sin_sq_add_cos_sq (freq*x/2),pow_le_pow_left₀
    (by positivity) hm 2,sq_nonneg x]

theorem pen_global (hθ : 0 ≤ θ) (he : θ ≤ 3.356) :
    9e-8*(min |θ-phase| 0.12)^2 ≤ pen θ := by
  let t := |θ-phase|
  have ht : t ≤ phase := by
    unfold t phase
    exact abs_le.mpr (by constructor <;> linarith only [hθ,he])
  have hf : 0 < freq := by linarith only [frequency.1]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ freq*min t 0.12 by unfold t;positivity)
    (show freq*t ≤ Real.pi from (mul_le_mul_of_nonneg_left ht hf.le).trans_eq
      (div_mul_cancel₀ _ (by norm_num [phase])))
    (mul_le_mul_of_nonneg_left (min_le_left t _) hf.le)
  rw [pen_abs]
  exact (pen_lower (le_min (abs_nonneg _) (by norm_num)) (min_le_right _ _)).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hc _) (by norm_num))

theorem energy_nonneg (u v w : ℝ) : 0 ≤ Switches.energy u v w := by
  unfold Switches.energy
  positivity

theorem initial_phase (hθ : 0 ≤ θ) (he : θ ≤ 3.356)
    (hk : pen θ + Switches.energy u v w < 1.064e-9) : |θ-phase| < 0.12 := by
  by_contra! hn
  have hh := pen_global hθ he
  rw [min_eq_right hn] at hh
  linarith only [hh,hk,energy_nonneg u v w]

theorem next_phase (hθ : |θ-phase| ≤ 0.12)
    (hk : pen θ + Switches.energy u v w < 2.125e-11) :
    9e-8*(θ-phase)^2 ≤ pen θ ∧ |θ-phase| < 0.021 ∧ Switches.energy u v w < 2.125e-11 := by
  have hh := pen_lower (abs_nonneg _) hθ
  rw [sq_abs,←pen_abs] at hh
  refine ⟨hh,?_,by linarith only [hh,hk,sq_nonneg (θ-phase)]⟩
  by_contra! hn
  linarith only [hh,hk,energy_nonneg u v w,sq_abs (θ-phase),pow_le_pow_left₀ (by norm_num) hn 2]

theorem wide_phase (hk : 1e-7*(θ-phase)^2+Switches.energy u v w < 5.928e-15) :
    |θ-phase| < 0.00026 ∧ Real.sqrt (u^2+v^2) < 6.14e-7 ∧ |w| < 9.6e-7 ∧
      Switches.energy u v w < 5.928e-15 := by
  refine ⟨?_,?_,?_,by linarith only [hk,sq_nonneg (θ-phase)]⟩
  · by_contra! hn
    linarith only [hk,energy_nonneg u v w,sq_abs (θ-phase),pow_le_pow_left₀ (by norm_num) hn 2]
  · unfold Switches.energy at hk
    by_contra! hn
    linarith only [hk,sq_nonneg v,sq_nonneg u,sq_nonneg w,sq_nonneg (θ-phase),
      Real.sq_sqrt (by positivity : 0 ≤ u^2+v^2),pow_le_pow_left₀ (by norm_num) hn 2]
  unfold Switches.energy at hk
  by_contra! hn
  linarith only [hk,sq_nonneg v,sq_nonneg u,sq_nonneg (θ-phase),sq_abs w,
    pow_le_pow_left₀ (by norm_num) hn 2]
end Debit.Fill

end Wits.Gaussian.V14.Outer
