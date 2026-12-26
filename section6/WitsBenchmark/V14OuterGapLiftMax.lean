/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapLiftBell_M
public import WitsBenchmark.V14OuterGapCrossRaw_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

def root (w : ℝ) := (w+Real.sqrt (w^2+4))/2

def H (v : ℝ) :=
  let w := max v 0
  (0.047*Real.exp (0.241*w)+0.006*gain (root w) w)/0.994 *
    Real.exp (0.241*max (-v) 0+0.241^2/2)

theorem root_positive {w : ℝ} (hw : 0 ≤ w) : 0 < root w := by unfold root;positivity

theorem root_identity (w : ℝ) : root w*(root w-w) = 1 := by
  unfold root
  linarith only [Real.sq_sqrt (by positivity : 0 ≤ w^2+4)]

theorem optimizer {w : ℝ} (hw : 0 ≤ w) (j : ℝ) :
    gain j w ≤ gain (root w) w := by
  let l := root w
  have hl : 0 < l := root_positive hw
  have he : l^2-l*w=1 := by linarith only [root_identity w]
  have hh : j ≤ l*Real.exp ((l*w-l^2/2)-(j*w-j^2/2)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hl.le)
    linarith only [mul_nonneg hl.le (sq_nonneg (l-j)),congrArg (fun x => (l-j)*x) he]
  have hi := mul_le_mul_of_nonneg_right hh (Real.exp_pos (j*w-j^2/2)).le
  rw [mul_assoc,←Real.exp_add,sub_add_cancel] at hi
  exact hi

theorem dominate {w t : ℝ} (ht : 0 ≤ t) (h : 1 ≤ 2*t*(t-w)) (j : ℝ) :
    gain j w ≤ t * Real.exp (w^2/2) := by
  have hp : 0 < t := lt_of_le_of_ne ht (by rintro he;rw [←he] at h;norm_num at h)
  have h₁ : j ≤ t*Real.exp ((j-w)^2/2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) ht)
    apply le_of_mul_le_mul_left _ hp
    linarith only [h,sq_nonneg (t*(j-w)-1)]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (j*w-j^2/2)).le
  rw [mul_assoc,←Real.exp_add,show (j-w)^2/2+(j*w-j^2/2)=w^2/2 by ring] at h₂
  exact h₂

theorem constant : Real.exp (0.241^2/2) ≤ 1.036*0.994 := by
  have hh := down (-58081)
  have hi : 97120 / 100000 < ex (e (-58081)) := by
    have ht : 971200000000000 < e (-58081) := by decide +kernel
    have he := (Int.cast_lt (R:=ℝ)).mpr ht
    push_cast at he
    unfold ex
    linarith only [he]
  rw [show ((-58081:ℤ):ℝ)/2000000 = -(0.241^2/2) by norm_num,Real.exp_neg] at hh
  have hn : 1/(1.036*0.994) ≤ (Real.exp (0.241^2/2))⁻¹ := by linarith only [hi,hh]
  simpa only [one_div,inv_le_inv₀ (by positivity : (0:ℝ) < 1.036*0.994) (Real.exp_pos _)] using hn

theorem envelope {v m : ℝ} (h : m ≤ H v) : Envelope v m := by
  intro w b t hw hv hb hb' ht h₁
  let W := max v 0
  have h₂ : 0 ≤ W := le_max_right _ _
  have h₃ : W ≤ w := max_le hv hw
  have h₄ := root_positive h₂
  have hm : gain (root W) W ≤ gain (root W) w :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_sub
      (mul_le_mul_of_nonneg_left h₃ h₄.le) le_rfl)) h₄.le
  have he := hm.trans (dominate ht h₁ _)
  have ha := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 0.241))
  have hc := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (max_le hb' hb)
    (by norm_num : (0:ℝ) ≤ 0.241))
  apply h.trans
  unfold H
  dsimp only
  rw [Real.exp_add]
  have hn : 0 ≤ gain (root W) W := mul_nonneg h₄.le (Real.exp_pos _).le
  refine le_trans (mul_le_mul (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left ha (by norm_num)) (mul_le_mul_of_nonneg_left he (by norm_num)))
      (by norm_num)) (mul_le_mul hc constant (Real.exp_pos _).le (Real.exp_pos _).le)
        (by positivity) (by positivity)) ?_
  exact le_of_eq (by unfold majorant;ring)

end Lift
end Gap

end Wits.Gaussian.V14.Outer
