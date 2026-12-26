/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracEntropy_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

def weight (whole : Bool) (u : ℝ) := if whole then (1:ℝ) else ladder u
def second (whole : Bool) (h : ℝ → ℝ) (a g : ℝ) := if whole then fromFull h a g else fromRight h a g
def bill (whole : Bool) (g m n t : ℝ) :=
  core g t (m*ladder (g*t)) (n*weight whole (g*(1-t)))

theorem weight_pos (whole : Bool) (u : ℝ) : 0 < weight whole u := by
  cases whole
  · exact (ladder_pos u).1
  exact one_pos

theorem at_left (hg : 0 < g) (ht : 0 < t) (a : ℝ) (h : ℝ → ℝ) :
    fromLeft h a g t = g*(ladder (g*t)*(h (a+g*t)-a)^2*bell (g*t)) := by
  rw [fromLeft,transport,sub_zero,indicator_of_mem (mem_Ioi.mpr (mul_pos hg ht))]
  rfl

theorem at_right (hg : 0 < g) (ht : t < 1) (a : ℝ) (h : ℝ → ℝ) (whole : Bool) :
    second whole h a g t =
      g*(weight whole (g*(1-t))*(h (a+g*t)-(a+g))^2*bell (g*(t-1))) := by
  have he : a+g+g*(t-1)=a+g*t := by ring
  cases whole
  · simp only [second,weight,Bool.false_eq_true,if_false]
    rw [fromRight,transport,indicator_of_mem (mem_Iio.mpr
      (mul_neg_of_pos_of_neg hg (sub_neg.mpr ht))),Low.account,he]
    have hn : ladder (g*(t-1))=ladder (g*(1-t)) := by
      rw [show g*(t-1) = -(g*(1-t)) by ring]
      simp only [ladder,abs_neg]
    rw [hn]
  simp only [second,if_true,fromFull,transport,he,weight,one_mul,sub_sq_comm (a+g)]

theorem half_box (hg : 0 < g) (ht : t ∈ Ioo (0:ℝ) 1) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (a : ℝ) (h : ℝ → ℝ) (whole : Bool) :
    bill whole g m n t ≤ m*fromLeft h a g t+n*second whole h a g t := by
  let H := h (a+g*t)
  have hh := costs
    (mul_nonneg (mul_nonneg hm (ladder_pos (g*t)).1.le) (bell_plus (g*t)).le)
    (mul_nonneg (mul_nonneg hn (weight_pos whole (g*(1-t))).le) (bell_plus (g*(t-1))).le)
    (H-a) (H-(a+g))
  rw [show H-(a+g)-(H-a) = -g by ring,neg_sq] at hh
  rw [at_left hg ht.1,at_right hg ht.2,bill,core]
  unfold H at hh
  linarith only [mul_le_mul_of_nonneg_left hh hg.le]

end Wits.Gaussian.Local.Charge
