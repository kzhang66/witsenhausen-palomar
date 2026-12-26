/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeSixClassicalInputs

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer Central
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

private theorem sin_factor (n : ℕ) (x : ℝ) : |Real.sin (n*x)| ≤ n*|Real.sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add,add_mul,one_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

private theorem cos_pair (x y : ℝ) :
    |Real.cos x - Real.cos y| = 2*|Real.sin ((x+y)/2)| * |Real.sin ((x-y)/2)| := by
  have h : Real.cos x - Real.cos y = -2*Real.sin ((x+y)/2)*Real.sin ((x-y)/2) := by
    have h₁ := Real.cos_add ((x+y)/2) ((x-y)/2)
    have h₂ := Real.cos_sub ((x+y)/2) ((x-y)/2)
    rw [show (x+y)/2+(x-y)/2 = x by ring] at h₁
    rw [show (x+y)/2-(x-y)/2 = y by ring] at h₂
    linarith
  rw [h,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem cheb_basis (n : ℕ) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    |Real.cos (n*Real.arccos x)-Real.cos (n*Real.arccos y)| ≤ (n:ℝ)^2*|x-y| := by
  let u := Real.arccos x
  let v := Real.arccos y
  have he : |x-y| = 2*|Real.sin ((u+v)/2)| * |Real.sin ((u-v)/2)| := by
    simpa only [u,v,Real.cos_arccos hx.1 hx.2,Real.cos_arccos hy.1 hy.2] using cos_pair u v
  change |Real.cos (n*u)-Real.cos (n*v)| ≤ _
  rw [cos_pair,he,← mul_add,← mul_sub,mul_div_assoc,mul_div_assoc]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (sin_factor n ((u+v)/2)) (by norm_num : (0:ℝ) ≤ 2))
    (sin_factor n ((u-v)/2)) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

def charge : ℕ → List ℝ → ℝ
| _, [] => 0
| j, a::as => |a| * (j:ℝ)^2 + charge (j+1) as

theorem cheb_change (cs : List ℝ) (n : ℕ) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    |cheb n cs x-cheb n cs y| ≤ charge n cs * |x-y| := by
  induction cs generalizing n with
  | nil => simp [cheb,charge]
  | cons a cs ih =>
    rw [cheb,cheb,charge,add_mul,add_sub_add_comm,←mul_sub, mul_assoc]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (cheb_basis n hx hy) (abs_nonneg _)) (ih _)

def safePiece (c : Piece) :=
  c.1 < c.2.1 ∧ size c.2.2 ≤ 46 ∧ 2*charge 0 c.2.2 ≤ 0.04*(c.2.1-c.1)

theorem branch_change {c : Piece} (hc : safePiece c)
    (hx : x ∈ Icc c.1 c.2.1) (hy : y ∈ Icc c.1 c.2.1) :
    |branch c x - branch c y| ≤ 0.04 * |x-y| := by
  have hp := sub_pos.mpr hc.1
  have hh (w : ℝ) (hw : w ∈ Icc c.1 c.2.1) :
      (2*w-c.1-c.2.1)/(c.2.1-c.1) ∈ Icc (-1:ℝ) 1 := by
    rw [mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith [hw.1,hw.2]
  apply (cheb_change c.2.2 0 (hh x hx) (hh y hy)).trans
  rw [←sub_div,show 2*x-c.1-c.2.1-(2*y-c.1-c.2.1)=2*(x-y) by ring,
    abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2),←mul_div_assoc,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hc.2.2 (abs_nonneg (x-y))]

end Wits.Gaussian.V14.ClassicalBounds
