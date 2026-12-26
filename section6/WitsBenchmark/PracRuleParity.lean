/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleInf

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem parity_basis (z : ℂ) (n : ℕ) :
    chebT n (-z) = (-1:ℂ)^n * chebT n z := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebT]
  | one => simp [chebT]
  | more n h1 h2 =>
    rw [chebT,chebT,h1,h2,pow_succ,pow_succ,pow_succ]
    ring

theorem flip_poly (us : List ℝ) (n : ℕ) (z : ℂ) :
    complexPoly n (flipCoeff n us) z = -complexPoly n us (-z) := by
  induction us generalizing n with
  | nil => simp [complexPoly,flipCoeff]
  | cons u us ih =>
    rw [flipCoeff,complexPoly,complexPoly,ih,parity_basis]
    push_cast
    rw [pow_succ]
    ring

theorem flip_real (us : List ℝ) (n : ℕ) (hx : x ∈ Icc (-1:ℝ) 1) :
    cheb n (flipCoeff n us) x = -cheb n us (-x) := by
  have hn : -x ∈ Icc (-1:ℝ) 1 := by constructor <;> linarith [hx.1,hx.2]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg,← poly_real hx,← poly_real hn,Complex.ofReal_neg,flip_poly]

theorem inside_param {c : Piece} (hc : ValidCell c) (hx : x ∈ Icc c.1 c.2.1) :
    (2*x-c.1-c.2.1)/(c.2.1-c.1) ∈ Icc (-1:ℝ) 1 := by
  have ht := hc.2.1
  unfold half at ht
  have hp : 0 < c.2.1-c.1 := by linarith
  rw [mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith [hx.1,hx.2]

theorem mirror_branch {c : Piece} (hc : ValidCell c) (hx : x ∈ Icc c.1 c.2.1) :
    branch (negative c) (-x) = -branch c x := by
  have hs := inside_param hc hx
  simp only [branch,negative]
  rw [show (2*(-x)- -c.2.1 - -c.1)/(-c.1- -c.2.1) =
      -((2*x-c.1-c.2.1)/(c.2.1-c.1)) by ring]
  rw [flip_real _ _ (by constructor <;> linarith only [hs.1,hs.2]),neg_neg]

end Wits.Gaussian.Reference.Rule
