/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14OuterGapLiftRaw_M

@[expose] public section

/-! ### V14OuterGapCrossRaw -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

namespace Cross

def deficit (R L B j : ℕ) := 160000 + B^2 - ((2*R+L)*L/25+2*B*j)
def score (R L B j : ℕ) := 2950 * B * ar (deficit R L B j)
def force (R L A B j : ℕ) :=
  let q := score R L B j
  (A-50)*q*unit / (100*((A-50)*unit+q))
def term (R L A B j k : ℕ) :=
  let t := force R L A B j
  if 100*unit ≤ j*t then
    k * (3989 * ar ((j+k)^2) * t * t / (1000000 * unit^2)) else 0
def costSum (R L A B c k n : ℕ) :=
  ∑ i ∈ Finset.range n, term R L A B (c+i*k) k
def delta (A B D U : ℕ) := max (A+D-U) (U-(D+B))
def valid (R D M A B L U c k n : ℕ) : Bool :=
  350 ≤ A && A ≤ B && D ≤ L && L ≤ U && 0 < n && c+(n-1)*k+60 ≤ A &&
  (220000+100*M+4*(U-D)^2)*unit <
    1000000*costSum R L A B c k n + 4*(delta A B D U)^2*unit

inductive Tree where
  | leaf (c k n : ℕ)
  | splitA (m : ℕ) (p q : Tree)
  | splitL (m : ℕ) (p q : Tree)

def verify (R D M A B L U : ℕ) : Tree → Bool
  | .leaf c k n => valid R D M A B L U c k n
  | .splitA m p q => verify R D M A m L U p && verify R D M m B L U q
  | .splitL m p q => verify R D M A B L m p && verify R D M A B m U q

end Cross

end Gap

end Wits.Gaussian.V14.Outer
end
end

/-! ### V14OuterGapKernel -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

variable {u j g G z : ℝ}

theorem suffix (hj : j ≤ 0) (hu : 0 ≤ u) (hz : 1 ≤ z*u) :
    -u ≤ (j-u)*likelihood j z := by
  have he : u-j ≤ u*Real.exp (-(j*z-j^2/2)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hu)
    linarith only [mul_le_mul_of_nonpos_left hz hj,mul_nonneg hu (sq_nonneg j)]
  unfold likelihood
  rw [Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at he
  linarith only [he]

theorem middle_gain (hj : g ≤ j) (hh : j ≤ G) (hg : 4.2 ≤ g)
    (hG : 7.30 ≤ G) (hz : z ≤ 4.25) : gain G z ≤ gain j z := by
  have h₁ : 1 ≤ j*((G+j)/2-z) := by
    have he : 1.5 ≤ (G+j)/2-z := by linarith
    linarith only [mul_le_mul (hg.trans hj) he (by norm_num) (by linarith : 0 ≤ j)]
  have h₂ : G ≤ j*Real.exp ((G-j)*((G+j)/2-z)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith : 0 ≤ j))
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hh)]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Real.exp_pos (G*z-G^2/2)).le
  rw [mul_assoc,←Real.exp_add,show (G-j)*((G+j)/2-z)+(G*z-G^2/2)=j*z-j^2/2 by ring] at h₃
  exact h₃

theorem middle (hj : g ≤ j) (hh : j ≤ G) (hg : 4.2 ≤ g)
    (hG : 7.30 ≤ G) (hz : z ≤ 4.25) (hu : 0 ≤ u) (h₁ : u ≤ g) :
    (g-u)*gain G z ≤ g * ((j-u)*likelihood j z) := by
  apply (mul_le_mul_of_nonneg_left (middle_gain hj hh hg hG hz) (sub_nonneg.mpr h₁)).trans
  unfold gain
  rw [←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left hj hu]

theorem factor (u v z : ℝ) :
    W (v-z) u = likelihood (v-u) z * Real.exp (-z^2/2) := by
  unfold W likelihood
  rw [←Real.exp_add];congr 1;ring

end Gap

end Wits.Gaussian.V14.Outer
end
end
