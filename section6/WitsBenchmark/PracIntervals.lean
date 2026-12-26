/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCost_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

def End (H d : ℝ) :=
  EdgeOK 1.25 1.8 0.5945 (H+1.8*0.16) 1.22474 (d^2)

theorem short0 : End 0.3504 1.146 ∧ End 0.3504 1.15 := by
  constructor <;> apply edge_cert <;> norm_num [ex]

theorem short1 : End 0.353 1.15 ∧ End 0.353 1.17 := by
  constructor <;> apply edge_cert <;> norm_num [ex]

theorem short2 : End 0.369 1.17 ∧ End 0.369 1.3 := by
  constructor <;> apply edge_cert <;> norm_num [ex]

theorem short3 : End 0.45 1.3 ∧ End 0.45 1.6 := by
  constructor <;> apply edge_cert <;> norm_num [ex]

theorem short_range (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : R h a ≤ 0.16) (hh : End H L ∧ End H U) (hp : 0 ≤ H)
    (hn : 0 ≤ L) (hl : L ≤ |u-a|) (hu : |u-a| ≤ U) : H < R h u := by
  have h1 := pow_le_pow_left₀ hn hl 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at h1 h2
  have hs : 1.22474 ≤ sqrt (2*1.25-1) := by apply Real.le_sqrt_of_sq_le;norm_num
  have he := by_edges (a := a) (u := u) hc hb hg (by norm_num : (0:ℝ)<1.8)
    (by norm_num : (0:ℝ)<2*1.25-1) (by positivity : 0 ≤ H+1.8*0.16) hs hh.1 hh.2 h1 h2
  linarith only [ha,he]

def EqEdge (H d : ℝ) := EdgeOK 3 1 0.5 H 2.23606 (d^2)

theorem equal_edges :
    (EqEdge 0.7 1.9 ∧ EqEdge 0.7 3.55) ∧
    (EqEdge 0.51 3.55 ∧ EqEdge 0.51 4) ∧
    (EqEdge 0.32 3.55 ∧ EqEdge 0.32 4.6) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> apply edge_cert <;> norm_num [ex]

theorem equal_cost (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (h1 : EqEdge H L) (h2 : EqEdge H U) (hp : 0 ≤ H) (hn : 0 ≤ L)
    (hl : L ≤ |u-a|) (hu : |u-a| ≤ U) : H < R h a + R h u := by
  have he := pow_le_pow_left₀ hn hl 2
  have hf := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at he hf
  have hs : 2.23606 ≤ sqrt (2*3-1) := by apply Real.le_sqrt_of_sq_le;norm_num
  simpa only [one_mul] using by_edges (a := a) (u := u) hc hb hg (by norm_num : (0:ℝ)<1)
    (by norm_num : (0:ℝ)<2*3-1) hp hs h1 h2 he hf

end Wits.Gaussian.Local.Low
