/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterTieSelect

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near
variable {i j k s : ℕ} {β L c ξ M V D N ρ : ℝ}

def minEffort (i j : ℕ) :=
  0.04 * (max (max (floorD i j) (-floorD i j-0.025)) 0)^2
def maxEffort (i j : ℕ) :=
  0.04 * max ((floorD i j)^2) ((floorD i j+0.025)^2)

theorem endpoints (h : TieBox i j k q D V) :
    minEffort i j ≤ 0.04*D^2 ∧ 0.04*D^2 ≤ maxEffort i j := by
  obtain ⟨hl,hu⟩ := h.dCell
  constructor
  · have he : max (max (floorD i j) (-floorD i j-0.025)) 0 ≤ |D| :=
      max_le (max_le (hl.trans (le_abs_self _))
        (le_trans (by linarith only [hu] : -floorD i j-0.025 ≤ -D) (neg_le_abs _))) (abs_nonneg _)
    have hp := pow_le_pow_left₀ (le_max_right _ _) he 2
    rw [sq_abs] at hp
    exact mul_le_mul_of_nonneg_left hp (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases le_total D 0 with hh|hh
  · have ht := pow_le_pow_left₀ (neg_nonneg.mpr hh) (neg_le_neg hl) 2
    rw [neg_sq,neg_sq] at ht
    exact le_max_of_le_left ht
  exact le_max_of_le_right (pow_le_pow_left₀ hh hu.le 2)

def minPrice (i j k : ℕ) :=
  max (0.032*(node j)^2) (floorV k+minEffort i j)

theorem price_test (hc : Candidate T (R f) a q u)
    (h : TieBox i j k q (u-(a+q)) (R f u)) (hr : R f a ≤ ρ) :
    minPrice i j k ≤ R f u+0.04*(u-(a+q))^2 ∧
    R f u+0.04*(u-(a+q))^2 ≤ ρ+0.04*(node j+0.025)^2 ∧
    0.032*(node j)^2-maxEffort i j ≤ R f u ∧
    floorV k+minEffort i j ≤ ρ+0.04*(node j+0.025)^2 := by
  have hq : 0 ≤ node j := by unfold node; positivity
  have h₁ := pow_le_pow_left₀ hq h.qCell.1 2
  have h₂ := pow_le_pow_left₀ (hq.trans h.qCell.1) h.qCell.2.le 2
  obtain ⟨hl,hu⟩ := endpoints h
  have hh := add_le_add h.vCell.1 hl
  have hlow : 0.032*(node j)^2 ≤ R f u+0.04*(u-(a+q))^2 :=
    by linarith only [R_nn f a,h₁,hc.low]
  have hhigh := hc.high.trans (add_le_add hr (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
  exact ⟨max_le hlow hh,hhigh,by linarith only [hlow,hu],hh.trans hhigh⟩

theorem minPrice_nn (i j k : ℕ) : 0 ≤ minPrice i j k :=
  le_max_of_le_left (by positivity)

theorem price_cone (ht : T ∈ p.canonical)
    (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i j k q (u-(a+q)) (R (p.fit T) u)) :
    coneMean p (a+q) (minPrice i j k) ≤
      ∫ x, costAt p T x ∂ProbabilityTheory.cond p.source (Ioi (a+q)) := by
  apply cone_lower ht (minPrice_nn i j k)
  intro v
  have hp := (price_test hc hh le_rfl).1
  exact le_trans (by rw [row,add_comm]; exact hp) (hc.chosen v)

end Wits.Gaussian.V14.Geo.OuterTrial
