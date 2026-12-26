/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracOuter
public import WitsBenchmark.PracIntervals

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

def target (W s : ℝ) := min (0.45 : ℝ) (poly W (min s 3.45))

theorem target_le (hw : W ≤ 0.16) (hs : 0 ≤ s) :
    target W s ≤ 0.16 + 0.038905*s^2 := by
  apply le_trans (min_le_right _ _)
  have h1 := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 1+0.003*(min s 3.45)^2)
  have h2 := pow_le_pow_left₀ (le_min hs (by norm_num)) (min_le_left s 3.45) 2
  unfold poly
  linarith only [h1,h2,sq_nonneg ((min s 3.45)^2)]

theorem corner (hs : 0 ≤ s) (hu : d ≤ D) (h1 : 0.972 ≤ D) (h2 : D ≤ 1.6)
    (hw : W ≤ 0.16) (hr : 0.45-0.04*(2.729-D)^2 ≤ H) :
    target W s ≤ H+0.04*(s-d)^2 := by
  by_cases ht : 2.729 ≤ s
  · apply le_trans (min_le_left _ _)
    linarith only [hr,pow_le_pow_left₀ (by linarith : 0 ≤ 2.729-D)
      (by linarith : 2.729-D ≤ s-d) 2]
  apply le_trans (target_le hw hs)
  by_cases h : s ≤ D
  · linarith only [hr,sq_nonneg (s-d),pow_le_pow_left₀ hs (h.trans h2) 2,
      pow_le_pow_left₀ (by linarith : 0 ≤ 2.729-D) (by linarith : 2.729-D ≤ 2.729-0.972) 2]
  linarith only [hr,pow_le_pow_left₀ (by linarith : 0 ≤ s-D) (by linarith : s-D ≤ s-d) 2,
    mul_nonneg (by linarith : 0 ≤ 2.729-s) (by linarith : 0 ≤ 0.08*D-0.001095*(2.729+s))]

theorem aim (hh : target W |x-a| ≤ R h u+0.04*(|x-a|-|u-a|)^2) :
    target W |x-a| ≤ R h u+0.04*(x-u)^2 := by
  have hi := pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub (x-a) (u-a)) 2
  rw [sq_abs,sq_abs,sub_sub_sub_cancel_right] at hi
  linarith only [hh,hi]

theorem high (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : R h a ≤ 0.16) (hw : W ≤ 0.16) (hl : 0.35 ≤ R h u) (hu : |u-a| ≤ 4) (x : ℝ) :
    target W |x-a| ≤ R h u+0.04*(x-u)^2 := by
  apply aim
  by_cases h0 : |u-a| ≤ 1.146
  · exact corner (abs_nonneg _) h0 (by norm_num) (by norm_num) hw (by linarith only [hl])
  by_cases h1 : |u-a| ≤ 1.15
  · have hk := short_range hc hb hg ha short0 (by norm_num) (by norm_num) (le_of_not_ge h0) h1
    exact corner (abs_nonneg _) h1 (by norm_num) (by norm_num) hw (by linarith only [hk])
  by_cases h2 : |u-a| ≤ 1.17
  · have hk := short_range hc hb hg ha short1 (by norm_num) (by norm_num) (le_of_not_ge h1) h2
    exact corner (abs_nonneg _) h2 (by norm_num) (by norm_num) hw (by linarith only [hk])
  by_cases h3 : |u-a| ≤ 1.3
  · have hk := short_range hc hb hg ha short2 (by norm_num) (by norm_num) (le_of_not_ge h2) h3
    exact corner (abs_nonneg _) h3 (by norm_num) (by norm_num) hw (by linarith only [hk])
  by_cases h4 : |u-a| ≤ 1.6
  · have hk := short_range hc hb hg ha short3 (by norm_num) (by norm_num) (le_of_not_ge h3) h4
    exact corner (abs_nonneg _) h4 (by norm_num) (by norm_num) hw (by linarith only [hk])
  apply le_trans (min_le_left _ _)
  linarith only [outer hc hb hg ha (le_of_not_ge h4) hu,sq_nonneg (|x-a|-|u-a|)]

end Wits.Gaussian.Local.Low
