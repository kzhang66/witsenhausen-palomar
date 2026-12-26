/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTwo
public import WitsBenchmark.PracShort
public import WitsBenchmark.PracBridge_M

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

variable {b : ℝ}

theorem row_cap (ha : f a < 0.16) (hb : f b < 0.16)
    (hu : u ∈ Icc a b) (ho : Opt 0.04 f x u) :
    f u ≤ 0.16+0.04*(u-a)*(b-u) := by
  have h1 := ho a
  have h2 := ho b
  unfold row at *
  rcases le_total x ((a+b)/2) with hx|hx
  · linarith only [h1,ha,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu.1)]
  linarith only [h2,hb,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu.2)]

theorem pick_side (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16)
    (hc' : Center (R h) b) (hr' : R h b < 0.16) (hs : b-a ≤ 7.222)
    (hx : x ∈ Icc a b) (ho : Opt 0.04 (R h) x u) :
    u ∈ basin (R h) a ∨ u ∈ basin (R h) b := by
  have hu := confined hc hm hb hg ha hr hc' hr' hx ho
  have hrisk := row_cap hr hr' hu ho
  have hst := Wits.stationary ho ((forced hc hm hb hg).diff u).hasDerivAt
  have hl := sub_nonneg.mpr hu.1
  have hh := sub_nonneg.mpr hu.2
  by_cases h1 : u-a ≤ 3.2
  · have hu' : a+1*(u-a) = u := by ring
    left
    rw [← hu']
    apply (short_general hc hm hb hg ha hr (by norm_num) hl h1 ?_ ?_).1
    · rw [hu']
      linarith only [hrisk,mul_le_mul_of_nonneg_left (show b-u ≤ 8.4-(u-a) by linarith) hl]
    rw [hu']
    intro h0 h2
    have ht := ho b
    unfold row at ht
    have hy : 2*x ≤ b+u := by
      by_contra! hn
      linarith only [ht,hr',h2,mul_le_mul_of_nonneg_left hn.le hh]
    linarith only [h0,hy,hst,hs]
  by_cases h2 : b-u ≤ 3.2
  · have hu' : b+(-1)*(b-u) = u := by ring
    right
    rw [← hu']
    apply (short_general hc hm hb hg hc' hr' (by norm_num) hh h2 ?_ ?_).1
    · rw [hu']
      linarith only [hrisk,mul_le_mul_of_nonneg_left (show u-a ≤ 8.4-(b-u) by linarith) hh]
    rw [hu']
    intro h0 h3
    have ht := ho a
    unfold row at ht
    have hy : a+u ≤ 2*x := by
      by_contra! hn
      linarith only [ht,hr,h3,mul_le_mul_of_nonneg_left hn.le hl]
    linarith only [h0,hy,hst,hs]
  have hm' := two_sides hc hb hg hr hr' (le_of_not_ge h1) (le_of_not_ge h2) hs
  linarith only [hm',hrisk,sq_nonneg (2*u-a-b),
    mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 7.222+(b-a) by linarith)]

end Wits.Gaussian.Local.Low
