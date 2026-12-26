/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBinary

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

theorem overlap_exact (hn : 0 < n) (d : ℝ) :
    overlap d n = binaryCost (classifier d n) d n := by
  obtain ⟨hc,hb⟩ := classifier_props hn d
  rw [← (binary_int hc hb d n).2]
  apply integral_congr_ae
  filter_upwards with y
  have hh := square _ _ 0 1 (classifier d n y) (phi_pos 0 y) (mul_pos hn (phi_pos d y)).le
  simpa only [← class_mean hn,sub_self,sub_zero,one_pow,zero_pow (by decide : 2 ≠ 0),
    mul_one,mul_zero,add_zero] using hh.symm

theorem overlap_best (hn : 0 < n) (d : ℝ)
    (hf : Continuous f) (hb : ∀ y, f y ∈ Icc (0:ℝ) 1) : overlap d n ≤ binaryCost f d n := by
  rw [← (binary_int hf hb d n).2]
  refine integral_mono_of_nonneg (.of_forall fun y => ?_) (binary_int hf hb d n).1 ?_
  · have h1 := phi_pos d y
    have h2 := phi_pos 0 y
    unfold harm
    positivity
  filter_upwards with y
  have h1 := phi_pos 0 y
  have h2 := mul_pos hn (phi_pos d y)
  rw [square _ _ _ _ _ h1 h2.le,sub_zero,one_pow,mul_one]
  exact le_add_of_nonneg_right (mul_nonneg (add_pos h1 h2).le (sq_nonneg _))

theorem overlap_decreases (hn : 0 < n) (ha : 0 ≤ a) (hab : a ≤ b) :
    overlap b n ≤ overlap a n := by
  obtain ⟨hc,hb⟩ := classifier_props hn a
  refine le_trans (overlap_best hn b hc hb) ?_
  rw [overlap_exact hn a,binaryCost,binaryCost]
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_left _ hn.le
  apply integral_mono (class_int hc hb b).2 (class_int hc hb a).2
  intro z
  exact pow_le_pow_left₀ (sub_nonneg.mpr (hb (b+z)).2)
    (sub_le_sub_left (classifier_mono hn ha (add_le_add hab (le_refl z))) _) 2

end Wits.Gaussian.Local.Low
