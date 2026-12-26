/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFlux
public import Mathlib.MeasureTheory.Order.Group.Lattice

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

def ladder (z : ℝ) := if |z|<2 then (0.1:ℝ) else if |z|<2.25 then 0.27 else
    if |z|<2.4 then 0.52 else if |z|<2.6 then 0.76 else if |z|<2.8 then 0.95 else 1

def excess (f : ℝ → ℝ) (z : ℝ) := f z +
    6.3*(Iic 2).indicator f z +
    1.8*(Iic 2.25).indicator f z +
    0.6*(Iic 2.4).indicator f z +
    0.27*(Iic 2.6).indicator f z +
    0.06*(Iic 2.8).indicator f z

theorem excess_int (hi : Integrable f) : Integrable (excess f) :=
  (((((hi.add ((hi.indicator (measurableSet_Iic (a := 2))).const_mul 6.3)).add ((hi.indicator (measurableSet_Iic (a := 2.25))).const_mul 1.8)).add ((hi.indicator (measurableSet_Iic (a := 2.4))).const_mul 0.6)).add ((hi.indicator (measurableSet_Iic (a := 2.6))).const_mul 0.27)).add ((hi.indicator (measurableSet_Iic (a := 2.8))).const_mul 0.06))

theorem ladder_pos (z : ℝ) : 0 < ladder z ∧ ladder z ≤ 1 := by
  unfold ladder
  split_ifs <;> norm_num

theorem ladder_meas : Measurable ladder := by
  unfold ladder
  repeat' first | exact measurable_const | apply Measurable.ite (measurableSet_lt measurable_id.abs measurable_const)

theorem excess_bound (hn : 0 ≤ f z) (hz : 0 < z) :
    f z / ladder z ≤ excess f z := by
  unfold excess ladder
  rw [abs_of_pos hz]
  have h0 : 0 ≤ (Iic 2).indicator f z := by
    by_cases h : z ∈ Iic (2:ℝ) <;> simp [h,hn]
  have h1 : 0 ≤ (Iic 2.25).indicator f z := by
    by_cases h : z ∈ Iic (2.25:ℝ) <;> simp [h,hn]
  have h2 : 0 ≤ (Iic 2.4).indicator f z := by
    by_cases h : z ∈ Iic (2.4:ℝ) <;> simp [h,hn]
  have h3 : 0 ≤ (Iic 2.6).indicator f z := by
    by_cases h : z ∈ Iic (2.6:ℝ) <;> simp [h,hn]
  have h4 : 0 ≤ (Iic 2.8).indicator f z := by
    by_cases h : z ∈ Iic (2.8:ℝ) <;> simp [h,hn]
  split_ifs with b0 b1 b2 b3 b4
  · rw [indicator_of_mem (mem_Iic.mpr (by linarith only [b0] : z ≤ 2)),indicator_of_mem (mem_Iic.mpr (by linarith only [b0] : z ≤ 2.25)),indicator_of_mem (mem_Iic.mpr (by linarith only [b0] : z ≤ 2.4)),indicator_of_mem (mem_Iic.mpr (by linarith only [b0] : z ≤ 2.6)),indicator_of_mem (mem_Iic.mpr (by linarith only [b0] : z ≤ 2.8))]
    norm_num
    linarith
  · rw [indicator_of_mem (mem_Iic.mpr (by linarith only [b1] : z ≤ 2.25)),indicator_of_mem (mem_Iic.mpr (by linarith only [b1] : z ≤ 2.4)),indicator_of_mem (mem_Iic.mpr (by linarith only [b1] : z ≤ 2.6)),indicator_of_mem (mem_Iic.mpr (by linarith only [b1] : z ≤ 2.8))]
    norm_num
    linarith
  · rw [indicator_of_mem (mem_Iic.mpr (by linarith only [b2] : z ≤ 2.4)),indicator_of_mem (mem_Iic.mpr (by linarith only [b2] : z ≤ 2.6)),indicator_of_mem (mem_Iic.mpr (by linarith only [b2] : z ≤ 2.8))]
    norm_num
    linarith
  · rw [indicator_of_mem (mem_Iic.mpr (by linarith only [b3] : z ≤ 2.6)),indicator_of_mem (mem_Iic.mpr (by linarith only [b3] : z ≤ 2.8))]
    norm_num
    linarith
  · rw [indicator_of_mem (mem_Iic.mpr (by linarith only [b4] : z ≤ 2.8))]
    norm_num
    linarith
  linarith

def account (h : ℝ → ℝ) (a z : ℝ) := ladder z*(h (a+z)-a)^2
def balance (h : ℝ → ℝ) (a : ℝ) := ∫ z, account h a z ∂noise
def rightPart (h : ℝ → ℝ) (a : ℝ) := ∫ z in Ioi 0, account h a z ∂noise
def leftPart (h : ℝ → ℝ) (a : ℝ) := ∫ z in Iio 0, account h a z ∂noise

theorem excess_sum (hi : Integrable f) :
    (∫ z, excess f z) = (∫ z, f z) +
      6.3*(∫ z, (Iic 2).indicator f z) +
      1.8*(∫ z, (Iic 2.25).indicator f z) +
      0.6*(∫ z, (Iic 2.4).indicator f z) +
      0.27*(∫ z, (Iic 2.6).indicator f z) +
      0.06*(∫ z, (Iic 2.8).indicator f z) := by
  have h0 := (hi.indicator (measurableSet_Iic (a := 2))).const_mul 6.3
  have h1 := (hi.indicator (measurableSet_Iic (a := 2.25))).const_mul 1.8
  have h2 := (hi.indicator (measurableSet_Iic (a := 2.4))).const_mul 0.6
  have h3 := (hi.indicator (measurableSet_Iic (a := 2.6))).const_mul 0.27
  have h4 := (hi.indicator (measurableSet_Iic (a := 2.8))).const_mul 0.06
  unfold excess
  erw [integral_add ((((hi.add h0).add h1).add h2).add h3) h4,
      integral_add (((hi.add h0).add h1).add h2) h3,
      integral_add ((hi.add h0).add h1) h2,
      integral_add (hi.add h0) h1,
      integral_add hi h0,
      integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul]

end Wits.Gaussian.Local.Low
