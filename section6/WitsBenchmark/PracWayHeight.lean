/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracWayComplete
public import Wits.TracePosterior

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

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

open Trace
def heightScore (c z v : ℝ) := (v-c)*likelihood v z

theorem height_score (u z c w : ℝ) :
    heightScore c z (w-u) = -term u z (-c) w := by
  rw [heightScore,likelihood,term_exp]
  rw [show -(u-w)*z-(u-w)^2/2 = (w-u)*z-(w-u)^2/2 by ring]
  ring

theorem score_int {ν : Measure ℝ} [IsProbabilityMeasure ν] (hm : Measurable T) (u z c : ℝ) :
    Integrable (fun x => heightScore c z (T x-u)) ν := by
  simp_rw [height_score]
  exact (term_formula hm _ _ _).1.neg

theorem eq_S4_6 (ht : T ∈ p.canonical) (hc : 0 ≤ c) (hL : ∀ x < r, T x ≤ u)
    (hh : (∫ x, heightScore c z (T x-u) ∂ProbabilityTheory.cond p.source (Ioi r)) ≤ 0) :
    p.fit T (u+z)-u ≤ c := by
  have hm := ht.1.sig
  have ha : p.source (Iic r) ≠ 0 := by
    intro h
    have h' := gaussianReal_absolutelyContinuous' 0 p.Vpos (measure_mono_null Iio_subset_Iic_self h)
    simp at h'
  have hb : p.source (Iic r)ᶜ ≠ 0 := by
    rw [compl_Iic]
    intro h
    have h' := gaussianReal_absolutelyContinuous' 0 p.Vpos h
    simp at h'
  letI := cond_isProbabilityMeasure ha
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hp : 0 ≤ ∫ x, term u z (-c) (T x) ∂ProbabilityTheory.cond p.source (Iic r) := by
    apply integral_nonneg_of_ae
    have hn : ∀ᵐ x ∂p.source, x ≠ r := by simp [ae_iff]
    filter_upwards [ae_cond_mem measurableSet_Iic,hn.filter_mono cond_absolutelyContinuous.ae_le]
      with x hx he
    rw [term_exp]
    exact mul_nonneg (by linarith only [hc,hL x (lt_of_le_of_ne hx he)]) (Real.exp_pos _).le
  simp_rw [height_score] at hh
  rw [integral_neg,neg_nonpos] at hh
  have hq : 0 ≤ ∫ x, term u z (-c) (T x) ∂p.source := by
    rw [split_avg measurableSet_Iic ha hb (term_formula hm _ _ _).1,compl_Iic]
    exact add_nonneg (mul_nonneg measureReal_nonneg hp) (mul_nonneg measureReal_nonneg hh)
  rw [(term_formula hm u z (-c)).2] at hq
  rw [le_div_iff₀ (Wpos z 0),zero_mul] at hq
  have h1 := nonneg_of_mul_nonneg_left hq (Zpos _ _)
  change post (p.source.map T) (u+z)-u ≤ c
  linarith only [h1]

end Wits.Gaussian.Local.Low
