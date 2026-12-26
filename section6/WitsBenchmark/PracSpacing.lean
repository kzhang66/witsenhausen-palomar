/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCos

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

theorem reach_cos (hd : 0 ≤ d) (hu : d ≤ reach) : 0 ≤ cos (freq*d) := by
  have h1 := mul_nonneg freq_pos.le hd
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],
    (mul_le_mul_of_nonneg_left hu freq_pos.le).trans reach_eq.le⟩

theorem Forced.noPeak (hf : Forced f) (ha : 0.35 ≤ f a) (he : e^2 = 1)
    (ht : deriv f a = 0) (hd : 0 ≤ d) (hu : d ≤ reach) : 0.35 ≤ f (a+e*d) := by
  linarith only [(hf.cosine ht he hd hu).1,
    mul_nonneg (sub_nonneg.mpr ha) (reach_cos hd hu)]

theorem Forced.short (hf : Forced f) (hx : f x < 0.35) (hy : f y < 0.35)
    (hd : y-x ≤ 2*reach) : Icc x y ⊆ low f := by
  rintro z hz
  change f z < 0.35
  by_contra! ha
  obtain ⟨b,hb,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨z,hz⟩ hf.diff.continuous.continuousOn
  have hb' : 0.35 ≤ f b := ha.trans (hmax hz)
  have h1 := hb.1.lt_of_ne (fun h => (not_lt.mpr hb') (h ▸ hx))
  have h2 := hb.2.lt_of_ne (fun h => (not_lt.mpr hb') (h.symm ▸ hy))
  have ht := (hmax.isLocalMax (Icc_mem_nhds h1 h2)).deriv_eq_zero
  by_cases h : b-x ≤ reach
  · have hh := hf.noPeak hb' (by norm_num : (-1:ℝ)^2=1) ht (sub_nonneg.mpr h1.le) h
    rw [show b+-1*(b-x) = x by ring] at hh
    exact (not_lt.mpr hh) hx
  have hh := hf.noPeak hb' (by norm_num : (1:ℝ)^2=1) ht (sub_nonneg.mpr h2.le) (by linarith)
  rw [show b+1*(y-b)=y by ring] at hh
  exact (not_lt.mpr hh) hy

theorem Forced.close (hf : Forced f) (hx : f x < 0.35) (hy : f y < 0.35)
    (hd : |y-x| ≤ 2*reach) : y ∈ basin f x := by
  rcases le_total x y with h|h
  · exact isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.mpr h)
      (hf.short hx hy ((le_abs_self _).trans hd)) (right_mem_Icc.mpr h)
  rw [abs_sub_comm] at hd
  exact isPreconnected_Icc.subset_connectedComponentIn (right_mem_Icc.mpr h)
    (hf.short hy hx ((le_abs_self _).trans hd)) (left_mem_Icc.mpr h)

theorem Forced.poles (hf : Forced f) (a : ℝ) :
    0.7 ≤ f (a-reach)+f (a+reach) := by
  have hp := (hf.ray a (by norm_num : (1:ℝ)^2=1) reach_pos.le (le_refl _)).1
  have hn := (hf.ray a (by norm_num : (-1:ℝ)^2=1) reach_pos.le (le_refl _)).1
  rw [reach_eq,Real.cos_pi_div_two,one_mul reach] at hp
  rw [reach_eq,Real.cos_pi_div_two,neg_one_mul reach,← sub_eq_add_neg] at hn
  apply le_of_mul_le_mul_left _ freq_pos
  linarith only [hp,hn]

end Wits.Gaussian.Local.Low
