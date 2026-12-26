/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFuture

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

def classifier (d n y : ℝ) := n*likelihood d y/(1+n*likelihood d y)

theorem classifier_props (hn : 0 < n) (d : ℝ) :
    Continuous (classifier d n) ∧ ∀ y, classifier d n y ∈ Icc (0:ℝ) 1 := by
  have hl (y : ℝ) : 0 < n*likelihood d y := mul_pos hn (Real.exp_pos _)
  constructor
  · unfold classifier
    exact Continuous.div (by unfold likelihood;fun_prop) (by unfold likelihood;fun_prop)
      (fun y => by have := hl y;positivity)
  intro y
  have := hl y
  unfold classifier
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem classifier_mono (hn : 0 < n) (hd : 0 ≤ d) : Monotone (classifier d n) := by
  intro x y h
  have hh := mul_le_mul_of_nonneg_left h hd
  have hx : 0 < likelihood d x := Real.exp_pos _
  have hy : 0 < likelihood d y := Real.exp_pos _
  have hs : likelihood d x ≤ likelihood d y := Real.exp_le_exp.mpr (by linarith)
  unfold classifier
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left hs hn.le]

theorem class_mean (hn : 0 < n) (d y : ℝ) :
    classifier d n y = mean (φ 0 y) (n*φ d y) 0 1 := by
  have hu : φ d y = likelihood d y*φ 0 y := (tilt_pdf d y).symm
  have hp := phi_pos 0 y
  have hx : 0 < likelihood d y := Real.exp_pos _
  rw [hu,classifier,mean]
  field_simp
  ring

def binaryCost (f : ℝ → ℝ) (d n : ℝ) :=
  (∫ z, f z^2 ∂noise)+n*(∫ z, (1-f (d+z))^2 ∂noise)

theorem class_int (hf : Continuous f) (hb : ∀ y, f y ∈ Icc (0:ℝ) 1) (d : ℝ) :
    Integrable (fun z => f z^2) noise ∧ Integrable (fun z => (1-f (d+z))^2) noise := by
  have h1 (z : ℝ) := hb (d+z)
  constructor
  · refine (integrable_const (μ := noise) (1:ℝ)).mono' (by apply Continuous.aestronglyMeasurable;fun_prop) (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [(hb z).1,(hb z).2]
  refine (integrable_const (μ := noise) (1:ℝ)).mono' (by apply Continuous.aestronglyMeasurable;fun_prop) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith [(h1 z).1,(h1 z).2]

theorem binary_int (hf : Continuous f) (hb : ∀ y, f y ∈ Icc (0:ℝ) 1) (d n : ℝ) :
    let g := fun y => φ 0 y*(f y-0)^2+(n*φ d y)*(1-f y)^2
    Integrable g ∧ (∫ y, g y)=binaryCost f d n := by
  obtain ⟨h1,h2⟩ := class_int hf hb d
  have hm : Measurable (fun y => (1-f y)^2) := by fun_prop
  have hi := (Resolution.unit_pdf _).1.mp h1
  have hj := ((Transfer.shift_iff d hm).mp h2).const_mul n
  have he : (fun y => φ 0 y*(f y-0)^2+(n*φ d y)*(1-f y)^2) = fun y =>
      f y^2*TableBound.bell y+n*((1-f y)^2*gaussianPDFReal d 1 y) := by
    ext y
    change φ 0 y*(f y-0)^2+(n*φ d y)*(1-f y)^2 =
      f y^2*φ 0 y+n*((1-f y)^2*φ d y)
    ring
  dsimp only
  rw [he,binaryCost,(Resolution.unit_pdf _).2,Transfer.shift d hm]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,integral_const_mul]

end Wits.Gaussian.Local.Low
