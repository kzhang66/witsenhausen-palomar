/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracWayBarrier
public import WitsBenchmark.PracWayTail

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
theorem eq_S4_20 (ht : T ∈ p.canonical)
    (hj : 4.2 ≤ T r-leftSignal T r) (hr : R (p.fit T) (T r) ≤ 0.24)
    (ha : T r ≤ a) (hw : a-T r ≤ 0.46) (hy : -1.45 ≤ y) :
    -0.46-4.2/(1+1.30*exp (4.2*(y+1.45))) ≤ p.fit T (a+y)-a := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  let H := fun w => p.fit T (T r+w)-T r
  have hs := empty_of_jump (mono_choice p.Kpos (Remote.canonical_policy ht).opt) hj
  have hm : Monotone (p.fit T) := post_mono _
  have h1 : Monotone H := fun _ _ h =>
    sub_le_sub (hm (add_le_add le_rfl h)) le_rfl
  have h2 : Differentiable ℝ H := by
    intro z
    have h3 : DifferentiableAt ℝ (p.fit T) (T r+z) :=
      (posterior_variance _ _).differentiableAt
    exact ((h3.comp z ((differentiableAt_id (x:=z)).const_add (T r))).sub_const (T r))
  have h4 := trace_noise (post_cont _) hm (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv hr
  have h5 := ratio_after_gap (g:=4.2) (q:=1.30) h1 h2
    (gap_ineq ht (by norm_num) hs) (by norm_num) (by norm_num) h4 hy
  rw [sub_neg_eq_add,neg_div] at h5
  have h6 := hm (add_le_add ha (le_refl y))
  unfold H at h5
  linarith only [h5,h6,hw]

end Wits.Gaussian.Local.Low
