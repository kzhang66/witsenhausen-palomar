/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTraceSine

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
theorem basic_center (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a) :
    Opt 0.04 (R (p.fit T)) a a := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  obtain ⟨v,hv⟩ := last_exists (by norm_num : (0:ℝ) < 0.04) (actual ht).diff.continuous
    (R_nn (p.fit T)) a
  exact wins_every (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv ha hv.1 ▸ hv.1

theorem start_analytic (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hr : R (p.fit T) a ≤ 0.22) (hx : x ∈ Icc (0:ℝ) 1.21) :
    let f := R (p.fit T)
    let F := inverseBranch f a
    OneSide f a (a+x) ∧ Opt 0.04 f (a+x) (F (a+x)) ∧
      AnalyticAt ℝ F (a+x) ∧ 0 < deriv F (a+x) ∧ deriv F (a+x) < 0.30 ∧
      ∀ u, Opt 0.04 f (a+x) u → 0 ≤ u-a ∧ u-a ≤ 0.20*x := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hf := actual ht
  have hdist : |a+x-a| ≤ 1.21 := by rw [add_sub_cancel_left,abs_of_nonneg hx.1];exact hx.2
  have hv (u : ℝ) (ho : Opt 0.04 (R (p.fit T)) (a+x) u) :=
    trace_start (post_cont _) (post_mono _) (by have := p.hs;positivity)
      (Remote.canonical_policy ht).recv ha hr hdist ho
  obtain ⟨v,hv'⟩ := last_exists (by norm_num : (0:ℝ) < 0.04) hf.diff.continuous
    (R_nn (p.fit T)) (a+x)
  have ho := hv'.1
  obtain ⟨h0,han,hp,he⟩ := physical_branch ht (hv v ho).1 ho
  refine ⟨one_of_all hf ⟨v,ho⟩ (fun w hw => (hv w hw).1),by rwa [h0],han,hp,?_,?_⟩
  · have hd := hf.force v
    rw [freq_sq] at hd
    norm_num at hd
    have hq : R (p.fit T) v ≤ 0.278564 := (hv v ho).2.2
    have hh : 0.1867 < deriv (deriv (R (p.fit T))) v := by
      linarith only [hd,hq]
    linarith only [hp,he,mul_lt_mul_of_pos_right hh hp]
  intro u hu
  have h1 : 0 ≤ u-a := by
    rcases hx.1.eq_or_lt with hx0|hx0
    · rw [← hx0,add_zero] at hu
      have hh := wins_every (post_cont _) (post_mono _) (by have := p.hs;positivity)
        (Remote.canonical_policy ht).recv ha hu
      exact sub_nonneg.mpr hh.ge
    exact sub_nonneg.mpr (ordered (by norm_num) (lt_add_of_pos_right _ hx0) (basic_center ht ha) hu)
  have hd := hf.radius ha (hv u hu).1
  rw [abs_of_nonneg h1] at hd
  exact ⟨h1,start_displacement hf ha hr (by rwa [add_sub_cancel]) h1 hd.le hx.2⟩

end Wits.Gaussian.Local.Low
