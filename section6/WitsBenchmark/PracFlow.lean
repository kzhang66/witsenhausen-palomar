/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracODE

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

def freq := sqrt (2/0.765)
def reach := π/2/freq
theorem freq_pos : 0 < freq := by unfold freq;positivity
theorem freq_sq : freq^2 = 2/0.765 := Real.sq_sqrt (by norm_num)
theorem reach_eq : freq*reach = π/2 := by unfold reach;have := freq_pos;field_simp
theorem reach_bounds : 0.971 < reach ∧ reach < 0.972 := by
  have h1 : 1.6168 < freq := by nlinarith [freq_sq,freq_pos]
  have h2 : freq < 1.617 := by nlinarith [freq_sq]
  rw [reach,lt_div_iff₀ freq_pos,div_lt_iff₀ freq_pos]
  constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]
theorem reach_pos : 0 < reach := by linarith [reach_bounds.1]

structure Forced (f : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ f
  diff₂ : Differentiable ℝ (deriv f)
  force : ∀ a, 0 < deriv (deriv f) a + freq^2*(f a-0.35)

theorem forced (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) : Forced (R h) := by
  refine ⟨fun x => (risk_derivative hc hb hg x).differentiableAt,
    fun x => (risk_second hc hb hg x).differentiableAt,fun x => ?_⟩
  rw [freq_sq]
  have hh := ode hc hm hb hg x
  norm_num at hh ⊢
  linarith only [hh]

theorem actual (ht : T ∈ p.canonical) : Forced (R (p.fit T)) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  exact forced (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv

def path (f : ℝ → ℝ) (a e x : ℝ) := f (a+e*x)

theorem path_deriv (hf : Differentiable ℝ f) (a e x : ℝ) :
    deriv (path f a e) x = e*deriv f (a+e*x) := by
  have hd := ((hasDerivAt_id' x).const_mul e).const_add a
  have he := (hf _).hasDerivAt.comp x hd
  rw [mul_one,mul_comm] at he
  exact he.deriv

theorem Forced.turn (hf : Forced f) (a : ℝ) (he : e^2 = 1) :
    Forced (path f a e) := by
  have hh : deriv (path f a e) = fun x => e*deriv f (a+e*x) := funext (path_deriv hf.diff a e)
  have h1 := hf.diff
  have h2 := hf.diff₂
  have hd (x : ℝ) : HasDerivAt (deriv (path f a e)) (deriv (deriv f) (a+e*x)) x := by
    rw [hh]
    refine HasDerivAt.congr_deriv ((((h2 _).hasDerivAt.comp x (((hasDerivAt_id' x).const_mul e).const_add a)).const_mul e)) (Eq.symm ?_)
    rw [mul_one]
    linear_combination -deriv (deriv f) (a+e*x)*he
  refine ⟨by unfold path;fun_prop,fun x => (hd x).differentiableAt,fun x => ?_⟩
  rw [(hd x).deriv]
  exact hf.force _

end Wits.Gaussian.Local.Low
