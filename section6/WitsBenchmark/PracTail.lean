/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPrimitive
public import Wits.ResolutionMoment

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

open TableBound

def piece (v : ℝ → ℝ) (z : ℝ) := w z*(v z)^2-2*t*z*v z

theorem crossing : ∃ b ∈ Icc (1.7:ℝ) 2, w b*meanW=t*b := by
  obtain ⟨h1,h2⟩ := mean_bounds
  let F := fun z => w z*meanW-t*z
  have hc : Continuous F := by unfold F w;fun_prop
  have hl : F 1.7 ≤ 0 := by unfold F w t;linarith
  have hu : 0 ≤ F 2 := by unfold F w t;linarith
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc (by norm_num : (1.7:ℝ) ≤ 2)
    hc.continuousOn (show (0:ℝ) ∈ Icc (F 1.7) (F 2) from ⟨hl,hu⟩)
  exact ⟨b,hb,sub_eq_zero.mp he⟩

theorem signed_tail {b : ℝ} (hm : Monotone v) (hb : 1.7 ≤ b) (he : w b*meanW=t*b)
    (hz : c ≤ z) :
    w z*(2*meanW*v b-meanW^2) - (2*t*v b)*z ≤ piece v z := by
  have hp : 0 ≤ meanW*(z+b)/2-1 := by
    unfold c at hz
    linarith only [mul_le_mul mean_bounds.1 (show 2.8 ≤ z+b by linarith) (by norm_num)
      (by linarith [mean_bounds.1])]
  have hq : 0 ≤ (z-b)*(v z-v b) := by
    rcases le_total z b with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hm h))
    exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hm h))
  have ht : (w z*meanW-t*z)*(v z-v b) ≥ 0 := by
    rw [show w z*meanW-t*z=t*(meanW*(z+b)/2-1)*(z-b) by
      unfold w at he ⊢;linarith only [he],mul_assoc]
    exact mul_nonneg (mul_nonneg tpos.le hp) hq
  unfold piece
  linarith only [ht,mul_nonneg (wpos z).le (sq_nonneg (v z-meanW))]

theorem tail_estimate (hm : Monotone v) (hi : Integrable (piece v) noise) :
    -(t*bell c*meanW) ≤ ∫ z in Ici c, piece v z ∂noise := by
  obtain ⟨b,hb,he⟩ := crossing
  have h₁ : Integrable (fun z : ℝ => z^2-1) noise := (Transfer.noise_int 2).sub (integrable_const _)
  have hw : Integrable w noise := (integrable_const 1).add (h₁.const_mul (t/2))
  have hx : (∫ z in Ici c, w z ∂noise) = denW := by
    unfold w denW
    rw [integral_add (integrable_const _) (h₁.integrableOn.const_mul _),setIntegral_const,
      smul_eq_mul,mul_one,integral_const_mul,Resolution.tail_two,mul_assoc]
    rfl
  have hz := Remote.centered_noise.1
  have h1 := hw.mul_const (2*meanW*v b-meanW^2)
  have h2 := hz.const_mul (2*t*v b)
  refine le_trans ?_ (setIntegral_mono_on (h1.sub h2).integrableOn hi.integrableOn
    measurableSet_Ici (fun _ h => signed_tail hm hb.1 he (mem_Ici.mp h)))
  erw [integral_sub h1.integrableOn h2.integrableOn, integral_mul_const, integral_const_mul,hx,
    moment_tail]
  have h3 : meanW*denW = t*bell c := (div_mul_cancel₀ _ denWpos.ne')
  linarith only [congrArg (fun q : ℝ => q*v b) h3,congrArg (fun q : ℝ => q*meanW) h3]

end Wits.Gaussian.Local.Low
