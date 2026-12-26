/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInverse
public import WitsBenchmark.PracUnique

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

theorem Forced.gamma_bound (hf : Forced f) (ha : Center f a) (hr : f a < 0.16)
    (he : |e|=1) (hs : s ∈ Icc (0:ℝ) 4.2) (hd : 0 ≤ d) (hu : a+e*d ∈ basin f a)
    (hs' : e*deriv f (a+e*d) ≤ 0.08*(s-d)) :
    d ≤ gamma s ∧ d ≤ 0.72 := by
  have hh := hf.radius ha hu
  rw [show a+e*d-a = e*d by ring,abs_mul,he,one_mul,abs_of_nonneg hd] at hh
  have he' : e^2=1 := by rw [← sq_abs,he,one_pow]
  have hx := (hf.cosine ha.2 he' hd hh.le).2
  have hz : 0 ≤ sin (freq*d) := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg freq_pos.le hd)
    (by linarith only [reach_eq,mul_le_mul_of_nonneg_left hh.le freq_pos.le,Real.pi_pos])
  have hx' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show 0.19 ≤ 0.35-f a by linarith) freq_pos.le) hz
  have h0 : disp d ≤ s := by
    unfold disp
    norm_num
    linarith only [hs',hx,hx']
  obtain ⟨hm,hg⟩ := gamma_spec hs
  have ht : d ≤ gamma s := by
    by_contra! hn
    exact (not_lt.mpr (h0.trans hg.ge)) (disp_mono
      ⟨hm.1,by linarith [hm.2]⟩ ⟨hd,(hh.trans reach_bounds.2).le⟩ hn)
  exact ⟨ht,ht.trans hm.2⟩

theorem move_bound (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16)
    (he : |e|=1) (hs : s ∈ Icc (0:ℝ) 4.2)
    (ho : Opt 0.04 (R h) (a+e*s) (a+e*d)) (hu : a+e*d ∈ basin (R h) a) :
    0 ≤ d ∧ e*deriv (R h) (a+e*d) = 0.08*(s-d) ∧ d ≤ gamma s ∧ d ≤ 0.72 := by
  have hf := forced hc hm hb hg
  have hw := wins hc hm hb hg ha hr
  have hk : (0:ℝ) < 0.04 := by norm_num
  have hd : 0 ≤ d := by
    rcases hs.1.eq_or_lt with hz|hz
    · rw [← hz,mul_zero,add_zero] at ho
      have hh := own_row hc hm hb hg ha hr ho
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with h1|h1 <;>
        rw [h1] at hh <;> linarith
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with h1|h1
    · subst e
      linarith only [ordered hk (by linarith) hw ho]
    subst e
    linarith only [ordered hk (by linarith) ho hw]
  have hs' := Wits.stationary ho (hf.diff _).hasDerivAt
  have hx : e*deriv (R h) (a+e*d) = 0.08*(s-d) := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with h1|h1 <;> subst e <;> linarith
  exact ⟨hd,hx,hf.gamma_bound ha hr he hs hd hu hx.le⟩

end Wits.Gaussian.Local.Low
