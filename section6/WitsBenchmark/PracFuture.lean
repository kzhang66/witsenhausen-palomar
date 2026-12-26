/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracEscape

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

variable {t b : ℝ}

def overlap (e n : ℝ) := ∫ y, harm (φ 0 y) (n*φ e y)

theorem binary_future (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (u e : ℝ) (hn : 0 < n) : (e^2*overlap e n-R h u)/n ≤ R h (u+e) := by
  obtain ⟨hc',hb',hg'⟩ := turn_growth hc hb hg (by norm_num : |(1:ℝ)|=1) u
  have hh := binary_overlap hc' hb' hg' (by norm_num : (0:ℝ)<1) hn.le 0 e
  rw [turn_risk hc (by norm_num),turn_risk hc (by norm_num)] at hh
  simp only [sub_zero,one_mul,add_zero] at hh
  rw [div_le_iff₀ hn]
  unfold overlap
  linarith only [hh]

theorem later_risks (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ho : Opt 0.04 (R h) r u) (he : 0 ≤ e) :
    let V := R h u
    let D := u-r
    0 ≤ R h (u+e) ∧ V-0.04*e*(2*D+e) ≤ R h (u+e) ∧
    (∀ n : ℝ, 0 < n → (e^2*overlap e n-V)/n ≤ R h (u+e)) ∧
    (e ≤ 1.94 → 0.35+(V-0.35)*cos (freq*e)-0.08*D*sin (freq*e)/freq ≤ R h (u+e)) := by
  refine ⟨R_nn h _,?_,fun n hn => binary_future hc hb hg u e hn,?_⟩
  · have hh := ho (u+e)
    unfold row at hh
    linarith only [hh]
  intro hu
  have hf := forced hc hm hb hg
  have h1 := (hf.turn u (by norm_num : (1:ℝ)^2=1)).long_sine he
    (by linarith [reach_bounds.1])
  rw [path_deriv hf.diff] at h1
  simp only [path,mul_zero,add_zero,one_mul] at h1
  have hs : deriv (R h) u = -0.08*(u-r) := by
    linarith only [Wits.stationary ho (hf.diff _).hasDerivAt]
  rw [hs] at h1
  apply le_of_mul_le_mul_left _ freq_pos
  rw [mul_sub,mul_div_cancel₀ _ freq_pos.ne']
  linarith only [h1]

theorem cut_consistency (hf : Forced (R h)) (ha : Center (R h) a) (hr : R h a < 0.16)
    (ht : OutCut (R h) T a r) (ho : Opt 0.04 (R h) r u) :
    0.036*(r-a)^2 ≤ R h u+0.04*(u-r)^2 ∧ R h u+0.04*(u-r)^2 ≤ 0.16+0.04*(r-a)^2 := by
  obtain ⟨_,_,_,hl,hc,_⟩ := ht
  have h1 := (coarse_row hf ha hl r).trans (hc u)
  have h2 := ho a
  unfold row at *
  constructor <;> linarith

theorem sqrt_cone (hf : Forced (R h)) (ha : Center (R h) a)
    (ht : OutCut (R h) T a r) (hs : 0 ≤ s) (v : ℝ) :
    (max (sqrt 0.036*(r-a)-0.2*s) 0)^2 ≤ row 0.04 (R h) (r+s) v := by
  obtain ⟨_,_,_,hl,hc,_⟩ := ht
  have h1 := (coarse_row hf ha hl r).trans (hc v)
  let m := row 0.04 (R h) (r+s) v
  have hn : 0 ≤ m := add_nonneg (by positivity) (R_nn h _)
  have h2 : 0.2*(v-r-s) ≤ sqrt m := by
    apply Real.le_sqrt_of_sq_le
    unfold m row
    linarith only [R_nn h v]
  have h3 : sqrt 0.036*(r-a) ≤ sqrt m+0.2*s := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num),add_sq,Real.sq_sqrt hn]
    have h4 := mul_le_mul_of_nonneg_right h2 hs
    unfold m row at *
    linarith only [h1,h4]
  exact le_trans (pow_le_pow_left₀ (le_max_right _ _)
    (max_le (sub_le_iff_le_add.mpr h3) (Real.sqrt_nonneg m)) 2) (Real.sq_sqrt hn).le

end Wits.Gaussian.Local.Low
