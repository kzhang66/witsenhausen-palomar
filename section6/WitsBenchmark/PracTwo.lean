/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracHalf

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

theorem half_bound (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (hl : 3.2 ≤ d) (hu : d ≤ 4.022) (hr : R h d < 0.16) :
    0.41 < front h := by
  have hk : (0:ℝ) < 2*3.5-1 := by norm_num
  have hp : (0:ℝ) < 3.5 := by norm_num
  have hs := Real.sqrt_pos.mpr hk
  let m := 0.46*d
  have ht := energy
    (B := (exp (exponent 3.5 d m)/2.4+exp (exponent 3.5 0 m))*(sqrt (2*3.5-1))⁻¹)
    (A := d*(∫ z, (Ioi 0).indicator (flux 3.5 m) z)) (C := front h+2.4*R h d)
    (by positivity) (by
      intro s
      have hh := front_pair hc hb hg (by norm_num : (0:ℝ)<2.4) hk m s d
      rw [(squared_mass hk 0 m).2,(squared_mass hk d m).2] at hh
      exact le_trans (le_of_eq (by ring)) hh)
  have hd : 0 ≤ d := by linarith
  have ht' := le_trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (half_mass hl) (by linarith : 0 ≤ d)) 2) ht
  rw [show exponent 3.5 d m = 3.5/(2*3.5-1)*0.54^2*d^2 by unfold exponent m;ring,
      show exponent 3.5 0 m = 3.5/(2*3.5-1)*(1-0.54)^2*d^2 by unfold exponent m;ring,
      ← mul_assoc d,mul_pow,inv_pow,Real.sq_sqrt hp.le,← div_eq_mul_inv,← div_eq_mul_inv,
      ← mul_div_assoc,div_le_div_iff₀ hp hs] at ht'
  have hedge := half_edges hl hu
  by_contra! bad
  unfold bill at hedge
  have hn : 0 ≤ exp (3.5/(2*3.5-1)*0.54^2*d^2)/2.4 +
      exp (3.5/(2*3.5-1)*(1-0.54)^2*d^2) := by positivity
  have hx : front h+2.4*R h d ≤ 0.41+2.4*0.16 := by linarith
  linarith only [ht',hedge,mul_le_mul_of_nonneg_right hx (mul_nonneg hp.le hn)]

theorem two_sides {b : ℝ} (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : R h a < 0.16) (hb' : R h b < 0.16)
    (hl : 3.2 ≤ u-a) (hu : 3.2 ≤ b-u) (hs : b-a ≤ 7.222) : 0.82 < R h u := by
  have hh (e d : ℝ) (he : |e|=1) (h1 : 3.2 ≤ d) (h2 : d ≤ 4.022) (h3 : R h (u+e*d)<0.16) :
      0.41 < front (turn h u e) := by
    obtain ⟨hc',hb'',hg'⟩ := turn_growth hc hb hg he u
    exact half_bound hc' hb'' hg' h1 h2 (by rwa [turn_risk hc he])
  have h1 := hh (-1) (u-a) (by norm_num) hl (by linarith)
    (by rw [show u + -1*(u-a) = a by ring];exact ha)
  have h2 := hh 1 (b-u) (by norm_num) hu (by linarith) (by simpa using hb')
  linarith only [h1,h2,front_split hc hb hg u]

end Wits.Gaussian.Local.Low
