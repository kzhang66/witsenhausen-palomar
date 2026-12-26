/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracClasses

@[expose] public section

/-! ### PracBridge -/
section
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

def TiltCertificate (h : ℝ → ℝ) (a u : ℝ) : Prop :=
  let d := |u-a|
  let W := balance h a
  ∃ c q : ℝ, d^2*c ≤ R h u-(1+q*d^2)*W ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 3.45/d →
      0.08*t-0.04-(0.04-0.038425-0.003*W)*t^2-0.000004*d^2*t^4 ≤ c+q*W

theorem near_bound (hd : 0 < |u-a|) (hu : |u-a| ≤ 0.96)
    (ht : TiltCertificate h a u) (x : ℝ) :
    target (balance h a) |x-a| ≤ R h u + 0.04*(x-u)^2 := by
  obtain ⟨c,q,hr,hm⟩ := ht
  apply aim
  apply le_trans (min_le_right _ _)
  by_cases h1 : |x-a| ≤ 3.45
  · rw [min_eq_left h1]
    exact tilted_row hd (abs_nonneg _) h1 hr hm
  rw [min_eq_right (le_of_not_ge h1)]
  have hb := tilted_row hd (by norm_num : (0:ℝ) ≤ 3.45) (le_refl _) hr hm
  linarith only [hb,pow_le_pow_left₀ (by linarith : 0 ≤ 3.45-|u-a|)
    (by linarith : 3.45-|u-a| ≤ |x-a|-|u-a|) 2]

theorem all_rows_of_tilt (hc : Continuous h) (hm : Monotone h)
    (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : Center (R h) a) (ha' : R h a < 0.16)
    (ht : ∀ u ∈ basin (R h) a, 0 < |u-a| → |u-a| < 0.96 → TiltCertificate h a u)
    (hu : u ∈ basin (R h) a ∨ 0.35 ≤ R h u ∧ |u-a| ≤ 4) (x : ℝ) :
    target (balance h a) |x-a| ≤ R h u + 0.04*(x-u)^2 := by
  have hw := (accounted hc hb hg a).2.1
  have hw' := hw.trans ha'.le
  rcases hu with h0 | ⟨h1,h2⟩
  · by_cases he : u = a
    · subst u
      apply le_trans (min_le_right _ _)
      unfold poly
      have hs := pow_le_pow_left₀ (le_min (abs_nonneg (x-a)) (by norm_num))
        (min_le_left |x-a| 3.45) 2
      rw [sq_abs] at hs
      linarith only [hw,hs,mul_le_mul_of_nonneg_right hw' (sq_nonneg (min |x-a| 3.45)),
        sq_nonneg ((min |x-a| 3.45)^2),sq_nonneg (x-a)]
    by_cases hl : 0.96 ≤ |u-a|
    · exact basin_edge (forced hc hm hb hg) ha h0 hl hw' x
    have hd := abs_pos.mpr (sub_ne_zero.mpr he)
    exact near_bound hd (le_of_not_ge hl) (ht u h0 hd (lt_of_not_ge hl)) x
  exact high hc hb hg ha'.le hw' h1 h2 x

end Wits.Gaussian.Local.Low
end
end

/-! ### PracReverse -/
section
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

theorem Forced.long_sine (hf : Forced f) (hd : 0 ≤ d) (hu : d ≤ 2*reach) :
    freq*(f 0-0.35)*cos (freq*d)+deriv f 0*sin (freq*d) ≤ freq*(f d-0.35) := by
  let b := fun x => freq*(d-x)
  have hb (x : ℝ) : HasDerivAt b (-freq) x := by
    convert ((hasDerivAt_id' x).const_sub d).const_mul freq using 1
    ring
  have hx (x : ℝ) (hh : x ∈ Icc 0 d) : b x ∈ Icc 0 π := by
    refine ⟨mul_nonneg freq_pos.le (sub_nonneg.mpr hh.2),?_⟩
    unfold b
    linarith only [reach_eq,mul_le_mul_of_nonneg_left
      (by linarith only [hh.1,hu] : d-x ≤ 2*reach) freq_pos.le]
  have h1 := hf.pairing (d := d) (P := fun x => -freq*cos (b x)) (K := fun x => sin (b x))
    (fun x => by convert (hb x).sin using 1;ring)
    (fun x => by convert ((hb x).cos.const_mul (-freq)) using 1;ring) hd
    (fun x h => Real.sin_nonneg_of_mem_Icc (hx x h))
  simp only [b,sub_zero,sub_self,mul_zero,Real.sin_zero,Real.cos_zero] at h1
  linarith only [h1]

theorem Forced.reverse_sine (hf : Forced f) (hd : 0 ≤ d) (hu : d ≤ 2*reach) :
    freq*(0.35-f 0) ≤ freq*(0.35-f d)*cos (freq*d)+deriv f d*sin (freq*d) := by
  have hh := (hf.turn d (by norm_num : (-1:ℝ)^2=1)).long_sine hd hu
  simp only [path_deriv hf.diff,path,mul_zero,add_zero,show d+-1*d=0 by ring] at hh
  linarith only [hh]

theorem freq_limits : 1.616 < freq ∧ freq < 1.617 := by
  constructor <;> nlinarith [freq_pos,freq_sq]

theorem cos_at_end (hl : reach ≤ d) (hu : d ≤ 1.1) :
    -0.21 ≤ cos (freq*d) := by
  have h1 : 0 ≤ freq*d-π/2 := by linarith [reach_eq,mul_le_mul_of_nonneg_left hl freq_pos.le]
  have h2 := Real.sin_le h1
  rw [Real.sin_sub,Real.sin_pi_div_two,Real.cos_pi_div_two] at h2
  linarith only [h2,mul_le_mul_of_nonneg_left hu freq_pos.le,freq_limits.2,Real.pi_gt_d20]

theorem short_exclusion (hf : Forced f) (ha : f 0 < 0.16) (hd : 0 ≤ d) (hu : d ≤ 1.1)
    (hc : f d ≤ 0.16+0.04*d*(8.4-d))
    (hg : 0.35 ≤ f d → deriv f d ≤ 0.08*(4.2-d)) :
    f d < 0.35 := by
  by_contra! bad
  have hf' := hg bad
  have hm : d ≤ 2*reach := by linarith [reach_bounds.1]
  have h1 := hf.reverse_sine hd hm
  have h2 := mul_lt_mul_of_pos_left ha freq_pos
  have h3 : 0 ≤ sin (freq*d) := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg freq_pos.le hd)
    (by linarith only [reach_eq,mul_le_mul_of_nonneg_left hm freq_pos.le])
  have h4 := mul_le_mul_of_nonneg_right hf' h3
  have h5 := Real.sin_le_one (freq*d)
  have h6 := freq_limits.1
  rcases le_total d reach with h|h
  · have ht := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) (reach_cos hd h)
    have hg' := mul_nonpos_of_nonneg_of_nonpos freq_pos.le ht
    by_cases hs : d ≤ 0.5
    · have h7 := Real.sin_le (mul_nonneg freq_pos.le hd)
      linarith only [h1,h2,h4,hg',h7,mul_nonneg hd h3,
        mul_le_mul_of_nonneg_left hs freq_pos.le,h6]
    have h7 := mul_le_mul_of_nonneg_right (le_of_not_ge hs) h3
    linarith only [h1,h2,h4,hg',h7,h5,h6]
  have ht : f d-0.35 ≤ 0.132 := by
    linarith only [hc,mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ 7.3-d)]
  have h7 := mul_le_mul_of_nonneg_left (cos_at_end h hu) (sub_nonneg.mpr bad)
  have h8 := mul_le_mul_of_nonneg_left h7 freq_pos.le
  have h9 := mul_le_mul_of_nonneg_left ht freq_pos.le
  have h10 := mul_le_mul_of_nonneg_right (reach_bounds.1.le.trans h) h3
  linarith only [h1,h2,h4,h5,h6,h8,h9,h10]

end Wits.Gaussian.Local.Low
end
end

/-! ### PracWin -/
section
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

variable {b w : ℝ}

theorem unique_branch (hf : Forced f) (hv : u ∈ basin f a) (hw : w ∈ basin f a)
    (h1 : Opt 0.04 f x u) (h2 : Opt 0.04 f x w) : u = w := by
  have h3 := Wits.stationary h1 (hf.diff u).hasDerivAt
  have h4 := Wits.stationary h2 (hf.diff w).hasDerivAt
  rcases lt_trichotomy u w with h|h|h
  · linarith only [h,h3,h4,hf.grad a hv hw h]
  · exact h
  linarith only [h,h3,h4,hf.grad a hw hv h]

theorem own_row (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16)
    (ho : Opt 0.04 (R h) a u) : u = a := by
  have hf := forced hc hm hb hg
  have hh := ho a
  unfold row at hh
  have hu : R h u < 0.35 := by linarith only [hh,hr,sq_nonneg (u-a)]
  have hd : |u-a| < 2 := by
    rw [abs_lt]
    constructor <;> nlinarith [R_nn h u]
  obtain ⟨c,h1,h2⟩ := hf.local_min hu
  have hv : u ∈ basin (R h) c := by
    unfold basin
    rw [← connectedComponentIn_eq h1]
    exact mem_connectedComponentIn hu
  have he : c = a := by
    by_contra hn
    have hs := (separation hc hm hb hg ha h2 hn).2.1 hr
    have ht := abs_sub_le c u a
    rw [abs_sub_comm c u] at ht
    linarith only [hs,ht,hd,(hf.radius h2 hv).trans reach_bounds.2]
  subst c
  have hl : R h a ≤ R h u := le_trans (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr ha.1.le) (sq_nonneg _))) (hf.increase ha hv)
  by_contra hn
  linarith only [hl,hh,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]

theorem wins (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16) :
    Opt 0.04 (R h) a a := by
  obtain ⟨u,hu⟩ := last_exists (by norm_num : (0:ℝ)<0.04) (forced hc hm hb hg).diff.continuous
    (R_nn h) a
  exact own_row hc hm hb hg ha hr hu.1 ▸ hu.1

theorem confined (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16)
    (hc' : Center (R h) b) (hr' : R h b < 0.16)
    (hx : x ∈ Icc a b) (ho : Opt 0.04 (R h) x u) : u ∈ Icc a b := by
  have hk : (0:ℝ) < 0.04 := by norm_num
  constructor
  · rcases hx.1.eq_or_lt with he|hl
    · subst x;exact (own_row hc hm hb hg ha hr ho).ge
    exact ordered hk hl (wins hc hm hb hg ha hr) ho
  rcases hx.2.eq_or_lt with he|hu
  · subst x;exact (own_row hc hm hb hg hc' hr' ho).le
  exact ordered hk hu ho (wins hc hm hb hg hc' hr')

theorem coarse_row (hf : Forced (R h)) (ha : Center (R h) a)
    (hu : u ∈ basin (R h) a) (x : ℝ) :
    0.036*(x-a)^2 ≤ row 0.04 (R h) x u := by
  have hd := (hf.radius ha hu).trans reach_bounds.2
  have h1 : (u-a)^2 ≤ 0.972^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hd.le 2
  have h2 := hf.increase ha hu
  rw [div_pow,sq_abs] at h2
  norm_num at h2
  unfold row
  linarith only [h2,mul_nonneg (R_nn h a) (sub_nonneg.mpr h1),sq_nonneg (u-a),
    sq_nonneg ((u-a)-0.1*(x-a))]

end Wits.Gaussian.Local.Low
end
end
