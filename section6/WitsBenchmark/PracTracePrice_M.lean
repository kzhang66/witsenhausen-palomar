/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracTraceLength

@[expose] public section

/-! ### PracTracePrice -/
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

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

def Remains (f : ℝ → ℝ) (a x : ℝ) :=
  ∀ y ∈ Icc 0 x, ∃ u, Opt 0.04 f (a+y) u ∧ u-a ≤ 0.20*y

theorem near_price (h : Remains f a x) (hx : 0 ≤ x) (ho : Opt 0.04 f a a)
    (hu : Opt 0.04 f (a+x) u) :
    f a+0.032*x^2 ≤ row 0.04 f (a+x) u := by
  have estimate (n : ℕ) : ∀ y z v w : ℝ, 0 ≤ y → y ≤ z → z ≤ x →
      Opt 0.04 f (a+y) v → Opt 0.04 f (a+z) w →
      row 0.04 f (a+y) v+0.032*(z^2-y^2) ≤
        row 0.04 f (a+z) w+0.008*(1/2)^n*(z-y)^2 := by
    induction n with
    | zero =>
      intro y z v w hy hyz hz hv hw
      obtain ⟨j,hj,hnear⟩ := h z ⟨hy.trans hyz,hz⟩
      have h1 := hv j
      have h2 := hj w
      unfold row at h1 h2 ⊢
      rw [pow_zero]
      linarith only [h1,h2,mul_le_mul_of_nonneg_right hnear (sub_nonneg.mpr hyz)]
    | succ n ih =>
      intro y z v w hy hyz hz hv hw
      let m := (y+z)/2
      have hl : y ≤ m := by unfold m;linarith
      have hr : m ≤ z := by unfold m;linarith
      obtain ⟨j,hj,_⟩ := h m ⟨hy.trans hl,hr.trans hz⟩
      have h1 := ih y m v j hy hl (hr.trans hz) hv hj
      have h2 := ih m z j w (hy.trans hl) hr hz hj hw
      rw [pow_succ (1/2:ℝ) n]
      unfold m at h1 h2
      linarith only [h1,h2]
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ))
    (by norm_num) (by norm_num)).const_mul (0.008:ℝ)
  have he' := (he.mul_const ((x-0)^2)).const_add (row 0.04 f (a+x) u)
  have hle := ge_of_tendsto he' (show ∀ᶠ n : ℕ in atTop,
    row 0.04 f (a+0) a+0.032*(x^2-0^2) ≤ row 0.04 f (a+x) u+0.008*(1/2)^n*(x-0)^2
      from .of_forall (fun n => estimate n 0 x a u le_rfl hx le_rfl (by rwa [add_zero]) hu))
  simpa [row] using hle

end Wits.Gaussian.Local.Low
end
end

/-! ### PracTraceStart -/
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

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

theorem trace_start (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : Center (R h) a) (hr : R h a ≤ 0.22) (hx : |x-a| ≤ 1.21)
    (ho : Opt 0.04 (R h) x u) :
    u ∈ basin (R h) a ∧ |u-a| < 0.66 ∧ R h u ≤ 0.278564 := by
  have hf := forced hc hm hb hg
  have hs := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs,sub_sq_comm] at hs
  have high : row 0.04 (R h) x u ≤ 0.278564 := by
    apply (ho a).trans
    unfold row
    linarith only [hr,hs]
  have hu : R h u ≤ 0.278564 := le_trans (le_add_of_nonneg_left (by positivity)) high
  obtain ⟨c,hc',hv⟩ := hf.owner (hu.trans_lt (by norm_num : (0.278564:ℝ)<0.35))
  have he : c=a := by
    by_contra hn
    have hh := separation hc hm hb hg hc' ha (Ne.symm hn)
    have hv' := abs_sub_le a x c
    rw [abs_sub_comm a x] at hv'
    rcases lt_or_ge (R h c) 0.16 with h1|h1
    · have h2 : 2.79 ≤ |x-c| := by linarith only [hv',hx,hh.2.1 h1]
      have h3 := pow_le_pow_left₀ (by norm_num) h2 2
      rw [sq_abs] at h3
      have h4 := (full_coarse hf hc' hv (R_nn h c) x).trans high
      norm_num at h4
      linarith only [h3,h4]
    have h2 : 2.34 ≤ |x-c| := by linarith only [hv',hx,hh.1]
    have h3 := pow_le_pow_left₀ (by norm_num) h2 2
    rw [sq_abs] at h3
    linarith only [h3,(coarse_D hf hc' hv h1 x).trans high]
  subst c
  refine ⟨hv,?_,hu⟩
  have hr' : 0.13 ≤ 0.35-R h a := by linarith
  have hlow := hf.increase ha hv
  have h0 := ho a
  unfold row at h0
  by_contra! hbad
  have hsq := pow_le_pow_left₀ (by norm_num) hbad 2
  have h5 := mul_le_mul_of_nonneg_right hr' (sq_nonneg (|u-a|/0.972))
  norm_num at hlow h5
  linarith only [h0,hlow,h5,sq_nonneg (u-x),hsq,hs]

end Wits.Gaussian.Local.Low
end
end
