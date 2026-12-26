/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP51CellB
public import WitsBenchmark.CP51CellC_T
public import WitsBenchmark.CP51Narrow_T
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import WitsBenchmark.V13EndPathZCertDisk_M

@[expose] public section

-- V14NewGramBernsteinFocal 75a4496ec6cc5efe92453b218248d8ab6e1c8eecb1cde1723c0c74f15c7eb3c1
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 22000
set_option maxHeartbeats 3600000
set_option Elab.async false
open V13.FixedPath
variable {a b k j : ℕ} {x : ℤ} {l : List ℤ} {τ z : ℂ}


/-- For a point on the mapped annulus, the power-sum identity
    gives a direct complex Chebyshev bound. -/
theorem identity (w : ℂ) (hw : w ≠ 0) (n : ℕ) :
    Tdisk n (jouk w) = (w^n+(w⁻¹)^n)/2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Tdisk]
  | one => simp [Tdisk,jouk]
  | more n h₀ h₁ =>
    rw [T_step,h₀,h₁,jouk]
    have hh : w*w⁻¹ = 1 := mul_inv_cancel₀ hw
    rw [pow_add w n 2,pow_add w⁻¹ n 2,pow_succ w n,pow_succ w⁻¹ n]
    linear_combination (w^n+(w⁻¹)^n)/2 * hh

theorem translated_bound {R : ℝ} {w : ℂ} (hw : w ≠ 0)
    (hu : ‖w‖ ≤ R) (hv : ‖w⁻¹‖ ≤ R) (n : ℕ) :
    ‖Tdisk n (jouk w)‖ ≤ R^n := by
  rw [identity w hw,norm_div,Complex.norm_ofNat]
  have he := norm_add_le (w^n) ((w⁻¹)^n)
  rw [norm_pow,norm_pow] at he
  linarith only [he,pow_le_pow_left₀ (norm_nonneg _) hu n,pow_le_pow_left₀ (norm_nonneg _) hv n]

theorem focal (w : ℂ) (hw : w ≠ 0) :
    (‖jouk w + 1‖+‖jouk w - 1‖)*‖w‖ = ‖w‖^2+1 := by
  have h₀ : (jouk w+1)*w = (w+1)^2/2 := by unfold jouk;field_simp;ring
  have h₁ : (jouk w-1)*w = (w-1)^2/2 := by unfold jouk;field_simp;ring
  rw [add_mul,←norm_mul,←norm_mul,h₀,h₁,norm_div,norm_div,norm_pow,norm_pow,Complex.norm_ofNat]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  ring

theorem onto (τ : ℂ) : ∃ w : ℂ, w ≠ 0 ∧ jouk w = τ := by
  have hr : ∃ s : ℂ, s^2 = τ^2-1 := by
    by_cases h : τ^2-1 = 0
    · exact ⟨0,by simp [h]⟩
    refine ⟨Complex.exp (Complex.log (τ^2-1)/2),?_⟩
    rw [sq,←Complex.exp_add,add_halves,Complex.exp_log h]
  obtain ⟨s,hs⟩ := hr
  have hv : (τ+s)*(τ-s) = 1 := by linear_combination -hs
  refine ⟨τ+s,left_ne_zero_of_mul_eq_one hv,?_⟩
  rw [jouk,inv_eq_of_mul_eq_one_right hv]
  ring

theorem unit_near {x : ℝ} (hx : |x| ≤ 1) (hτ : ‖τ-(x:ℂ)‖ ≤ 1/12) (n : ℕ) :
    ‖Tdisk n τ‖ ≤ (1.5:ℝ)^n := by
  have h₀ : ‖τ+1‖+‖τ-1‖ ≤ 13/6 := by
    have ha := norm_add_le (τ-(x:ℂ)) ((x:ℂ)+1)
    have hb := norm_add_le (τ-(x:ℂ)) ((x:ℂ)-1)
    rw [show τ-(x:ℂ)+((x:ℂ)+1)= τ+1 by ring,←Complex.ofReal_one,
      ←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_one,
      abs_of_nonneg (by linarith only [(abs_le.mp hx).1] : 0 ≤ x+1)] at ha
    rw [show τ-(x:ℂ)+((x:ℂ)-1)= τ-1 by ring,←Complex.ofReal_one,
      ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_one,
      abs_of_nonpos (by linarith only [(abs_le.mp hx).2] : x-1 ≤ 0)] at hb
    linarith only [ha,hb,hτ]
  obtain ⟨w,hw,rfl⟩ := onto τ
  have hh (v : ℂ) (hv : v ≠ 0) (he : jouk v = jouk w) : ‖v‖ ≤ 1.5 := by
    have hf := focal v hv
    rw [he] at hf
    nlinarith only [hf,mul_le_mul_of_nonneg_right h₀ (norm_nonneg v),sq_nonneg (‖v‖-1.5)]
  exact translated_bound hw (hh _ hw rfl)
    (hh _ (inv_ne_zero hw) (by rw [jouk,jouk,inv_inv,add_comm])) n

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinPhase 796f80cba71dce58964dfdea34cb7ab20efc9e57271ed0fc16438ad7b5672fcc
section
open Set Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Round
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option Elab.async false
variable {x y h c a b s v : ℝ} {i j n : ℕ} {C : ℕ → ℝ}

theorem Table.node_read (ht : Table n C) (hn : 0<n) (hj : j ≤ n) :
    |C j-cos (node n j)| ≤ 1e-30 := by
  have he := ht j (by omega)
  rwa [folded,min_eq_left (by omega : j ≤ 2*n-j)] at he

def Location (a h x s : ℝ) :=
  ∃ b r, Fl h b ∧ Fl (b*x) r ∧ Fl (a+r) s

theorem Location.error (hh : Location a h x s) (ha : |a-c| ≤ 1e-32)
    (hc : |c| ≤ 4) (hd : |h| ≤ 1) (hy : |y| ≤ 1) (hx : |x-y| ≤ 1e-30) :
    |s-(c+h*y)| ≤ 2e-30 := by
  obtain ⟨b,r,hb,hr,hs⟩ := hh
  have h₁ := hb.err hd
  have h₂ := transport hx hy
  have h₃ := mul_bound (transport h₁ hd) h₂
  have h₄ := hr.err h₃
  have h₅ := hs.err (binary_sum (transport ha hc) (transport h₄ h₃))
  have h₆ := chain h₄ (chain (times_bound h₁ h₂) (bound_times hd hx))
  have h₇ := binary_sum ha h₆
  rw [show a-c+(r-h*y) = a+r-(c+h*y) by ring] at h₇
  exact (chain h₅ h₇).trans (by norm_num)

def ContinuedLocation (x s : ℝ) :=
  ∃ p q a, Fl pin p ∧ Fl 0.035 q ∧ Fl (p+q) a ∧ Location a 0.04375 x s

theorem ContinuedLocation.error (h : ContinuedLocation x s) (hy : |y| ≤ 1)
    (hx : |x-y| ≤ 1e-30) :
    |s-((pin+0.035)+0.04375*y)| ≤ 1e-29 := by
  obtain ⟨p,q,a,hp,hq,ha,h⟩ := h
  have h₁ : |pin| ≤ 4 := by rw [abs_le];norm_num [pin]
  have h₂ : |(0.035:ℝ)| ≤ 1 := by rw [abs_le];norm_num
  have h₃ := hp.err h₁
  have h₄ := hq.err h₂
  have h₅ := ha.err (binary_sum (transport h₃ h₁) (transport h₄ h₂))
  have h₆ := binary_sum h₃ h₄
  rw [show p-pin+(q-0.035) = p+q-(pin+0.035) by ring] at h₆
  have h₇ : |a-(pin+0.035)| ≤ 1e-32 := (chain h₅ h₆).trans (by norm_num)
  exact (h.error h₇ (by rw [abs_le];norm_num [pin]) (by rw [abs_le];norm_num) hy hx).trans
    (by norm_num)

def OriginalLocation (i : ℕ) (x s : ℝ) :=
  ∃ p q a b, Fl pin p ∧ Fl (p/28) q ∧ Fl (0.625*x) a ∧
    Fl ((i:ℝ)+0.5+a) b ∧ Fl (q*b) s

theorem OriginalLocation.error (h : OriginalLocation i x s) (hi : i < 28)
    (hy : |y| ≤ 1) (hx : |x-y| ≤ 1e-30) :
    |s-(center12 i+span12*y)| ≤ 1e-29 := by
  obtain ⟨p,q,a,b,hp,hq,ha,hb,hs⟩ := h
  have hi' : (i:ℝ) ≤ 27 := by exact_mod_cast (show i ≤ 27 by omega)
  have h₀ : |pin| ≤ 4 := by rw [abs_le];norm_num [pin]
  have h₁ : |(0.625:ℝ)| ≤ 1 := by rw [abs_le];norm_num
  have h₂ : |(i:ℝ)+0.5| ≤ 28 := by rw [abs_of_nonneg (by positivity)];linarith only [hi']
  have h₃ := hp.err h₀
  have h₄ : |p/28| ≤ 1 := div_bound (transport h₃ h₀) (by norm_num) (by norm_num)
  have h₅ := hq.err h₄
  have h₆ := chain h₅ (quot_bound (B:=1e-34) h₃ (by norm_num) (by norm_num))
  have h₇ := mul_bound h₁ (transport hx hy)
  have h₈ := ha.err h₇
  have h₉ := binary_sum h₂ (transport h₈ h₇)
  have h₁₀ := hb.err h₉
  have h₁₁ := chain h₈ (bound_times h₁ hx)
  have h₁₂ : |(i:ℝ)+0.5+a-(i+0.5+0.625*y)| ≤
      1e-34*(1*(1e-30+1))+1e-40+1*1e-30 := by
    rw [add_sub_add_left_eq_sub]
    exact h₁₁
  have h₁₃ := chain h₁₀ h₁₂
  have h₁₄ := transport h₁₀ h₉
  have h₁₅ := hs.err (mul_bound (transport h₅ h₄) h₁₄)
  have h₁₆ : |pin/28| ≤ 1 := div_bound h₀ (by norm_num) (by norm_num)
  rw [show center12 i+span12*y = pin/28*(i+0.5+0.625*y) by unfold center12 span12;ring]
  exact (chain h₁₅ (chain (times_bound h₆ h₁₄) (bound_times h₁₆ h₁₃))).trans (by norm_num)

end Wits.Gaussian.V14.Interpolation.Bernstein.Round

end
end

-- V14NewGramBernsteinSharper 24cfca3d4639073365d2fe3514255f2ce243bb85816f40ed1bbb31b958cdfd75
section
open Set Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Round
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option Elab.async false
variable {x y h c a b s v : ℝ} {i j n : ℕ} {C : ℕ → ℝ}

theorem cosine_sharp (ht : t ∈ Icc (0:ℝ) π) (hx : |x-t| ≤ 2e-33) (hs : Cq x y) :
    |y - cos t| < 5e-31 := by
  obtain ⟨s,h₀,rfl,hr⟩ := hs
  have u := propagation ht hx h₀ hr 30 le_rfl
  have e : approxAt s t 30 = Csum 31 t := by
    rw [approxAt,h₀,mul_one,Csum,Csum,sum_range_succ (n:=30)]
  rw [e] at u
  have v := tail_cost ht.1 (ten ht)
  rw [abs_sub_comm] at v
  exact (chain u v).trans_lt (by linarith only [absolute (ten ht) 30 (by decide)])


theorem TableTrace.sharp (ht : TableTrace n C) (hn : 0<n) (hj : j ≤ n) :
    |C j-cos (node n j)| ≤ 5e-31 := by
  obtain ⟨p,hp,hc⟩ := ht
  obtain ⟨u,x,hu,hx,hs⟩ := hc j (by omega)
  have he := folded_le n j
  have hh := (cosine_sharp (node_angle hn he) (quotient hn he hp hu hx) hs).le
  rwa [folded,min_eq_left (by omega : j ≤ 2*n-j)] at hh

theorem Location.sharp {δ : ℝ} (hm : δ ≤ 1e-32) (hh : Location a h x s) (ha : |a-c| ≤ δ)
    (hc : |c| ≤ 4) (hd : |h| ≤ 1) (hy : |y| ≤ 1) (hx : |x-y| ≤ 5e-31) :
    |s-(c+h*y)| ≤ δ + |h| * 5e-31 + 1e-33 := by
  obtain ⟨b,r,hb,hr,hs⟩ := hh
  have h₁ := hb.err hd
  have h₂ := transport hx hy
  have h₃ := mul_bound (transport h₁ hd) h₂
  have h₄ := hr.err h₃
  have h₅ := hs.err (binary_sum (transport ha hc) (transport h₄ h₃))
  have h₆ := chain h₄ (chain (times_bound h₁ h₂) (bound_times (le_refl |h|) hx))
  have h₇ := binary_sum ha h₆
  rw [show a-c+(r-h*y) = a+r-(c+h*y) by ring] at h₇
  exact (chain h₅ h₇).trans (by linarith only [hm])

theorem ContinuedLocation.sharp (h : ContinuedLocation x s) (hy : |y| ≤ 1)
    (hx : |x-y| ≤ 5e-31) :
    |s-((pin+0.035)+0.04375*y)| ≤ 2e-31 := by
  obtain ⟨p,q,a,hp,hq,ha,h⟩ := h
  have h₁ : |pin| ≤ 4 := by rw [abs_le];norm_num [pin]
  have h₂ : |(0.035:ℝ)| ≤ 1 := by rw [abs_le];norm_num
  have h₃ := hp.err h₁
  have h₄ := hq.err h₂
  have h₅ := ha.err (binary_sum (transport h₃ h₁) (transport h₄ h₂))
  have h₆ := binary_sum h₃ h₄
  rw [show p-pin+(q-0.035) = p+q-(pin+0.035) by ring] at h₆
  have h₇ : |a-(pin+0.035)| ≤ 1e-32 := (chain h₅ h₆).trans (by norm_num)
  exact (h.sharp le_rfl h₇ (by rw [abs_le];norm_num [pin]) (by rw [abs_le];norm_num) hy hx).trans
    (by norm_num [abs_div])

theorem OriginalLocation.sharp (h : OriginalLocation i x s) (hi : i < 28)
    (hy : |y| ≤ 1) (hx : |x-y| ≤ 1e-30) :
    |s-(center12 i+span12*y)| ≤ 2e-31 := by
  obtain ⟨p,q,a,b,hp,hq,ha,hb,hs⟩ := h
  have hi' : (i:ℝ) ≤ 27 := by exact_mod_cast (show i ≤ 27 by omega)
  have h₀ : |pin| ≤ 4 := by rw [abs_le];norm_num [pin]
  have h₁ : |(0.625:ℝ)| ≤ 1 := by rw [abs_le];norm_num
  have h₂ : |(i:ℝ)+0.5| ≤ 28 := by rw [abs_of_nonneg (by positivity)];linarith only [hi']
  have h₃ := hp.err h₀
  have h₄ : |p/28| ≤ 1 := div_bound (transport h₃ h₀) (by norm_num) (by norm_num)
  have h₅ := hq.err h₄
  have h₆ := chain h₅ (quot_bound (B:=1e-34) h₃ (by norm_num) (by norm_num))
  have h₇ := mul_bound h₁ (transport hx hy)
  have h₈ := ha.err h₇
  have h₉ := binary_sum h₂ (transport h₈ h₇)
  have h₁₀ := hb.err h₉
  have h₁₁ := chain h₈ (bound_times h₁ hx)
  have h₁₂ : |(i:ℝ)+0.5+a-(i+0.5+0.625*y)| ≤
      1e-34*(1*(1e-30+1))+1e-40+1*1e-30 := by
    rw [add_sub_add_left_eq_sub]
    exact h₁₁
  have h₁₃ := chain h₁₀ h₁₂
  have h₁₄ := transport h₁₀ h₉
  have h₁₅ := hs.err (mul_bound (transport h₅ h₄) h₁₄)
  have h₁₆ : |pin/28| ≤ 0.15 := div_bound h₀ (by norm_num) (by norm_num)
  rw [show center12 i+span12*y = pin/28*(i+0.5+0.625*y) by unfold center12 span12;ring]
  exact (chain h₁₅ (chain (times_bound h₆ h₁₄) (bound_times h₁₆ h₁₃))).trans (by norm_num)


theorem local_sharp (hp : Fl 0 a) (hs : Location a 0.004 x s) (hy : |y| ≤ 1)
    (hx : |x-y| ≤ 5e-31) : |s-0.004*y| ≤ 3.1e-33 := by
  have ha : |a-0| ≤ 1e-40 := (hp.err (by norm_num : |(0:ℝ)| ≤ 0)).trans (by norm_num)
  have h₀ := hs.sharp (by norm_num [abs_div]) ha (by norm_num [abs_div]) (by norm_num [abs_div]) hy hx
  rw [zero_add] at h₀
  exact h₀.trans (by norm_num [abs_div])

theorem wide_sharp (hp : Fl c a) (hs : Location a 0.10 x s) (hc : |c| ≤ 0.06)
    (hy : |y| ≤ 1) (hx : |x-y| ≤ 5e-31) : |s-(c+0.10*y)| ≤ 6e-32 := by
  have ha : |a-c| ≤ 1e-34 := (hp.err hc).trans (by norm_num [abs_div])
  exact (hs.sharp (by norm_num [abs_div]) ha (hc.trans (by norm_num [abs_div])) (by norm_num [abs_div])
    hy hx).trans (by norm_num [abs_div])

end Wits.Gaussian.V14.Interpolation.Bernstein.Round

end
end

-- V14NewGramBernsteinCoordinates d190273fa2434b2c0e7838d2c6ed777dca541543a463a6d870db7138dc6b3403
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence
set_option maxRecDepth 15000
set_option maxHeartbeats 2700000
set_option Elab.async false
variable {x y R E L : ℝ} {n k : ℕ}

open Round
variable {s v u a t d D : ℝ} {i : ℕ}

/-- Error budget for the actual division by a rounded phase scale.
    E is the requested final accuracy measured in the normalized variable. -/
theorem argument_div (hd : 0.004 ≤ d) (hD : Fl d D) (hx : |x/d| ≤ 3)
    (he : 1e-32 ≤ E) (hs : |s-x| ≤ 0.9*E*d) (hv : Fl (s/D) v) :
    |v-x/d| ≤ E := by
  have hp : 0 < d := by linarith only [hd]
  have hE : 0 < E := by linarith only [he]
  have h₁ : |D-d| ≤ 1.1e-34*d := (hD.err (abs_of_pos hp).le).trans (by linarith only [hd])
  have h₂ : 0.99*d ≤ D := by linarith only [hd,(abs_le.mp h₁).1]
  have h₃ : 0 < D := by linarith only [hd,h₂]
  have h₄ : |s/D-x/d| ≤ 0.95*E := by
    rw [show s/D-x/d = ((s-x)+(d-D)*(x/d))/D by field_simp;ring]
    rw [abs_sub_comm] at h₁
    exact div_bound (binary_sum hs (mul_bound h₁ hx)) h₃
      (by linarith only [mul_le_mul_of_nonneg_left h₂ hE.le,mul_le_mul_of_nonneg_right he hp.le,hp])
  have h₅ := hv.err (transport h₄ hx)
  exact (Round.chain h₅ h₄).trans (by linarith only [he])

def ArcArgument (s d y : ℝ) := ∃ a v, Fl (2*s) a ∧ Fl (a/d) v ∧ Fl (v-1) y

theorem ArcArgument.error (h : ArcArgument s d y) (hd : Fl pin d)
    (hs : |s-t| ≤ 2e-31) (ht : |t| ≤ 3.4) :
    |y-(2*t/pin-1)| ≤ 1e-30 := by
  obtain ⟨a,v,ha,hv,hy⟩ := h
  have h₁ := ha.err (mul_bound (by norm_num : |(2:ℝ)| ≤ 2) (transport hs ht))
  have h₂ := Round.chain h₁ (bound_times (by norm_num : |(2:ℝ)| ≤ 2) hs)
  have h₃ : |2*t/pin| ≤ 3 := div_bound (mul_bound (by norm_num : |(2:ℝ)| ≤ 2) ht)
    (by norm_num [pin,abs_div]) (by norm_num [pin,abs_div])
  have h₄ := argument_div (E:=9e-31) (by norm_num [pin,abs_div]) hd h₃ (by norm_num)
    (h₂.trans (by norm_num [pin,abs_div])) hv
  have h₅ : |v-1| ≤ 5 := (abs_sub _ _).trans
    ((add_le_add (transport h₄ h₃) (le_refl |(1:ℝ)|)).trans (by norm_num))
  have h₆ : |v-1-(2*t/pin-1)| ≤ 9e-31 := by rw [sub_sub_sub_cancel_right]; exact h₄
  exact (Round.chain (hy.err h₅) h₆).trans (by norm_num)

theorem arc_scale (hd : Fl pin d) (hv : Fl (2/d) u) (hD : Fl (4/d) D) :
    |u-2/pin| ≤ 1e-32 ∧ |D-2*(2/pin)| ≤ 1e-32 := by
  have h₁ := argument_div (x:=2) (E:=1e-32) (by norm_num [pin,abs_div]) hd
    (by norm_num [pin,abs_div]) le_rfl (by norm_num [pin,abs_div]) hv
  have h₂ := argument_div (x:=4) (E:=1e-32) (by norm_num [pin,abs_div]) hd
    (by norm_num [pin,abs_div]) le_rfl (by norm_num [pin,abs_div]) hD
  rw [show 2*(2/pin)=4/pin by ring]
  exact ⟨h₁,h₂⟩

theorem original_domain (hi : i < 28) (hx : |x| ≤ 1) :
    |center12 i+span12*x| ≤ 3.4 ∧ |2*(center12 i+span12*x)/pin-1| ≤ 1.05 := by
  have hh : (i:ℝ) ≤ 27 := by exact_mod_cast (show i ≤ 27 by omega)
  rw [abs_le,abs_le]
  unfold center12 span12 pin
  norm_num
  constructor <;> constructor <;> linarith only [hh,Nat.cast_nonneg (α:=ℝ) i,
    (abs_le.mp hx).1,(abs_le.mp hx).2]

theorem continued_domain (hx : |x| ≤ 1) :
    |pin+0.035+0.04375*x| ≤ 3.4 ∧ |2*(pin+0.035+0.04375*x)/pin-1| ≤ 1.05 := by
  rw [abs_le,abs_le]
  unfold pin
  norm_num
  constructor <;> constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2]

theorem wide_argument (ha : Fl t a) (hl : Location a 0.10 x s)
    (ht : |t| ≤ 0.06) (hu : |u| ≤ 1) (hx : |x-u| ≤ 5e-31)
    (hd : Fl 0.16 d) (hy : Fl (s/d) y) :
    |(t+0.10*u)/0.16| ≤ 1 ∧ |y-(t+0.10*u)/0.16| ≤ 1e-30 := by
  have hb : |(t+0.10*u)/0.16| ≤ 1 :=
    div_bound (binary_sum ht (mul_bound (by rw [abs_le];norm_num : |(0.10:ℝ)| ≤ 0.10) hu))
      (by norm_num) (by norm_num)
  exact ⟨hb,argument_div (by norm_num) hd (hb.trans (by norm_num)) (by norm_num)
    ((wide_sharp ha hl ht hu hx).trans (by norm_num)) hy⟩

theorem local_argument (ha : Fl 0 a) (hl : Location a 0.004 x s)
    (hu : |u| ≤ 1) (hx : |x-u| ≤ 5e-31)
    (hy : Fl (s*250) y ∨ ∃ d, Fl 0.004 d ∧ Fl (s/d) y) :
    |y-u| ≤ 1e-30 := by
  have hs := local_sharp ha hl hu hx
  rcases hy with hy|⟨d,hd,hy⟩
  · have hb := mul_bound (by rw [abs_le];norm_num : |(0.004:ℝ)| ≤ 0.004) hu
    have hm : |(250:ℝ)| ≤ 250 := by norm_num
    have he := Round.chain (hy.err (mul_bound (transport hs hb) hm)) (times_bound hs hm)
    rw [show 0.004*u*250=u by ring] at he
    exact he.trans (by norm_num)
  have hb : |0.004*u/0.004| ≤ 3 := by rw [show 0.004*u/0.004=u by ring]; exact hu.trans (by norm_num)
  have he := argument_div le_rfl hd hb (E:=1e-30) (by norm_num) (hs.trans (by norm_num)) hy
  rwa [show 0.004*u/0.004=u by ring] at he

end Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence

end
end

-- V14NewGramBernsteinDomain c365c6206339dcafec7af258e38f6541a1d1f4885f3ec48782aee2b899a4fe08
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 22000
set_option maxHeartbeats 3600000
set_option Elab.async false
open V13.FixedPath
variable {a b k j : ℕ} {x : ℤ} {l : List ℤ} {τ z : ℂ}

open Set
variable {w : ℂ} {R x c : ℝ}

theorem real_basis (x : ℝ) (k : ℕ) : Tdisk k x = (cheb k x:ℂ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Tdisk,cheb]
  | one => simp [Tdisk,cheb]
  | more k ha hb =>
    rw [T_step,Recurrence.cheb_step,ha,hb]
    push_cast
    rfl

theorem real_derivative (x : ℝ) (k : ℕ) :
    Ddisk k x = (Recurrence.tangent x 1 k:ℂ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Ddisk,Recurrence.tangent]
  | one => simp [Ddisk,Recurrence.tangent]
  | more k ha hb =>
    rw [Ddisk,Recurrence.tangent_step,ha,hb,real_basis]
    push_cast
    ring

theorem real_weights (hx : |x| ≤ 1.05) (j : ℕ) :
    ‖Tdisk j x‖ ≤ ((69:ℕ)/50:ℝ)^j := by
  rw [real_basis,Complex.norm_real,Real.norm_eq_abs]
  convert (Recurrence.certified (hx.trans (by norm_num))).first j using 1
  norm_num

theorem real_cell (hx : |x| ≤ 1.25) (j : ℕ) :
    ‖Ddisk j x‖ ≤ j^2*((10:ℕ)/5:ℝ)^(j-1) := by
  have hr : Recurrence.Region 2 x := ⟨by norm_num,by linarith only [hx]⟩
  rw [real_derivative,Complex.norm_real,Real.norm_eq_abs]
  rw [show ((10:ℕ)/5:ℝ) = 2 by norm_num]
  simpa using hr.tangent_bound 1 j

theorem disk_cell (hz : ‖z‖ ≤ 3.5) (j : ℕ) :
    ‖Ddisk j z‖ ≤ j^2*((36:ℕ)/5:ℝ)^(j-1) := by
  have he := derivative_weights hz j
  rw [(first_T _ _).deriv] at he
  convert he using 1
  norm_num

theorem annulus (hw : ‖w‖ ∈ Set.Icc 1 R) : ‖jouk w‖ ≤ (R+1/R)/2 := by
  have hw' : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hw.1
  have hR : 0 < R := hw'.trans_le hw.2
  rw [jouk,norm_div,Complex.norm_ofNat]
  refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) (by norm_num)
  rw [norm_inv,←one_div]
  have hp : 1 ≤ R*‖w‖ := one_le_mul_of_one_le_of_one_le (hw.1.trans hw.2) hw.1
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr hp)]

def arcArg (θ : ℂ) := 2*θ/(pin:ℂ)-1

theorem original_weight (i : ℕ) (hi : i < 28) (hw : ‖w‖ ∈ Set.Icc 1 2.4) (j : ℕ) :
    ‖Tdisk j (arcArg (center12 i + span12*jouk w))‖ ≤ ((75:ℕ)/50:ℝ)^j := by
  have hc : |2*center12 i/pin-1| ≤ 1 := by
    have hh : (i:ℝ) ≤ 27 := by exact_mod_cast (show i ≤ 27 by omega)
    rw [abs_le]
    norm_num [center12,pin]
    constructor <;> linarith only [hh,Nat.cast_nonneg (α:=ℝ) i]
  rw [show ((75:ℕ)/50:ℝ) = 1.5 by norm_num]
  refine unit_near hc ?_ j
  rw [show arcArg (center12 i+span12*jouk w)-((2*center12 i/pin-1:ℝ):ℂ) =
    ((2*span12/pin:ℝ):ℂ)*jouk w by unfold arcArg;push_cast;ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (annulus hw) (abs_nonneg _)).trans
    (by norm_num [span12,pin,abs_div])

theorem continued_weight (hw : ‖w‖ ∈ Set.Icc 1 2.4) (j : ℕ) :
    ‖Tdisk j (arcArg (((pin+0.035:ℝ):ℂ) + (0.04375:ℝ)*jouk w))‖ ≤ ((75:ℕ)/50:ℝ)^j := by
  rw [show ((75:ℕ)/50:ℝ) = 1.5 by norm_num]
  refine unit_near (by norm_num : |(1:ℝ)| ≤ 1) ?_ j
  have hp : (pin:ℂ) ≠ 0 := by exact_mod_cast (by norm_num [pin] : pin ≠ 0)
  rw [show arcArg (((pin+0.035:ℝ):ℂ) + (0.04375:ℝ)*jouk w)-((1:ℝ):ℂ) =
    ((2/pin:ℝ):ℂ)*(((0.035:ℝ):ℂ)+(0.04375:ℝ)*jouk w)
    by unfold arcArg;push_cast;field_simp;ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (annulus hw) (abs_nonneg _))) (abs_nonneg _)).trans ?_
  norm_num [pin,abs_div]

theorem wide_weight (hc : |c| ≤ 0.06) (hw : ‖w‖ ∈ Set.Icc 1 1.9) (j : ℕ) :
    ‖Tdisk j (((c:ℂ)+(0.1:ℝ)*jouk w)/((0.16:ℝ):ℂ))‖ ≤ ((250:ℕ)/50:ℝ)^j := by
  have hs : ‖(c:ℂ)+(0.1:ℝ)*jouk w‖ ≤ 0.20 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
    exact (add_le_add hc (mul_le_mul_of_nonneg_left (annulus hw) (abs_nonneg _))).trans
      (by norm_num [abs_div])
  apply Tweight (by norm_num)
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs]
  norm_num [abs_div] at hs ⊢
  linarith only [hs]

theorem local_weight (hw : ‖w‖ ∈ Set.Icc 1 5) (j : ℕ) :
    ‖Tdisk j (jouk w)‖ ≤ ((250:ℕ)/50:ℝ)^j := by
  have h₀ : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hw.1
  rw [show ((250:ℕ)/50:ℝ) = 5 by norm_num]
  refine translated_bound (norm_pos_iff.mp h₀) hw.2 ?_ j
  rw [norm_inv,←one_div,div_le_iff₀ h₀]
  linarith only [hw.1]

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinDerivativeData 1ea7b77e96b639553880856e16cc05cf913fd887beee91bbd1680650a0b55cd3
section
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxHeartbeats 18000000
set_option maxRecDepth 27000
set_option Elab.async false
open Outer

/-- Integer majorants. The phase and cell bases are a/50 and b/5.
    Using a fixed denominator makes the comparisons exact. -/
def phaseNum (a k : ℕ) : List ℤ → ℕ
  | [] => 0
  | x::l => x.natAbs*a^k*50^(20-k) + phaseNum a (k+1) l

def slopeNum (a b k : ℕ) : Outer.Polynomial → ℕ
  | [] => 0
  | l::p => k^2*b^(k-1)*5^(10-(k-1))*phaseNum a 0 l + slopeNum a b (k+1) p

def slopeDen := 5^10*50^20*Outer.scale

def slopeCheck (a : ℕ) (p : Outer.Polynomial) : Bool :=
  decide (4*slopeNum a 10 0 p < slopeDen) &&
    decide (2*slopeNum 69 36 0 p < slopeDen)

theorem check12 : (List.finRange 12).all (fun i => slopeCheck 75 (Arc.cells i)) = true :=
  by decide +kernel

theorem checkWide : (List.finRange 13).all (fun i => slopeCheck 250 (Wide13.cells i)) = true :=
  by decide +kernel

theorem checkLocal : (List.finRange 13).all (fun i => slopeCheck 250 (Local13.cells i)) = true :=
  by decide +kernel

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinSlope e51634e0204ed72e2374011f7a1845fc7cc1d8343ba9eb6e28384a491a3193ff
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 22000
set_option maxHeartbeats 3600000
set_option Elab.async false
open V13.FixedPath
variable {a b k j : ℕ} {x : ℤ} {l : List ℤ} {p : Outer.Polynomial} {τ z : ℂ}

def phaseCap (a k : ℕ) (l : List ℤ) :=
  (phaseNum a k l:ℝ)/(50^20 * Outer.scale)
def slopeCap (a b k : ℕ) (p : Outer.Polynomial) :=
  (slopeNum a b k p:ℝ)/slopeDen

theorem phase_pos (a k : ℕ) (l : List ℤ) : 0 ≤ phaseCap a k l :=
  by unfold phaseCap; positivity

theorem phase_cons (a : ℕ) (hk : k ≤ 20) (x : ℤ) (l : List ℤ) :
    phaseCap a k (x::l) = (a/50:ℝ)^k * |Outer.ordinate x| + phaseCap a (k+1) l := by
  have he : (50:ℝ)^(20-k) = 50^20/50^k := by
    rw [eq_div_iff (by positivity),←pow_add,Nat.sub_add_cancel hk]
  rw [phaseCap,phaseCap,phaseNum,Nat.cast_add,add_div,add_left_inj,Outer.ordinate,
    abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) Outer.scale),div_pow]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_natAbs,
    Int.cast_abs,he]
  ring

theorem slope_cons (a b : ℕ) (hk : k ≤ 10) (l : List ℤ) (p : Outer.Polynomial) :
    slopeCap a b k (l::p) = k^2*(b/5:ℝ)^(k-1)*phaseCap a 0 l + slopeCap a b (k+1) p := by
  have he : (5:ℝ)^(10-(k-1)) = 5^10/5^(k-1) := by
    rw [eq_div_iff (by positivity),←pow_add,Nat.sub_add_cancel (by omega : k-1 ≤ 10)]
  rw [slopeCap,slopeCap,slopeNum,Nat.cast_add,add_div,add_left_inj,phaseCap,slopeDen,div_pow]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,he]
  ring

def phaseDot (τ : ℂ) (k : ℕ) : List ℤ → ℂ
  | [] => 0
  | a::l => Tdisk k τ * (Outer.ordinate a:ℂ) + phaseDot τ (k+1) l

def path (τ : ℂ) (k : ℕ) : Outer.Polynomial → ℂ → ℂ
  | [],_ => 0
  | l::p,z => Tdisk k z * phaseDot τ 0 l + path τ (k+1) p z

def slope (τ : ℂ) (k : ℕ) : Outer.Polynomial → ℂ → ℂ
  | [],_ => 0
  | l::p,z => Ddisk k z * phaseDot τ 0 l + slope τ (k+1) p z

theorem path_deriv (τ : ℂ) (k : ℕ) (p : Outer.Polynomial) (z : ℂ) :
    HasDerivAt (path τ k p) (slope τ k p z) z := by
  induction p generalizing k with
  | nil => exact hasDerivAt_const _ _
  | cons l p ih => exact ((first_T k z).mul_const _).add (ih (k+1))

theorem phase_bound (ht : ∀ j, ‖Tdisk j τ‖ ≤ (a/50:ℝ)^j) (hl : l.length+k ≤ 21) :
    ‖phaseDot τ k l‖ ≤ phaseCap a k l := by
  induction l generalizing k with
  | nil => simp [phaseDot,phaseCap,phaseNum]
  | cons x l ih =>
    rw [List.length_cons] at hl
    rw [phaseDot,phase_cons a (by omega : k ≤ 20)]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih (by omega)))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (ht k) (abs_nonneg _)

theorem slope_bound (ht : ∀ j, ‖Tdisk j τ‖ ≤ (a/50:ℝ)^j)
    (hz : ∀ j, ‖Ddisk j z‖ ≤ j^2*(b/5:ℝ)^(j-1))
    (hp : p.length+k ≤ 11) (hc : ∀ l ∈ p, l.length = 21) :
    ‖slope τ k p z‖ ≤ slopeCap a b k p := by
  induction p generalizing k with
  | nil => simp [slope,slopeCap,slopeNum]
  | cons l p ih =>
    rw [List.length_cons] at hp
    rw [slope,slope_cons a b (by omega : k ≤ 10)]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih (by omega)
      (fun x hx => hc _ (List.mem_cons_of_mem _ hx))))
    rw [norm_mul]
    exact mul_le_mul (hz k) (phase_bound ht (by rw [hc l (by simp)]))
      (norm_nonneg _) (by positivity)

theorem checked_slope {n : ℕ} (h : profile n p = true)
    (ht : ∀ j, ‖Tdisk j τ‖ ≤ (a/50:ℝ)^j)
    (hz : ∀ j, ‖Ddisk j z‖ ≤ j^2*(b/5:ℝ)^(j-1)) :
    ‖deriv (path τ 0 p) z‖ ≤ slopeCap a b 0 p := by
  obtain ⟨hp,hc,_⟩ := cell_clean h
  rw [(path_deriv _ _ _ _).deriv]
  exact slope_bound ht hz (by omega) (fun l hl => (hc _ hl).1)

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinCellDerivative f3b8ae2db60112ffba848ba51bcbe0e06f6b749d85f9714f2b960b807435275e
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 22000
set_option maxHeartbeats 3600000
set_option Elab.async false
open V13.FixedPath
variable {a b k j : ℕ} {x y c : ℝ} {l : List ℤ} {p : Outer.Polynomial} {τ z w : ℂ}


theorem phase_on_real (x : ℝ) (k : ℕ) (l : List ℤ) :
    phaseDot x k l = (Outer.evaluate x Outer.ordinate k l:ℂ) := by
  induction l generalizing k with
  | nil => simp [phaseDot,Outer.evaluate]
  | cons a l ih =>
    rw [phaseDot,Outer.evaluate,ih,same_cheb,real_basis]
    push_cast
    rfl

theorem path_on_real (x y : ℝ) (k : ℕ) (p : Outer.Polynomial) :
    path x k p y = (Outer.evaluate y (Outer.evaluate x Outer.ordinate 0) k p:ℂ) := by
  induction p generalizing k with
  | nil => simp [path,Outer.evaluate]
  | cons l p ih =>
    rw [path,Outer.evaluate,ih,same_cheb,real_basis,phase_on_real]
    push_cast
    rfl

theorem trial_real (x y : ℝ) (p : Outer.Polynomial) :
    path x 0 p y = (Outer.trial p x y:ℂ) := path_on_real x y 0 p

def strip (p : Outer.Polynomial) (τ : ℂ) :=
  ∀ y : ℝ, |y| ≤ 1.25 → ‖deriv (path τ 0 p) y‖ < 0.25

def disk (p : Outer.Polynomial) (x : ℝ) :=
  ∀ z : ℂ, ‖z‖ ≤ 3.5 → ‖deriv (path x 0 p) z‖ < 0.5

def region (a : ℕ) (p : Outer.Polynomial) :=
  (∀ τ : ℂ, (∀ j, ‖Tdisk j τ‖ ≤ (a/50:ℝ)^j) → strip p τ) ∧
    ∀ x : ℝ, |x| ≤ 1.05 → disk p x

theorem region_of_data {n : ℕ} (hf : profile n p = true) (hc : slopeCheck a p = true) :
    region a p := by
  simp only [slopeCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hp : (0:ℝ) < slopeDen := by norm_num [slopeDen,Outer.scale]
  constructor
  · intro τ hτ y hy
    refine (checked_slope hf hτ (real_cell hy)).trans_lt ?_
    rw [slopeCap,div_lt_iff₀ hp]
    have hh : 4*(slopeNum a 10 0 p:ℝ) < slopeDen := by exact_mod_cast hc.1
    linarith only [hh]
  · intro x hx z hz
    refine (checked_slope hf (real_weights hx) (disk_cell hz)).trans_lt ?_
    rw [slopeCap,div_lt_iff₀ hp]
    have hh : 2*(slopeNum 69 36 0 p:ℝ) < slopeDen := by exact_mod_cast hc.2
    linarith only [hh]

theorem region_all {n m : ℕ} {d : Fin (m+1) → List ℤ} {v : Fin m → Outer.Polynomial}
    (hf : checked n d v = true)
    (hc : (List.finRange m).all (fun i => slopeCheck a (v i)) = true) (i : Fin m) :
    region a (v i) := by
  rw [checked,Bool.and_eq_true] at hf
  exact region_of_data (List.all_eq_true.mp hf.2 i (List.mem_finRange i))
    (List.all_eq_true.mp hc i (List.mem_finRange i))

theorem arc_region : ∀ i, region 75 (Outer.Arc.cells i) := region_all twelve check12
theorem wide_region : ∀ i, region 250 (Outer.Wide13.cells i) := region_all wide checkWide
theorem local_region : ∀ i, region 250 (Outer.Local13.cells i) := region_all local13 checkLocal

theorem original_strip (j : ℕ) (hj : j < 28) (hw : ‖w‖ ∈ Set.Icc 1 2.4) (i : Fin 12) :
    strip (Outer.Arc.cells i) (arcArg (center12 j + span12*jouk w)) :=
  (arc_region i).1 _ (original_weight j hj hw)

theorem continued_strip (hw : ‖w‖ ∈ Set.Icc 1 2.4) (i : Fin 12) :
    strip (Outer.Arc.cells i) (arcArg (((pin+0.035:ℝ):ℂ) + (0.04375:ℝ)*jouk w)) :=
  (arc_region i).1 _ (continued_weight hw)

theorem wide_strip (hc : |c| ≤ 0.06) (hw : ‖w‖ ∈ Set.Icc 1 1.9) (i : Fin 13) :
    strip (Outer.Wide13.cells i) (((c:ℂ)+(0.1:ℝ)*jouk w)/((0.16:ℝ):ℂ)) :=
  (wide_region i).1 _ (wide_weight hc hw)

theorem local_strip (hw : ‖w‖ ∈ Set.Icc 1 5) (i : Fin 13) :
    strip (Outer.Local13.cells i) (jouk w) :=
  (local_region i).1 _ (local_weight hw)

theorem disk_im (h : disk p x) (hz : ‖z‖ ≤ 3.5) (shift : ℝ) :
    |(path x 0 p z - shift).im| < 1.8 := by
  have hh : ‖path x 0 p z - path x 0 p 0‖ ≤ 0.5*‖z-(0:ℂ)‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => (path_deriv _ _ _ _).differentiableAt)
      (fun t ht => (h t (by simpa [Metric.mem_closedBall,dist_eq_norm] using ht)).le)
      (convex_closedBall (0:ℂ) 3.5) (Metric.mem_closedBall_self (by norm_num))
      (by simpa [Metric.mem_closedBall,dist_eq_norm] using hz)
  have h₀ : path x 0 p 0 = (Outer.trial p x 0:ℂ) := by simpa using trial_real x 0 p
  have hi := (Complex.abs_im_le_norm _).trans hh
  simp only [h₀,Complex.sub_im,Complex.ofReal_im,sub_zero] at hi ⊢
  linarith only [hi,hz]

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinVelocityExact d62cb0a54fff403e5b0e6b968b19233062efd6b8d50cf324dfa95d84f469f128
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round Arithmetic
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

variable {f g : ℝ → ℝ} {a b : ℝ}

def velocityValue (x z d a : ℝ) (k : ℕ) (l : List ℤ) :=
  cheb k z * exactDot (tangent x d) 0 l -
    (tangent z 1 k * a) * exactDot (valuesAt x) 0 l

theorem tangent_linear (x d : ℝ) (k : ℕ) : tangent x d k = d*tangent x 1 k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [tangent]
  | one => simp [tangent]
  | more k ha hb => rw [tangent_step,tangent_step,ha,hb]; ring

theorem phase_deriv (hf : HasDerivAt f d t) (k : ℕ) (l : List ℤ) :
    HasDerivAt (fun u => Outer.evaluate (f u) Outer.ordinate k l)
      (exactDot (tangent (f t) d) k l) t := by
  induction l generalizing k with
  | nil => exact hasDerivAt_const t 0
  | cons a l ih =>
    simp only [Outer.evaluate,exactDot,same_cheb]
    exact ((tangent_deriv hf k).mul_const (Outer.ordinate a)).add (ih _)

theorem velocity_deriv (hf : HasDerivAt f d t) (hg : HasDerivAt g (-a) t)
    (k : ℕ) (p : Outer.Polynomial) :
    HasDerivAt (fun u => Outer.evaluate (g u) (Outer.evaluate (f u) Outer.ordinate 0) k p)
      (total (velocityValue (f t) (g t) d a) k p) t := by
  induction p generalizing k with
  | nil => exact hasDerivAt_const t 0
  | cons l p ih =>
    simp only [Outer.evaluate,total,same_cheb]
    have h₁ := ((tangent_deriv hg k).mul (phase_deriv hf 0 l)).add (ih (k+1))
    rw [tangent_linear (g t) (-a),←real_dot (f t) 0 l] at h₁
    rw [velocityValue]
    unfold valuesAt
    convert h₁ using 1
    ring

theorem fixed_position (hf : HasDerivAt f d t) (hg : HasDerivAt g (-a) t)
    (p : Outer.Polynomial) :
    HasDerivAt (fun u => Outer.trial p (f u) (g u))
      (total (velocityValue (f t) (g t) d a) 0 p) t :=
  velocity_deriv hf hg 0 p

theorem velocity_difference (x z d a b : ℝ) (k : ℕ) (p : Outer.Polynomial) :
    ((total (velocityValue x z d a) k p - total (velocityValue x z d b) k p:ℝ):ℂ) =
      (b-a:ℂ)*slope x k p z := by
  induction p generalizing k with
  | nil => simp [total,slope]
  | cons l p ih =>
    rw [total,total,add_sub_add_comm,Complex.ofReal_add,ih,slope,phase_on_real,real_derivative,
      ←real_dot x 0 l]
    unfold velocityValue
    unfold valuesAt
    push_cast
    ring

theorem velocity_error (h : strip p x) (hz : |z| ≤ 1.25)
    (he : |a-b| ≤ E) (d : ℝ) :
    |total (velocityValue x z d a) 0 p - total (velocityValue x z d b) 0 p| ≤ E*0.25 := by
  have hs := h z hz
  rw [(path_deriv _ _ _ _).deriv] at hs
  rw [←Real.norm_eq_abs,←Complex.norm_real,velocity_difference]
  rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  exact mul_le_mul he hs.le (norm_nonneg _) ((abs_nonneg _).trans he)

theorem region.real {q : ℕ} (h : region q p) (hq : 69 ≤ q) (hx : |x| ≤ 1.05) : strip p x := by
  refine h.1 _ (fun j => (real_weights hx j).trans ?_)
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hq) (by norm_num)

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end
