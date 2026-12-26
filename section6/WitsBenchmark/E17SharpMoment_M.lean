/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.Main93Facets

@[expose] public section

/-! ### E17SharpMoment -/
section
/-! E.17, sharp half-line risk, step 1. A mean-zero law on [-1/2,1/2] enters the two likelihood
integrals only through its second moment. The four constants are the extreme second-order quotients;
away from the centre they are the values at an end of the strip, by convexity of the likelihood and
of its derivative. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
set_option autoImplicit false
variable {a b w x y s m v A B : ℝ} {ν : Measure ℝ}

def hiA (a : ℝ) := max (a+1/4) (2*(Real.exp (a/2-1/8)-1))
def loA (a : ℝ) := min (a-1/4) (2*(1-Real.exp (-a/2-1/8)))
def hiB (x : ℝ) := max ((x+1/4)^2/2-1/2) (4*(Real.exp (x/2-1/8)-1-x/2))
def loB (x : ℝ) := min ((max (x-1/4) 0)^2/2-1/2) (4*(Real.exp (-x/2-1/8)-1+x/2))

/-! ### Elementary bounds of the exponential -/
theorem exp_neg_quad (hs : s ≤ 0) : Real.exp s ≤ 1+s+s^2/2 := by
  have h := Real.quadratic_le_exp_of_nonneg (neg_nonneg.mpr hs)
  have hp := Real.exp_pos s
  have he : Real.exp s*Real.exp (-s) = 1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have h₁ := mul_le_mul_of_nonneg_left h hp.le
  rw [he] at h₁
  have h₂ : 0 < 1-s+s^2/2 := by nlinarith only [sq_nonneg s,hs]
  have h₃ : 1 ≤ (1+s+s^2/2)*(1-s+s^2/2) := by nlinarith only [sq_nonneg (s^2)]
  by_contra! h₄
  nlinarith only [mul_lt_mul_of_pos_right h₄ h₂,h₁,h₃]

theorem exp_cubic_upper (hs : |s| ≤ 1) : Real.exp s ≤ 1+s+s^2/2+2/9*|s|^3 := by
  have h := (abs_le.mp (Real.exp_bound hs (n:=3) (by norm_num))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

theorem exp_cubic_lower (hs : |s| ≤ 1) : 1+s+s^2/2+s^3/6 ≤ Real.exp s := by
  have h := (abs_le.mp (Real.exp_bound hs (n:=5) (by norm_num))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have h₁ : |s|^5 ≤ s^4 := by
    have h₂ : |s|^4 = s^4 := by rw [←abs_pow,abs_of_nonneg (by positivity)]
    rw [pow_succ,h₂]
    exact mul_le_of_le_one_right (by positivity) hs
  have h₃ : 0 ≤ s^4 := by positivity
  linarith only [h,h₁,h₃]

/-! ### Convexity of the likelihood and of its derivative -/
def bump (b u : ℝ) := Real.exp (u*b-u^2/2)

theorem bump_d (b u : ℝ) : HasDerivAt (bump b) ((b-u)*bump b u) u := by
  have h := (((hasDerivAt_id' u).mul_const b).sub (((hasDerivAt_id' u).pow 2).div_const 2)).exp
  refine HasDerivAt.congr_deriv (h) (Eq.symm ?_)
  unfold bump
  norm_num
  ring

theorem bump_d2 (b u : ℝ) : HasDerivAt (fun u => (b-u)*bump b u) (((b-u)^2-1)*bump b u) u := by
  convert ((hasDerivAt_id' u).const_sub b).mul (bump_d b u) using 1
  ring

theorem bump_d3 (b u : ℝ) :
    HasDerivAt (fun u => ((b-u)^2-1)*bump b u) (((b-u)^3-3*(b-u))*bump b u) u := by
  convert ((((hasDerivAt_id' u).const_sub b).pow 2).sub_const 1).mul (bump_d b u) using 1
  norm_num
  ring

theorem bump_pos (b u : ℝ) : 0 < bump b u := Real.exp_pos _
theorem bump_zero (b : ℝ) : bump b 0 = 1 := by norm_num [bump]
theorem bump_half (b : ℝ) : bump b (1/2) = Real.exp (b/2-1/8) := by unfold bump;ring_nf

theorem convex_from {f g h : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (h₁ : ∀ x, HasDerivAt f (g x) x) (h₂ : ∀ x, HasDerivAt g (h x) x)
    (h₃ : ∀ x ∈ D, 0 ≤ h x) : ConvexOn ℝ D f := by
  have e₁ : deriv f = g := funext fun x => (h₁ x).deriv
  have e₂ : deriv g = h := funext fun x => (h₂ x).deriv
  refine convexOn_of_deriv2_nonneg' hD (fun x _ => (h₁ x).differentiableAt.differentiableWithinAt) ?_ ?_
  · rw [e₁]
    exact fun x _ => (h₂ x).differentiableAt.differentiableWithinAt
  intro x hx
  change 0 ≤ deriv (deriv f) x
  rw [e₁,e₂]
  exact h₃ x hx

/-- A function with convex derivative has increasing second-order quotients. -/
theorem second_quotient {f g : ℝ → ℝ} {d : ℝ} (h₁ : ∀ x, HasDerivAt f (g x) x)
    (hc : ConvexOn ℝ (Icc 0 d) g) (hw : 0 < w) (hd : w ≤ d) :
    f w-f 0-g 0*w ≤ (f d-f 0-g 0*d)/d^2*w^2 := by
  have hp := hw.trans_le hd
  set C := (f d-f 0-g 0*d)/d^2 with hC
  have hC' : C*d^2 = f d-f 0-g 0*d := by rw [hC];field_simp
  let P := fun x => f x-f 0-g 0*x-C*x^2
  have hP (x : ℝ) : HasDerivAt P (g x-g 0-2*C*x) x := by
    convert (((h₁ x).sub_const (f 0)).sub ((hasDerivAt_id' x).const_mul (g 0))).sub
      (((hasDerivAt_id' x).pow 2).const_mul C) using 1
    norm_num
    ring
  have p₀ : P 0 = 0 := by simp [P]
  have p₁ : P d = 0 := by change f d-f 0-g 0*d-C*d^2=0;linarith only [hC']
  have hct : Continuous P := continuous_iff_continuousAt.mpr fun x => (hP x).continuousAt
  by_contra! hh
  have p₂ : 0 < P w := by change 0 < f w-f 0-g 0*w-C*w^2;linarith only [hh]
  have hw' : w < d := by
    refine lt_of_le_of_ne hd ?_
    intro he
    rw [he,p₁] at p₂
    exact p₂.false
  obtain ⟨x,hx,ex⟩ := exists_hasDerivAt_eq_slope P (fun x => g x-g 0-2*C*x) hw hct.continuousOn
    (fun x _ => hP x)
  obtain ⟨y,hy,ey⟩ := exists_hasDerivAt_eq_slope P (fun x => g x-g 0-2*C*x) hw' hct.continuousOn
    (fun x _ => hP x)
  have dx : 0 < g x-g 0-2*C*x := by rw [ex,p₀];exact div_pos (by linarith only [p₂]) (by linarith only [hw])
  have dy : g y-g 0-2*C*y < 0 := by
    rw [ey,p₁]
    exact div_neg_of_neg_of_pos (by linarith only [p₂]) (by linarith only [hw'])
  have y₀ : 0 < y := hw.trans hy.1
  have xy : x < y := hx.2.trans hy.1
  have hv := hc.2 (show (0:ℝ) ∈ Icc 0 d from ⟨le_rfl,hp.le⟩) (show y ∈ Icc 0 d from ⟨y₀.le,hy.2.le⟩)
    (show 0 ≤ 1-x/y by rw [sub_nonneg,div_le_one y₀];exact xy.le) (show 0 ≤ x/y from (div_pos hx.1 y₀).le)
    (by ring)
  have ez : (1-x/y)•(0:ℝ)+(x/y)•y = x := by
    simp only [smul_eq_mul,mul_zero,zero_add]
    exact div_mul_cancel₀ _ y₀.ne'
  rw [ez] at hv
  simp only [smul_eq_mul] at hv
  have h₂ : g x-g 0-2*C*x ≤ x/y*(g y-g 0-2*C*y) := by
    have e₂ : x/y*(2*C*y) = 2*C*x := by field_simp
    linarith only [hv,e₂]
  linarith only [dx,h₂,mul_neg_of_pos_of_neg (div_pos hx.1 y₀) dy]

theorem half_convex (hb : b ≤ -1 ∨ 3/2 ≤ b) (hw : 0 ≤ w) (hw' : w ≤ 1/2) :
    bump b w ≤ 1+2*(Real.exp (b/2-1/8)-1)*w := by
  have hc := convex_from (convex_Icc (0:ℝ) (1/2)) (bump_d b) (bump_d2 b) (by
    intro x hx
    refine mul_nonneg ?_ (bump_pos b x).le
    rcases hb with h|h <;> nlinarith only [h,hx.1,hx.2])
  have h := hc.2 (show (0:ℝ) ∈ Icc (0:ℝ) (1/2) by constructor <;> norm_num)
    (show (1/2:ℝ) ∈ Icc (0:ℝ) (1/2) by constructor <;> norm_num)
    (show 0 ≤ 1-2*w by linarith only [hw']) (show 0 ≤ 2*w by linarith only [hw]) (by ring)
  have e : (1-2*w)•(0:ℝ)+(2*w)•(1/2:ℝ) = w := by simp only [smul_eq_mul];ring
  rw [e,bump_zero,bump_half] at h
  simp only [smul_eq_mul] at h
  linarith only [h]

theorem third_upper (hb : 9/4 ≤ b) (hw : 0 < w) (hw' : w ≤ 1/2) :
    bump b w ≤ 1+w*b+4*(Real.exp (b/2-1/8)-1-b/2)*w^2 := by
  have hc := convex_from (convex_Icc (0:ℝ) (1/2)) (bump_d2 b) (bump_d3 b) (by
    intro x hx
    refine mul_nonneg ?_ (bump_pos b x).le
    have h : 7/4 ≤ b-x := by linarith only [hb,hx.2]
    have h₁ : 3 ≤ (b-x)^2 := by nlinarith only [h]
    nlinarith only [h,h₁])
  have h := second_quotient (bump_d b) hc hw hw'
  rw [bump_half,bump_zero] at h
  norm_num at h ⊢
  linarith only [h]

theorem third_lower (hb : b ≤ -(7/4)) (hw : 0 < w) (hw' : w ≤ 1/2) :
    1+w*b+4*(Real.exp (b/2-1/8)-1-b/2)*w^2 ≤ bump b w := by
  have hc := convex_from (convex_Icc (0:ℝ) (1/2)) (fun x => (bump_d2 b x).fun_neg)
    (fun x => (bump_d3 b x).fun_neg) (by
    intro x hx
    have h : 7/4 ≤ x-b := by linarith only [hb,hx.1]
    have h₁ : 3 ≤ (x-b)^2 := by nlinarith only [h]
    have h₂ : 0 ≤ (x-b)^3-3*(x-b) := by nlinarith only [h,h₁]
    have h₃ := mul_nonneg h₂ (bump_pos b x).le
    linarith only [h₃])
  have h := second_quotient (fun x => (bump_d b x).fun_neg) hc hw hw'
  rw [bump_half,bump_zero] at h
  norm_num at h ⊢
  linarith only [h]

/-! ### The four pointwise bounds -/
theorem slope_high (a : ℝ) (hw : |w| ≤ 1/2) :
    w*Real.exp (w*a-w^2/2) ≤ w+hiA a*w^2 := by
  obtain ⟨w₁,w₂⟩ := abs_le.mp hw
  rcases le_or_gt w 0 with h|h
  · have h₁ := mul_le_mul_of_nonpos_left (Real.add_one_le_exp (w*a-w^2/2)) h
    have h₂ := mul_le_mul_of_nonneg_right (le_max_left (a+1/4) (2*(Real.exp (a/2-1/8)-1))) (sq_nonneg w)
    change (a+1/4)*w^2 ≤ hiA a*w^2 at h₂
    nlinarith only [h₁,h₂,mul_nonneg (sq_nonneg w) (show 0 ≤ w+1/2 by linarith only [w₁])]
  suffices hh : Real.exp (w*a-w^2/2) ≤ 1+hiA a*w by
    nlinarith only [mul_le_mul_of_nonneg_left hh h.le]
  by_cases hb : a ≤ -1 ∨ 3/2 ≤ a
  · refine (half_convex hb h.le w₂).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (le_max_right (a+1/4) (2*(Real.exp (a/2-1/8)-1))) h.le,
      show hiA a*w = max (a+1/4) (2*(Real.exp (a/2-1/8)-1))*w from rfl]
  push_neg at hb
  obtain ⟨a₁,a₂⟩ := hb
  have h₂ := mul_le_mul_of_nonneg_right (le_max_left (a+1/4) (2*(Real.exp (a/2-1/8)-1))) h.le
  change (a+1/4)*w ≤ hiA a*w at h₂
  refine le_trans ?_ (add_le_add_right h₂ 1)
  have t₀ : |a-w/2| ≤ 3/2-w/2 := abs_le.mpr ⟨by linarith only [a₁,w₂],by linarith only [a₂]⟩
  have t₁ : 0 ≤ |a-w/2| := abs_nonneg _
  have es : w*a-w^2/2 = w*(a-w/2) := by ring
  have ea : |w*(a-w/2)| = w*|a-w/2| := by rw [abs_mul,abs_of_pos h]
  set t := |a-w/2| with ht
  have st : w*t ≤ 5/8 := by nlinarith only [t₀,h,w₂,mul_le_mul_of_nonneg_left t₀ h.le]
  have hs := exp_cubic_upper (s:=w*(a-w/2)) (by rw [ea];linarith only [st])
  rw [ea] at hs
  rw [es]
  refine hs.trans ?_
  have e₁ : (w*(a-w/2))^2 = (w*t)^2 := by rw [ht,←ea,sq_abs]
  rw [e₁]
  have h₃ : (w*t)^2/2+2/9*(w*t)^3 ≤ 23/36*(w*t)^2 := by
    nlinarith only [mul_nonneg (sq_nonneg (w*t)) (show 0 ≤ 5/8-w*t by linarith only [st])]
  have h₄ : (w*t)^2 ≤ (w*(3/2-w/2))^2 :=
    pow_le_pow_left₀ (mul_nonneg h.le t₁) (mul_le_mul_of_nonneg_left t₀ h.le) 2
  have h₅ : 23/36*(w*(3/2-w/2)^2) ≤ w/2+1/4 := by
    nlinarith only [h,w₂,mul_nonneg h.le (show 0 ≤ 1/2-w by linarith only [w₂]),
      mul_nonneg (mul_nonneg h.le h.le) (show 0 ≤ 1/2-w by linarith only [w₂])]
  have h₆ : 23/36*(w*(3/2-w/2))^2 ≤ w*(w/2+1/4) := by nlinarith only [mul_le_mul_of_nonneg_left h₅ h.le]
  linarith only [h₃,h₄,h₆]

theorem hiA_neg (a : ℝ) : loA a = -hiA (-a) := by
  unfold loA hiA
  rw [←min_neg_neg]
  congr 1 <;> ring

theorem slope_low (a : ℝ) (hw : |w| ≤ 1/2) :
    w+loA a*w^2 ≤ w*Real.exp (w*a-w^2/2) := by
  have h := slope_high (w:=-w) (-a) (by rwa [abs_neg])
  rw [neg_mul_neg,neg_sq] at h
  rw [hiA_neg]
  linarith only [h]

theorem rise_high₀ (hx : 0 ≤ x) (hw : |w| ≤ 1/2) :
    Real.exp (w*x-w^2/2) ≤ 1+w*x+hiB x*w^2 := by
  obtain ⟨w₁,w₂⟩ := abs_le.mp hw
  have b₁ := mul_le_mul_of_nonneg_right (le_max_left ((x+1/4)^2/2-1/2)
    (4*(Real.exp (x/2-1/8)-1-x/2))) (sq_nonneg w)
  have b₂ := mul_le_mul_of_nonneg_right (le_max_right ((x+1/4)^2/2-1/2)
    (4*(Real.exp (x/2-1/8)-1-x/2))) (sq_nonneg w)
  change _ ≤ hiB x*w^2 at b₁ b₂
  have es : w*x-w^2/2 = w*(x-w/2) := by ring
  have key (h : w*(x-w/2) ≤ 0) (ht : (x-w/2)^2 ≤ (x+1/4)^2) :
      Real.exp (w*x-w^2/2) ≤ 1+w*x+hiB x*w^2 := by
    have h₁ := exp_neg_quad h
    rw [es]
    nlinarith only [h₁,b₁,mul_le_mul_of_nonneg_left ht (sq_nonneg w)]
  rcases le_or_gt w 0 with h|h
  · exact key (mul_nonpos_of_nonpos_of_nonneg h (by linarith only [hx,h]))
      (pow_le_pow_left₀ (by linarith only [hx,h]) (by linarith only [w₁]) 2)
  rcases le_or_gt (9/4) x with h'|h'
  · refine (third_upper h' h w₂).trans ?_
    linarith only [b₂]
  rcases le_or_gt (x-w/2) 0 with h₁|h₁
  · refine key (mul_nonpos_of_nonneg_of_nonpos h.le h₁) ?_
    rw [←neg_sq (x-w/2)]
    exact pow_le_pow_left₀ (by linarith only [h₁]) (by linarith only [hx,w₂]) 2
  obtain ⟨t,ht⟩ : ∃ t, t = x-w/2 := ⟨_,rfl⟩
  rw [←ht] at h₁
  have t₂ : t ≤ 9/4-w/2 := by linarith only [ht,h']
  have st : w*t ≤ 1 := by
    have q₁ : w*t ≤ w*(9/4-w/2) := mul_le_mul_of_nonneg_left t₂ h.le
    have q₂ : 0 ≤ (1/2-w)*(2-w/2) := mul_nonneg (by linarith only [w₂]) (by linarith only [w₂])
    linarith only [q₁,q₂]
  have p := mul_pos h h₁
  have hs := exp_cubic_upper (s:=w*t) (by rw [abs_of_pos p];exact st)
  rw [abs_of_pos p] at hs
  rw [es,←ht]
  refine hs.trans ?_
  have h₂ : 4/9*(w*t^2) ≤ w+1/2 := by
    have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁.le t₂ 2) h.le
    nlinarith only [h₃,h,w₂,mul_nonneg h.le (show 0 ≤ 1/2-w by linarith only [w₂]),
      mul_nonneg (mul_nonneg h.le h.le) (show 0 ≤ 1/2-w by linarith only [w₂])]
  have h₃ : t^2+4/9*(w*t^2)*t ≤ (x+1/4)^2 := by
    have e : x = t+w/2 := by linarith only [ht]
    rw [e]
    nlinarith only [mul_le_mul_of_nonneg_right h₂ h₁.le,sq_nonneg (w/2+1/4)]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg w)
  have e : w*x = w*t+w^2/2 := by rw [ht];ring
  rw [e]
  nlinarith only [h₄,b₁]

theorem rise_low₀ (_ : 0 ≤ x) (hw : |w| ≤ 1/2) :
    1+w*x+loB x*w^2 ≤ Real.exp (w*x-w^2/2) := by
  obtain ⟨w₁,w₂⟩ := abs_le.mp hw
  have b₁ := mul_le_mul_of_nonneg_right (min_le_left ((max (x-1/4) 0)^2/2-1/2)
    (4*(Real.exp (-x/2-1/8)-1+x/2))) (sq_nonneg w)
  have b₂ := mul_le_mul_of_nonneg_right (min_le_right ((max (x-1/4) 0)^2/2-1/2)
    (4*(Real.exp (-x/2-1/8)-1+x/2))) (sq_nonneg w)
  change loB x*w^2 ≤ _ at b₁ b₂
  have es : w*x-w^2/2 = w*(x-w/2) := by ring
  have small (h : x ≤ 1/4) : 1+w*x+loB x*w^2 ≤ Real.exp (w*x-w^2/2) := by
    rw [max_eq_right (by linarith only [h])] at b₁
    linarith only [b₁,Real.add_one_le_exp (w*x-w^2/2)]
  rcases le_or_gt x (1/4) with h₀|h₀
  · exact small h₀
  rw [max_eq_left (by linarith only [h₀])] at b₁
  rcases le_or_gt 0 w with h|h
  · have t₁ : x-1/4 ≤ x-w/2 := by linarith only [w₂]
    have t₂ : 0 ≤ x-w/2 := by linarith only [w₂,h₀]
    have h₁ := Real.quadratic_le_exp_of_nonneg (mul_nonneg h t₂)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [h₀]) t₁ 2) (sq_nonneg w)
    rw [es]
    nlinarith only [h₁,h₂,b₁]
  rcases le_or_gt (7/4) x with h'|h'
  · have h₁ := third_lower (b:=-x) (w:=-w) (by linarith only [h']) (by linarith only [h]) (by linarith only [w₁])
    have e : bump (-x) (-w) = Real.exp (w*x-w^2/2) := by unfold bump;ring_nf
    rw [e,neg_mul_neg,neg_sq] at h₁
    refine le_trans ?_ h₁
    linarith only [b₂]
  -- the short branch: a cubic lower bound of the exponential
  obtain ⟨y,rfl⟩ : ∃ y, w = -y := ⟨-w,(neg_neg w).symm⟩
  have y₁ : 0 < y := by linarith only [h]
  have y₂ : y ≤ 1/2 := by linarith only [w₁]
  obtain ⟨t,ht⟩ : ∃ t, t = x+y/2 := ⟨_,rfl⟩
  have t₁ : y/2+1/4 ≤ t := by linarith only [ht,h₀]
  have t₂ : t ≤ 2 := by linarith only [ht,h',y₂]
  have t₀ : 0 < t := by linarith only [t₁,y₁]
  have p := mul_pos y₁ t₀
  have st : y*t ≤ 1 := by nlinarith only [mul_le_mul y₂ t₂ t₀.le (by norm_num)]
  have hs := exp_cubic_lower (s:=-(y*t)) (by rw [abs_neg,abs_of_pos p];exact st)
  have e₁ : -y*x-(-y)^2/2 = -(y*t) := by rw [ht];ring
  rw [e₁]
  refine le_trans ?_ hs
  have hf : (x-1/4)^2 ≤ t^2-y*t^3/3 := by
    have e : x = t-y/2 := by linarith only [ht]
    rw [e]
    have c₁ : 0 ≤ (t-(y/2+1/4))*(2-t) := mul_nonneg (by linarith only [t₁]) (by linarith only [t₂])
    have c₂ : t^3 ≤ (4+2*(y/2+1/4)+(y/2+1/4)^2)*t-(2*(y/2+1/4)*(2+(y/2+1/4))) := by
      nlinarith only [mul_nonneg c₁ (show 0 ≤ t+(y/2+1/4)+2 by linarith only [t₀,y₁])]
    have c₃ := mul_le_mul_of_nonneg_left c₂ y₁.le
    nlinarith only [c₃,t₁,t₂,y₁,y₂,mul_nonneg (show 0 ≤ t-(y/2+1/4) by linarith only [t₁]) y₁.le,
      mul_nonneg (show 0 ≤ t-(y/2+1/4) by linarith only [t₁]) (show 0 ≤ 1/2-y by linarith only [y₂]),
      mul_nonneg (mul_nonneg (show 0 ≤ t-(y/2+1/4) by linarith only [t₁]) y₁.le)
        (show 0 ≤ 1/2-y by linarith only [y₂]),mul_nonneg y₁.le (show 0 ≤ 1/2-y by linarith only [y₂]),
      mul_nonneg (mul_nonneg y₁.le y₁.le) (show 0 ≤ 1/2-y by linarith only [y₂])]
  have h₄ := mul_le_mul_of_nonneg_left hf (sq_nonneg y)
  have e₂ : y*x = y*t-y^2/2 := by rw [ht];ring
  nlinarith only [h₄,b₁,e₂]

theorem fold_abs (w a : ℝ) : ∃ u : ℝ, |u| = |w| ∧ u*|a| = w*a ∧ u^2 = w^2 := by
  rcases le_total 0 a with h|h
  · exact ⟨w,rfl,by rw [abs_of_nonneg h],rfl⟩
  exact ⟨-w,abs_neg w,by rw [abs_of_nonpos h,neg_mul_neg],neg_sq w⟩

theorem rise_high (a : ℝ) (hw : |w| ≤ 1/2) :
    Real.exp (w*a-w^2/2) ≤ 1+w*a+hiB |a| *w^2 := by
  obtain ⟨u,h₁,h₂,h₃⟩ := fold_abs w a
  rw [←h₂,←h₃]
  exact rise_high₀ (abs_nonneg a) (by rwa [h₁])

theorem rise_low (a : ℝ) (hw : |w| ≤ 1/2) :
    1+w*a+loB |a| *w^2 ≤ Real.exp (w*a-w^2/2) := by
  obtain ⟨u,h₁,h₂,h₃⟩ := fold_abs w a
  rw [←h₂,←h₃]
  exact rise_low₀ (abs_nonneg a) (by rwa [h₁])

/-! ### Integration -/
/-- Step 1. Four constants with the pointwise property bound the two likelihood integrals of a
narrow law to second order; `m` is its second moment. -/
theorem second_order [IsProbabilityMeasure ν] (h : Narrow ν v) (a : ℝ) {A₀ A₁ B₀ B₁ : ℝ}
    (hA₀ : ∀ w, |w| ≤ 1/2 → w+A₀*w^2 ≤ w*Real.exp (w*a-w^2/2))
    (hA₁ : ∀ w, |w| ≤ 1/2 → w*Real.exp (w*a-w^2/2) ≤ w+A₁*w^2)
    (hB₀ : ∀ w, |w| ≤ 1/2 → 1+w*a+B₀*w^2 ≤ Real.exp (w*a-w^2/2))
    (hB₁ : ∀ w, |w| ≤ 1/2 → Real.exp (w*a-w^2/2) ≤ 1+w*a+B₁*w^2) :
    ratioD ν a ∈ Icc (A₀*∫ x, x^2 ∂ν) (A₁*∫ x, x^2 ∂ν) ∧
    ratioF ν a ∈ Icc (1+B₀*∫ x, x^2 ∂ν) (1+B₁*∫ x, x^2 ∂ν) := by
  have i₁ : Integrable (fun w : ℝ => w) ν := h.strip.int continuous_id'
  have i₂ : Integrable (fun w : ℝ => w^2) ν := h.strip.int (by fun_prop)
  have j₁ : Integrable (fun w : ℝ => w*Real.exp (w*a-w^2/2)) ν := h.strip.int (by fun_prop)
  have j₂ : Integrable (fun w : ℝ => Real.exp (w*a-w^2/2)) ν := h.strip.int (by fun_prop)
  have lim : ∀ᵐ w ∂ν, |w| ≤ 1/2 := h.limit.mono fun w hw => hw.trans_eq (by norm_num)
  have iA (C : ℝ) : Integrable (fun w : ℝ => w+C*w^2) ν := i₁.add (i₂.const_mul C)
  have k₁ : Integrable (fun w : ℝ => 1+w*a) ν := (integrable_const 1).add (i₁.mul_const a)
  have iB (C : ℝ) : Integrable (fun w : ℝ => 1+w*a+C*w^2) ν := k₁.add (i₂.const_mul C)
  have eA (C : ℝ) : (∫ w, w+C*w^2 ∂ν) = C*∫ x, x^2 ∂ν := by
    rw [integral_add i₁ (i₂.const_mul C),h.zero,integral_const_mul,zero_add]
  have eB (C : ℝ) : (∫ w, 1+w*a+C*w^2 ∂ν) = 1+C*∫ x, x^2 ∂ν := by
    rw [integral_add k₁ (i₂.const_mul C),integral_add (integrable_const 1) (i₁.mul_const a),
      integral_mul_const,h.zero,integral_const_mul,integral_const,probReal_univ,
      one_smul,zero_mul,add_zero]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [←eA]
    exact integral_mono_ae (iA _) j₁ (lim.mono fun w hw => hA₀ w hw)
  · rw [←eA]
    exact integral_mono_ae j₁ (iA _) (lim.mono fun w hw => hA₁ w hw)
  · rw [←eB]
    exact integral_mono_ae (iB _) j₂ (lim.mono fun w hw => hB₀ w hw)
  rw [←eB]
  exact integral_mono_ae j₂ (iB _) (lim.mono fun w hw => hB₁ w hw)

/-- The version with the bound of the variance, for nonnegative constants. -/
theorem second_order_upper [IsProbabilityMeasure ν] (h : Narrow ν v) (a : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : ∀ w, |w| ≤ 1/2 → w*Real.exp (w*a-w^2/2) ≤ w+A*w^2)
    (h₂ : ∀ w, |w| ≤ 1/2 → Real.exp (w*a-w^2/2) ≤ 1+w*a+B*w^2) :
    ratioD ν a ≤ A*v ∧ ratioF ν a ≤ 1+B*v := by
  obtain ⟨⟨_,h₃⟩,_,h₄⟩ := second_order h a (fun _ hw => slope_low a hw) h₁ (fun _ hw => rise_low a hw) h₂
  exact ⟨h₃.trans (mul_le_mul_of_nonneg_left h.variance hA),
    h₄.trans (add_le_add_right (mul_le_mul_of_nonneg_left h.variance hB) 1)⟩

theorem second_order_lower [IsProbabilityMeasure ν] (h : Narrow ν v) (a : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : ∀ w, |w| ≤ 1/2 → w-A*w^2 ≤ w*Real.exp (w*a-w^2/2))
    (h₂ : ∀ w, |w| ≤ 1/2 → 1+w*a-B*w^2 ≤ Real.exp (w*a-w^2/2)) :
    -(A*v) ≤ ratioD ν a ∧ 1-B*v ≤ ratioF ν a := by
  obtain ⟨⟨h₃,_⟩,h₄,_⟩ := second_order h a (A₀:=-A) (B₀:=-B)
    (fun w hw => by linarith only [h₁ w hw]) (fun _ hw => slope_high a hw)
    (fun w hw => by linarith only [h₂ w hw]) (fun _ hw => rise_high a hw)
  have h₅ := mul_le_mul_of_nonneg_left h.variance hA
  have h₆ := mul_le_mul_of_nonneg_left h.variance hB
  constructor <;> linarith only [h₃,h₄,h₅,h₆]

/-- The two integrals with the explicit constants. -/
theorem likelihood_box [IsProbabilityMeasure ν] (h : Narrow ν v) (a : ℝ) :
    ∃ m : ℝ, 0 ≤ m ∧ m ≤ v ∧ ratioD ν a ∈ Icc (loA a*m) (hiA a*m) ∧
      ratioF ν a ∈ Icc (1+loB |a| *m) (1+hiB |a| *m) := by
  have hh := second_order h a (fun _ hw => slope_low a hw) (fun _ hw => slope_high a hw)
    (fun _ hw => rise_low a hw) (fun _ hw => rise_high a hw)
  exact ⟨_,integral_nonneg (fun _ => sq_nonneg _),h.variance,hh.1,hh.2⟩

/-! ### Monotonicity of the constants -/
theorem hiA_mono (h : a ≤ b) : hiA a ≤ hiA b :=
  max_le_max (by linarith only [h]) (by
    linarith only [Real.exp_le_exp.mpr (show a/2-1/8 ≤ b/2-1/8 by linarith only [h])])

theorem loA_mono (h : a ≤ b) : loA a ≤ loA b := by
  rw [hiA_neg,hiA_neg]
  exact neg_le_neg (hiA_mono (neg_le_neg h))

theorem hiB_mono (hx : 0 ≤ x) (h : x ≤ y) : hiB x ≤ hiB y := by
  have h₀ : (x+1/4)^2 ≤ (y+1/4)^2 := pow_le_pow_left₀ (by linarith only [hx]) (by linarith only [h]) 2
  refine max_le ((by linarith only [h₀] : _ ≤ (y+1/4)^2/2-1/2).trans (le_max_left _ _)) ?_
  rcases le_total x (1/4) with h₁|h₁
  · have h₂ := exp_neg_quad (s:=x/2-1/8) (by linarith only [h₁])
    refine le_trans ?_ (le_max_left _ _)
    nlinarith only [h₂,h₀,hx]
  refine le_trans ?_ (le_max_right _ _)
  have h₂ := Real.add_one_le_exp ((y-x)/2)
  have h₃ : 1 ≤ Real.exp (x/2-1/8) := Real.one_le_exp (by linarith only [h₁])
  have h₄ : Real.exp (y/2-1/8) = Real.exp (x/2-1/8)*Real.exp ((y-x)/2) := by
    rw [←Real.exp_add];ring_nf
  rw [h₄]
  nlinarith only [mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans h₃),
    mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h)]

theorem loB_mono (hx : 0 ≤ x) (h : x ≤ y) : loB x ≤ loB y := by
  apply min_le_min
  · have h₀ : (max (x-1/4) 0)^2 ≤ (max (y-1/4) 0)^2 :=
      pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith only [h]) le_rfl) 2
    linarith only [h₀]
  have h₂ := Real.add_one_le_exp ((x-y)/2)
  have h₃ : Real.exp (-x/2-1/8) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hx])
  have h₄ : Real.exp (-y/2-1/8) = Real.exp (-x/2-1/8)*Real.exp ((x-y)/2) := by
    rw [←Real.exp_add];ring_nf
  rw [h₄]
  nlinarith only [mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (-x/2-1/8)).le,
    mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h)]

end Wits.Gaussian.V14.Adjacent
end
end

/-! ### Main93Exp -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
set_option Elab.async false
variable {a d : ℤ} {x : ℝ}
-- The fixed point lower approximation from V14NewGramAbstractExpDown.
def precision : ℕ := 10^64
def ofNat (a : ℕ) := (a:ℝ)/precision

def start (a d : ℤ) := ((d*2^52+a).toNat * precision) / (d*2^52).toNat

def repeatSq (b : ℕ) : ℕ → ℕ
  | 0 => b
  | n+1 => repeatSq (b*b/precision) n

def expDown (a d : ℤ) := repeatSq (start a d) 52

theorem prec_pos : 0 < (precision:ℝ) := by norm_num [precision]

theorem rounded (m n : ℕ) (hn : 0 < (n:ℝ)) :
    ((m/n:ℕ):ℝ) ≤ (m:ℝ)/n := by
  rw [le_div_iff₀ hn]
  exact_mod_cast Nat.div_mul_le_self m n

theorem start_le (hd : 0 < d) :
    ofNat (start a d) ≤ Real.exp (((a:ℝ)/d) / 2^52) := by
  by_cases hh : 0 ≤ d*2^52+a
  · have h₁ : 0 < (d:ℝ) := by exact_mod_cast hd
    have h₂ : 0 < d*2^52 := by positivity
    have hp := prec_pos
    have hu : ((d*2^52).toNat:ℝ) = (d:ℝ)*2^52 := by
      rw [←Int.cast_natCast,Int.toNat_of_nonneg h₂.le]
      push_cast
      norm_num
    have hv : ((d*2^52+a).toNat:ℝ) = (d:ℝ)*2^52+a := by
      rw [←Int.cast_natCast,Int.toNat_of_nonneg hh]
      push_cast
      norm_num
    apply le_trans _ (Real.add_one_le_exp _)
    unfold ofNat start
    refine (div_le_div_of_nonneg_right (rounded _ _ (by rw [hu];positivity)) hp.le).trans ?_
    rw [Nat.cast_mul,hu,hv]
    exact le_of_eq (by field_simp;ring)
  rw [start,Int.toNat_eq_zero.mpr (lt_of_not_ge hh).le]
  simp [ofNat,(Real.exp_pos _).le]

theorem squared {b : ℕ} : ofNat (b*b/precision) ≤ ofNat b * ofNat b := by
  unfold ofNat
  refine (div_le_div_of_nonneg_right (rounded _ _ prec_pos) prec_pos.le).trans ?_
  rw [Nat.cast_mul]
  have := prec_pos
  exact le_of_eq (by field_simp)

theorem repeated {b : ℕ} (h : ofNat b ≤ Real.exp x) (k : ℕ) :
    ofNat (repeatSq b k) ≤ Real.exp (x*2^k) := by
  induction k generalizing b x with
  | zero => simpa [repeatSq] using h
  | succ k ih =>
    have hn : 0 ≤ ofNat b := by unfold ofNat;positivity
    have ht : ofNat (b*b/precision) ≤ Real.exp (x+x) := by
      rw [Real.exp_add]
      exact squared.trans (mul_self_le_mul_self hn h)
    rw [repeatSq,show x*2^(k+1) = (x+x)*2^k by ring]
    exact ih ht

theorem exp_down (hd : 0 < d) : ofNat (expDown a d) ≤ Real.exp ((a:ℝ)/d) := by
  have hh := repeated (start_le (a:=a) hd) 52
  rw [div_mul_cancel₀ _ (by norm_num)] at hh
  exact hh

theorem lower_exp (a d : ℤ) (n : ℕ) (hd : 0 < d)
    (ha : (a:ℝ)/d ≤ x) (hn : n*precision ≤ 1000000*expDown a d) :
    (n:ℝ)/1000000 ≤ Real.exp x := by
  refine le_trans ?_ ((exp_down (a:=a) hd).trans (Real.exp_le_exp.mpr ha))
  unfold ofNat
  rw [div_le_div_iff₀ (by norm_num) prec_pos, mul_comm _ (1000000:ℝ)]
  exact_mod_cast hn

theorem unit_floor : (0.398:ℝ) ≤ unitFactor := by
  rw [unitFactor,le_inv_comm₀ (by norm_num) (by positivity)]
  apply Real.sqrt_le_iff.mpr
  constructor
  · norm_num
  · nlinarith only [Real.pi_lt_d2]

theorem lower_noise {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    0.398*((v-u)*Real.exp (-(v^2/2))) ≤ noise.real (Ioc u v) := by
  letI : NullSingletonClass noise := ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton y)⟩
  rw [← measureReal_congr (Ico_ae_eq_Ioc (μ:=noise)),Quad.mass_shape hv]
  refine mul_le_mul unit_floor ?_ (mul_nonneg (sub_nonneg.mpr hv) (Real.exp_pos _).le) norm_pos.le
  have h : (∫ _ : ℝ in u..v, Real.exp (-(v^2/2))) ≤ ∫ z in u..v, Quad.shape z := by
    apply intervalIntegral.integral_mono_on hv intervalIntegrable_const (Quad.shape_cont.intervalIntegrable _ _)
    intro z hz
    unfold Quad.shape
    exact Real.exp_le_exp.mpr (by linarith only [pow_le_pow_left₀ (hu.trans hz.1) hz.2 2])
  rwa [intervalIntegral.integral_const,smul_eq_mul] at h

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end
end
