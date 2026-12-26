/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Switches

@[expose] public section

/-! E.18, conversion of the last-column and endpoint tests into prices.
Only derivatives and the anchor tests are inputs. There is no input
inequality for the prices away from the central phase. -/
open Set Real
noncomputable section
namespace Wits.Gaussian.V14.PhasePrices
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option Elab.async false

def d : ℝ := 3.29462462351828166
def ω : ℝ := π/d
variable {j : ℝ → ℝ} {x a b I R : ℝ}

theorem d_pos : 0 < d := by norm_num [d]
theorem omega_d : ω*d = π := div_mul_cancel₀ _ d_pos.ne'
theorem omega_bound : 0.953 ≤ ω ∧ ω ≤ 0.954 := by
  unfold ω
  rw [le_div_iff₀ d_pos,div_le_iff₀ d_pos]
  unfold d
  constructor <;> linarith only [Real.pi_lt_d4,Real.pi_gt_d4]
theorem omega_pos : 0 < ω := by linarith only [omega_bound.1]

private theorem ends {f g : ℝ → ℝ} (h : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) (hp : ∀ t ∈ Icc a b, 0 ≤ g t) :
    f a ≤ f b := by
  have hh : MonotoneOn f (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hp t (interior_subset ht))
  exact hh (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

/-- Both thirteen-cell intervals, retaining extra latitude in the anchor
derivative test. In particular the manuscript's 10⁻²⁴ is sufficient. -/
theorem thirteen (ht : |x-d| ≤ R) (hi : I-j d ≤ 4.32113e-23)
    (he : |deriv j d| ≤ 1.4e-17)
    (hd : ∀ t, |t-d| ≤ R → DifferentiableAt ℝ j t ∧
      DifferentiableAt ℝ (deriv j) t ∧ |deriv (deriv j) t - 2.1275e-7| ≤ 9e-9) :
    I-4.324e-23+1e-7*(x-d)^2 ≤ j x := by
  refine le_trans ?_ (Variation.phase (c:=2.0375e-7) (s:=x) ?_ he)
  · rw [←sq_abs (x-d)]
    linarith only [hi,sq_nonneg (|x-d|-1.4e-17/3.75e-9)]
  intro t ht'
  have hx : |d+t*(x-d)-d| ≤ R := by
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg ht'.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht'.2).trans ht
  obtain ⟨h₁,h₂,h₃⟩ := hd _ hx
  exact ⟨h₁,h₂,by linarith only [(abs_le.mp h₃).1]⟩

theorem jordan (hx : x ∈ Icc (0:ℝ) (d/2)) :
    x ≤ d/2 * sin (ω*x) := by
  have ht : ω*x ≤ π/2 := by
    rw [←omega_d]
    linarith only [mul_le_mul_of_nonneg_left hx.2 omega_pos.le]
  have hh := Real.mul_le_sin (mul_nonneg omega_pos.le hx.1) ht
  have he : d/2 * (2/π*(ω*x)) = x := by
    unfold ω
    field_simp [Real.pi_pos.ne',d_pos.ne']
  exact he.ge.trans (mul_le_mul_of_nonneg_left hh (by linarith only [d_pos]))

theorem cosine_floor (hx : x ∈ Icc (0:ℝ) d) :
    2*(d-x)^2/d^2 ≤ 1+cos (ω*x) := by
  let y := (d-x)/2
  have hy : y ∈ Icc (0:ℝ) (d/2) :=
    ⟨by unfold y;linarith only [hx.2],by unfold y;linarith only [hx.1]⟩
  have h : y^2 ≤ (d/2 * sin (ω*y))^2 := pow_le_pow_left₀ hy.1 (jordan hy) 2
  have he : ω*x = π-2*(ω*y) := by unfold y;linarith only [omega_d]
  rw [he,Real.cos_pi_sub,Real.cos_two_mul',div_le_iff₀ (sq_pos_of_pos d_pos)]
  rw [mul_pow] at h
  have hh : d^2*(sin (ω*y)^2+cos (ω*y)^2) = d^2 := by
    rw [Real.sin_sq_add_cos_sq,mul_one]
  have hs : 4*y^2 = (d-x)^2 := by unfold y;ring
  linarith only [hh,hs,h]

def Test (j : ℝ → ℝ) (t r : ℝ) : Prop :=
  DifferentiableAt ℝ j t ∧ DifferentiableAt ℝ (deriv j) t ∧
  |deriv (deriv j) t+2.24e-7*cos (ω*t)*ω| ≤ r

private theorem freq_deriv (t : ℝ) : HasDerivAt (fun z : ℝ => ω*z) ω t := by
  simpa only [mul_one] using (hasDerivAt_id' t).const_mul ω

theorem original_slope (hx : x ∈ Icc (0:ℝ) d)
    (h : ∀ t ∈ Icc (0:ℝ) d, Test j t 1.7e-8)
    (h₀ : deriv j 0 = 0) (h₁ : deriv j d ≤ 2.602e-16) :
    2.05e-7*ω*sin (ω*x)-2.602e-16 ≤ -deriv j x := by
  let f : ℝ → ℝ := fun t => deriv j t + 2.24e-7*sin (ω*t)
  let g : ℝ → ℝ := fun t => deriv (deriv j) t + 2.24e-7*(cos (ω*t)*ω)
  have hd (t) (ht : t ∈ Icc (0:ℝ) d) : HasDerivAt f (g t) t :=
    (h t ht).2.1.hasDerivAt.add ((freq_deriv t).sin.const_mul _)
  have he (t) (ht : t ∈ Icc (0:ℝ) d) : |g t| ≤ 1.7e-8 := by
    dsimp only [g];rw [←mul_assoc];exact (h t ht).2.2
  have hb : ∃ a, 0 ≤ a ∧ a ≤ d/2*sin (ω*x) ∧ f x ≤ 1.7e-8*a+2.602e-16 := by
    rcases le_total x (d/2) with hh|hh
    · refine ⟨x,hx.1,jordan ⟨hx.1,hh⟩,?_⟩
      have hsub : Icc (0:ℝ) x ⊆ Icc (0:ℝ) d := Icc_subset_Icc_right hx.2
      have hl := ends (f:=fun t => 1.7e-8*t-f t) (g:=fun t => 1.7e-8*1-g t) hx.1
        (fun t ht => ((hasDerivAt_id' t).const_mul _).sub (hd t (hsub ht)))
        (fun t ht => by linarith only [(abs_le.mp (he t (hsub ht))).2])
      have hf₀ : f 0 = 0 := by simp [f,h₀]
      simp only [hf₀] at hl
      linarith only [hl]
    have ha : d-x ∈ Icc (0:ℝ) (d/2) :=
      ⟨sub_nonneg.mpr hx.2,by linarith only [hh]⟩
    have hsub : Icc x d ⊆ Icc (0:ℝ) d := Icc_subset_Icc_left hx.1
    have hl := ends (f:=fun t => 1.7e-8*t+f t) (g:=fun t => 1.7e-8*1+g t) hx.2
      (fun t ht => ((hasDerivAt_id' t).const_mul _).add (hd t (hsub ht)))
      (fun t ht => by linarith only [(abs_le.mp (he t (hsub ht))).1])
    have hj := jordan ha
    rw [mul_sub,omega_d,Real.sin_pi_sub] at hj
    have hf₁ : f d = deriv j d := by simp [f,omega_d]
    simp only [hf₁] at hl
    exact ⟨d-x,ha.1,hj,by linarith only [hl,h₁]⟩
  obtain ⟨a,_,h₂,h₃⟩ := hb
  have hs : 0 ≤ sin (ω*x) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg omega_pos.le hx.1)
    ((mul_le_mul_of_nonneg_left hx.2 omega_pos.le).trans_eq omega_d)
  have hw : 2.05e-7*ω ≤ 2.24e-7-1.7e-8*d/2 := by
    unfold d
    linarith only [omega_bound.2]
  dsimp only [f] at h₃
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right hw hs]

theorem original (hx : x ∈ Icc (0:ℝ) d)
    (h : ∀ t ∈ Icc (0:ℝ) d, Test j t 1.7e-8)
    (hi : 1.17127e-16 ≤ j d-I)
    (h₀ : deriv j 0 = 0) (h₁ : deriv j d ≤ 2.602e-16) :
    I+1.1e-16+2e-7*(1+cos (ω*x)) ≤ j x := by
  have hsub : Icc x d ⊆ Icc (0:ℝ) d := Icc_subset_Icc_left hx.1
  have hl := ends (f:=fun t => 2.05e-7*cos (ω*t)+2.602e-16*t-j t)
    (g:=fun t => 2.05e-7*(-sin (ω*t)*ω)+2.602e-16*1-deriv j t) hx.2
    (fun t ht => (((freq_deriv t).cos.const_mul _).add
      ((hasDerivAt_id' t).const_mul _)).sub (h t (hsub ht)).1.hasDerivAt)
    (fun t ht => by linarith only [original_slope (hsub ht) h h₀ h₁])
  simp only [omega_d,Real.cos_pi] at hl
  exact Switches.phase_twelve (cosine_floor hx) (by linarith only [hi,hl])

theorem continued_curvature (hx : x ∈ Icc d (d+0.070))
    (h : Test j x 2.8e-8) :
    0 < deriv (deriv j) x + 2e-7*ω*(cos (ω*x)*ω) := by
  have h₀ : 0 ≤ ω*x-π := by linarith only [omega_d, mul_le_mul_of_nonneg_left hx.1 omega_pos.le]
  have h₁ : ω*x-π ≤ 0.07 := by linarith only [omega_d, mul_le_mul_of_nonneg_left hx.2 omega_pos.le,omega_bound.2]
  have hc := Real.one_sub_sq_div_two_le_cos (x:=ω*x-π)
  rw [Real.cos_sub_pi] at hc
  have hn : 0.997 ≤ -cos (ω*x) := by
    linarith only [hc,pow_le_pow_left₀ h₀ h₁ 2]
  have hp : 3e-8 ≤ 2.24e-7*ω-2e-7*ω^2 := by
    linarith only [omega_bound.1,pow_le_pow_left₀ omega_pos.le omega_bound.2 2]
  have hb := mul_le_mul hp hn (by norm_num) (le_trans (by norm_num) hp)
  linarith only [hb,(abs_le.mp h.2.2).1]

theorem continued (hx : x ∈ Icc d (d+0.070))
    (h : ∀ t ∈ Icc d (d+0.070), Test j t 2.8e-8)
    (hi : 1.17127e-16 ≤ j d-I) (h₁ : 0 ≤ deriv j d) :
    I+1.1e-16+2e-7*(1+cos (ω*x)) ≤ j x := by
  have hs (a : ℝ) (ha : a ∈ Icc d (d+0.070)) :
      0 ≤ deriv j a + 2e-7*ω*sin (ω*a) := by
    have hsub : Icc d a ⊆ Icc d (d+0.070) := Icc_subset_Icc_right ha.2
    have hz := ends (f:=fun t => deriv j t + 2e-7*ω*sin (ω*t))
      (g:=fun t => deriv (deriv j) t+2e-7*ω*(cos (ω*t)*ω)) ha.1
      (fun t ht => (h t (hsub ht)).2.1.hasDerivAt.add ((freq_deriv t).sin.const_mul _))
      (fun t ht => (continued_curvature (hsub ht) (h t (hsub ht))).le)
    simp only [omega_d,Real.sin_pi] at hz
    linarith only [hz,h₁]
  have hsub : Icc d x ⊆ Icc d (d+0.070) := Icc_subset_Icc_right hx.2
  have hl := ends (f:=fun t => j t-2e-7*cos (ω*t))
    (g:=fun t => deriv j t-2e-7*(-sin (ω*t)*ω)) hx.1
    (fun t ht => (h t (hsub ht)).1.hasDerivAt.sub ((freq_deriv t).cos.const_mul _))
    (fun t ht => by linarith only [hs t (hsub ht)])
  simp only [omega_d,Real.cos_pi] at hl
  linarith only [hl,hi]

theorem twelve
    (h₀ : ∀ t ∈ Icc (0:ℝ) d, Test j t 1.7e-8)
    (h₁ : ∀ t ∈ Icc d (d+0.070), Test j t 2.8e-8)
    (hi : 1.17127e-16 ≤ j d-I) (hz : deriv j 0 = 0)
    (he : deriv j d ∈ Icc (2.60e-16:ℝ) 2.602e-16)
    (hx : x ∈ Icc (0:ℝ) (d+0.070)) :
    I+1.1e-16+2e-7*(1+cos (ω*x)) ≤ j x := by
  rcases le_total x d with h|h
  · exact original ⟨hx.1,h⟩ h₀ hi hz he.2
  exact continued ⟨h,hx.2⟩ h₁ hi (le_trans (by norm_num) he.1)

end Wits.Gaussian.V14.PhasePrices
