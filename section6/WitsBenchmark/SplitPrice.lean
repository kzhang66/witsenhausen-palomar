/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.WinFinal_T_M

@[expose] public section

/-! E.18 split, part 1: the cost along the arc.
Below `cut = 3.177` only a one-sided bound of the FIRST derivative with tolerance `3e-8` is used; the second-derivative tests are used only
on `[cut, 3.348]`. The result is the sharp price above `cut` and the flat price `1.1e-9` below it. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Split
open PhasePrices (Test)
open Real
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option Elab.async false
set_option autoImplicit false
variable {j : ℝ → ℝ} {x a b I : ℝ}

/-- Where the sharp tests start: 0.1176 before the phase. -/
def cut : ℝ := 3.177

local notation "d" => PhasePrices.d
local notation "ω" => PhasePrices.ω

theorem freq (t : ℝ) : HasDerivAt (fun z : ℝ => ω*z) ω t := by
  simpa only [mul_one] using (hasDerivAt_id' t).const_mul ω

/-- `original_slope` with the test only from `a` on. -/
theorem late_slope (ha : d/2 ≤ a) (hx : x ∈ Icc a d) (h : ∀ t ∈ Icc a d, Test j t 1.7e-8) (h₁ : deriv j d ≤ 2.602e-16) :
    2.05e-7*ω*sin (ω*x)-2.602e-16 ≤ -deriv j x ∧
    deriv j x ≤ 1.7e-8*(d-x)+2.602e-16-2.24e-7*sin (ω*x) := by
  have hd (t) (ht : t ∈ Icc a d) : HasDerivAt (fun t => deriv j t + 2.24e-7*sin (ω*t))
      (deriv (deriv j) t + 2.24e-7*(cos (ω*t)*ω)) t :=
    (h t ht).2.1.hasDerivAt.add ((freq t).sin.const_mul _)
  have he (t) (ht : t ∈ Icc a d) : |deriv (deriv j) t + 2.24e-7*(cos (ω*t)*ω)| ≤ 1.7e-8 := by
    rw [←mul_assoc]; exact (h t ht).2.2
  have hsub : Icc x d ⊆ Icc a d := Icc_subset_Icc_left hx.1
  have hl := Need.mono_of (f:=fun t => 1.7e-8*t+(deriv j t + 2.24e-7*sin (ω*t)))
    (g:=fun t => 1.7e-8*1+(deriv (deriv j) t + 2.24e-7*(cos (ω*t)*ω))) hx.2
    (fun t ht => ((hasDerivAt_id' t).const_mul _).add (hd t (hsub ht)))
    (fun t ht => by linarith only [(abs_le.mp (he t (hsub ht))).1])
  simp only [PhasePrices.omega_d,Real.sin_pi,mul_zero,add_zero] at hl
  have hd0 := PhasePrices.d_pos
  have hj := PhasePrices.jordan (x:=d-x) ⟨sub_nonneg.mpr hx.2,by linarith only [hx.1,ha]⟩
  rw [mul_sub,PhasePrices.omega_d,Real.sin_pi_sub] at hj
  have hx0 : 0 ≤ x := by linarith only [hx.1,ha,hd0]
  have hs : 0 ≤ sin (ω*x) := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg PhasePrices.omega_pos.le hx0)
    ((mul_le_mul_of_nonneg_left hx.2 PhasePrices.omega_pos.le).trans_eq PhasePrices.omega_d)
  have hw : 2.05e-7*ω ≤ 2.24e-7-1.7e-8*d/2 := by
    unfold PhasePrices.d
    linarith only [PhasePrices.omega_bound.2]
  exact ⟨by linarith only [hj,hl,h₁,mul_le_mul_of_nonneg_right hw hs],by linarith only [hl,h₁]⟩

theorem late_price (ha : d/2 ≤ a) (hx : x ∈ Icc a d) (h : ∀ t ∈ Icc a d, Test j t 1.7e-8)
    (hi : 1.17127e-16 ≤ j d-I) (h₁ : deriv j d ≤ 2.602e-16) : I+1.1e-16+2e-7*(1+cos (ω*x)) ≤ j x := by
  have hsub : Icc x d ⊆ Icc a d := Icc_subset_Icc_left hx.1
  have hl := Need.mono_of (f:=fun t => 2.05e-7*cos (ω*t)+2.602e-16*t-j t)
    (g:=fun t => 2.05e-7*(-sin (ω*t)*ω)+2.602e-16*1-deriv j t) hx.2
    (fun t ht => (((freq t).cos.const_mul _).add ((hasDerivAt_id' t).const_mul _)).sub (h t (hsub ht)).1.hasDerivAt)
    (fun t ht => by linarith only [(late_slope ha (hsub ht) h h₁).1])
  simp only [PhasePrices.omega_d,Real.cos_pi] at hl
  have hx0 : x ∈ Icc (0:ℝ) d := ⟨by linarith only [hx.1,ha,PhasePrices.d_pos],hx.2⟩
  exact Switches.phase_twelve (PhasePrices.cosine_floor hx0) (by linarith only [hi,hl])

/-- `continued` with the test only up to `b`. -/
theorem next_price (hb : b ≤ d+0.070) (hx : x ∈ Icc d b) (h : ∀ t ∈ Icc d b, Test j t 2.8e-8)
    (hi : 1.17127e-16 ≤ j d-I) (h₁ : 0 ≤ deriv j d) : I+1.1e-16+2e-7*(1+cos (ω*x)) ≤ j x := by
  have hs (a : ℝ) (ha : a ∈ Icc d b) : 0 ≤ deriv j a + 2e-7*ω*sin (ω*a) := by
    have hsub : Icc d a ⊆ Icc d b := Icc_subset_Icc_right ha.2
    have hz := Need.mono_of (f:=fun t => deriv j t + 2e-7*ω*sin (ω*t))
      (g:=fun t => deriv (deriv j) t+2e-7*ω*(cos (ω*t)*ω)) ha.1
      (fun t ht => (h t (hsub ht)).2.1.hasDerivAt.add ((freq t).sin.const_mul _))
      (fun t ht => (PhasePrices.continued_curvature ⟨ht.1,(hsub ht).2.trans hb⟩ (h t (hsub ht))).le)
    simp only [PhasePrices.omega_d,Real.sin_pi] at hz
    linarith only [hz,h₁]
  have hsub : Icc d x ⊆ Icc d b := Icc_subset_Icc_right hx.2
  have hl := Need.mono_of (f:=fun t => j t-2e-7*cos (ω*t)) (g:=fun t => deriv j t-2e-7*(-sin (ω*t)*ω)) hx.1
    (fun t ht => (h t (hsub ht)).1.hasDerivAt.sub ((freq t).cos.const_mul _))
    (fun t ht => by linarith only [hs t (hsub ht)])
  simp only [PhasePrices.omega_d,Real.cos_pi] at hl
  linarith only [hl,hi]

theorem sin_floor {u q : ℝ} (h0 : 0 ≤ u) (hq : u ≤ q) (h1 : q ≤ 1) : (1-q^2/4)*u ≤ sin u := by
  rcases h0.eq_or_lt with h | h
  · rw [←h]; simp
  have := Real.sin_gt_sub_cube h   -- 4.36 Mathlib: u-u^3/6 without the bound u <= 1
  have h3 : 0 ≤ u^3 := pow_nonneg h0 3
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hq 2) h0
  linarith only [this,h2,h3]

/-- `1+cos (ω x)` near the phase. -/
theorem floor_near {x : ℝ} (h0 : x ≤ d) (h1 : d-x ≤ 0.5) : 0.4412*(d-x)^2 ≤ 1+cos (ω*x) := by
  have hy : 0 ≤ d-x := sub_nonneg.mpr h0
  have hl := mul_le_mul_of_nonneg_right PhasePrices.omega_bound.1 hy
  have hu := mul_le_mul_of_nonneg_right PhasePrices.omega_bound.2 hy
  have hs := sin_floor (u:=ω*(d-x)/2) (q:=0.2385) (by linarith only [hl,hy]) (by linarith only [hu,h1]) (by norm_num)
  have hm : 0.46971*(d-x) ≤ sin (ω*(d-x)/2) := by linarith only [hs,hl,hy]
  have he : ω*x = π-2*(ω*(d-x)/2) := by linarith only [PhasePrices.omega_d]
  rw [he,Real.cos_pi_sub,Real.cos_two_mul']
  linarith only [Real.sin_sq_add_cos_sq (ω*(d-x)/2),pow_le_pow_left₀ (by linarith only [hy]) hm 2,sq_nonneg (d-x)]

theorem floor_mid {x : ℝ} (h0 : x ≤ d) (h1 : d-x ≤ 0.65) : 0.4324*(d-x)^2 ≤ 1+cos (ω*x) := by
  have hy : 0 ≤ d-x := sub_nonneg.mpr h0
  have hl := mul_le_mul_of_nonneg_right PhasePrices.omega_bound.1 hy
  have hu := mul_le_mul_of_nonneg_right PhasePrices.omega_bound.2 hy
  have hs := sin_floor (u:=ω*(d-x)/2) (q:=0.3101) (by linarith only [hl,hy]) (by linarith only [hu,h1]) (by norm_num)
  have hm : 0.465*(d-x) ≤ sin (ω*(d-x)/2) := by linarith only [hs,hl,hy]
  have he : ω*x = π-2*(ω*(d-x)/2) := by linarith only [PhasePrices.omega_d]
  rw [he,Real.cos_pi_sub,Real.cos_two_mul']
  linarith only [Real.sin_sq_add_cos_sq (ω*(d-x)/2),pow_le_pow_left₀ (by linarith only [hy]) hm 2,sq_nonneg (d-x)]

theorem budget_near {A F P Q y : ℝ} (e1 : 2.348e-7*F ≤ P) (e2 : Q ≤ 2.3505e-7*0.0063) (hA : 0.0062 ≤ A)
    (f : 0.4412*y^2 ≤ F) : 1.1e-9 ≤ 2e-7*A+(P-Q)-3e-8*(y-0.11762462351828166) := by
  linarith only [e1,e2,hA,f,sq_nonneg (y-0.1448),sq_nonneg y]
theorem budget_mid {A F P Q y : ℝ} (e1 : 2.348e-7*F ≤ P) (e2 : Q ≤ 2.3505e-7*0.0063) (hA : 0.0062 ≤ A)
    (f : 0.4324*y^2 ≤ F) (h : 0.5 ≤ y) : 1.1e-9 ≤ 2e-7*A+(P-Q)-3e-8*(y-0.11762462351828166) := by
  linarith only [e1,e2,hA,f,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h),h]
theorem budget_far {A F P Q y : ℝ} (e1 : 2.348e-7*F ≤ P) (e2 : Q ≤ 2.3505e-7*0.0063) (hA : 0.0062 ≤ A)
    (f : 0.184*y^2 ≤ F) (h : 0.65 ≤ y) : 1.1e-9 ≤ 2e-7*A+(P-Q)-3e-8*(y-0.11762462351828166) := by
  linarith only [e1,e2,hA,f,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h),h]

theorem early_numbers (h0 : 0 ≤ x) (h1 : x ≤ cut) :
    1.1e-9 ≤ 2e-7*(1+cos (ω*cut))+2.24e-7/ω*(cos (ω*x)-cos (ω*cut))-3e-8*(cut-x) := by
  have hw := PhasePrices.omega_pos
  have hd : d = 3.29462462351828166 := rfl
  have hc : cut = 3.177 := rfl
  have C0 : 2.348e-7 ≤ 2.24e-7/ω := by
    rw [le_div_iff₀ hw]; linarith only [PhasePrices.omega_bound.2]
  have C1 : 2.24e-7/ω ≤ 2.3505e-7 := by
    rw [div_le_iff₀ hw]; linarith only [PhasePrices.omega_bound.1]
  have A0 : 0 ≤ 1+cos (ω*cut) := by linarith only [Real.neg_one_le_cos (ω*cut)]
  have A1 : 1+cos (ω*cut) ≤ 0.0063 := by
    have h := Real.one_sub_sq_div_two_le_cos (x:=ω*(d-cut))
    have he : ω*cut = π-ω*(d-cut) := by linarith only [PhasePrices.omega_d]
    rw [he,Real.cos_pi_sub]
    have h2 : ω*(d-cut) ≤ 0.11222 := by rw [hd,hc]; linarith only [PhasePrices.omega_bound.2]
    have h3 : 0 ≤ ω*(d-cut) := mul_nonneg hw.le (by rw [hd,hc]; norm_num)
    linarith only [h,pow_le_pow_left₀ h3 h2 2]
  have hF : 0 ≤ 1+cos (ω*x) := by linarith only [Real.neg_one_le_cos (ω*x)]
  have e1 := mul_le_mul_of_nonneg_right C0 hF
  have e2 := mul_le_mul C1 A1 A0 (by norm_num)
  have e3 : 2.24e-7/ω*(cos (ω*x)-cos (ω*cut)) = 2.24e-7/ω*(1+cos (ω*x))-2.24e-7/ω*(1+cos (ω*cut)) := by ring
  have hA : 0.0062 ≤ 1+cos (ω*cut) := by
    have he : ω*cut = π-2*(ω*(d-cut)/2) := by linarith only [PhasePrices.omega_d]
    have h2 : 0.112096 ≤ ω*(d-cut) := by rw [hd,hc]; linarith only [PhasePrices.omega_bound.1]
    have h3 : ω*(d-cut) ≤ 0.11222 := by rw [hd,hc]; linarith only [PhasePrices.omega_bound.2]
    have hs := sin_floor (u:=ω*(d-cut)/2) (q:=0.0562) (by linarith only [h2]) (by linarith only [h3]) (by norm_num)
    have hm : 0.056 ≤ sin (ω*(d-cut)/2) := by linarith only [hs,h2]
    rw [he,Real.cos_pi_sub,Real.cos_two_mul']
    linarith only [Real.sin_sq_add_cos_sq (ω*(d-cut)/2),pow_le_pow_left₀ (by norm_num) hm 2]
  rw [e3]
  have hy : cut-x = (d-x)-0.11762462351828166 := by rw [hd,hc]; ring
  rw [hy]
  rcases le_total (d-x) 0.5 with h | h
  · exact budget_near e1 e2 hA (floor_near (h1.trans (by rw [hd,hc]; norm_num)) h)
  rcases le_total (d-x) 0.65 with h' | h'
  · exact budget_mid e1 e2 hA (floor_mid (h1.trans (by rw [hd,hc]; norm_num)) h') h
  · have f := PhasePrices.cosine_floor (x:=x) ⟨h0,h1.trans (by rw [hd,hc]; norm_num)⟩
    rw [div_le_iff₀ (by rw [hd]; norm_num)] at f
    refine budget_far e1 e2 hA ?_ h'
    have : d^2 ≤ 10.8546 := by rw [hd]; norm_num
    linarith only [f,mul_le_mul_of_nonneg_left this hF,sq_nonneg (d-x)]

/-- One-sided bound of the first derivative, tolerance `3e-8`. -/
def Slope (j : ℝ → ℝ) (t : ℝ) : Prop := DifferentiableAt ℝ j t ∧ deriv j t ≤ 3e-8-2.24e-7*sin (ω*t)

/-- The flat price below `cut`. -/
theorem early_price (h : ∀ t ∈ Icc (0:ℝ) cut, Slope j t) (hc : I+1.1e-16+2e-7*(1+cos (ω*cut)) ≤ j cut)
    (h0 : 0 ≤ x) (h1 : x ≤ cut) : I+1.1e-9 ≤ j x := by
  have hw := PhasePrices.omega_pos.ne'
  have hsub : Icc x cut ⊆ Icc 0 cut := Icc_subset_Icc_left h0
  have hl := Need.mono_of (f:=fun t => 2.24e-7/ω*cos (ω*t)+3e-8*t-j t)
    (g:=fun t => 2.24e-7/ω*(-sin (ω*t)*ω)+3e-8*1-deriv j t) h1
    (fun t ht => (((freq t).cos.const_mul _).add ((hasDerivAt_id' t).const_mul _)).sub (h t (hsub ht)).1.hasDerivAt)
    (fun t ht => by
      have e : 2.24e-7/ω*(-sin (ω*t)*ω) = -(2.24e-7*sin (ω*t)) := by
        rw [div_mul_eq_mul_div,div_eq_iff hw]; ring
      show 0 ≤ 2.24e-7/ω*(-sin (ω*t)*ω)+3e-8*1-deriv j t
      rw [e]
      linarith only [(h t (hsub ht)).2])
  have hn := early_numbers h0 h1
  try simp only at hl
  generalize 2.24e-7/ω = C at hl hn
  linarith only [hl,hn,hc]

/-- Between `cut` and `3.1838` the sharp price gives `1.1e-9` as well. -/
theorem mid_floor (h0 : cut ≤ x) (h1 : x ≤ 3.1838) : 1.1e-9 ≤ 2e-7*(1+cos (ω*x)) := by
  have hd : d = 3.29462462351828166 := rfl
  have hc : cut = 3.177 := rfl
  rw [hc] at h0
  have he : ω*x = π-2*(ω*(d-x)/2) := by linarith only [PhasePrices.omega_d]
  have a : 0.11082462351828166 ≤ d-x := by rw [hd]; linarith only [h1]
  have b : d-x ≤ 0.118 := by rw [hd]; linarith only [h0]
  have hl := mul_le_mul_of_nonneg_right PhasePrices.omega_bound.1 (by linarith only [a] : 0 ≤ d-x)
  have hu := mul_le_mul_of_nonneg_right PhasePrices.omega_bound.2 (by linarith only [a] : 0 ≤ d-x)
  have hs := sin_floor (u:=ω*(d-x)/2) (q:=0.0563) (by linarith only [hl,a]) (by linarith only [hu,b]) (by norm_num)
  have hm : 0.05276 ≤ sin (ω*(d-x)/2) := by linarith only [hs,hl,a]
  rw [he,Real.cos_pi_sub,Real.cos_two_mul']
  linarith only [Real.sin_sq_add_cos_sq (ω*(d-x)/2),pow_le_pow_left₀ (by norm_num) hm 2]

/-- The full second-derivative test on `[0,d]` gives the slope bound. -/
theorem slope_of_test (h : ∀ t ∈ Icc (0:ℝ) d, Test j t 1.7e-8) (h₀ : deriv j 0 = 0) (h₁ : deriv j d ≤ 2.602e-16)
    (hx : x ∈ Icc (0:ℝ) d) : Slope j x := by
  refine ⟨(h x hx).1,?_⟩
  have hd : d = 3.29462462351828166 := rfl
  rcases le_total x (d/2) with hh | hh
  · have hsub : Icc (0:ℝ) x ⊆ Icc (0:ℝ) d := Icc_subset_Icc_right hx.2
    have hl := Need.mono_of (f:=fun t => 1.7e-8*t-(deriv j t + 2.24e-7*sin (ω*t)))
      (g:=fun t => 1.7e-8*1-(deriv (deriv j) t + 2.24e-7*(cos (ω*t)*ω))) hx.1
      (fun t ht => ((hasDerivAt_id' t).const_mul _).sub
        ((h t (hsub ht)).2.1.hasDerivAt.add ((freq t).sin.const_mul _)))
      (fun t ht => by
        have := (abs_le.mp (h t (hsub ht)).2.2).2
        rw [mul_assoc] at this
        linarith only [this])
    simp only [h₀,mul_zero,Real.sin_zero,add_zero,sub_zero] at hl
    rw [hd] at hh
    linarith only [hl,hh]
  · have := (late_slope le_rfl ⟨hh,hx.2⟩ (fun t ht => h t ⟨(by linarith only [ht.1,PhasePrices.d_pos]),ht.2⟩) h₁).2
    rw [hd] at hh this
    linarith only [this,hh]
end Wits.Gaussian.V14.Split
end
