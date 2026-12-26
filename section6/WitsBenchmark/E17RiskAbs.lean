/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17RiskLayer
public import WitsBenchmark.E17RiskTab

@[expose] public section

/-! E.17, risk above 21 without a next gap, step 1: the half-line integral by the trapezoid rule. The bound
`capD z/0.9949+t*unknownPrice z/0.9949` is convex and increasing in `z`, so on each cell the integral against the
decreasing normal density is at most the mean of the end values times the mass. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Risk
open Adjacent
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {Φ : Measure ℝ} {a b s t : ℝ} {g : ℝ → ℝ}

/-- `bell a - bell b ≤ (a+b)/2*(Q a-Q b)`. -/
theorem bell_mid (ha : 0 ≤ a) (h : a ≤ b) :
    TableBound.bell a-TableBound.bell b ≤ (a+b)/2*(TableBound.Q a-TableBound.Q b) := by
  let f := fun x : ℝ => (a+x)/2*(TableBound.Q a-TableBound.Q x)+TableBound.bell x
  have fd (x : ℝ) : HasDerivAt f ((TableBound.Q a-TableBound.Q x)/2-(x-a)/2*TableBound.bell x) x := by
    have h₁ := ((((hasDerivAt_id' x).const_add a).div_const 2).mul ((Q_deriv x).const_sub (TableBound.Q a))).add (bell_deriv x)
    convert h₁ using 1
    ring
  have hm : MonotoneOn f (Ici a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici a) (fun x _ => (fd x).continuousAt.continuousWithinAt)
      (fun x _ => (fd x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Ici] at hx
    have hx' : a ≤ x := le_of_lt hx
    rw [(fd x).deriv]
    have h₂ : (x-a)*TableBound.bell x ≤ TableBound.Q a-TableBound.Q x := by
      have hq : MonotoneOn (fun y : ℝ => -TableBound.Q y-y*TableBound.bell x) (Icc a x) := by
        have gd (y : ℝ) : HasDerivAt (fun y : ℝ => -TableBound.Q y-y*TableBound.bell x) (TableBound.bell y-TableBound.bell x) y := by
          convert (Q_deriv y).neg.sub ((hasDerivAt_id' y).mul_const (TableBound.bell x)) using 1
          ring
        apply monotoneOn_of_deriv_nonneg (convex_Icc a x) (fun x _ => (gd x).continuousAt.continuousWithinAt)
          (fun x _ => (gd x).differentiableAt.differentiableWithinAt)
        intro y hy
        rw [interior_Icc] at hy
        rw [(gd y).deriv]
        exact sub_nonneg.mpr (bell_anti (ha.trans hy.1.le) hy.2.le)
      have := hq (left_mem_Icc.mpr hx') (right_mem_Icc.mpr hx') hx'
      dsimp only at this
      linarith only [this]
    linarith only [h₂]
  have := hm (self_mem_Ici) (show b ∈ Ici a from h) h
  simp only [f,sub_self,mul_zero,zero_add] at this
  linarith only [this]

theorem first_Ioc (h : a ≤ b) : (∫ z in Ioc a b, z ∂noise) = TableBound.bell a-TableBound.bell b := by
  letI : NullSingletonClass noise := ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton y)⟩
  have hi := Remote.centered_noise.1
  have h₁ := TableBound.moment_tail a
  have h₂ := TableBound.moment_tail b
  rw [integral_Ici_eq_integral_Ioi] at h₁ h₂
  rw [←Ioc_union_Ioi_eq_Ioi h,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    hi.integrableOn hi.integrableOn,h₂] at h₁
  linarith only [h₁]

/-- A convex increasing nonnegative bound of the posterior mean. -/
structure Maj (g : ℝ → ℝ) : Prop where
  conv : ConvexOn ℝ (Ici 0) g
  mono : MonotoneOn g (Ici 0)
  pos : ∀ z, 0 ≤ z → 0 ≤ g z

theorem Maj.step (m : Maj g) (h : Tame Φ) (hg : ∀ z, 0 ≤ z → max (post Φ z) 0 ≤ g z) (ha : 0 ≤ a) (hb : a < b) :
    part Φ b ≤ part Φ a+(g a^2+g b^2)/2*(TableBound.Q a-TableBound.Q b) := by
  letI := h.1
  have hi := paid_integrable h.2
  have hd : 0 < b-a := sub_pos.mpr hb
  have hb₀ : 0 ≤ b := ha.trans hb.le
  rw [part_step h ha hb.le]
  refine add_le_add le_rfl ?_
  have hu (z : ℝ) (hz : z ∈ Ioc a b) : posPost Φ z ≤ (g a^2-(g b^2-g a^2)/(b-a)*a)+(g b^2-g a^2)/(b-a)*z := by
    have z₀ : 0 ≤ z := ha.trans hz.1.le
    have h₁ : posPost Φ z ≤ g z^2 := pow_le_pow_left₀ (le_max_right _ _) (hg z z₀) 2
    let w := (z-a)/(b-a)
    have w₀ : 0 ≤ w := div_nonneg (sub_nonneg.mpr hz.1.le) hd.le
    have w₁ : w ≤ 1 := (div_le_one hd).mpr (sub_le_sub_right hz.2 _)
    have e : (1-w)*a+w*b = z := by
      have : w*(b-a) = z-a := div_mul_cancel₀ _ hd.ne'
      linarith only [this]
    have h₂ : g z ≤ (1-w)*g a+w*g b := by
      have := m.conv.2 (show a ∈ Ici (0:ℝ) from ha) (show b ∈ Ici (0:ℝ) from hb₀) (sub_nonneg.mpr w₁) w₀ (by ring)
      simp only [smul_eq_mul] at this
      rwa [e] at this
    have h₃ : ((1-w)*g a+w*g b)^2 ≤ (1-w)*g a^2+w*g b^2 := by
      nlinarith only [mul_nonneg (mul_nonneg w₀ (sub_nonneg.mpr w₁)) (sq_nonneg (g a-g b))]
    refine h₁.trans ((pow_le_pow_left₀ (m.pos z z₀) h₂ 2).trans (h₃.trans (le_of_eq ?_)))
    unfold w
    ring
  have hz := Remote.centered_noise.1
  have h₁ : (∫ z in Ioc a b, posPost Φ z ∂noise) ≤
      ∫ z in Ioc a b, ((g a^2-(g b^2-g a^2)/(b-a)*a)+(g b^2-g a^2)/(b-a)*z) ∂noise :=
    setIntegral_mono_on hi.integrableOn (((integrable_const _).add (hz.const_mul _)).integrableOn) measurableSet_Ioc hu
  refine h₁.trans ?_
  rw [integral_add (integrable_const _).integrableOn (hz.const_mul _).integrableOn,setIntegral_const,
    integral_const_mul,first_Ioc hb.le,noise_Ioc hb.le,smul_eq_mul]
  have h₂ := bell_mid ha hb.le
  have h₃ : 0 ≤ (g b^2-g a^2)/(b-a) := div_nonneg (sub_nonneg.mpr
    (pow_le_pow_left₀ (m.pos a ha) (m.mono (show a ∈ Ici (0:ℝ) from ha) (show b ∈ Ici (0:ℝ) from hb₀) hb.le) 2)) hd.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ h₃
  have h₅ : (g b^2-g a^2)/(b-a)*(b-a) = g b^2-g a^2 := div_mul_cancel₀ _ hd.ne'
  have h₆ : (g b^2-g a^2)/(b-a)*((a+b)/2*(TableBound.Q a-TableBound.Q b)) =
      (g b^2-g a^2)/(b-a)*a*(TableBound.Q a-TableBound.Q b)+(g b^2-g a^2)/2*(TableBound.Q a-TableBound.Q b) := by
    linear_combination (TableBound.Q a-TableBound.Q b)/2*h₅
  linarith only [h₄,h₆]

/-! ### The two bounds -/
def ex (z : ℝ) : ℝ := (z^2-(max (4.2-z) 0)^2)/2
theorem ex_line {v : ℝ} (hv : 4.2 ≤ v) (z : ℝ) : v*z-v^2/2 ≤ ex z := by
  unfold ex
  rcases le_total z 4.2 with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr h),sq_nonneg (v-4.2)]
  rw [max_eq_right (sub_nonpos.mpr h)]
  nlinarith only [sq_nonneg (v-z)]
theorem ex_at (z : ℝ) : ex z = max 4.2 z*z-(max 4.2 z)^2/2 := by
  unfold ex
  rcases le_total z 4.2 with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_left h];ring
  rw [max_eq_right (sub_nonpos.mpr h),max_eq_right h];ring
theorem ex_mono {x y : ℝ} (h : x ≤ y) : ex x ≤ ex y := by
  rw [ex_at x]
  refine le_trans ?_ (ex_line (le_max_left 4.2 x) y)
  have : (0:ℝ) ≤ max 4.2 x := (by norm_num : (0:ℝ) ≤ 4.2).trans (le_max_left _ _)
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left h this) _

theorem price_maj : Maj unknownPrice := by
  have f₁ : ConvexOn ℝ (Ici (0:ℝ)) (fun z : ℝ => max 4.2 (z+1)) :=
    (convexOn_const (4.2:ℝ) (convex_Ici 0)).sup ((convexOn_id (convex_Ici 0)).add_const 1)
  have f₂ : ConvexOn ℝ (Ici (0:ℝ)) (fun z : ℝ => Real.exp (ex z)) := by
    refine ⟨convex_Ici 0,?_⟩
    intro x _ y _ p q hp hq h
    have h₁ := convexOn_exp.2 (mem_univ (ex x)) (mem_univ (ex y)) hp hq h
    refine le_trans (Real.exp_le_exp.mpr ?_) h₁
    simp only [smul_eq_mul]
    rw [ex_at (p*x+q*y)]
    have h₂ := mul_le_mul_of_nonneg_left (ex_line (le_max_left 4.2 (p*x+q*y)) x) hp
    have h₃ := mul_le_mul_of_nonneg_left (ex_line (le_max_left 4.2 (p*x+q*y)) y) hq
    refine le_trans (le_of_eq ?_) (add_le_add h₂ h₃)
    linear_combination (max 4.2 (p*x+q*y))^2/2*h
  have m₁ : MonotoneOn (fun z : ℝ => max 4.2 (z+1)) (Ici 0) := fun x _ y _ h => max_le_max le_rfl (by linarith only [h])
  have m₂ : MonotoneOn (fun z : ℝ => Real.exp (ex z)) (Ici 0) := fun x _ y _ h => Real.exp_le_exp.mpr (ex_mono h)
  have p₁ (z : ℝ) : (0:ℝ) ≤ max 4.2 (z+1) := (by norm_num : (0:ℝ) ≤ 4.2).trans (le_max_left _ _)
  refine ⟨f₁.mul f₂ (fun z _ => p₁ z) (fun z _ => (Real.exp_pos _).le) (m₁.monovaryOn m₂),?_,fun z _ => unknown_positive z⟩
  intro x hx y hy h
  exact mul_le_mul (m₁ hx hy h) (m₂ hx hy h) (Real.exp_pos _).le (p₁ y)

theorem capD_maj : Maj capD := by
  have h (x : ℝ) : capD x = 0.0204*Real.exp (0.5*x)-0.01785 := by unfold capD;ring
  refine ⟨⟨convex_Ici 0,?_⟩,?_,fun z hz => capD_pos hz⟩
  · intro x _ y _ p q hp hq e
    have h₁ := convexOn_exp.2 (mem_univ (0.5*x)) (mem_univ (0.5*y)) hp hq e
    simp only [smul_eq_mul] at h₁ ⊢
    rw [h,h,h,show 0.5*(p*x+q*y)=p*(0.5*x)+q*(0.5*y) by ring]
    linear_combination 0.0204*h₁+0.01785*e
  intro x _ y _ e
  rw [h,h]
  have := Real.exp_le_exp.mpr (show 0.5*x ≤ 0.5*y by linarith only [e])
  linarith only [this]

/-- The bound with the unknown packet: `t` is a bound of the mass ratio. -/
def gA (t z : ℝ) : ℝ := capD z/0.9949+t*(unknownPrice z/0.9949)
def gB (z : ℝ) : ℝ := 2*z+11

theorem gA_maj (ht : 0 ≤ t) : Maj (gA t) := by
  have e : gA t = fun z => (0.9949:ℝ)⁻¹ • capD z+(t*(0.9949:ℝ)⁻¹) • unknownPrice z := by
    funext z;unfold gA;simp only [smul_eq_mul];ring
  have p : 0 ≤ t*(0.9949:ℝ)⁻¹ := mul_nonneg ht (by norm_num)
  rw [e]
  refine ⟨(capD_maj.conv.smul (by norm_num)).add (price_maj.conv.smul p),?_,fun z hz => ?_⟩
  · intro x hx y hy h
    exact add_le_add (mul_le_mul_of_nonneg_left (capD_maj.mono hx hy h) (by norm_num))
      (mul_le_mul_of_nonneg_left (price_maj.mono hx hy h) p)
  exact add_nonneg (mul_nonneg (by norm_num) (capD_pos hz)) (mul_nonneg p (unknown_positive z))
theorem gB_maj : Maj gB := by
  have e : gB = fun z : ℝ => (2:ℝ) • z+11 := by funext z;unfold gB;simp only [smul_eq_mul]
  rw [e]
  refine ⟨((convexOn_id (convex_Ici 0)).smul (by norm_num)).add_const 11,?_,fun z hz => ?_⟩
  · intro x _ y _ h
    simp only [smul_eq_mul]
    linarith only [h]
  simp only [smul_eq_mul]
  linarith only [hz]

theorem absent_A {r : ℝ} (h : absentPacket Φ r) (hr : r ≤ t) (z : ℝ) (hz : 0 ≤ z) : max (post Φ z) 0 ≤ gA t z := by
  refine (h.2.2 z hz).trans ((min_le_right _ _).trans ?_)
  have h₁ : capB z ≤ capD z/0.9949 := by
    refine (min_le_right _ _).trans (le_of_eq ?_)
    rw [max_eq_left hz]
  have h₂ : r*0.9949⁻¹*unknownPrice z ≤ t*(unknownPrice z/0.9949) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hr (div_nonneg (unknown_positive z) (by norm_num)))
    ring
  exact add_le_add h₁ h₂
theorem absent_B {r : ℝ} (h : absentPacket Φ r) (z : ℝ) (hz : 0 ≤ z) : max (post Φ z) 0 ≤ gB z :=
  (h.2.2 z hz).trans (min_le_left _ _)
theorem absent_tame {r : ℝ} (h : absentPacket Φ r) : Tame Φ := ⟨h.1,h.2.1⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Risk
end
