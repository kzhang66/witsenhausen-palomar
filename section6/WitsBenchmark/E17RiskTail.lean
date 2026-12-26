/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBend_M
public import WitsBenchmark.PracEvery

@[expose] public section

/-! E.17, risk tables, step 1: the normal tail `Q x = noise.real (Ici x)`: derivative, convexity on
`[0,∞)`, the chord above and below, and two-sided bounds of the mass of one short cell. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Risk
open TableBound
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {a b c d w x y J : ℝ}

theorem shape_cont : Continuous Quad.shape := by unfold Quad.shape;fun_prop
theorem factor_pos : 0 < unitFactor := by unfold unitFactor;positivity
theorem bell_pos (x : ℝ) : 0 < TableBound.bell x := by
  rw [bell_eq];exact mul_pos factor_pos (Real.exp_pos _)

theorem Q_split (h : a ≤ b) : TableBound.Q a = unitFactor*(∫ x in a..b, Quad.shape x)+TableBound.Q b := by
  rw [←Quad.mass_shape h]
  unfold TableBound.Q
  rw [←measureReal_union (μ:=noise) (s₁:=Ico a b) (s₂:=Ici b) (disjoint_left.mpr fun _ h h' => not_le.mpr h.2 h') measurableSet_Ici,
    Set.Ico_union_Ici_eq_Ici h]

theorem Q_int (a b : ℝ) : TableBound.Q b = TableBound.Q a-unitFactor*(∫ x in a..b, Quad.shape x) := by
  rcases le_total a b with h|h
  · linarith only [Q_split h]
  rw [intervalIntegral.integral_symm]
  linarith only [Q_split h]

theorem Q_deriv (x : ℝ) : HasDerivAt TableBound.Q (-TableBound.bell x) x := by
  have h := (intervalIntegral.integral_hasDerivAt_right (shape_cont.intervalIntegrable 0 x)
    (shape_cont.stronglyMeasurableAtFilter _ _) shape_cont.continuousAt).const_mul unitFactor
  have h' := h.const_sub (TableBound.Q 0)
  rw [bell_eq]
  refine h'.congr_of_eventuallyEq (.of_forall fun t => ?_)
  exact Q_int 0 t

theorem Q_cont : Continuous TableBound.Q := continuous_iff_continuousAt.mpr fun x => (Q_deriv x).continuousAt
theorem Q_diff : Differentiable ℝ TableBound.Q := fun x => (Q_deriv x).differentiableAt
theorem Q_anti : Antitone TableBound.Q := by
  apply antitone_of_deriv_nonpos Q_diff
  intro x
  rw [(Q_deriv x).deriv]
  exact neg_nonpos.mpr (bell_pos x).le

theorem bell_deriv (x : ℝ) : HasDerivAt TableBound.bell (-(x*TableBound.bell x)) x := by
  have h : HasDerivAt (fun x : ℝ => unitFactor*Real.exp (-(x^2/2))) (unitFactor*(Real.exp (-(x^2/2))*(-x))) x := by
    have h₁ : HasDerivAt (fun x : ℝ => -(x^2/2)) (-x) x := by
      have := ((hasDerivAt_pow 2 x).div_const 2).neg
      convert this using 1
      push_cast
      ring
    exact h₁.exp.const_mul _
  have e : TableBound.bell = fun x : ℝ => unitFactor*Real.exp (-(x^2/2)) := funext fun x => bell_eq x
  rw [e]
  convert h using 1
  ring

theorem bell_anti (ha : 0 ≤ a) (h : a ≤ b) : TableBound.bell b ≤ TableBound.bell a := by
  rw [bell_eq,bell_eq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) factor_pos.le
  nlinarith only [ha,h]

theorem Q_convex : ConvexOn ℝ (Ici 0) TableBound.Q := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ici 0) Q_cont.continuousOn Q_diff.differentiableOn
  intro x hx y hy h
  rw [interior_Ici] at hx hy
  rw [(Q_deriv x).deriv,(Q_deriv y).deriv]
  exact neg_le_neg (bell_anti (le_of_lt hx) h)

/-- Above: the chord. -/
theorem chord_above (ha : 0 ≤ a) (h : a ≤ b) (h₀ : 0 ≤ w) (h₁ : w ≤ 1) :
    TableBound.Q ((1-w)*a+w*b) ≤ (1-w)*TableBound.Q a+w*TableBound.Q b := by
  have := Q_convex.2 (show a ∈ Ici (0:ℝ) from ha) (show b ∈ Ici (0:ℝ) from ha.trans h)
    (sub_nonneg.mpr h₁) h₀ (by ring)
  simpa only [smul_eq_mul] using this

/-- Below: the chord minus the curvature term. -/
theorem chord_below (h : a ≤ b) (hJ : ∀ y ∈ Icc a b, y*TableBound.bell y ≤ J) (h₀ : 0 ≤ w) (h₁ : w ≤ 1) :
    (1-w)*TableBound.Q a+w*TableBound.Q b-J*(w*(1-w))*(b-a)^2/2 ≤ TableBound.Q ((1-w)*a+w*b) := by
  let f := fun x : ℝ => TableBound.Q x-J*x^2/2
  have fd (x : ℝ) : HasDerivAt f (-TableBound.bell x-J*x) x := by
    have h₂ := (Q_deriv x).sub (((hasDerivAt_pow 2 x).const_mul J).div_const 2)
    convert h₂ using 1
    push_cast
    ring
  have gd (x : ℝ) : HasDerivAt (fun x => -TableBound.bell x-J*x) (x*TableBound.bell x-J) x := by
    have h₂ := (bell_deriv x).neg.sub ((hasDerivAt_id x).const_mul J)
    refine HasDerivAt.congr_deriv (h₂) ?_
    ring
  have hc : ConcaveOn ℝ (Icc a b) f := by
    apply AntitoneOn.concaveOn_of_deriv (convex_Icc a b)
      (fun x _ => (fd x).continuousAt.continuousWithinAt)
      (fun x _ => (fd x).differentiableAt.differentiableWithinAt)
    have e : deriv f = fun x => -TableBound.bell x-J*x := funext fun x => (fd x).deriv
    rw [e]
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b).interior
      (fun x _ => (gd x).continuousAt.continuousWithinAt)
      (fun x _ => (gd x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(gd x).deriv]
    exact sub_nonpos.mpr (hJ x (interior_subset (interior_subset hx)))
  have := hc.2 (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) (sub_nonneg.mpr h₁) h₀ (by ring)
  simp only [smul_eq_mul,f] at this
  nlinarith only [this]

theorem curve_cap (ha : 0 ≤ a) (h : y ∈ Icc a b) : y*TableBound.bell y ≤ b*TableBound.bell a :=
  mul_le_mul h.2 (bell_anti ha h.1) (bell_pos _).le (ha.trans (h.1.trans h.2))

/-! ### Mass of one short cell -/
theorem linear_integral (a d p q : ℝ) :
    (∫ x in a..(a+d), (p+q*(x-(a+d/2)))) = p*d := by
  rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (by simp) (by simp),
    integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem shape_above {m h t : ℝ} (hh : 0 < h) (ht : |t| ≤ h) :
    Quad.shape (m+t) ≤ Real.exp (h^2/2)*(Quad.shape (m-h)+Quad.shape (m+h))/2+
      Real.exp (h^2/2)*(Quad.shape (m+h)-Quad.shape (m-h))/(2*h)*t := by
  obtain ⟨t₀,t₁⟩ := abs_le.mp ht
  have hc := convexOn_exp.2 (mem_univ (-(m^2/2)+m*h)) (mem_univ (-(m^2/2)-m*h))
    (show 0 ≤ (h-t)/(2*h) by exact div_nonneg (by linarith only [t₁]) (by linarith only [hh]))
    (show 0 ≤ (h+t)/(2*h) by exact div_nonneg (by linarith only [t₀]) (by linarith only [hh]))
    (by field_simp;ring)
  simp only [smul_eq_mul] at hc
  have e₁ : (h-t)/(2*h)*(-(m^2/2)+m*h)+(h+t)/(2*h)*(-(m^2/2)-m*h) = -(m^2/2)-m*t := by
    field_simp;ring
  have e₂ : Real.exp (-(m^2/2)+m*h) = Real.exp (h^2/2)*Quad.shape (m-h) := by
    unfold Quad.shape;rw [←Real.exp_add];ring_nf
  have e₃ : Real.exp (-(m^2/2)-m*h) = Real.exp (h^2/2)*Quad.shape (m+h) := by
    unfold Quad.shape;rw [←Real.exp_add];ring_nf
  rw [e₁,e₂,e₃] at hc
  have h₁ : Quad.shape (m+t) ≤ Real.exp (-(m^2/2)-m*t) :=
    Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg t])
  refine h₁.trans (hc.trans (le_of_eq ?_))
  field_simp
  ring

theorem shape_below (m t : ℝ) {h : ℝ} (ht : |t| ≤ h) :
    Quad.shape m*(1-h^2/2)+(-(Quad.shape m*m))*t ≤ Quad.shape (m+t) := by
  have h₁ := Real.add_one_le_exp (-(m*t)-t^2/2)
  have h₂ : Quad.shape (m+t) = Quad.shape m*Real.exp (-(m*t)-t^2/2) := by
    unfold Quad.shape;rw [←Real.exp_add];ring_nf
  have h₃ : t^2 ≤ h^2 := by
    have := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rwa [sq_abs] at this
  have h₄ : 0 < Quad.shape m := Real.exp_pos _
  rw [h₂]
  nlinarith only [mul_le_mul_of_nonneg_left h₁ h₄.le,mul_le_mul_of_nonneg_left h₃ h₄.le]

theorem cell_above (hd : 0 < d) :
    TableBound.Q a ≤ d*Real.exp (d^2/8)*(TableBound.bell a+TableBound.bell (a+d))/2+TableBound.Q (a+d) := by
  rw [Q_split (by linarith only [hd] : a ≤ a+d),bell_eq,bell_eq]
  have h := intervalIntegral.integral_mono_on (by linarith only [hd] : a ≤ a+d)
    (shape_cont.intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ =>
      Real.exp ((d/2)^2/2)*(Quad.shape a+Quad.shape (a+d))/2+
      Real.exp ((d/2)^2/2)*(Quad.shape (a+d)-Quad.shape a)/(2*(d/2))*(x-(a+d/2))) by fun_prop).intervalIntegrable (μ:=volume) _ _)
    (fun x hx => by
      have h₁ := shape_above (m:=a+d/2) (h:=d/2) (t:=x-(a+d/2)) (by positivity)
        (abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩)
      rwa [show a+d/2+(x-(a+d/2))=x by ring,show a+d/2-d/2=a by ring,
        show a+d/2+d/2=a+d by ring] at h₁)
  rw [linear_integral,show (d/2)^2/2=d^2/8 by ring] at h
  have := mul_le_mul_of_nonneg_left h factor_pos.le
  linarith only [this]

theorem cell_below (hd : 0 < d) :
    TableBound.bell (a+d/2)*d*(1-d^2/8)+TableBound.Q (a+d) ≤ TableBound.Q a := by
  rw [Q_split (by linarith only [hd] : a ≤ a+d),bell_eq]
  have h := intervalIntegral.integral_mono_on (by linarith only [hd] : a ≤ a+d)
    ((show Continuous (fun x : ℝ =>
      Quad.shape (a+d/2)*(1-(d/2)^2/2)+(-(Quad.shape (a+d/2)*(a+d/2)))*(x-(a+d/2))) by fun_prop).intervalIntegrable (μ:=volume) _ _)
    (shape_cont.intervalIntegrable _ _)
    (fun x hx => by
      have h₁ := shape_below (a+d/2) (x-(a+d/2)) (h:=d/2)
        (abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩)
      rwa [show a+d/2+(x-(a+d/2))=x by ring] at h₁)
  rw [linear_integral,show (d/2)^2/2=d^2/8 by ring] at h
  have := mul_le_mul_of_nonneg_left h factor_pos.le
  linarith only [this]

theorem Q_far (ha : 1 ≤ a) : TableBound.Q a ≤ TableBound.bell a := by
  rw [←moment_tail,TableBound.Q,←mul_one (noise.real (Ici a)),←smul_eq_mul,←setIntegral_const]
  exact setIntegral_mono_on (integrable_const _) Remote.centered_noise.1.integrableOn
    measurableSet_Ici (fun _ h => ha.trans h)

theorem noise_Ioc (h : a ≤ b) : noise.real (Ioc a b) = TableBound.Q a-TableBound.Q b := by
  letI : NullSingletonClass noise := ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton y)⟩
  rw [Q_split h,←Quad.mass_shape h,add_sub_cancel_right]
  exact congrArg ENNReal.toReal (measure_congr Ico_ae_eq_Ioc.symm)

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Risk
end
