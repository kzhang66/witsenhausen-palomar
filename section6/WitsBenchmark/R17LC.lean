/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17UpSum
public import WitsBenchmark.R17Tab

@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 10: functions of the gap `y` that are logarithmically
convex up to `ρ` on a short cell; every weight of a fixed knot is one, so it lies below its chord. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData.Sweep.Light.Risk
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {a b c d ρ σ θ x y k s : ℝ} {f g f' f'' g' g'' : ℝ → ℝ}

theorem chord_on (h₀ : a ≤ b) (d₁ : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (d₂ : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hC : ∀ x ∈ Icc a b, -c ≤ f'' x) (u₀ : 0 ≤ θ) (u₁ : θ ≤ 1) :
    f ((1-θ)*a+θ*b) ≤ (1-θ)*f a+θ*f b+c*(θ*(1-θ))*(b-a)^2/2 := by
  let g := fun x : ℝ => f x+c*x^2/2
  have fd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt g (f' x+c*x) x := by
    have h₂ := (d₁ x hx).fun_add (((hasDerivAt_pow 2 x).const_mul c).div_const 2)
    refine HasDerivAt.congr_deriv h₂ ?_
    push_cast
    ring
  have gd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt (fun x => f' x+c*x) (f'' x+c) x := by
    have h₂ := (d₂ x hx).fun_add ((hasDerivAt_id' x).const_mul c)
    refine HasDerivAt.congr_deriv h₂ ?_
    ring
  have hc : ConvexOn ℝ (Icc a b) g := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (f':=fun x => f' x+c*x) (f'':=fun x => f'' x+c)
      (fun x hx => (fd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (fd x (interior_subset hx)).hasDerivWithinAt) (fun x hx => (gd x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    linarith only [hC x (interior_subset hx)]
  have k := hc.2 (left_mem_Icc.mpr h₀) (right_mem_Icc.mpr h₀) (sub_nonneg.mpr u₁) u₀ (by ring)
  simp only [smul_eq_mul,g] at k
  linarith only [k]

/-- `g` lies below `e^{ρ θ (1-θ)}` times the geometric mean of its end values. -/
def LC (a b ρ : ℝ) (g : ℝ → ℝ) : Prop := 0 < g a ∧ 0 < g b ∧
  ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → g ((1-θ)*a+θ*b) ≤ Real.exp (ρ*(θ*(1-θ)))*(g a^(1-θ)*g b^θ)

theorem LC.mono (h : LC a b ρ g) (hr : ρ ≤ σ) : LC a b σ g :=
  ⟨h.1,h.2.1,fun θ h₀ h₁ => (h.2.2 θ h₀ h₁).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (mul_nonneg h₀ (sub_nonneg.mpr h₁))))
    (mul_nonneg (Real.rpow_nonneg h.1.le _) (Real.rpow_nonneg h.2.1.le _)))⟩
theorem LC.mul (hf : LC a b ρ f) (hg : LC a b σ g) (h : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → 0 ≤ g ((1-θ)*a+θ*b)) : LC a b (ρ+σ) (fun x => f x*g x) := by
  refine ⟨mul_pos hf.1 hg.1,mul_pos hf.2.1 hg.2.1,fun θ h₀ h₁ => ?_⟩
  have := mul_le_mul (hf.2.2 θ h₀ h₁) (hg.2.2 θ h₀ h₁) (h θ h₀ h₁) (by have := hf.1;have := hf.2.1;positivity)
  refine this.trans (le_of_eq ?_)
  rw [Real.mul_rpow hf.1.le hg.1.le,Real.mul_rpow hf.2.1.le hg.2.1.le,add_mul,Real.exp_add]
  ring
theorem holder_two {p q r s : ℝ} (p₀ : 0 < p) (q₀ : 0 < q) (r₀ : 0 < r) (s₀ : 0 < s) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    p^(1-θ)*q^θ+r^(1-θ)*s^θ ≤ (p+r)^(1-θ)*(q+s)^θ := by
  have P : 0 < p+r := add_pos p₀ r₀
  have Q : 0 < q+s := add_pos q₀ s₀
  have h₂ := sub_nonneg.mpr h₁
  have k₁ := Real.geom_mean_le_arith_mean2_weighted h₂ h₀ (div_nonneg p₀.le P.le) (div_nonneg q₀.le Q.le) (by ring)
  have k₂ := Real.geom_mean_le_arith_mean2_weighted h₂ h₀ (div_nonneg r₀.le P.le) (div_nonneg s₀.le Q.le) (by ring)
  rw [Real.div_rpow p₀.le P.le,Real.div_rpow q₀.le Q.le] at k₁
  rw [Real.div_rpow r₀.le P.le,Real.div_rpow s₀.le Q.le] at k₂
  have w₁ := Real.rpow_pos_of_pos P (1-θ)
  have w₂ := Real.rpow_pos_of_pos Q θ
  have e : (1-θ)*(p/(p+r))+θ*(q/(q+s))+((1-θ)*(r/(p+r))+θ*(s/(q+s))) = 1 := by field_simp;(try ring)
  have k := add_le_add k₁ k₂
  rw [e,div_mul_div_comm,div_mul_div_comm,←add_div,div_le_one (mul_pos w₁ w₂)] at k
  exact k
theorem LC.add (hf : LC a b ρ f) (hg : LC a b ρ g) : LC a b ρ (fun x => f x+g x) := by
  refine ⟨add_pos hf.1 hg.1,add_pos hf.2.1 hg.2.1,fun θ h₀ h₁ => ?_⟩
  refine (add_le_add (hf.2.2 θ h₀ h₁) (hg.2.2 θ h₀ h₁)).trans ?_
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (holder_two hf.1 hf.2.1 hg.1 hg.2.1 h₀ h₁) (Real.exp_pos _).le
theorem LC.expo {h : ℝ → ℝ} (H : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → h ((1-θ)*a+θ*b) ≤ (1-θ)*h a+θ*h b+ρ*(θ*(1-θ))) : LC a b ρ (fun x => Real.exp (h x)) := by
  refine ⟨Real.exp_pos _,Real.exp_pos _,fun θ h₀ h₁ => ?_⟩
  rw [←Real.exp_mul,←Real.exp_mul,←Real.exp_add,←Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [H θ h₀ h₁])
theorem LC.const (hc : 0 < c) : LC a b 0 (fun _ => c) := by
  refine ⟨hc,hc,fun θ h₀ h₁ => ?_⟩
  rw [←Real.rpow_add hc,sub_add_cancel,Real.rpow_one,zero_mul,Real.exp_zero,one_mul]
theorem LC.congr (h : LC a b ρ f) (e : ∀ x, g x = f x) : LC a b ρ g := by
  have : g = f := funext e
  rwa [this]

/-- From two derivatives: `g'^2-g g'' ≤ c g^2`. -/
theorem LC.of (hab : a ≤ b) (p : ∀ x ∈ Icc a b, 0 < g x) (d₁ : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (d₂ : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hc : ∀ x ∈ Icc a b, g' x^2-g x*g'' x ≤ c*g x^2) (hr : c*(b-a)^2/2 ≤ ρ) : LC a b ρ g := by
  have ma := left_mem_Icc.mpr hab
  have mb := right_mem_Icc.mpr hab
  refine ⟨p a ma,p b mb,fun θ h₀ h₁ => ?_⟩
  have hx : (1-θ)*a+θ*b ∈ Icc a b := ⟨by nlinarith only [h₀,h₁,hab],by nlinarith only [h₀,h₁,hab]⟩
  have k := chord_on (f:=fun x => Real.log (g x)) (f':=fun x => g' x/g x) (f'':=fun x => (g'' x*g x-g' x*g' x)/g x^2) (c:=c) hab
    (fun x hx => (d₁ x hx).log (p x hx).ne') (fun x hx => (d₂ x hx).div (d₁ x hx) (p x hx).ne')
    (fun x hx => by
      have := pow_pos (p x hx) 2
      rw [le_div_iff₀ this]
      linarith only [hc x hx]) h₀ h₁
  rw [←Real.exp_log (p _ hx),←Real.exp_log (p a ma),←Real.exp_log (p b mb),←Real.exp_mul,←Real.exp_mul,←Real.exp_add,←Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have := mul_le_mul_of_nonneg_right hr (mul_nonneg h₀ (sub_nonneg.mpr h₁))
  linarith only [k,this]

/-- The chord. -/
theorem LC.chord (h : LC a b ρ g) (r₀ : 0 ≤ ρ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) {E : ℝ} (hE : Real.exp (ρ/4) ≤ E) :
    g ((1-θ)*a+θ*b) ≤ E*((1-θ)*g a+θ*g b) := by
  have k := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr h₁) h₀ h.1.le h.2.1.le (by ring)
  have e : Real.exp (ρ*(θ*(1-θ))) ≤ E := (Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left (quarter θ) r₀;linarith only [this])).trans hE
  refine (h.2.2 θ h₀ h₁).trans (mul_le_mul e k ?_ ((Real.exp_pos _).le.trans hE))
  exact mul_nonneg (Real.rpow_nonneg h.1.le _) (Real.rpow_nonneg h.2.1.le _)

/-! ### The knot as a function of the gap -/
def kv (s y : ℝ) : ℝ := y/2+s/y
theorem kx_kv (y : ℝ) (n : ℤ) : kx y n = kv (0.4*n) y := rfl
theorem kv_d (s : ℝ) (hy : 0 < y) : HasDerivAt (kv s) (1/2-s/y^2) y := by
  have h := ((hasDerivAt_id' y).div_const 2).fun_add ((hasDerivAt_inv hy.ne').const_mul s)
  refine HasDerivAt.congr_deriv h ?_
  field_simp;(try ring)
theorem kv_d2 (s : ℝ) (hy : 0 < y) : HasDerivAt (fun y => 1/2-s/y^2) (2*s/y^3) y := by
  have h := (((hasDerivAt_pow 2 y).fun_inv (by positivity : y^2 ≠ 0)).const_mul s).const_sub (1/2)
  refine HasDerivAt.congr_deriv h ?_
  push_cast
  field_simp;(try ring)

/-- What is known of the knot on the cell. -/
structure Cell (a b s : ℝ) : Prop where
  a₀ : 4.2 ≤ a
  ab : a ≤ b
  bb : b-a ≤ 0.01
  s₁ : -(1.34*a^2) ≤ s
  s₂ : s ≤ 1.34*a^2

theorem Cell.at (h : Cell a b s) (hy : y ∈ Icc a b) : 4.2 ≤ y ∧ ∃ w : ℝ, s = w*y^2 ∧ -1.34 ≤ w ∧ w ≤ 1.34 := by
  have y₀ : 4.2 ≤ y := h.a₀.trans hy.1
  have p : 0 < y^2 := by positivity
  have q : a^2 ≤ y^2 := pow_le_pow_left₀ (by linarith only [h.a₀]) hy.1 2
  refine ⟨y₀,s/y^2,by field_simp,?_,?_⟩
  · rw [le_div_iff₀ p];linarith only [h.s₁,q]
  rw [div_le_iff₀ p];linarith only [h.s₂,q]
theorem Cell.sq (h : Cell a b s) {c : ℝ} (hc : 0 ≤ c) : c*(b-a)^2/2 ≤ c*5e-5 := by
  have := pow_le_pow_left₀ (sub_nonneg.mpr h.ab) h.bb 2
  have := mul_le_mul_of_nonneg_left this hc
  norm_num at this ⊢
  linarith only [this]
theorem Cell.neg (h : Cell a b s) : Cell a b (-s) := ⟨h.a₀,h.ab,h.bb,by linarith only [h.s₂],by linarith only [h.s₁]⟩
theorem kv_neg (s : ℝ) (y : ℝ) : y-kv s y = kv (-s) y := by unfold kv;ring

/-- `e^{c x}` with `|c| ≤ 3`. -/
theorem lc_exp (h : Cell a b s) (hc : -3 ≤ c) (hc' : c ≤ 3) : LC a b (|c| *0.64*5e-5) (fun y => Real.exp (c*kv s y)) := by
  refine LC.expo fun θ h₀ h₁ => ?_
  have k := chord_on (f:=fun y => c*kv s y) (f':=fun y => c*(1/2-s/y^2)) (f'':=fun y => c*(2*s/y^3)) (c:=|c| *0.64) (θ:=θ) h.ab
    (fun y hy => (kv_d s (by linarith only [(h.at hy).1])).const_mul c) (fun y hy => (kv_d2 s (by linarith only [(h.at hy).1])).const_mul c)
    (fun y hy => by
      obtain ⟨y₀,w,rfl,w₁,w₂⟩ := h.at hy
      have p : 0 < y := by linarith only [y₀]
      have e : 2*(w*y^2)/y^3 = 2*w/y := by field_simp;(try ring)
      beta_reduce
      rw [e]
      have : |2*w/y| ≤ 0.64 := by
        rw [abs_div,abs_of_pos p,div_le_iff₀ p]
        exact abs_le.mpr ⟨by linarith only [w₁,y₀],by linarith only [w₂,y₀]⟩
      have h₂ := mul_le_mul_of_nonneg_left this (abs_nonneg c)
      rw [←abs_mul] at h₂
      linarith only [h₂,neg_abs_le (c*(2*w/y))]) h₀ h₁
  refine k.trans ?_
  have := mul_le_mul_of_nonneg_right (h.sq (show 0 ≤ |c| *0.64 by positivity)) (mul_nonneg h₀ (sub_nonneg.mpr h₁))
  linarith only [this]

theorem lc_nd (h : Cell a b s) : LC a b (5.64*5e-5) (fun y => nd (kv s y)) := by
  have w : LC a b (5.64*5e-5) (fun y => Real.exp (-(kv s y^2/2))) := by
    refine LC.expo fun θ h₀ h₁ => ?_
    have k := chord_on (f:=fun y => -(kv s y^2/2)) (f':=fun y => -(kv s y*(1/2-s/y^2))) (f'':=fun y => -((1/2-s/y^2)*(1/2-s/y^2)+kv s y*(2*s/y^3))) (c:=5.64) (θ:=θ) h.ab
      (fun y hy => by
        have := (((kv_d s (y:=y) (by linarith only [(h.at hy).1])).fun_pow 2).div_const 2).fun_neg
        refine HasDerivAt.congr_deriv this ?_
        push_cast;ring)
      (fun y hy => ((kv_d s (by linarith only [(h.at hy).1])).fun_mul (kv_d2 s (by linarith only [(h.at hy).1]))).fun_neg)
      (fun y hy => by
        obtain ⟨y₀,w,rfl,w₁,w₂⟩ := h.at hy
        have p : 0 < y := by linarith only [y₀]
        have e : (1/2-w*y^2/y^2)*(1/2-w*y^2/y^2)+kv (w*y^2) y*(2*(w*y^2)/y^3) = 1/4+3*w^2 := by unfold kv;field_simp;(try ring)
        beta_reduce
        rw [e]
        nlinarith only [w₁,w₂]) h₀ h₁
    refine k.trans ?_
    have := mul_le_mul_of_nonneg_right (h.sq (show (0:ℝ) ≤ 5.64 by norm_num)) (mul_nonneg h₀ (sub_nonneg.mpr h₁))
    linarith only [this]
  have p : 0 < (√(2*Real.pi))⁻¹ := by have := Real.pi_pos;positivity
  exact ((LC.const p).mul w (fun θ _ _ => (Real.exp_pos _).le)).mono (by norm_num)

theorem Cell.pos (h : Cell a b s) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) : (1-θ)*a+θ*b ∈ Icc a b := by
  have := h.ab
  exact ⟨by nlinarith only [h₀,h₁,this],by nlinarith only [h₀,h₁,this]⟩

theorem lc_id (h : Cell a b s) : LC a b (0.64*5e-5) (fun y => y) :=
  LC.of (g':=fun _ => 1) (g'':=fun _ => 0) (c:=0.64) h.ab (fun y hy => by linarith only [(h.at hy).1]) (fun y _ => hasDerivAt_id y) (fun y _ => hasDerivAt_const y 1)
    (fun y hy => by have := (h.at hy).1;nlinarith only [this]) (h.sq (by norm_num))
theorem lc_inv (h : Cell a b s) : LC a b 0 (fun y => 0.4/y) := by
  have w : LC a b 0 (fun y => y⁻¹) := by
    refine LC.of (g':=fun y => -(y^2)⁻¹) (g'':=fun y => 2/y^3) (c:=0) h.ab (fun y hy => inv_pos.mpr (by linarith only [(h.at hy).1]))
      (fun y hy => hasDerivAt_inv (by linarith only [(h.at hy).1])) (fun y hy => ?_) (fun y hy => ?_) (by simp)
    · have p : 0 < y := by linarith only [(h.at hy).1]
      have := ((hasDerivAt_pow 2 y).fun_inv (by positivity : y^2 ≠ 0)).fun_neg
      refine HasDerivAt.congr_deriv this ?_
      push_cast;field_simp;(try ring)
    have p : 0 < y := by linarith only [(h.at hy).1]
    have : (-(y^2)⁻¹)^2-y⁻¹*(2/y^3) = -(y^2)⁻¹^2 := by field_simp;(try ring)
    rw [this,zero_mul]
    exact neg_nonpos.mpr (by positivity)
  exact ((LC.const (show (0:ℝ) < 0.4 by norm_num)).mul w (fun θ h₀ h₁ => (inv_pos.mpr (by linarith only [(h.at (h.pos h₀ h₁)).1])).le)).mono (by norm_num)

theorem lc_A (h : Cell a b s) (hk : 0 < k) : LC a b (0.64*5e-5) (fun y => Ax k y (kv s y)) := by
  have w := (LC.const (a:=a) (b:=b) (show 0 < k*0.65 by positivity)).mul (lc_exp h.neg (c:=-1) (by norm_num) (by norm_num)) (fun _ _ _ => (Real.exp_pos _).le)
  refine ((lc_id h).add (w.mono (by norm_num))).congr fun y => ?_
  unfold Ax hC
  rw [kv_neg,neg_one_mul];ring

theorem lc_H (h : Cell a b s) (hk : 0 < k) : LC a b (8.6*5e-5) (fun y => Hx k (kv s y)) := by
  have w : LC a b (8.6*5e-5) (fun y => hA (kv s y)) := by
    have d₂ (z : ℝ) : HasDerivAt hA' (1/4*(hA z+2)) z := by
      have h := ((half_d (1/2) z).const_mul 0.8825).fun_sub ((half_d (-(1/2)) z).const_mul 0.325)
      have e : (fun z => 0.8825*Real.exp (1/2*z)-0.325*Real.exp (-(1/2)*z)) = hA' := by funext z;unfold hA';ring_nf
      rw [e] at h
      refine HasDerivAt.congr_deriv h ?_
      unfold hA
      ring_nf
    refine LC.of (g':=fun y => hA' (kv s y)*(1/2-s/y^2)) (g'':=fun y => 1/4*(hA (kv s y)+2)*(1/2-s/y^2)*(1/2-s/y^2)+hA' (kv s y)*(2*s/y^3)) (c:=8.6) h.ab
      (fun y _ => by linarith only [hA_low (kv s y)]) (fun y hy => (hA_deriv _).comp y (kv_d s (by linarith only [(h.at hy).1])))
      (fun y hy => ((d₂ _).comp y (kv_d s (by linarith only [(h.at hy).1]))).fun_mul (kv_d2 s (by linarith only [(h.at hy).1]))) (fun y hy => ?_) (h.sq (by norm_num))
    obtain ⟨y₀,w,rfl,w₁,w₂⟩ := h.at hy
    have p : 0 < y := by linarith only [y₀]
    obtain ⟨b₁,b₂⟩ := hA'_abs (kv (w*y^2) y)
    have b₀ := hA_low (kv (w*y^2) y)
    have e₁ : w*y^2/y^2 = w := by field_simp
    have e₂ : 2*(w*y^2)/y^3 = 2*w/y := by field_simp;(try ring)
    beta_reduce
    rw [e₁,e₂]
    generalize hA (kv (w*y^2) y) = A at *
    generalize hA' (kv (w*y^2) y) = B at *
    have z₁ : |2*w/y| ≤ 0.64 := by
      rw [abs_div,abs_of_pos p,div_le_iff₀ p]
      exact abs_le.mpr ⟨by linarith only [w₁,y₀],by linarith only [w₂,y₀]⟩
    generalize 2*w/y = z at *
    have A₀ : 0 ≤ A := by linarith only [b₀]
    have c₁ : |B| ≤ 1.5*A := abs_le.mpr ⟨b₁,b₂⟩
    have c₂ : B^2 ≤ 2.25*A^2 := by
      have := pow_le_pow_left₀ (abs_nonneg B) c₁ 2
      rw [sq_abs] at this;linarith only [this]
    have c₃ : (1/2-w)^2 ≤ 3.3856 := by nlinarith only [w₁,w₂]
    have c₄ : |B*z| ≤ 1.5*A*0.64 := by rw [abs_mul];exact mul_le_mul c₁ z₁ (abs_nonneg _) (by positivity)
    have c₅ := mul_le_mul_of_nonneg_left (neg_le_of_abs_le c₄) A₀
    have c₆ := mul_le_mul c₂ c₃ (sq_nonneg _) (by positivity)
    have c₇ : 0 ≤ A*(1/4*(A+2)*(1/2-w)*(1/2-w)) := by
      have : 0 ≤ (1/2-w)^2 := sq_nonneg _
      have e : A*(1/4*(A+2)*(1/2-w)*(1/2-w)) = A*(1/4*(A+2))*(1/2-w)^2 := by ring
      rw [e];positivity
    linarith only [c₅,c₆,c₇,sq_nonneg A]
  exact ((LC.const hk).mul w (fun θ _ _ => by linarith only [hA_low (kv s ((1-θ)*a+θ*b))])).mono (by norm_num)

theorem lc_BD (h : Cell a b s) : LC a b (42.3*5e-5) (fun y => y*hB (y-kv s y)+hD (y-kv s y)) := by
  have t := h.neg
  have e : (fun y => y*hB (y-kv s y)+hD (y-kv s y)) = fun y => y*hB (kv (-s) y)+hD (kv (-s) y) := funext fun y => by rw [kv_neg]
  rw [e]
  generalize -s = s' at *
  clear e h
  let hB2 := fun z : ℝ => 0.8825*Real.exp (z/2)+3.5*Real.exp (-z)
  have d₂ (z : ℝ) : HasDerivAt hB' (hB2 z) z := by
    have h := (((half_d (1/2) z).const_mul 1.765).sub_const 2).fun_sub ((half_d (-1) z).const_mul 3.5)
    have e : (fun z => 1.765*Real.exp (1/2*z)-2-3.5*Real.exp (-1*z)) = hB' := by funext z;unfold hB';ring_nf
    rw [e] at h
    refine HasDerivAt.congr_deriv h ?_
    simp only [hB2]
    ring_nf
  have d₃ (z : ℝ) : HasDerivAt hD' (1/4*(hD z+2)) z := by
    have h := ((half_d (-(1/2)) z).const_mul 0.8825).fun_neg
    have e : (fun z => -(0.8825*Real.exp (-(1/2)*z))) = hD' := by funext z;unfold hD';ring_nf
    rw [e] at h
    refine HasDerivAt.congr_deriv h ?_
    unfold hD
    ring_nf
  refine LC.of (g':=fun y => (1*hB (kv s' y)+y*(hB' (kv s' y)*(1/2-s'/y^2)))+hD' (kv s' y)*(1/2-s'/y^2))
    (g'':=fun y => (1*(hB' (kv s' y)*(1/2-s'/y^2))+(1*(hB' (kv s' y)*(1/2-s'/y^2))+y*(hB2 (kv s' y)*(1/2-s'/y^2)*(1/2-s'/y^2)+hB' (kv s' y)*(2*s'/y^3))))+
      (1/4*(hD (kv s' y)+2)*(1/2-s'/y^2)*(1/2-s'/y^2)+hD' (kv s' y)*(2*s'/y^3))) (c:=42.3) t.ab
    (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) (t.sq (by norm_num))
  · have h₁ := hD_hB (kv s' y)
    have h₂ := hB_low (kv s' y)
    have h₃ := mul_le_mul_of_nonneg_right (t.at hy).1 (by linarith only [h₂] : 0 ≤ hB (kv s' y))
    linarith only [h₁,h₂,h₃]
  · have k := kv_d s' (y:=y) (by linarith only [(t.at hy).1])
    exact ((hasDerivAt_id' y).fun_mul ((hB_deriv _).comp y k)).fun_add ((hD_deriv _).comp y k)
  · have k := kv_d s' (y:=y) (by linarith only [(t.at hy).1])
    have k' := kv_d2 s' (y:=y) (by linarith only [(t.at hy).1])
    exact (((hB_deriv _).comp y k).const_mul 1 |>.fun_add ((hasDerivAt_id' y).fun_mul (((d₂ _).comp y k).fun_mul k'))).fun_add (((d₃ _).comp y k).fun_mul k')
  obtain ⟨y₀,w,rfl,w₁,w₂⟩ := t.at hy
  have p : 0 < y := by linarith only [y₀]
  obtain ⟨b₁,b₂⟩ := hB'_abs (kv (w*y^2) y)
  have b₀ := hB_low (kv (w*y^2) y)
  have b₃ := hD_hB (kv (w*y^2) y)
  have b₄ : hD' (kv (w*y^2) y) = -(1/2)*(hD (kv (w*y^2) y)+2) := by unfold hD hD';ring
  have b₅ : -2 ≤ hD (kv (w*y^2) y) := by unfold hD;linarith only [Real.exp_pos (-((kv (w*y^2) y)/2))]
  have b₆ : 0 ≤ hB2 (kv (w*y^2) y) := by simp only [hB2];positivity
  have e₁ : w*y^2/y^2 = w := by field_simp
  have e₂ : 2*(w*y^2)/y^3 = 2*w/y := by field_simp;(try ring)
  beta_reduce
  rw [e₁,e₂,b₄]
  generalize hB (kv (w*y^2) y) = A at *
  generalize hB' (kv (w*y^2) y) = B at *
  generalize hB2 (kv (w*y^2) y) = C at *
  generalize hD (kv (w*y^2) y) = D at *
  have z₁ : |2*w/y| ≤ 0.64 := by
    rw [abs_div,abs_of_pos p,div_le_iff₀ p]
    exact abs_le.mpr ⟨by linarith only [w₁,y₀],by linarith only [w₂,y₀]⟩
  generalize 2*w/y = z at *
  have x₁ : |1/2-w| ≤ 1.84 := abs_le.mpr ⟨by linarith only [w₂],by linarith only [w₁]⟩
  generalize 1/2-w = X at *
  obtain ⟨G,hG⟩ : ∃ G, G = y*A+D := ⟨_,rfl⟩
  rw [←hG]
  have A₀ : 0 ≤ A := by linarith only [b₀]
  have q₁ : 4.2*A ≤ y*A := mul_le_mul_of_nonneg_right y₀ A₀
  have g₁ : y*A ≤ 1.33334*G := by linarith only [q₁,b₃,hG,A₀]
  have G₀ : 0 ≤ G := by linarith only [hG,q₁,b₃,A₀]
  have g₂ : A ≤ 0.31747*G := by linarith only [g₁,q₁,G₀]
  have g₃ : D+2 ≤ G := by linarith only [hG,q₁,b₀]
  have B₁ : |B| ≤ 2*A := abs_le.mpr ⟨by linarith only [b₁],by linarith only [b₂]⟩
  have B₂ : |B| ≤ 2*(0.31747*G) := B₁.trans (by linarith only [g₂])
  have B₃ : |y*B| ≤ 2*(1.33334*G) := by
    rw [abs_mul,abs_of_pos p]
    linarith only [mul_le_mul_of_nonneg_left B₁ p.le,g₁]
  have D₁ : |(-(1/2)*(D+2))| ≤ 1/2*G := abs_le.mpr ⟨by linarith only [g₃],by linarith only [b₅,G₀]⟩
  have t₁ : |y*B*X| ≤ 2*(1.33334*G)*1.84 := by rw [abs_mul];exact mul_le_mul B₃ x₁ (abs_nonneg _) (by positivity)
  have t₂ : |(-(1/2)*(D+2))*X| ≤ 1/2*G*1.84 := by rw [abs_mul];exact mul_le_mul D₁ x₁ (abs_nonneg _) (by positivity)
  have t₃ : |B*X| ≤ 2*(0.31747*G)*1.84 := by rw [abs_mul];exact mul_le_mul B₂ x₁ (abs_nonneg _) (by positivity)
  have t₄ : |y*B*z| ≤ 2*(1.33334*G)*0.64 := by rw [abs_mul];exact mul_le_mul B₃ z₁ (abs_nonneg _) (by positivity)
  have t₅ : |(-(1/2)*(D+2))*z| ≤ 1/2*G*0.64 := by rw [abs_mul];exact mul_le_mul D₁ z₁ (abs_nonneg _) (by positivity)
  have s₁ : |1*A+y*(B*X)+(-(1/2)*(D+2))*X| ≤ 6.1447*G := by
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [neg_le_of_abs_le t₁,neg_le_of_abs_le t₂,A₀,G₀]
    linarith only [le_of_abs_le t₁,le_of_abs_le t₂,g₂,G₀]
  have s₂ := pow_le_pow_left₀ (abs_nonneg _) s₁ 2
  rw [sq_abs] at s₂
  have s₃ : -(4.3636*G) ≤ (1*(B*X)+(1*(B*X)+y*(C*X*X+B*z)))+(1/4*(D+2)*X*X+(-(1/2)*(D+2))*z) := by
    have u₁ : 0 ≤ y*(C*(X*X)) := mul_nonneg p.le (mul_nonneg b₆ (mul_self_nonneg X))
    have u₂ : 0 ≤ 1/4*(D+2)*(X*X) := mul_nonneg (by linarith only [b₅]) (mul_self_nonneg X)
    linarith only [neg_le_of_abs_le t₃,neg_le_of_abs_le t₄,neg_le_of_abs_le t₅,u₁,u₂,G₀]
  have s₄ := mul_le_mul_of_nonneg_left s₃ G₀
  nlinarith only [s₂,s₄,sq_nonneg G]

end Wits.Gaussian.V14.R17
end
