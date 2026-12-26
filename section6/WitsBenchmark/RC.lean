/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.RB

@[expose] public section

/-! Lane D, real part C: from one mesh point to a row. -/
set_option autoImplicit false
namespace PanD.R
open Real Finset
open PanD (FC PC shR)

theorem abs_add4 (a b c d : ℝ) : |a+b+c+d| ≤ |a|+|b|+|c|+|d| := (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
theorem w_mul {w a c r C : ℝ} (hw : 0 ≤ w) (h : w* |a| ≤ r) (hc : |c| ≤ C) : |w*(c*a)| ≤ C*r := by
  rw [abs_mul,abs_mul,abs_of_nonneg hw,show w*(|c| * |a|) = |c| *(w* |a|) by ring]
  exact mul_le_mul hc h (by positivity) ((abs_nonneg _).trans hc)
/-- the exact numbers for the full series -/
noncomputable def Xf (ξ t β β2 : ℝ) : ℝ := 128*((ξ/4-β)*(1+(ξ/4-β)*(t/2-ξ/8)))+(β2-β^2)*(64*t-16*ξ)
noncomputable def Xp (ξ β β2 : ℝ) : ℝ := 16*(ξ/4-β)^2+16*(β2-β^2)
theorem fj_rem {w ξ τ β β2 r₁ r₂ r₃ r₄ B B2 M : ℝ} (hw : 0 ≤ w) (hR : Rem w ξ τ r₁ r₂ r₃ r₄) (hξ : |ξ| ≤ 1.081) (hβ : |β| ≤ B) (hβ2 : |β2| ≤ B2) (hτ : |τ| ≤ M) :
    |w*fj (fun n => τ^n/n.factorial) β β2 ξ-w*exp (ξ*τ)*Xf ξ (4*τ) β β2| ≤ 1.27*r₁+(9.36*B+18.72*M)*r₂+(256*B2*M+34.6+138.4*B*M+17.3*B2)*r₃+128*B*r₄ := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hR
  have hB : 0 ≤ B := (abs_nonneg _).trans hβ
  have hB2 : 0 ≤ B2 := (abs_nonneg _).trans hβ2
  have hM : 0 ≤ M := (abs_nonneg _).trans hτ
  have x₂ : |ξ| ^2 ≤ 1.17 := (pow_le_pow_left₀ (abs_nonneg _) hξ 2).trans (by norm_num)
  have x₃ : |ξ| ^3 ≤ 1.27 := (pow_le_pow_left₀ (abs_nonneg _) hξ 3).trans (by norm_num)
  have hx := abs_nonneg ξ
  rw [fj_eq]
  have e : w*(8*ξ^2*β*eT 18 (ξ*τ)+256*β2*τ*eT 19 (ξ*τ)+16*(2*ξ*eT 19 (ξ*τ)+ξ^2*τ*eT 18 (ξ*τ))
    -128*β*(eT 20 (ξ*τ)+ξ*τ*eT 19 (ξ*τ))-16*ξ*β2*eT 19 (ξ*τ)-ξ^3*eT 17 (ξ*τ))-w*exp (ξ*τ)*Xf ξ (4*τ) β β2 =
    w*(ξ^3*(exp (ξ*τ)-eT 17 (ξ*τ)))+w*(-(8*ξ^2*β+16*ξ^2*τ)*(exp (ξ*τ)-eT 18 (ξ*τ)))+
      w*(-(256*β2*τ+32*ξ-128*β*ξ*τ-16*ξ*β2)*(exp (ξ*τ)-eT 19 (ξ*τ)))+w*(128*β*(exp (ξ*τ)-eT 20 (ξ*τ))) := by unfold Xf; ring
  rw [e]
  refine (abs_add4 _ _ _ _).trans (add_le_add (add_le_add (add_le_add (w_mul hw h₁ ?_) (w_mul hw h₂ ?_)) (w_mul hw h₃ ?_)) (w_mul hw h₄ ?_))
  · rw [abs_pow]; exact x₃
  · rw [abs_neg]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 8),abs_of_pos (by norm_num : (0:ℝ) < 16)]
    have a := mul_le_mul x₂ hβ (abs_nonneg _) (by norm_num)
    have b := mul_le_mul x₂ hτ (abs_nonneg _) (by norm_num)
    linarith
  · rw [abs_neg]
    have a₁ : |256*β2*τ| ≤ 256*B2*M := by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 256)]; gcongr
    have a₂ : |32*ξ| ≤ 34.6 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 32)]; linarith
    have a₃ : |128*β*ξ*τ| ≤ 128*B*1.081*M := by rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 128)]; gcongr
    have a₄ : |16*ξ*β2| ≤ 16*1.081*B2 := by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 16)]; gcongr
    have p₁ : 0 ≤ B*M := by positivity
    rw [abs_le] at *
    constructor <;> linarith [a₁.1,a₁.2,a₂.1,a₂.2,a₃.1,a₃.2,a₄.1,a₄.2]
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 128)]; linarith
theorem pj_rem {w ξ τ β β2 r₁ r₂ r₃ r₄ B B2 : ℝ} (hw : 0 ≤ w) (hR : Rem w ξ τ r₁ r₂ r₃ r₄) (hξ : |ξ| ≤ 1.081) (hβ : |β| ≤ B) (hβ2 : |β2| ≤ B2) :
    |w*pj (fun n => τ^n/n.factorial) β β2 ξ-w*exp (ξ*τ)*Xp ξ β β2| ≤ 1.17*r₂+8.65*B*r₃+16*B2*r₄ := by
  obtain ⟨-,h₂,h₃,h₄⟩ := hR
  have hB : 0 ≤ B := (abs_nonneg _).trans hβ
  have x₂ : |ξ| ^2 ≤ 1.17 := (pow_le_pow_left₀ (abs_nonneg _) hξ 2).trans (by norm_num)
  rw [pj_eq]
  have e : w*(16*β2*eT 20 (ξ*τ)+ξ^2*eT 18 (ξ*τ)-8*ξ*β*eT 19 (ξ*τ))-w*exp (ξ*τ)*Xp ξ β β2 =
    w*(-(ξ^2)*(exp (ξ*τ)-eT 18 (ξ*τ)))+w*(8*ξ*β*(exp (ξ*τ)-eT 19 (ξ*τ)))+w*(-(16*β2)*(exp (ξ*τ)-eT 20 (ξ*τ))) := by unfold Xp; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (w_mul hw h₂ ?_) (w_mul hw h₃ ?_))) (w_mul hw h₄ ?_))
  · rw [abs_neg,abs_pow]; exact x₂
  · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8)]
    have := mul_le_mul hξ hβ (abs_nonneg _) (by norm_num); linarith
  · rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 16)]; linarith

/-- the data of one mesh point: distance from the centre, row of the table, receiver minus centre and its square -/
structure Jd (t : ℝ) (T : ℕ → ℝ) (β β2 : ℝ) : Prop where
  ht : |t| ≤ 10.084
  tab : ∀ n < 20, |T n-exp (-(8*(t/4)^2))*((t/4)^n/n.factorial)| ≤ 1.05e-23
  tab' : 7.5 ≤ |t| → ∀ n < 20, |T n-exp (-(8*(t/4)^2))*((t/4)^n/n.factorial)| ≤ 4e-28
  b : |β| ≤ 110
  b' : |t| ≤ 7.5 → |β| ≤ 21.1
  sq : |β2-β^2| ≤ 1.36e-15
variable {t β β2 ξ : ℝ} {T : ℕ → ℝ}
theorem Jd.b2 (h : Jd t T β β2) {B : ℝ} (hb : |β| ≤ B) : |β2| ≤ B^2+1 := by
  have a := abs_sub_abs_le_abs_sub β2 (β^2)
  have b : |β^2| ≤ B^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have := h.sq
  linarith [show (1.36e-15:ℝ) ≤ 1 by norm_num]
theorem Jd.force (h : Jd t T β β2) (hξ : |ξ| ≤ 1.081) : |fj T β β2 ξ-exp (-(8*(t/4)^2))*exp (ξ*(t/4))*Xf ξ t β β2| ≤ 1.3e-13 := by
  have hw := (exp_pos (-(8*(t/4)^2))).le
  have hτ : |t/4| = |t|/4 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have e : fj T β β2 ξ-exp (-(8*(t/4)^2))*exp (ξ*(t/4))*Xf ξ t β β2 = fj (fun n => T n-exp (-(8*(t/4)^2))*((t/4)^n/n.factorial)) β β2 ξ+
      (exp (-(8*(t/4)^2))*fj (fun n => (t/4)^n/n.factorial) β β2 ξ-exp (-(8*(t/4)^2))*exp (ξ*(t/4))*Xf ξ (4*(t/4)) β β2) := by
    rw [←fj_sub,show 4*(t/4) = t by ring]; ring
  rw [e]
  rcases le_total |t| 7.5 with ht | ht
  · have b₁ := h.b' ht
    have b₂ := h.b2 b₁
    have a₁ := fj_small (β:=β) (β2:=β2) h.tab (by norm_num) hξ
    have a₂ := fj_rem hw (rem_near (τ:=t/4) hξ) hξ b₁ b₂ (show |t/4| ≤ 1.875 by rw [hτ]; linarith)
    refine (abs_add_le _ _).trans ((add_le_add a₁ a₂).trans ?_)
    have : 88*(5136* |β2|+2568* |β|+321)*1.05e-23 ≤ 88*(5136*(21.1^2+1)+2568*21.1+321)*(1.05e-23:ℝ) := by gcongr
    refine (add_le_add_left this _).trans (by norm_num)
  · have b₁ := h.b
    have b₂ := h.b2 b₁
    have a₁ := fj_small (β:=β) (β2:=β2) (h.tab' ht) (by norm_num) hξ
    have a₂ := fj_rem hw (rem_far (τ:=t/4) hξ (by rw [hτ]; linarith) (by rw [hτ]; linarith [h.ht])) hξ b₁ b₂ (show |t/4| ≤ 2.521 by rw [hτ]; linarith [h.ht])
    refine (abs_add_le _ _).trans ((add_le_add a₁ a₂).trans ?_)
    have : 88*(5136* |β2|+2568* |β|+321)*4e-28 ≤ 88*(5136*(110^2+1)+2568*110+321)*(4e-28:ℝ) := by gcongr
    refine (add_le_add_left this _).trans (by norm_num)
theorem Jd.price (h : Jd t T β β2) (hξ : |ξ| ≤ 1.081) : |pj T β β2 ξ-exp (-(8*(t/4)^2))*exp (ξ*(t/4))*Xp ξ β β2| ≤ 5e-16 := by
  have hw := (exp_pos (-(8*(t/4)^2))).le
  have hτ : |t/4| = |t|/4 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have e : pj T β β2 ξ-exp (-(8*(t/4)^2))*exp (ξ*(t/4))*Xp ξ β β2 = pj (fun n => T n-exp (-(8*(t/4)^2))*((t/4)^n/n.factorial)) β β2 ξ+
      (exp (-(8*(t/4)^2))*pj (fun n => (t/4)^n/n.factorial) β β2 ξ-exp (-(8*(t/4)^2))*exp (ξ*(t/4))*Xp ξ β β2) := by
    rw [←pj_sub]; ring
  rw [e]
  rcases le_total |t| 7.5 with ht | ht
  · have b₁ := h.b' ht
    have b₂ := h.b2 b₁
    have a₁ := pj_small (β:=β) (β2:=β2) h.tab (by norm_num) hξ
    have a₂ := pj_rem hw (rem_near (τ:=t/4) hξ) hξ b₁ b₂
    refine (abs_add_le _ _).trans ((add_le_add a₁ a₂).trans ?_)
    have : 88*(16* |β2|+8* |β|+1)*1.05e-23 ≤ 88*(16*(21.1^2+1)+8*21.1+1)*(1.05e-23:ℝ) := by gcongr
    refine (add_le_add_left this _).trans (by norm_num)
  · have b₁ := h.b
    have b₂ := h.b2 b₁
    have a₁ := pj_small (β:=β) (β2:=β2) (h.tab' ht) (by norm_num) hξ
    have a₂ := pj_rem hw (rem_far (τ:=t/4) hξ (by rw [hτ]; linarith) (by rw [hτ]; linarith [h.ht])) hξ b₁ b₂
    refine (abs_add_le _ _).trans ((add_le_add a₁ a₂).trans ?_)
    have : 88*(16* |β2|+8* |β|+1)*4e-28 ≤ 88*(16*(110^2+1)+8*110+1)*(4e-28:ℝ) := by gcongr
    refine (add_le_add_left this _).trans (by norm_num)

/-! ### The closed form -/
noncomputable def φF (t s β : ℝ) : ℝ := exp (-((t-s)^2/2))*((s-β)*(1+(s-β)*(t-s)/2))
noncomputable def φP (t s β : ℝ) : ℝ := exp (-((t-s)^2/2))*(s-β)^2
theorem bell_mul (t s : ℝ) : exp (-(s^2/2))*(exp (-(8*(t/4)^2))*exp (4*s*(t/4))) = exp (-((t-s)^2/2)) := by
  rw [←exp_add,←exp_add]; congr 1; ring
theorem bell_1 (d : ℝ) : |d| *exp (-(d^2/2)) ≤ 1 := by
  have h := Real.add_one_le_exp (d^2/2)
  rw [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]
  nlinarith [sq_nonneg (|d|-1),sq_abs d]
theorem bell_2 (d : ℝ) : d^2*exp (-(d^2/2)) ≤ 1 := by
  have h := Real.quadratic_le_exp_of_nonneg (x:=d^2/2) (by positivity)
  rw [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]
  nlinarith [sq_nonneg (d^2/2-1)]
theorem bell_3 (d : ℝ) : exp (-(d^2/2)) ≤ 1.6488*exp (-|d|) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right exp_half (exp_pos _).le)
  rw [←exp_add]; exact exp_le_exp.mpr (by nlinarith [sq_nonneg (|d|-1),sq_abs d])
theorem bell_le (d : ℝ) : exp (-(d^2/2)) ≤ 1 := exp_le_one_iff.mpr (by have := sq_nonneg d; linarith)
theorem Jd.forceS (h : Jd t T β β2) {s : ℝ} (hs : |s| ≤ 0.2702) : |exp (-(s^2/2))*fj T β β2 (4*s)-128*φF t s β| ≤ 2.2e-13 := by
  have hξ : |4*s| ≤ 1.081 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith
  have a := h.force hξ
  have e : exp (-(s^2/2))*fj T β β2 (4*s)-128*φF t s β = exp (-(s^2/2))*(fj T β β2 (4*s)-exp (-(8*(t/4)^2))*exp (4*s*(t/4))*Xf (4*s) t β β2)+
      exp (-((t-s)^2/2))*((β2-β^2)*(64*(t-s))) := by
    rw [mul_sub,show exp (-(s^2/2))*(exp (-(8*(t/4)^2))*exp (4*s*(t/4))*Xf (4*s) t β β2) = exp (-(s^2/2))*(exp (-(8*(t/4)^2))*exp (4*s*(t/4)))*Xf (4*s) t β β2 by ring,bell_mul]
    unfold φF Xf; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (b:=1.3e-13) (d:=64*1.36e-15) ?_ ?_).trans (by norm_num))
  · rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_mul (bell_le s) a (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  · rw [abs_mul,abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (by norm_num : (0:ℝ) < 64),
      show exp (-((t-s)^2/2))*(|β2-β^2| *(64* |t-s|)) = 64* |β2-β^2| *(|t-s| *exp (-((t-s)^2/2))) by ring]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h.sq (by norm_num)) (bell_1 _) (by positivity) (by norm_num)).trans_eq (mul_one _)
theorem Jd.priceS (h : Jd t T β β2) {s : ℝ} (hs : |s| ≤ 0.2702) : |exp (-(s^2/2))*pj T β β2 (4*s)-16*φP t s β| ≤ 5e-16+16*1.36e-15*1.6488*exp (-|t-s|) := by
  have hξ : |4*s| ≤ 1.081 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith
  have a := h.price hξ
  have e : exp (-(s^2/2))*pj T β β2 (4*s)-16*φP t s β = exp (-(s^2/2))*(pj T β β2 (4*s)-exp (-(8*(t/4)^2))*exp (4*s*(t/4))*Xp (4*s) β β2)+
      exp (-((t-s)^2/2))*(16*(β2-β^2)) := by
    rw [mul_sub,show exp (-(s^2/2))*(exp (-(8*(t/4)^2))*exp (4*s*(t/4))*Xp (4*s) β β2) = exp (-(s^2/2))*(exp (-(8*(t/4)^2))*exp (4*s*(t/4)))*Xp (4*s) β β2 by ring,bell_mul]
    unfold φP Xp; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_mul (bell_le s) a (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  · rw [abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (by norm_num : (0:ℝ) < 16)]
    refine (mul_le_mul (bell_3 _) (mul_le_mul_of_nonneg_left h.sq (by norm_num)) (by positivity) (by positivity)).trans (le_of_eq (by ring))

/-! ### Change of the point -/
theorem lip_of {f f' : ℝ → ℝ} {K a b : ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (hb : ∀ x, |x| ≤ 0.28 → |f' x| ≤ K) (h₁ : |a| ≤ 0.28) (h₂ : |b| ≤ 0.28) : |f a-f b| ≤ K* |a-b| := by
  have := (convex_Icc (-0.28:ℝ) 0.28).norm_image_sub_le_of_norm_hasDerivWithin_le (f:=f) (f':=f') (C:=K) (x:=b) (y:=a) (fun x _ => (hd x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hb x (abs_le.mpr hx)) (abs_le.mp h₂) (abs_le.mp h₁)
  simpa [Real.norm_eq_abs] using this
theorem φP_lip {a b : ℝ} (hβ : |β| ≤ 110) (h₁ : |a| ≤ 0.28) (h₂ : |b| ≤ 0.28) : |φP t a β-φP t b β| ≤ 1.3e4* |a-b| := by
  refine lip_of (f:=fun s => φP t s β) (f':=fun s => exp (-((t-s)^2/2))*(t-s)*(s-β)^2+exp (-((t-s)^2/2))*(2*(s-β))) (fun x => ?_) (fun x hx => ?_) h₁ h₂
  · have d₁ : HasDerivAt (fun s => -((t-s)^2/2)) (t-x) x := by
      have := ((((hasDerivAt_id x).const_sub t).pow 2).div_const 2).neg
      refine this.congr_deriv ?_; simp; ring
    have d₂ : HasDerivAt (fun s => (s-β)^2) (2*(x-β)) x := by
      have := ((hasDerivAt_id x).sub_const β).pow 2
      refine this.congr_deriv ?_; simp
    exact d₁.exp.mul d₂
  · (try dsimp only)
    have hx' : |x-β| ≤ 110.28 := (abs_sub _ _).trans (by linarith)
    have b₁ := bell_1 (t-x)
    have b₂ := bell_le (t-x)
    have q := pow_le_pow_left₀ (abs_nonneg _) hx' 2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_pow,abs_two]
    have c₁ := mul_le_mul b₁ q (by positivity) (by norm_num)
    have c₂ := mul_le_mul b₂ hx' (abs_nonneg _) (by norm_num)
    norm_num at c₁ c₂ ⊢; linarith
theorem φF_lip {a b : ℝ} (hβ : |β| ≤ 110) (h₁ : |a| ≤ 0.28) (h₂ : |b| ≤ 0.28) : |φF t a β-φF t b β| ≤ 1.3e4* |a-b| := by
  refine lip_of (f:=fun s => φF t s β) (f':=fun s => exp (-((t-s)^2/2))*(t-s)*((s-β)*(1+(s-β)*(t-s)/2))+exp (-((t-s)^2/2))*(1+(s-β)*(t-s)-(s-β)^2/2)) (fun x => ?_) (fun x hx => ?_) h₁ h₂
  · have d₁ : HasDerivAt (fun s => -((t-s)^2/2)) (t-x) x := by
      have := ((((hasDerivAt_id x).const_sub t).pow 2).div_const 2).neg
      refine this.congr_deriv ?_; simp; ring
    have d₂ : HasDerivAt (fun s => (s-β)*(1+(s-β)*(t-s)/2)) (1+(x-β)*(t-x)-(x-β)^2/2) x := by
      have k₁ := (hasDerivAt_id x).sub_const β
      have k₂ := (hasDerivAt_id x).const_sub t
      have := k₁.mul (((k₁.mul k₂).div_const 2).const_add 1)
      refine this.congr_deriv ?_; simp; ring
    exact d₁.exp.mul d₂
  · (try dsimp only)
    have hx' : |x-β| ≤ 110.28 := (abs_sub _ _).trans (by linarith)
    have b₁ := bell_1 (t-x)
    have b₂ := bell_le (t-x)
    have b₃ := bell_2 (t-x)
    have q := pow_le_pow_left₀ (abs_nonneg _) hx' 2
    have e₀ := exp_pos (-((t-x)^2/2))
    generalize exp (-((t-x)^2/2)) = E at *
    generalize t-x = d at *
    generalize x-β = y at *
    have e : E*d*(y*(1+y*d/2))+E*(1+y*d-y^2/2) = 2*(y*(E*d))+y^2/2*(d^2*E)+E-y^2/2*E := by ring
    have c₁ : |y*(E*d)| ≤ 110.28*1 := by rw [abs_mul,abs_mul,abs_of_pos e₀,mul_comm E]; exact mul_le_mul hx' b₁ (by positivity) (by norm_num)
    rw [sq_abs] at q
    have c₂ : 0 ≤ y^2/2*(d^2*E) := by positivity
    have c₃ : y^2/2*(d^2*E) ≤ 110.28^2/2*1 := mul_le_mul (by linarith) b₃ (by positivity) (by norm_num)
    have c₄ : 0 ≤ y^2/2*E := by positivity
    have c₅ : y^2/2*E ≤ 110.28^2/2*1 := mul_le_mul (by linarith) b₂ (by positivity) (by norm_num)
    rw [e]
    rw [abs_le] at c₁ ⊢
    norm_num at c₁ c₃ c₅ ⊢
    constructor <;> linarith [c₁.1,c₁.2]

/-! ### Change of the receiver -/
theorem φF_ex {o γ : ℝ} (hγ : |γ-t| ≤ 12) : |φF t o β-φF t o γ| ≤ exp (-((t-o)^2/2))* |β-γ| *(1+ |t-o| *(|t-o|+12)+ |β-γ| * |t-o|/2) := by
  have e : φF t o β-φF t o γ = exp (-((t-o)^2/2))*((γ-β)*(1+(t-o)*(-(t-o)-(γ-t))+(γ-β)*(t-o)/2)) := by unfold φF; ring
  rw [e,abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_sub_comm γ β,mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (exp_pos _).le
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (le_of_eq abs_one) ?_)) ?_)
  · rw [abs_mul]; refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
    rw [abs_neg]; linarith
  · rw [abs_div,abs_mul,abs_two,abs_sub_comm γ β]
theorem φP_ex {o γ : ℝ} (hγ : |γ-t| ≤ 12) : |φP t o β-φP t o γ| ≤ exp (-((t-o)^2/2))* |β-γ| *(24+2* |t-o|+ |β-γ|) := by
  have e : φP t o β-φP t o γ = exp (-((t-o)^2/2))*((γ-β)*(-2*(t-o)-2*(γ-t)+(γ-β))) := by unfold φP; ring
  rw [e,abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_sub_comm γ β,mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (exp_pos _).le
  refine (abs_add_le _ _).trans ?_
  rw [abs_sub_comm γ β]
  refine add_le_add_left ((abs_sub _ _).trans ?_) _
  rw [abs_mul,abs_mul,abs_neg,abs_two]; linarith
end PanD.R
