/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17LoSum
public import WitsBenchmark.R17UpCell

@[expose] public section

/-! E.17, risk tables by an analytic mesh, lower side, step 4: the paid amount for all gaps between two rows
and all log ratios between two columns, above the bilinear interpolation of four row values. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk Adjacent
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {Φ : Measure ℝ} {v a b s x y k l u θ r c t : ℝ} {m : ℕ}

/-! ### The lower chord of the main weight -/
theorem exp_two_up {z : ℝ} (h : |z| ≤ 0.04) : Real.exp z ≤ 1+z+0.51*z^2 := by
  have b := (abs_le.mp (Real.exp_bound (x:=z) (h.trans (by norm_num)) (n:=3) (by norm_num))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at b
  have : |z|^3 ≤ 0.04*z^2 := by
    rw [pow_succ,sq_abs,mul_comm];exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  linarith only [b,this,sq_nonneg z]
theorem mean_two {L : ℝ} (hL : |L| ≤ 0.0304) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) : (1-1.2e-4)*((1-θ)+θ*Real.exp L) ≤ Real.exp (θ*L) := by
  have q₀ := sub_nonneg.mpr h₁
  have a₁ : |-(θ*L)| ≤ 0.04 := by
    rw [abs_neg,abs_mul,abs_of_nonneg h₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₁).trans (hL.trans (by norm_num))
  have a₂ : |(1-θ)*L| ≤ 0.04 := by
    rw [abs_mul,abs_of_nonneg q₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [h₀])).trans (hL.trans (by norm_num))
  have e₁ := mul_le_mul_of_nonneg_left (exp_two_up a₁) q₀
  have e₂ := mul_le_mul_of_nonneg_left (exp_two_up a₂) h₀
  have L₂ : L^2 ≤ 0.00092416 := by
    have := pow_le_pow_left₀ (abs_nonneg L) hL 2
    rw [sq_abs] at this;norm_num at this ⊢;exact this
  have q := quarter θ
  have k : (1-θ)*Real.exp (-(θ*L))+θ*Real.exp ((1-θ)*L) ≤ 1+0.51*(1/4*0.00092416) := by
    have := mul_le_mul q L₂ (sq_nonneg L) (by norm_num)
    nlinarith only [e₁,e₂,this]
  have p := Real.exp_pos (θ*L)
  have f₁ : Real.exp (θ*L)*Real.exp (-(θ*L)) = 1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have f₂ : Real.exp (θ*L)*Real.exp ((1-θ)*L) = Real.exp L := by rw [←Real.exp_add];ring_nf
  have := mul_le_mul_of_nonneg_left k p.le
  have e : Real.exp (θ*L)*((1-θ)*Real.exp (-(θ*L))+θ*Real.exp ((1-θ)*L)) = 1-θ+θ*Real.exp L := by linear_combination (1-θ)*f₁+θ*f₂
  rw [e] at this
  linarith only [this,p]

/-- The knot is not far outside `[0,y]`. -/
structure Win (a b s : ℝ) : Prop where
  a₀ : 4.2 ≤ a
  ab : a ≤ b
  bb : b-a ≤ 0.01
  b₁ : b ≤ 12.1
  s₁ : -(a^2/2+1.9*a) ≤ s
  s₂ : s ≤ a^2/2+1.9*a

theorem main_chord (h : Win a b s) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    (1-1.2e-4)*((1-θ)*(0.4/a*nd (kv s a)*a^2)+θ*(0.4/b*nd (kv s b)*b^2)) ≤
      0.4/((1-θ)*a+θ*b)*nd (kv s ((1-θ)*a+θ*b))*((1-θ)*a+θ*b)^2 := by
  have a₀ := h.a₀
  have ab := h.ab
  have ma := Set.left_mem_Icc.mpr ab
  have mb := Set.right_mem_Icc.mpr ab
  have mx : (1-θ)*a+θ*b ∈ Icc a b := ⟨by nlinarith only [h₀,h₁,ab],by nlinarith only [h₀,h₁,ab]⟩
  have yp (y : ℝ) (hy : y ∈ Icc a b) : 0 < y := by linarith only [hy.1,a₀]
  let φ := fun y : ℝ => Real.log y-kv s y^2/2
  have d₁ (y : ℝ) (hy : y ∈ Icc a b) : HasDerivAt φ (1/y-kv s y*(1/2-s/y^2)) y := by
    have := (Real.hasDerivAt_log (yp y hy).ne').fun_sub (((kv_d s (yp y hy)).fun_pow 2).div_const 2)
    refine HasDerivAt.congr_deriv this ?_
    rw [one_div];push_cast;ring
  have d₂ (y : ℝ) (hy : y ∈ Icc a b) : HasDerivAt (fun y => 1/y-kv s y*(1/2-s/y^2)) (-(y^2)⁻¹-((1/2-s/y^2)*(1/2-s/y^2)+kv s y*(2*s/y^3))) y := by
    have := (hasDerivAt_inv (yp y hy).ne').fun_sub ((kv_d s (yp y hy)).fun_mul (kv_d2 s (yp y hy)))
    simpa only [one_div] using this
  have eg (y : ℝ) (hy : y ∈ Icc a b) : 0.4/y*nd (kv s y)*y^2 = 0.4*(√(2*Real.pi))⁻¹*Real.exp (φ y) := by
    have p := yp y hy
    simp only [φ]
    rw [Real.exp_sub,Real.exp_log p]
    unfold nd
    rw [Real.exp_neg]
    field_simp;(try ring)
  have cc := chord_on (f:=fun y => -φ y) (f':=fun y => -(1/y-kv s y*(1/2-s/y^2))) (f'':=fun y => -(-(y^2)⁻¹-((1/2-s/y^2)*(1/2-s/y^2)+kv s y*(2*s/y^3)))) (c:=0) ab
    (fun y hy => (d₁ y hy).fun_neg) (fun y hy => (d₂ y hy).fun_neg) (fun y hy => by
      have p := yp y hy
      have e : (1/2-s/y^2)*(1/2-s/y^2)+kv s y*(2*s/y^3) = 1/4+3*(s/y^2)^2 := by unfold kv;field_simp;(try ring)
      beta_reduce
      rw [e]
      have : 0 < (y^2)⁻¹ := by positivity
      linarith only [this,sq_nonneg (s/y^2)]) h₀ h₁
  have mv : |φ b-φ a| ≤ 0.0304 := by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=φ) (C:=3.04) (fun y hy => (d₁ y hy).hasDerivWithinAt) (fun y hy => by
      have p := yp y hy
      have y₁ := hy.2.trans h.b₁
      have y₀ := a₀.trans hy.1
      obtain ⟨w,hw⟩ : ∃ w, s = w*y^2 := ⟨s/y^2,by field_simp⟩
      have aa : a^2/2+1.9*a ≤ y^2/2+1.9*y := by nlinarith only [hy.1,a₀]
      have e : 1/y-kv s y*(1/2-s/y^2) = 1/y-y/4+s^2/y^3 := by unfold kv;field_simp;(try ring)
      rw [e,Real.norm_eq_abs]
      have s₂ : s^2 ≤ (y^2/2+1.9*y)^2 := by
        have : |s| ≤ y^2/2+1.9*y := abs_le.mpr ⟨by linarith only [h.s₁,aa],by linarith only [h.s₂,aa]⟩
        have := pow_le_pow_left₀ (abs_nonneg s) this 2
        rwa [sq_abs] at this
      have i₁ : 1/y ≤ 0.2381 := by rw [div_le_iff₀ p];linarith only [y₀]
      have i₀ : 0 < 1/y := by positivity
      have q : s^2/y^3 ≤ y/4+1.9+3.61*(1/y) := by
        rw [div_le_iff₀ (by positivity)]
        refine s₂.trans (le_of_eq ?_)
        field_simp;(try ring)
      have q₀ : 0 ≤ s^2/y^3 := by positivity
      exact abs_le.mpr ⟨by linarith only [q₀,i₀,y₁],by linarith only [q,i₁]⟩) (convex_Icc a b) ma mb
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ab)] at this
    linarith only [this,h.bb]
  have M := mean_two mv h₀ h₁
  rw [eg a ma,eg b mb,eg _ mx]
  have K : 0 ≤ 0.4*(√(2*Real.pi))⁻¹ := by positivity
  have e₁ : Real.exp (φ b) = Real.exp (φ a)*Real.exp (φ b-φ a) := by rw [←Real.exp_add];ring_nf
  have e₂ : Real.exp (φ a)*Real.exp (θ*(φ b-φ a)) ≤ Real.exp (φ ((1-θ)*a+θ*b)) := by
    rw [←Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    beta_reduce at cc
    clear_value φ
    generalize φ ((1-θ)*a+θ*b) = X at cc ⊢
    generalize φ a = A at cc ⊢
    generalize φ b = B at cc ⊢
    rw [zero_mul,zero_mul,zero_div,add_zero] at cc
    linarith only [cc]
  have e₃ := (mul_le_mul_of_nonneg_left M (Real.exp_pos (φ a)).le).trans e₂
  have e₄ := mul_le_mul_of_nonneg_left e₃ K
  refine le_trans (le_of_eq ?_) e₄
  rw [e₁];ring

/-! ### Upper chords of the subtracted weights -/
def Par.gL (p : Par) (y : ℝ) (n : ℤ) : ℝ := «GL» p.k p.c₀ p.c₁ p.k₀ p.κ y (kx y n)
def Par.eL (p : Par) (y : ℝ) (n : ℤ) : ℝ := EL p.k (kx y n)
def Par.hL (p : Par) (y : ℝ) (n : ℤ) : ℝ := Hx p.k (y-kx y n)
def zL (y : ℝ) (n : ℤ) : ℝ := Zf (kx y n)

theorem kx_flip (y : ℝ) (n : ℤ) : y-kx y n = kx y (-n) := by unfold kx;push_cast;ring
theorem Par.gL_eq (p : Par) (y : ℝ) (n : ℤ) : p.gL y n = p.G y (-n) := by
  unfold Par.gL Par.G «GL» Gx
  rw [←kx_flip,sub_sub_cancel];ring
theorem Par.hL_eq (p : Par) (y : ℝ) (n : ℤ) : p.hL y n = p.H y (-n) := by
  unfold Par.hL Par.H
  rw [kx_flip]
theorem Par.gL_nonneg {p : Par} (o : p.Ok) (hy : 4.2 ≤ y) (n : ℤ) : 0 ≤ p.gL y n := by rw [Par.gL_eq];exact Par.G_nonneg o hy _
theorem Par.hL_nonneg {p : Par} (o : p.Ok) (y : ℝ) (n : ℤ) : 0 ≤ p.hL y n := Hx_nonneg o.k₁.le _
theorem zL_nonneg (y : ℝ) (n : ℤ) : 0 ≤ zL y n := (Zf_pos _).le
theorem Par.eL_nonneg {p : Par} (o : p.Ok) (y : ℝ) (n : ℤ) : 0 ≤ p.eL y n := add_nonneg (mul_nonneg o.k₁.le (hC_pos _).le) (Zf_pos _).le

theorem lc_Z (h : Cell a b s) : LC a b (2.56*5e-5) (fun y => Zf (kv s y)) := by
  have e := lc_exp h (c:=-2) (by norm_num) (by norm_num)
  have w := (LC.const (a:=a) (b:=b) (show (0:ℝ) < 0.0315 by norm_num)).mul (e.mul e (fun _ _ _ => (Real.exp_pos _).le)) (fun _ _ _ => by positivity)
  refine (w.mono (by norm_num)).congr fun y => ?_
  unfold Zf
  rw [←Real.exp_add];ring_nf
theorem lc_E (h : Cell a b s) (hk : 0 < k) : LC a b (2.56*5e-5) (fun y => EL k (kv s y)) := by
  have w := (LC.const (a:=a) (b:=b) (show 0 < k*0.65 by positivity)).mul (lc_exp h (c:=-1) (by norm_num) (by norm_num)) (fun _ _ _ => (Real.exp_pos _).le)
  refine ((w.mono (by norm_num)).add (lc_Z h)).congr fun y => ?_
  unfold EL hC
  rw [neg_one_mul];ring

theorem chordsL {p : Par} (o : p.Ok) {n : ℤ} (h : Cell a b (0.4*n)) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    let y := (1-θ)*a+θ*b
    Pw y n*(y*p.gL y n) ≤ 1.0007*((1-θ)*(Pw a n*(a*p.gL a n))+θ*(Pw b n*(b*p.gL b n))) ∧
    Pw y n*(y*p.eL y n) ≤ 1.0002*((1-θ)*(Pw a n*(a*p.eL a n))+θ*(Pw b n*(b*p.eL b n))) ∧
    Pw y n*(y*p.hL y n) ≤ 1.0002*((1-θ)*(Pw a n*(a*p.hL a n))+θ*(Pw b n*(b*p.hL b n))) ∧
    Pw y n*(y*zL y n) ≤ 1.0002*((1-θ)*(Pw a n*(a*zL a n))+θ*(Pw b n*(b*zL b n))) := by
  have P := lc_P h
  have I := lc_id h
  have h' : Cell a b (0.4*(-n:ℤ)) := by have := h.neg;rwa [show -(0.4*(n:ℝ)) = 0.4*((-n:ℤ):ℝ) by push_cast;ring] at this
  have G : LC a b (42.3*5e-5) (fun y => p.gL y n) := (lc_G o h').congr fun y => Par.gL_eq p y n
  have H : LC a b (8.6*5e-5) (fun y => p.hL y n) := (lc_H h' o.k₁).congr fun y => Par.hL_eq p y n
  have E : LC a b (2.56*5e-5) (fun y => p.eL y n) := lc_E h o.k₁
  have Z : LC a b (2.56*5e-5) (fun y => zL y n) := lc_Z h
  have y₀ (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) := (h.at (h.pos h₀ h₁)).1
  have y₁ (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) : 0 ≤ (1-θ)*a+θ*b := by linarith only [y₀ θ h₀ h₁]
  have pG (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) := Par.gL_nonneg o (y₀ θ h₀ h₁) n
  have pH (θ : ℝ) (_ : 0 ≤ θ) (_ : θ ≤ 1) := Par.hL_nonneg o ((1-θ)*a+θ*b) n
  have pE (θ : ℝ) (_ : 0 ≤ θ) (_ : θ ≤ 1) := Par.eL_nonneg o ((1-θ)*a+θ*b) n
  have pZ (θ : ℝ) (_ : 0 ≤ θ) (_ : θ ≤ 1) := zL_nonneg ((1-θ)*a+θ*b) n
  refine ⟨?_,?_,?_,?_⟩
  · exact (P.mul (I.mul G pG) (fun θ i j => mul_nonneg (y₁ θ i j) (pG θ i j))).chord (by norm_num) h₀ h₁ (small_exp (by norm_num) (by norm_num) (by norm_num))
  · exact (P.mul (I.mul E pE) (fun θ i j => mul_nonneg (y₁ θ i j) (pE θ i j))).chord (by norm_num) h₀ h₁ (small_exp (by norm_num) (by norm_num) (by norm_num))
  · exact (P.mul (I.mul H pH) (fun θ i j => mul_nonneg (y₁ θ i j) (pH θ i j))).chord (by norm_num) h₀ h₁ (small_exp (by norm_num) (by norm_num) (by norm_num))
  exact (P.mul (I.mul Z pZ) (fun θ i j => mul_nonneg (y₁ θ i j) (pZ θ i j))).chord (by norm_num) h₀ h₁ (small_exp (by norm_num) (by norm_num) (by norm_num))

/-! ### Tables and row sums -/
structure TabsL (m : ℕ) (D : ℕ → ℕ → ℕ) : Prop where
  t₀ : LoTab 1 (fun _ => 2) (fun _ => 0) (D 0)
  t₁ : UpTab 2 1 (D 1)
  t₂ : UpTab 1 1 (D 2)
  t₃ : UpTab (m+2) 0 (D 3)
  t₄ : UpTab (m+3) 0 (D 4)
  t₅ : UpTab 2 0 (D 5)

def Par.QL (p : Par) (D : ℕ → ℕ → ℕ) (y : ℝ) (n : ℤ) (i : ℕ) : ℝ :=
  1.0007*(Pw y n*(y*p.gL y n))*dg D 1 i+1.0002*(Pw y n*(y*p.eL y n))*dg D 2 i+
    1.0002*(Pw y n*(y*p.hL y n))*((1-p.l)*dg D 3 i+p.l*dg D 4 i)+1.0002*(Pw y n*(y*zL y n))*dg D 5 i

theorem termL {p : Par} (o : p.Ok) {D : ℕ → ℕ → ℕ} (hD : TabsL p.m D) {n : ℤ} (h : Cell a b (0.4*n)) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1)
    (u₀ : 0 ≤ u) (u₁ : u ≤ 1) {i : ℕ} (hi : i < 1700) (ht : t = ((i:ℝ)-1000+u)/10) :
    0.4/((1-θ)*a+θ*b)*nd (kx ((1-θ)*a+θ*b) n)*fvL p.k p.l p.c₀ p.c₁ p.k₀ p.κ p.m ((1-θ)*a+θ*b) (kx ((1-θ)*a+θ*b) n) t ≤
      (1-u)*((1-θ)*p.QL D a n i+θ*p.QL D b n i)+u*((1-θ)*p.QL D a n (i+1)+θ*p.QL D b n (i+1)) := by
  obtain ⟨c₁,c₂,c₃,c₄⟩ := chordsL o h h₀ h₁
  have ya := h.a₀
  have yb : 4.2 ≤ b := h.a₀.trans h.ab
  have pa : 0 ≤ a := by linarith only [ya]
  have pb : 0 ≤ b := by linarith only [yb]
  have h₁' := sub_nonneg.mpr h₁
  have T (i' j' q : ℕ) (hT : UpTab i' j' (D q)) : mono i' j' t ≤ (1-u)*dg D q i+u*dg D q (i+1) := by rw [ht];exact hT i hi u u₀ u₁
  have Pa := Pw_nonneg ya n
  have Pb := Pw_nonneg yb n
  have Ga := Par.gL_nonneg o ya n
  have Gb := Par.gL_nonneg o yb n
  have Ea := Par.eL_nonneg o a n
  have Eb := Par.eL_nonneg o b n
  have Ha := Par.hL_nonneg o a n
  have Hb := Par.hL_nonneg o b n
  have Za := zL_nonneg a n
  have Zb := zL_nonneg b n
  have l₀ := o.l₀
  have l₁ := sub_nonneg.mpr o.l₁
  have X : (1-p.l)*mono (p.m+2) 0 t+p.l*mono (p.m+3) 0 t ≤ (1-u)*((1-p.l)*dg D 3 i+p.l*dg D 4 i)+u*((1-p.l)*dg D 3 (i+1)+p.l*dg D 4 (i+1)) :=
    (add_le_add (mul_le_mul_of_nonneg_left (T _ _ _ hD.t₃) l₁) (mul_le_mul_of_nonneg_left (T _ _ _ hD.t₄) l₀)).trans (le_of_eq (by ring))
  have d₁ := mix_le (T _ _ _ hD.t₁) c₁ (mono_pos _ _ _).le (by positivity)
  have d₂ := mix_le (T _ _ _ hD.t₂) c₂ (mono_pos _ _ _).le (by positivity)
  have d₃ := mix_le X c₃ (by have := mono_pos (p.m+2) 0 t;have := mono_pos (p.m+3) 0 t;positivity) (by positivity)
  have d₄ := mix_le (T _ _ _ hD.t₅) c₄ (mono_pos _ _ _).le (by positivity)
  have e : 0.4/((1-θ)*a+θ*b)*nd (kx ((1-θ)*a+θ*b) n)*fvL p.k p.l p.c₀ p.c₁ p.k₀ p.κ p.m ((1-θ)*a+θ*b) (kx ((1-θ)*a+θ*b) n) t =
      Pw ((1-θ)*a+θ*b) n*(((1-θ)*a+θ*b)*p.gL ((1-θ)*a+θ*b) n)*mono 2 1 t+Pw ((1-θ)*a+θ*b) n*(((1-θ)*a+θ*b)*p.eL ((1-θ)*a+θ*b) n)*mono 1 1 t+
      Pw ((1-θ)*a+θ*b) n*(((1-θ)*a+θ*b)*p.hL ((1-θ)*a+θ*b) n)*((1-p.l)*mono (p.m+2) 0 t+p.l*mono (p.m+3) 0 t)+
      Pw ((1-θ)*a+θ*b) n*(((1-θ)*a+θ*b)*zL ((1-θ)*a+θ*b) n)*mono 2 0 t := by
    unfold fvL Pw Par.gL Par.eL Par.hL zL;ring
  rw [e]
  refine (add_le_add (add_le_add (add_le_add d₁ d₂) d₃) d₄).trans (le_of_eq ?_)
  unfold Par.QL
  ring

/-- The two row sums; `i` is the table index of the first knot. -/
def Par.BS (p : Par) (D : ℕ → ℕ → ℕ) (z N i : ℕ) (y : ℝ) : ℝ :=
  (∑ j ∈ Finset.range N, p.QL D y (-z+j) (i+4*j))+18*p.QL D y (-z) i+30*p.QL D y (-z+(N-1:ℕ)) (i+4*(N-1))
def AS (D : ℕ → ℕ → ℕ) (z N i : ℕ) (y : ℝ) : ℝ := ∑ j ∈ Finset.range N, (1-1.2e-4)*(Pw y (-z+j)*y^2)*dg D 0 (i+4*j)
def XL (K : ℕ) (y : ℝ) : ℝ := 0.1996*y*Real.exp (2*(((K:ℝ)-160)/10)-y^2)
/-- The value of a row at one column for the multiplier `c`. -/
def Par.V (p : Par) (D : ℕ → ℕ → ℕ) (z N N' : ℕ) (c : ℝ) (K : ℕ) (y : ℝ) : ℝ :=
  (2*c-c^2)*AS D z N' (K+840-4*z) y-2*c*p.BS D z N (K+840-4*z) y-XL K y-farL y-5e-10

theorem farL_chord (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) : farL ((1-θ)*a+θ*b) ≤ (1-θ)*farL a+θ*farL b := by
  have := (convexOn_exp).2 (mem_univ (-5*(a-4.2))) (mem_univ (-5*(b-4.2))) (sub_nonneg.mpr h₁) h₀ (by ring)
  simp only [smul_eq_mul] at this
  rw [show (1-θ)*(-5*(a-4.2))+θ*(-5*(b-4.2)) = -5*((1-θ)*a+θ*b-4.2) by ring] at this
  unfold farL
  linarith only [mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 6.7e-7 by norm_num)]

theorem XL_chord {K : ℕ} (h : Cell a b 0) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) (u₀ : 0 ≤ u) (u₁ : u ≤ 1) :
    0.1994715*((1-θ)*a+θ*b)*Real.exp (2*(((K:ℝ)-160)/10+u/10)-((1-θ)*a+θ*b)^2) ≤
      (1-u)*((1-θ)*XL K a+θ*XL K b)+u*((1-θ)*XL (K+1) a+θ*XL (K+1) b) := by
  have E : LC a b (1e-4) (fun y => Real.exp (-y^2)) := by
    refine LC.expo fun θ h₀ h₁ => ?_
    have := pow_le_pow_left₀ (sub_nonneg.mpr h.ab) h.bb 2
    have := mul_le_mul_of_nonneg_left this (mul_nonneg h₀ (sub_nonneg.mpr h₁))
    norm_num at this ⊢
    linarith only [this]
  have L := ((lc_id h).mul E (fun _ _ _ => (Real.exp_pos _).le)).chord (E:=1.0001) (by norm_num) h₀ h₁ (small_exp (by norm_num) (by norm_num) (by norm_num))
  have c := (convexOn_exp).2 (mem_univ (2*(((K:ℝ)-160)/10))) (mem_univ (2*((((K+1:ℕ):ℝ)-160)/10))) (sub_nonneg.mpr u₁) u₀ (by ring)
  simp only [smul_eq_mul] at c
  rw [show (1-u)*(2*(((K:ℝ)-160)/10))+u*(2*((((K+1:ℕ):ℝ)-160)/10)) = 2*(((K:ℝ)-160)/10+u/10) by push_cast;ring] at c
  have y₀ : 0 ≤ (1-θ)*a+θ*b := by linarith only [(h.at (h.pos h₀ h₁)).1]
  have ya : 0 ≤ a := by linarith only [h.a₀]
  have yb : 0 ≤ b := by linarith only [h.a₀,h.ab]
  have h₁' := sub_nonneg.mpr h₁
  have u₁' := sub_nonneg.mpr u₁
  have m := mul_le_mul L c (Real.exp_pos _).le (by positivity)
  have e (x y : ℝ) : Real.exp (x-y^2) = Real.exp x*Real.exp (-y^2) := by rw [←Real.exp_add];ring_nf
  unfold XL
  simp only [e]
  have m' := mul_le_mul_of_nonneg_left m (show (0:ℝ) ≤ 0.1994715 by norm_num)
  refine le_trans (le_of_eq (by ring)) (m'.trans ?_)
  have q : 0 ≤ ((1-θ)*(a*Real.exp (-a^2))+θ*(b*Real.exp (-b^2)))*((1-u)*Real.exp (2*(((K:ℝ)-160)/10))+u*Real.exp (2*((((K+1:ℕ):ℝ)-160)/10))) := by positivity
  linarith only [q]

theorem low_cell {p : Par} (o : p.Ok) {D : ℕ → ℕ → ℕ} (hD : TabsL p.m D) (v₀ : 0 ≤ v) (hv : v < 2) (hk : v/(1-v/2) ≤ p.k)
    {z N N' K : ℕ} (a₀ : 4.2 ≤ a) (hab : a ≤ b) (hb : b-a ≤ 0.01) (hb' : b ≤ 12.1) (hN : 0 < N) (hz : 36 ≤ z) (hz' : 0.4*(z:ℝ) ≤ 1.34*a^2)
    (hz₀ : 4*z ≤ K+840) (hM : 0.4*((N:ℝ)-1-z) ≤ 1.34*a^2) (hi : K+840+4*N ≤ 1700+4*z) (hK : (K:ℝ)+1+80-160 ≤ 4*z) (hK' : (160:ℝ)+30 ≤ K+4*((N:ℝ)-1-z))
    (hN' : N' ≤ N) (hw : 0.4*(z:ℝ) ≤ a^2/2+1.9*a) (hw' : 0.4*((N':ℝ)-1-z) ≤ a^2/2+1.9*a)
    (hx : ∀ y ∈ Set.Icc a b, 7*y ≤ y^2/2+0.4*((N:ℝ)-1-z)) (hc₀ : p.c₀ ≤ 2^16) (hc₁ : p.c₁*Real.exp (p.κ*b) ≤ 2^19) (hS' : (p.m+p.l)/4+b/2 ≤ p.c₀)
    (hS : ∀ y ∈ Set.Icc a b, ∀ x, 0 ≤ x → x ≤ y+1.65 → (p.m+p.l)*hiA x-y*loB x ≤ Sx p.c₀ p.c₁ p.k₀ p.κ x) (d₀ : 0 ≤ c) (d₁ : c ≤ 1)
    (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) (u₀ : 0 ≤ u) (u₁ : u ≤ 1) (hy : y = (1-θ)*a+θ*b) (h : sharpPacket v Φ y r) (hr : Real.exp (((K:ℝ)-160)/10+u/10) ≤ r) :
    (1-u)*((1-θ)*p.V D z N N' c K a+θ*p.V D z N N' c K b)+u*((1-θ)*p.V D z N N' c (K+1) a+θ*p.V D z N N' c (K+1) b) ≤ halfPaid Φ := by
  have ym : y ∈ Set.Icc a b := by rw [hy];exact ⟨by nlinarith only [h₀,h₁,hab],by nlinarith only [h₀,h₁,hab]⟩
  have y₀ : 4.2 ≤ y := a₀.trans ym.1
  have yp : 0 < y := by linarith only [y₀]
  have hz1 : (36:ℝ) ≤ z := by exact_mod_cast hz
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have cN : (((-z:ℤ)+N-1:ℤ):ℝ) = N-1-z := by push_cast;ring
  have hc₁' : p.c₁*Real.exp (p.κ*y) ≤ 2^19 := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ym.2 o.b₀)) o.c₁.le).trans hc₁
  have s := low_sum (β:=((K:ℝ)-160)/10+u/10) (m:=p.m) h v₀ hv hk o.k₂ y₀ (ym.2.trans hb') hr o.m₃ o.l₀ o.l₁ o.c₀.le o.c₁.le o.a₀ o.a₁ o.b₀ o.b₁ hc₀ hc₁'
    (fun x x₀ x₁ => hS y ym x x₀ (by linarith only [x₁])) (by linarith only [hS',ym.2]) d₀ d₁ (-z) N N' hN
    (by push_cast;linarith only [hK,u₁])
    (by
      unfold kx
      rw [show y/2+0.4*((-z:ℤ):ℝ)/y = (y^2/2-0.4*z)/y by push_cast;field_simp;(try ring),div_le_iff₀ yp]
      nlinarith only [hz1,sq_nonneg (y-6.25)])
    (by rw [cN];linarith only [hK',u₀])
    (by
      unfold kx
      rw [cN,show y/2+0.4*((N:ℝ)-1-z)/y = (y^2/2+0.4*((N:ℝ)-1-z))/y by field_simp;(try ring),le_div_iff₀ yp]
      exact hx y ym)
  have T (j : ℕ) (hj : j < N) : Tn p.k p.l p.c₀ p.c₁ p.k₀ p.κ p.m y (((K:ℝ)-160)/10+u/10) (-z+j) ≤
      (1-u)*((1-θ)*p.QL D a (-z+j) (K+840-4*z+4*j)+θ*p.QL D b (-z+j) (K+840-4*z+4*j))+
      u*((1-θ)*p.QL D a (-z+j) (K+840-4*z+4*j+1)+θ*p.QL D b (-z+j) (K+840-4*z+4*j+1)) := by
    unfold Tn
    rw [hy]
    have hj' : (j:ℝ) ≤ N-1 := by have : j+1 ≤ N := hj;have : ((j+1:ℕ):ℝ) ≤ N := by exact_mod_cast this
                                 push_cast at this;linarith only [this]
    have j₀ : (0:ℝ) ≤ j := Nat.cast_nonneg j
    refine termL o hD ⟨a₀,hab,hb,?_,?_⟩ h₀ h₁ u₀ u₁ (by omega) ?_
    · push_cast;linarith only [hz',j₀]
    · push_cast;linarith only [hM,hj']
    push_cast [Nat.cast_sub hz₀]
    ring
  have U (j : ℕ) (hj : j < N') : (1-u)*((1-θ)*((1-1.2e-4)*(Pw a (-z+j)*a^2)*dg D 0 (K+840-4*z+4*j))+θ*((1-1.2e-4)*(Pw b (-z+j)*b^2)*dg D 0 (K+840-4*z+4*j)))+
      u*((1-θ)*((1-1.2e-4)*(Pw a (-z+j)*a^2)*dg D 0 (K+840-4*z+4*j+1))+θ*((1-1.2e-4)*(Pw b (-z+j)*b^2)*dg D 0 (K+840-4*z+4*j+1))) ≤
      0.4/y*nd (kx y (-z+j))*y^2*mono 2 0 (((K:ℝ)-160)/10+u/10+0.4*(-z+j:ℤ)) := by
    have hj' : (j:ℝ) ≤ N'-1 := by have : j+1 ≤ N' := hj;have : ((j+1:ℕ):ℝ) ≤ N' := by exact_mod_cast this
                                  push_cast at this;linarith only [this]
    have j₀ : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have w := main_chord (a:=a) (b:=b) (s:=0.4*(-z+j:ℤ)) ⟨a₀,hab,hb,hb',by push_cast;linarith only [hw,j₀],by push_cast;linarith only [hw',hj']⟩ h₀ h₁
    rw [←hy] at w
    have tt := hD.t₀ (K+840-4*z+4*j) (by omega) u u₀ u₁
    have et : (((K+840-4*z+4*j:ℕ):ℝ)-1000+u)/10 = ((K:ℝ)-160)/10+u/10+0.4*(-z+j:ℤ) := by push_cast [Nat.cast_sub hz₀];ring
    rw [et] at tt
    unfold psum at tt
    rw [sum_range_one] at tt
    have ya : 0 ≤ a := by linarith only [a₀]
    have yb : 0 ≤ b := by linarith only [a₀,hab]
    have h₁' := sub_nonneg.mpr h₁
    have u₁' := sub_nonneg.mpr u₁
    have M₀ := mono_pos 2 0 (((K:ℝ)-160)/10+u/10+0.4*(-z+j:ℤ))
    have m₁ := mul_le_mul w tt (by positivity) (by have := nd_pos (kv (0.4*(-z+j:ℤ)) y);positivity)
    refine le_trans (le_of_eq ?_) m₁
    unfold Pw dg
    simp only [kx_kv]
    ring
  have S := sum_le_sum fun j hj => T j (Finset.mem_range.mp hj)
  have S' := sum_le_sum fun j hj => U j (Finset.mem_range.mp hj)
  have T₀ := T 0 hN
  have T₁ := T (N-1) (by omega)
  rw [Nat.cast_zero,add_zero,mul_zero,add_zero] at T₀
  have e₁ : (-z:ℤ)+N-1 = -z+((N-1:ℕ):ℤ) := by omega
  rw [e₁] at s
  have f := farL_chord (a:=a) (b:=b) h₀ h₁
  have g := XL_chord (K:=K) (a:=a) (b:=b) ⟨a₀,hab,hb,by nlinarith only [a₀],by nlinarith only [a₀]⟩ h₀ h₁ u₀ u₁
  rw [←hy] at f g
  simp only [sum_add_distrib,←mul_sum] at S S'
  have i₁ (j : ℕ) : K+840-4*z+4*j+1 = K+840-4*z+1+4*j := by ring
  have i₂ : K+1+840-4*z = K+840-4*z+1 := by omega
  simp only [i₁] at S S' T₁
  have A₀ : 0 ≤ 2*c-c^2 := by nlinarith only [d₀,d₁]
  have B₀ : 0 ≤ 2*c := by positivity
  have W : (∑ j ∈ Finset.range N, Tn p.k p.l p.c₀ p.c₁ p.k₀ p.κ p.m y (((K:ℝ)-160)/10+u/10) (-z+j))+18*Tn p.k p.l p.c₀ p.c₁ p.k₀ p.κ p.m y (((K:ℝ)-160)/10+u/10) (-z)+
      30*Tn p.k p.l p.c₀ p.c₁ p.k₀ p.κ p.m y (((K:ℝ)-160)/10+u/10) (-z+((N-1:ℕ):ℤ)) ≤
      (1-u)*((1-θ)*p.BS D z N (K+840-4*z) a+θ*p.BS D z N (K+840-4*z) b)+u*((1-θ)*p.BS D z N (K+840-4*z+1) a+θ*p.BS D z N (K+840-4*z+1) b) := by
    unfold Par.BS
    linarith only [S,T₀,T₁]
  have W' : (1-u)*((1-θ)*AS D z N' (K+840-4*z) a+θ*AS D z N' (K+840-4*z) b)+u*((1-θ)*AS D z N' (K+840-4*z+1) a+θ*AS D z N' (K+840-4*z+1) b) ≤
      ∑ j ∈ Finset.range N', 0.4/y*nd (kx y (-z+j))*y^2*mono 2 0 (((K:ℝ)-160)/10+u/10+0.4*(-z+j:ℤ)) := by
    unfold AS
    refine le_trans (le_of_eq ?_) S'
    simp only [mul_assoc,mul_sum]
  have w₁ := mul_le_mul_of_nonneg_left W B₀
  have w₂ := mul_le_mul_of_nonneg_left W' A₀
  unfold Par.V
  rw [i₂]
  linarith only [s,w₁,w₂,f,g]

end Wits.Gaussian.V14.R17
end
