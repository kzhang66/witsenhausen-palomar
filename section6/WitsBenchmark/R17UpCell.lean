/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17LC

@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 11: the paid amount for all gaps between two rows
and all log ratios between two columns, below the bilinear interpolation of four row sums. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk Adjacent
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {Φ : Measure ℝ} {v a b s x y k l u θ r c₀ c₁ k₀ κ t : ℝ} {m : ℕ}

theorem lc_S {c₀ c₁ : ℝ} (h : Cell a b s) (h₀ : 0 < c₀) (h₁ : 0 < c₁) (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) :
    LC a b (42.3*5e-5) (fun y => Sx c₀ c₁ k₀ κ (kv s y)) := by
  have w₁ := ((LC.const (a:=a) (b:=b) h₀).mul (lc_exp h (c:=-k₀) (by linarith) (by linarith)) (fun _ _ _ => (Real.exp_pos _).le)).mono (σ:=42.3*5e-5)
    (by rw [abs_neg,abs_of_nonneg a₀];linarith only [a₁])
  have w₂ := ((LC.const (a:=a) (b:=b) h₁).mul (lc_exp h (c:=κ) (by linarith) (by linarith)) (fun _ _ _ => (Real.exp_pos _).le)).mono (σ:=42.3*5e-5)
    (by rw [abs_of_nonneg b₀];linarith only [b₁])
  exact w₁.add w₂

/-- Parameters of one band of rows and one class. -/
structure Par where
  (k l c₀ c₁ k₀ κ : ℝ)
  m : ℕ
structure Par.Ok (p : Par) : Prop where
  k₁ : 0 < p.k
  k₂ : p.k ≤ 0.0103
  l₀ : 0 ≤ p.l
  l₁ : p.l ≤ 1
  c₀ : 0 < p.c₀
  c₁ : 0 < p.c₁
  a₀ : 0 ≤ p.k₀
  a₁ : p.k₀ ≤ 3
  b₀ : 0 ≤ p.κ
  b₁ : p.κ ≤ 3
  m₃ : p.m ≤ 3

def Pw (y : ℝ) (n : ℤ) : ℝ := 0.4/y*nd (kx y n)
def Par.A (p : Par) (y : ℝ) (n : ℤ) : ℝ := Ax p.k y (kx y n)
def Par.G (p : Par) (y : ℝ) (n : ℤ) : ℝ := Gx p.k y (Sx p.c₀ p.c₁ p.k₀ p.κ (kx y n)) (kx y n)
def Par.H (p : Par) (y : ℝ) (n : ℤ) : ℝ := Hx p.k (kx y n)

theorem Par.G_nonneg {p : Par} (o : p.Ok) (hy : 4.2 ≤ y) (n : ℤ) : 0 ≤ p.G y n := Gx_nonneg o.k₁.le hy (Sx_nonneg o.c₀.le o.c₁.le _) _
theorem Par.A_nonneg {p : Par} (o : p.Ok) (hy : 4.2 ≤ y) (n : ℤ) : 0 ≤ p.A y n := Ax_nonneg o.k₁.le (by linarith only [hy]) _
theorem Par.H_nonneg {p : Par} (o : p.Ok) (y : ℝ) (n : ℤ) : 0 ≤ p.H y n := Hx_nonneg o.k₁.le _
theorem Pw_nonneg (hy : 4.2 ≤ y) (n : ℤ) : 0 ≤ Pw y n := by have := nd_pos (kx y n);have : 0 < y := (by linarith only [hy]);unfold Pw;positivity

theorem lc_P {n : ℤ} (h : Cell a b (0.4*n)) : LC a b (5.64*5e-5) (fun y => Pw y n) :=
  ((lc_inv h).mul (lc_nd h) (fun _ _ _ => (nd_pos _).le)).mono (by norm_num)
theorem lc_G {p : Par} (o : p.Ok) {n : ℤ} (h : Cell a b (0.4*n)) : LC a b (42.3*5e-5) (fun y => p.G y n) := by
  have w := (LC.const (a:=a) (b:=b) o.k₁).mul ((lc_S h o.c₀ o.c₁ o.a₀ o.a₁ o.b₀ o.b₁).add (lc_BD h)) (fun θ h₀ h₁ =>
    add_nonneg (Sx_nonneg o.c₀.le o.c₁.le _) (BD_pos (h.at (h.pos h₀ h₁)).1 _))
  refine (w.mono (by norm_num)).congr fun y => ?_
  unfold Par.G Gx
  rw [kx_kv]
  ring

theorem small_exp {x E : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) (h : 1+x+x^2 ≤ E) : Real.exp x ≤ E := (exp_quad h₀ h₁).trans h

/-- The five weights below their chords. -/
theorem chords {p : Par} (o : p.Ok) {n : ℤ} (h : Cell a b (0.4*n)) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    let y := (1-θ)*a+θ*b
    Pw y n*(p.A y n*p.A y n) ≤ 1.0001*((1-θ)*(Pw a n*(p.A a n*p.A a n))+θ*(Pw b n*(p.A b n*p.A b n))) ∧
    Pw y n*(p.A y n*p.G y n) ≤ 1.0007*((1-θ)*(Pw a n*(p.A a n*p.G a n))+θ*(Pw b n*(p.A b n*p.G b n))) ∧
    Pw y n*(p.G y n*p.G y n) ≤ 1.0012*((1-θ)*(Pw a n*(p.G a n*p.G a n))+θ*(Pw b n*(p.G b n*p.G b n))) ∧
    Pw y n*(p.A y n*p.H y n) ≤ 1.0002*((1-θ)*(Pw a n*(p.A a n*p.H a n))+θ*(Pw b n*(p.A b n*p.H b n))) ∧
    Pw y n*(p.G y n*p.H y n) ≤ 1.0008*((1-θ)*(Pw a n*(p.G a n*p.H a n))+θ*(Pw b n*(p.G b n*p.H b n))) := by
  have P := lc_P h
  have A : LC a b (0.64*5e-5) (fun y => p.A y n) := lc_A h o.k₁
  have H : LC a b (8.6*5e-5) (fun y => p.H y n) := lc_H h o.k₁
  have G := lc_G o h
  have y₀ (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) := (h.at (h.pos h₀ h₁)).1
  have pA (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) := Par.A_nonneg o (y₀ θ h₀ h₁) n
  have pG (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) := Par.G_nonneg o (y₀ θ h₀ h₁) n
  have pH (θ : ℝ) (_ : 0 ≤ θ) (_ : θ ≤ 1) := Par.H_nonneg o ((1-θ)*a+θ*b) n
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (P.mul (A.mul A pA) (fun θ i j => mul_nonneg (pA θ i j) (pA θ i j))).chord (by norm_num) h₀ h₁ (small_exp (by norm_num) (by norm_num) (by norm_num))
  · exact (P.mul (A.mul G pG) (fun θ i j => mul_nonneg (pA θ i j) (pG θ i j))).chord (by norm_num) h₀ h₁ (small_exp (by norm_num) (by norm_num) (by norm_num))
  · exact (P.mul (G.mul G pG) (fun θ i j => mul_nonneg (pG θ i j) (pG θ i j))).chord (by norm_num) h₀ h₁ (small_exp (by norm_num) (by norm_num) (by norm_num))
  · exact (P.mul (A.mul H pH) (fun θ i j => mul_nonneg (pA θ i j) (pH θ i j))).chord (by norm_num) h₀ h₁ (small_exp (by norm_num) (by norm_num) (by norm_num))
  exact (P.mul (G.mul H pH) (fun θ i j => mul_nonneg (pG θ i j) (pH θ i j))).chord (by norm_num) h₀ h₁ (small_exp (by norm_num) (by norm_num) (by norm_num))

/-- Six tables. -/
structure Tabs (m : ℕ) (D : ℕ → ℕ → ℕ) : Prop where
  t₀ : UpTab 2 0 (D 0)
  t₁ : UpTab 2 1 (D 1)
  t₂ : UpTab 2 2 (D 2)
  t₃ : UpTab 1 (m+1) (D 3)
  t₄ : UpTab 1 (m+2) (D 4)
  t₅ : UpTab 1 (m+3) (D 5)

def dg (D : ℕ → ℕ → ℕ) (j i : ℕ) : ℝ := (D j i:ℝ)/2^44
theorem dg_nonneg (D : ℕ → ℕ → ℕ) (j i : ℕ) : 0 ≤ dg D j i := by unfold dg;positivity
/-- One term of a row sum at the table index `i`. -/
def Par.Q (p : Par) (D : ℕ → ℕ → ℕ) (y : ℝ) (n : ℤ) (i : ℕ) : ℝ :=
  1.0001*(Pw y n*(p.A y n*p.A y n))*dg D 0 i+2*1.0007*(Pw y n*(p.A y n*p.G y n))*dg D 1 i+1.0012*(Pw y n*(p.G y n*p.G y n))*dg D 2 i+
    2*1.0002*(Pw y n*(p.A y n*p.H y n))*((1-p.l)*dg D 3 i+p.l*dg D 4 i)+2*1.0008*(Pw y n*(p.G y n*p.H y n))*((1-p.l)*dg D 4 i+p.l*dg D 5 i)
theorem Par.Q_nonneg {p : Par} (o : p.Ok) (D : ℕ → ℕ → ℕ) (hy : 4.2 ≤ y) (n : ℤ) (i : ℕ) : 0 ≤ p.Q D y n i := by
  have := Pw_nonneg hy n
  have := Par.A_nonneg o hy n
  have := Par.G_nonneg o hy n
  have := Par.H_nonneg o y n
  have := o.l₀
  have := sub_nonneg.mpr o.l₁
  have d := dg_nonneg D
  have := d 0 i;have := d 1 i;have := d 2 i;have := d 3 i;have := d 4 i;have := d 5 i
  unfold Par.Q
  positivity

theorem mix_le {A B X Y M : ℝ} (hM : M ≤ (1-u)*X+u*Y) (h : A ≤ B) (M₀ : 0 ≤ M) (B₀ : 0 ≤ B) : A*M ≤ (1-u)*(B*X)+u*(B*Y) :=
  (mul_le_mul h hM M₀ B₀).trans (le_of_eq (by ring))

theorem term_cell {p : Par} (o : p.Ok) {D : ℕ → ℕ → ℕ} (hD : Tabs p.m D) {n : ℤ} (h : Cell a b (0.4*n)) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1)
    (u₀ : 0 ≤ u) (u₁ : u ≤ 1) {i : ℕ} (hi : i < 1700) (ht : t = ((i:ℝ)-1000+u)/10) :
    0.4/((1-θ)*a+θ*b)*nd (kx ((1-θ)*a+θ*b) n)*five p.k p.l p.c₀ p.c₁ p.k₀ p.κ p.m ((1-θ)*a+θ*b) (kx ((1-θ)*a+θ*b) n) t ≤
      (1-u)*((1-θ)*p.Q D a n i+θ*p.Q D b n i)+u*((1-θ)*p.Q D a n (i+1)+θ*p.Q D b n (i+1)) := by
  obtain ⟨c₁,c₂,c₃,c₄,c₅⟩ := chords o h h₀ h₁
  have ya := h.a₀
  have yb : 4.2 ≤ b := h.a₀.trans h.ab
  have h₁' := sub_nonneg.mpr h₁
  have T (i' j' q : ℕ) (hT : UpTab i' j' (D q)) : mono i' j' t ≤ (1-u)*dg D q i+u*dg D q (i+1) := by rw [ht];exact hT i hi u u₀ u₁
  have Pa := Pw_nonneg ya n
  have Pb := Pw_nonneg yb n
  have Aa := Par.A_nonneg o ya n
  have Ab := Par.A_nonneg o yb n
  have Ga := Par.G_nonneg o ya n
  have Gb := Par.G_nonneg o yb n
  have Ha := Par.H_nonneg o a n
  have Hb := Par.H_nonneg o b n
  have l₀ := o.l₀
  have l₁ := sub_nonneg.mpr o.l₁
  have X (q r : ℕ) (hq : UpTab 1 (p.m+q) (D r)) (hq' : UpTab 1 (p.m+(q+1)) (D (r+1))) :
      (1-p.l)*mono 1 (p.m+q) t+p.l*mono 1 (p.m+(q+1)) t ≤ (1-u)*((1-p.l)*dg D r i+p.l*dg D (r+1) i)+u*((1-p.l)*dg D r (i+1)+p.l*dg D (r+1) (i+1)) :=
    (add_le_add (mul_le_mul_of_nonneg_left (T _ _ _ hq) l₁) (mul_le_mul_of_nonneg_left (T _ _ _ hq') l₀)).trans (le_of_eq (by ring))
  have d₁ := mix_le (T _ _ _ hD.t₀) c₁ (mono_pos _ _ _).le (by positivity)
  have d₂ := mix_le (T _ _ _ hD.t₁) c₂ (mono_pos _ _ _).le (by positivity)
  have d₃ := mix_le (T _ _ _ hD.t₂) c₃ (mono_pos _ _ _).le (by positivity)
  have d₄ := mix_le (X 1 3 hD.t₃ hD.t₄) c₄ (by have := mono_pos 1 (p.m+1) t;have := mono_pos 1 (p.m+(1+1)) t;positivity) (by positivity)
  have d₅ := mix_le (X 2 4 hD.t₄ hD.t₅) c₅ (by have := mono_pos 1 (p.m+2) t;have := mono_pos 1 (p.m+(2+1)) t;positivity) (by positivity)
  have e : 0.4/((1-θ)*a+θ*b)*nd (kx ((1-θ)*a+θ*b) n)*five p.k p.l p.c₀ p.c₁ p.k₀ p.κ p.m ((1-θ)*a+θ*b) (kx ((1-θ)*a+θ*b) n) t =
      Pw ((1-θ)*a+θ*b) n*(p.A ((1-θ)*a+θ*b) n*p.A ((1-θ)*a+θ*b) n)*mono 2 0 t+2*(Pw ((1-θ)*a+θ*b) n*(p.A ((1-θ)*a+θ*b) n*p.G ((1-θ)*a+θ*b) n)*mono 2 1 t)+
      Pw ((1-θ)*a+θ*b) n*(p.G ((1-θ)*a+θ*b) n*p.G ((1-θ)*a+θ*b) n)*mono 2 2 t+
      2*(Pw ((1-θ)*a+θ*b) n*(p.A ((1-θ)*a+θ*b) n*p.H ((1-θ)*a+θ*b) n)*((1-p.l)*mono 1 (p.m+1) t+p.l*mono 1 (p.m+(1+1)) t))+
      2*(Pw ((1-θ)*a+θ*b) n*(p.G ((1-θ)*a+θ*b) n*p.H ((1-θ)*a+θ*b) n)*((1-p.l)*mono 1 (p.m+2) t+p.l*mono 1 (p.m+(2+1)) t)) := by
    unfold five Pw Par.A Par.G Par.H;ring
  rw [e]
  clear e X T
  generalize Pw ((1-θ)*a+θ*b) n = P at *
  generalize p.A ((1-θ)*a+θ*b) n = A at *
  generalize p.G ((1-θ)*a+θ*b) n = G at *
  generalize p.H ((1-θ)*a+θ*b) n = H at *
  refine (add_le_add (add_le_add (add_le_add (add_le_add d₁ (mul_le_mul_of_nonneg_left d₂ zero_le_two)) d₃) (mul_le_mul_of_nonneg_left d₄ zero_le_two))
    (mul_le_mul_of_nonneg_left d₅ zero_le_two)).trans (le_of_eq ?_)
  unfold Par.Q
  ring

/-- A row sum: the window starts at the knot `-z` and has `N` knots; `i` is the table index of the first one. -/
def Par.R (p : Par) (D : ℕ → ℕ → ℕ) (z N i : ℕ) (y : ℝ) : ℝ :=
  (∑ j ∈ Finset.range N, p.Q D y (-z+j) (i+4*j))+18*p.Q D y (-z) i+30*p.Q D y (-z+(N-1:ℕ)) (i+4*(N-1))+
    p.k^2*0.98366+farB y+(4.4e-11+4.95e-8*((p.k*p.c₀)^2+(p.k*p.c₁)^2))

theorem farB_chord (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) : farB ((1-θ)*a+θ*b) ≤ (1-θ)*farB a+θ*farB b := by
  have := (convexOn_exp).2 (mem_univ (-3.8*(a-4.2))) (mem_univ (-3.8*(b-4.2))) (sub_nonneg.mpr h₁) h₀ (by ring)
  simp only [smul_eq_mul] at this
  rw [show (1-θ)*(-3.8*(a-4.2))+θ*(-3.8*(b-4.2)) = -3.8*((1-θ)*a+θ*b-4.2) by ring] at this
  unfold farB
  linarith only [mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 4.8e-5 by norm_num)]

theorem up_cell {p : Par} (o : p.Ok) {D : ℕ → ℕ → ℕ} (hD : Tabs p.m D) (v₀ : 0 ≤ v) (hv : v < 2) (hk : v/(1-v/2) ≤ p.k)
    {z N K : ℕ} (a₀ : 4.2 ≤ a) (hab : a ≤ b) (hb : b-a ≤ 0.01) (hb' : b ≤ 12.1) (hN : 0 < N) (hz : 36 ≤ z) (hz' : 0.4*(z:ℝ) ≤ 1.34*a^2)
    (hz₀ : 4*z ≤ K+840) (hM : 0.4*((N:ℝ)-1-z) ≤ 1.34*a^2) (hi : K+840+4*N ≤ 1700+4*z) (hK : (K:ℝ)+1+80-160 ≤ 4*z) (hK' : (160:ℝ)+30 ≤ K+4*((N:ℝ)-1-z))
    (hx : ∀ y ∈ Set.Icc a b, 7*y ≤ y^2/2+0.4*((N:ℝ)-1-z))
    (hS : ∀ y ∈ Set.Icc a b, ∀ x, 0 ≤ x → x ≤ y+1.65 → (p.m+p.l)*hiA x-y*loB x ≤ Sx p.c₀ p.c₁ p.k₀ p.κ x)
    (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) (u₀ : 0 ≤ u) (u₁ : u ≤ 1) (hy : y = (1-θ)*a+θ*b) (h : sharpPacket v Φ y r) (hr : r ≤ Real.exp (((K:ℝ)-160)/10+u/10)) :
    halfPaid Φ ≤ (1-u)*((1-θ)*p.R D z N (K+840-4*z) a+θ*p.R D z N (K+840-4*z) b)+u*((1-θ)*p.R D z N (K+840-4*z+1) a+θ*p.R D z N (K+840-4*z+1) b) := by
  have ym : y ∈ Set.Icc a b := by rw [hy];exact ⟨by nlinarith only [h₀,h₁,hab],by nlinarith only [h₀,h₁,hab]⟩
  have y₀ : 4.2 ≤ y := a₀.trans ym.1
  have yp : 0 < y := by linarith only [y₀]
  have hz1 : (36:ℝ) ≤ z := by exact_mod_cast hz
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have cN : (((-z:ℤ)+N-1:ℤ):ℝ) = N-1-z := by push_cast;ring
  have s := up_sum (β:=((K:ℝ)-160)/10+u/10) (m:=p.m) h v₀ hv hk o.k₂ y₀ (ym.2.trans hb') hr o.m₃ o.l₀ o.l₁ o.c₀.le o.c₁.le o.a₀ o.a₁ o.b₀ o.b₁ (hS y ym) (-z) N hN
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
  have T (j : ℕ) (hj : j < N) : Tm p.k p.l p.c₀ p.c₁ p.k₀ p.κ p.m y (((K:ℝ)-160)/10+u/10) (-z+j) ≤
      (1-u)*((1-θ)*p.Q D a (-z+j) (K+840-4*z+4*j)+θ*p.Q D b (-z+j) (K+840-4*z+4*j))+
      u*((1-θ)*p.Q D a (-z+j) (K+840-4*z+4*j+1)+θ*p.Q D b (-z+j) (K+840-4*z+4*j+1)) := by
    unfold Tm
    rw [hy]
    have hj' : (j:ℝ) ≤ N-1 := by have : j+1 ≤ N := hj;have : ((j+1:ℕ):ℝ) ≤ N := by exact_mod_cast this
                                 push_cast at this;linarith only [this]
    have j₀ : (0:ℝ) ≤ j := Nat.cast_nonneg j
    refine term_cell o hD ⟨a₀,hab,hb,?_,?_⟩ h₀ h₁ u₀ u₁ (by omega) ?_
    · push_cast;linarith only [hz',j₀]
    · push_cast;linarith only [hM,hj']
    push_cast [Nat.cast_sub hz₀]
    ring
  have S := sum_le_sum fun j hj => T j (Finset.mem_range.mp hj)
  have T₀ := T 0 hN
  have T₁ := T (N-1) (by omega)
  rw [Nat.cast_zero,add_zero,mul_zero,add_zero] at T₀
  have e₁ : (-z:ℤ)+N-1 = -z+((N-1:ℕ):ℤ) := by omega
  rw [e₁] at s
  have f := farB_chord (a:=a) (b:=b) h₀ h₁
  rw [←hy] at f
  simp only [sum_add_distrib,←mul_sum] at S
  unfold Par.R
  have i₁ (j : ℕ) : K+840-4*z+4*j+1 = K+840-4*z+1+4*j := by ring
  simp only [i₁] at S T₁
  linarith only [s,S,T₀,T₁,f]

end Wits.Gaussian.V14.R17
end
