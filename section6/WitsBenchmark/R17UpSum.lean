/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17Rate

@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 9: the paid amount below a finite sum over the
knots `x = y/2+0.4 n/y`; the log odds at the knot `n` are `β+0.4 n`, whatever the gap `y`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk Adjacent
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {Φ : Measure ℝ} {v ε r s a c h x y k l β c₀ c₁ k₀ κ t : ℝ} {i j m : ℕ} {f g : ℝ → ℝ} {I : Set ℝ}

/-- The knot. -/
def kx (y : ℝ) (n : ℤ) : ℝ := y/2+0.4*n/y
theorem kx_eq (y : ℝ) (n : ℤ) : (n:ℝ)*(0.4/y)+y/2 = kx y n := by unfold kx;ring
theorem kx_t (hy : 0 < y) (n : ℤ) : β+y*kx y n-y^2/2 = β+0.4*n := by unfold kx;field_simp;(try ring)

/-- The five terms of the square at one observation. -/
def five (k l c₀ c₁ k₀ κ : ℝ) (m : ℕ) (y x t : ℝ) : ℝ :=
  Ax k y x^2*mono 2 0 t+2*Ax k y x*Gx k y (Sx c₀ c₁ k₀ κ x) x*mono 2 1 t+Gx k y (Sx c₀ c₁ k₀ κ x) x^2*mono 2 2 t+
    2*Ax k y x*Hx k x*((1-l)*mono 1 (m+1) t+l*mono 1 (m+2) t)+
    2*Gx k y (Sx c₀ c₁ k₀ κ x) x*Hx k x*((1-l)*mono 1 (m+2) t+l*mono 1 (m+3) t)
theorem five_eq (k l c₀ c₁ k₀ κ : ℝ) (m : ℕ) (y x t : ℝ) :
    five k l c₀ c₁ k₀ κ m y x t = Sq (Ax k y x) (Gx k y (Sx c₀ c₁ k₀ κ x) x) (Hx k x) (1-sig t) (qm m l (1-sig t)) := by
  unfold five Sq qm mono;ring

theorem sig_small (h : t ≤ -8) : sig t ≤ 0.00034 := by
  have h₁ : sig t ≤ Real.exp t := by
    unfold sig
    rw [inv_le_comm₀ (by positivity) (Real.exp_pos _),←Real.exp_neg]
    linarith only
  have h₂ : Real.exp (-(16*0.5)) ≤ 0.00034 := by
    have := big_exp (z:=1.6487) (M:=0.00034) (L:=0.5) 16 (by norm_num) (by pexp) (by norm_num) (by norm_num)
    exact_mod_cast this
  exact h₁.trans ((Real.exp_le_exp.mpr (by linarith only [h])).trans h₂)
theorem sig_big (h : 3 ≤ t) : 0.952 ≤ sig t := by
  have h₂ : Real.exp (-(8*0.375)) ≤ 0.05 := by
    have := big_exp (z:=1.4549) (M:=0.05) (L:=0.375) 8 (by norm_num) (by pexp) (by norm_num) (by norm_num)
    exact_mod_cast this
  have h₁ : Real.exp (-t) ≤ 0.05 := (Real.exp_le_exp.mpr (by linarith only [h])).trans h₂
  unfold sig
  rw [le_inv_comm₀ (by norm_num) (by positivity)]
  norm_num at h₁ ⊢
  linarith only [h₁]

/-- To the left the terms fall by the factor `e^{-0.055}` a step. -/
theorem rate_left (hy : 4.2 ≤ y) (k₀' : 0 ≤ k) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (hm : m ≤ 3) (l₀ : 0 ≤ l) (l₁ : l ≤ 1)
    (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) {X : ℝ} (hX : X ≤ 0.86*y-4.5) (hI : ∀ x ∈ I, x ≤ X) (ht : ∀ x ∈ I, β+y*x-y^2/2 ≤ -8) :
    Rate (-1) I (-(0.1375*y)) (fun x => five k l c₀ c₁ k₀ κ m y x (β+y*x-y^2/2)*nd x) := by
  have y₀ : 0 ≤ y := by linarith only [hy]
  have A := rate_A' (y:=y) I y₀ k₀'
  have G := rate_G (.inr rfl) I hy k₀' h₀ h₁ a₀ a₁ b₀ b₁
  have H := rate_H (.inr rfl) I k₀'
  have n := rate_nd (I:=I) (-1) X (fun x hx => by linarith only [hI x hx])
  have M (i j : ℕ) (hi : 1 ≤ i) (hij : i+j ≤ 7) : Rate (-1) I (-(0.9976*(i*y))) (fun x => mono i j (β+y*x-y^2/2)) := by
    refine rate_M _ _ i j fun x hx => ?_
    have s := sig_small (ht x hx)
    have : (0.9976:ℝ)*i ≤ slope i j (β+y*x-y^2/2) := by
      unfold slope
      have h₁ : (1:ℝ) ≤ i := by exact_mod_cast hi
      have h₂ : (i:ℝ)+j ≤ 7 := by exact_mod_cast hij
      nlinarith only [h₁,h₂,s,sig_pos (β+y*x-y^2/2)]
    linarith only [mul_le_mul_of_nonneg_left this y₀]
  have cc (c : ℝ) (hc : 0 ≤ c) := Rate.const (-1) I hc
  have t₁ := ((A.mul A).mul (M 2 0 (by norm_num) (by norm_num))).mono (s:=-(0.1375*y)-X) (by push_cast;linarith only [hX,hy])
  have t₂ := (((cc 2 zero_le_two).mul (A.mul G)).mul (M 2 1 (by norm_num) (by norm_num))).mono (s:=-(0.1375*y)-X) (by push_cast;linarith only [hX,hy])
  have t₃ := ((G.mul G).mul (M 2 2 (by norm_num) (by norm_num))).mono (s:=-(0.1375*y)-X) (by push_cast;linarith only [hX,hy])
  have R (j : ℕ) (hj : j ≤ 5) := ((cc (1-l) (sub_nonneg.mpr l₁)).mul (M 1 j le_rfl (by omega))).add ((cc l l₀).mul (M 1 (j+1) le_rfl (by omega)))
  have t₄ := (((cc 2 zero_le_two).mul (A.mul H)).mul (R (m+1) (by omega))).mono (s:=-(0.1375*y)-X) (by push_cast;linarith only [hX,hy])
  have t₅ := (((cc 2 zero_le_two).mul (G.mul H)).mul (R (m+2) (by omega))).mono (s:=-(0.1375*y)-X) (by push_cast;linarith only [hX,hy])
  have := (((((t₁.add t₂).add t₃).add t₄).add t₅).mul n).mono (s:=-(0.1375*y)) (by linarith only)
  refine this.congr fun x => ?_
  unfold five;ring

/-- To the right by the factor `e^{-0.4/y}`. -/
theorem rate_right (hy : 4.2 ≤ y) (hy' : y ≤ 12.1) (k₀' : 0 ≤ k) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (l₀ : 0 ≤ l) (l₁ : l ≤ 1)
    (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) (hI : ∀ x ∈ I, 7 ≤ x) (ht : ∀ x ∈ I, 3 ≤ β+y*x-y^2/2) :
    Rate 1 I (-1) (fun x => five k l c₀ c₁ k₀ κ m y x (β+y*x-y^2/2)*nd x) := by
  have y₀ : 0 ≤ y := by linarith only [hy]
  have A := rate_A (y:=y) (.inl rfl) I y₀ k₀'
  have G := rate_G (.inl rfl) I hy k₀' h₀ h₁ a₀ a₁ b₀ b₁
  have H := rate_H (.inl rfl) I k₀'
  have n := rate_nd (I:=I) 1 (-7) (fun x hx => by linarith only [hI x hx])
  have M₀ : Rate 1 I 2 (fun x => mono 2 0 (β+y*x-y^2/2)) := by
    refine rate_M _ _ 2 0 fun x hx => ?_
    have s := sig_big (ht x hx)
    have h₁ : slope 2 0 (β+y*x-y^2/2) ≤ 0.096 := by unfold slope;push_cast;linarith only [s]
    have h₂ := mul_le_mul_of_nonneg_left h₁ y₀
    linarith only [h₂,hy']
  have M (i j : ℕ) (hi : i ≤ 2) (hj : 1 ≤ j) : Rate 1 I 0 (fun x => mono i j (β+y*x-y^2/2)) := by
    refine rate_M _ _ i j fun x hx => ?_
    have s := sig_big (ht x hx)
    have : slope i j (β+y*x-y^2/2) ≤ 0 := by
      unfold slope
      have h₁ : (i:ℝ) ≤ 2 := by exact_mod_cast hi
      have h₂ : (1:ℝ) ≤ j := by exact_mod_cast hj
      nlinarith only [h₁,h₂,s,sig_lt (β+y*x-y^2/2)]
    linarith only [mul_nonpos_of_nonneg_of_nonpos y₀ this]
  have cc (c : ℝ) (hc : 0 ≤ c) := Rate.const 1 I hc
  have t₁ := ((A.mul A).mul M₀).mono (s:=6) (by norm_num)
  have t₂ := (((cc 2 zero_le_two).mul (A.mul G)).mul (M 2 1 le_rfl le_rfl)).mono (s:=6) (by norm_num)
  have t₃ := ((G.mul G).mul (M 2 2 le_rfl (by norm_num))).mono (s:=6) (by norm_num)
  have R (j : ℕ) (hj : 1 ≤ j) := ((cc (1-l) (sub_nonneg.mpr l₁)).mul (M 1 j (by norm_num) hj)).add ((cc l l₀).mul (M 1 (j+1) (by norm_num) (by omega)))
  have t₄ := (((cc 2 zero_le_two).mul (A.mul H)).mul (R (m+1) (by omega))).mono (s:=6) (by norm_num)
  have t₅ := (((cc 2 zero_le_two).mul (G.mul H)).mul (R (m+2) (by omega))).mono (s:=6) (by norm_num)
  have := (((((t₁.add t₂).add t₃).add t₄).add t₅).mul n).mono (s:=-1) (by norm_num)
  refine this.congr fun x => ?_
  unfold five;ring

/-- One term of the mesh sum. -/
def Tm (k l c₀ c₁ k₀ κ : ℝ) (m : ℕ) (y β : ℝ) (n : ℤ) : ℝ :=
  0.4/y*nd (kx y n)*five k l c₀ c₁ k₀ κ m y (kx y n) (β+0.4*n)

theorem up_sum (h : sharpPacket v Φ y r) (v₀ : 0 ≤ v) (hv : v < 2) (hk : v/(1-v/2) ≤ k) (hk' : k ≤ 0.0103) (hy : 4.2 ≤ y) (hy' : y ≤ 12.1)
    (hr : r ≤ Real.exp β) (hm : m ≤ 3) (l₀ : 0 ≤ l) (l₁ : l ≤ 1) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁)
    (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3)
    (hS : ∀ x, 0 ≤ x → x ≤ y+1.65 → (m+l)*hiA x-y*loB x ≤ Sx c₀ c₁ k₀ κ x)
    (n₀ : ℤ) (N : ℕ) (hN : 0 < N) (e₁ : β+0.4*n₀ ≤ -8) (e₂ : kx y n₀ ≤ 0.86*y-4.5)
    (e₃ : 3 ≤ β+0.4*(n₀+N-1:ℤ)) (e₄ : 7 ≤ kx y (n₀+N-1)) :
    halfPaid Φ ≤ (∑ j ∈ Finset.range N, Tm k l c₀ c₁ k₀ κ m y β (n₀+j))+18*Tm k l c₀ c₁ k₀ κ m y β n₀+30*Tm k l c₀ c₁ k₀ κ m y β (n₀+N-1)+
      k^2*0.98366+farB y+(4.4e-11+4.95e-8*((k*c₀)^2+(k*c₁)^2)) := by
  have k₀' : 0 ≤ k := le_trans (div_nonneg v₀ (by linarith only [hv])) hk
  have y₀ : 0 < y := by linarith only [hy]
  obtain ⟨i,s,e⟩ := mesh_Sq (k₀:=k₀) (κ:=κ) (m:=m) hy hy' k₀' hk' h₀ h₁ hm l₀ l₁ a₀ a₁ b₀ b₁ β (q:=fun x => 1-sig (β+y*x-y^2/2)) (fun _ => rfl) (y/2)
    (f:=fun x => five k l c₀ c₁ k₀ κ m y x (β+y*x-y^2/2)) (fun x => five_eq _ _ _ _ _ _ _ _ _ _)
  have p := half_up (m:=m) (S:=Sx c₀ c₁ k₀ κ) (q:=fun x => 1-sig (β+y*x-y^2/2)) h v₀ hv hk hy hr l₀ l₁ (fun x => Sx_nonneg h₀ h₁ x) hS (fun _ => rfl)
    (i.congr (.of_forall fun x => by simp only [five_eq]))
  have eI : ∫ x, Sq (Ax k y x) (Gx k y (Sx c₀ c₁ k₀ κ x) x) (Hx k x) (1-sig (β+y*x-y^2/2)) (qm m l (1-sig (β+y*x-y^2/2)))*nd x =
      ∫ x, five k l c₀ c₁ k₀ κ m y x (β+y*x-y^2/2)*nd x := integral_congr_ae (.of_forall fun x => by simp only [five_eq])
  rw [eI] at p
  simp only [kx_eq] at s e
  have hh : 0 ≤ 0.4/y := by positivity
  have hs (n : ℤ) : kx y (n+1) = kx y n+0.4/y := by unfold kx;push_cast;ring
  have hs' (n : ℤ) : kx y (n-1) = kx y n-0.4/y := by unfold kx;push_cast;ring
  have mo {a b : ℤ} (hab : a ≤ b) : kx y a ≤ kx y b := by
    unfold kx
    have : (a:ℝ) ≤ b := by exact_mod_cast hab
    gcongr
  have tx {x x' : ℝ} (hx : x ≤ x') : β+y*x-y^2/2 ≤ β+y*x'-y^2/2 := by linarith only [mul_le_mul_of_nonneg_left hx y₀.le]
  have hnn (n : ℤ) : 0 ≤ five k l c₀ c₁ k₀ κ m y (kx y n) (β+y*kx y n-y^2/2)*nd (kx y n) := by
    refine mul_nonneg ?_ (nd_pos _).le
    rw [five_eq]
    have q₀ := (sig_co (β+y*kx y n-y^2/2)).le
    have q₁ : 1-sig (β+y*kx y n-y^2/2) ≤ 1 := by linarith only [sig_pos (β+y*kx y n-y^2/2)]
    exact Sq_nonneg (Ax_nonneg k₀' y₀.le _) (Gx_nonneg k₀' hy (Sx_nonneg h₀ h₁ _) _) (Hx_nonneg k₀' _) q₀ q₁ (qm_range l₀ l₁ q₀ q₁).1
  have L := rate_left (I:=Set.Iic (kx y n₀)) (m:=m) (β:=β) hy k₀' h₀ h₁ hm l₀ l₁ a₀ a₁ b₀ b₁ e₂ (fun x hx => hx) (fun x hx => (tx hx).trans (by rw [kx_t y₀];exact e₁))
  have R := rate_right (I:=Set.Ici (kx y (n₀+N-1))) (m:=m) (β:=β) hy hy' k₀' h₀ h₁ l₀ l₁ a₀ a₁ b₀ b₁ (fun x hx => e₄.trans hx) (fun x hx => le_trans (by rw [kx_t y₀];exact e₃) (tx hx))
  have ex₁ : Real.exp (-(0.1375*y)*(0.4/y)) ≤ 0.947 := by
    rw [show -(0.1375*y)*(0.4/y) = -0.055 by field_simp;(try norm_num);(try ring)]
    have h : (1.056:ℝ) ≤ Real.exp 0.055 := by pexp
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    exact le_trans (by norm_num) h
  have ex₂ : Real.exp (-1*(0.4/y)) ≤ 0.9677 := by
    have h : (1.0335:ℝ) ≤ Real.exp 0.033 := by pexp
    have h' : 0.033 ≤ 0.4/y := by rw [le_div_iff₀ y₀];linarith only [hy']
    refine (Real.exp_le_exp.mpr (show -1*(0.4/y) ≤ -0.033 by linarith only [h'])).trans ?_
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    exact le_trans (by norm_num) h
  have W := window hnn s n₀ N hN (ρ₁:=0.947) (ρ₂:=0.9677) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun n hn => by
      rw [hs']
      refine (L.back hh (fun z hz => hz.2.trans (mo hn))).trans ?_
      exact mul_le_mul_of_nonneg_right ex₁ (hnn n))
    (fun n hn => by
      rw [hs]
      refine (R.go hh (fun z hz => (mo hn).trans hz.1)).trans ?_
      exact mul_le_mul_of_nonneg_right ex₂ (hnn n))
  have eT (n : ℤ) : Tm k l c₀ c₁ k₀ κ m y β n = 0.4/y*(five k l c₀ c₁ k₀ κ m y (kx y n) (β+y*kx y n-y^2/2)*nd (kx y n)) := by
    rw [kx_t y₀];unfold Tm;ring
  simp only [eT]
  rw [←mul_sum]
  have W' := mul_le_mul_of_nonneg_left W hh
  have w₁ := mul_le_mul_of_nonneg_right (show (0.947:ℝ)/(1-0.947) ≤ 18 by norm_num) (hnn n₀)
  have w₂ := mul_le_mul_of_nonneg_right (show (0.9677:ℝ)/(1-0.9677) ≤ 30 by norm_num) (hnn (n₀+N-1))
  have w₁ := mul_le_mul_of_nonneg_left w₁ hh
  have w₂ := mul_le_mul_of_nonneg_left w₂ hh
  have e' := (abs_le.mp e).1
  linarith only [p,W',w₁,w₂,e']

end Wits.Gaussian.V14.R17
end
