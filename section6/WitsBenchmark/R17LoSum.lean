/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17LoB

@[expose] public section

/-! E.17, risk tables by an analytic mesh, lower side, step 3: the paid amount above a finite sum over the knots. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk Adjacent
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {Φ : Measure ℝ} {v ε r s a c h x y k l β c₀ c₁ k₀ κ t : ℝ} {i j m : ℕ} {f g : ℝ → ℝ} {I J : Set ℝ}

def «GL» (k c₀ c₁ k₀ κ y x : ℝ) : ℝ := k*(Sx c₀ c₁ k₀ κ (y-x)+(y*hB x+hD x))
def EL (k x : ℝ) : ℝ := k*hC x+Zf x
/-- The subtracted part in monomials of the share. -/
def fvL (k l c₀ c₁ k₀ κ : ℝ) (m : ℕ) (y x t : ℝ) : ℝ :=
  y*(«GL» k c₀ c₁ k₀ κ y x*mono 2 1 t+EL k x*mono 1 1 t+Hx k (y-x)*((1-l)*mono (m+2) 0 t+l*mono (m+3) 0 t)+Zf x*mono 2 0 t)
theorem Nv_eq (k l c₀ c₁ k₀ κ : ℝ) (m : ℕ) (y β x : ℝ) : Nv k l c₀ c₁ k₀ κ m y β x = fvL k l c₀ c₁ k₀ κ m y x (β+y*x-y^2/2) := by
  unfold Nv Ns Ls fvL «GL» EL Hx qm mono;ring

theorem Rate.refl {y : ℝ} (hf : Rate (-ε) univ r f) : Rate ε I r (fun x => f (y-x)) := by
  intro x _
  obtain ⟨f₀,f',d₁,b₁⟩ := hf (y-x) (mem_univ _)
  refine ⟨f₀,-f',?_,by linarith only [b₁]⟩
  have := d₁.comp x ((hasDerivAt_id' x).const_sub y)
  simpa using! this
theorem flip_sign (he : ε = 1 ∨ ε = -1) : -ε = 1 ∨ -ε = -1 := by rcases he with h|h <;> rw [h] <;> norm_num

theorem rate_GL (he : ε = 1 ∨ ε = -1) (I : Set ℝ) (hy : 4.2 ≤ y) (k₀' : 0 ≤ k) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) :
    Rate ε I 3 («GL» k c₀ c₁ k₀ κ y) := by
  have R := (Rate.refl (I:=I) (y:=y) (rate_G (flip_sign he) univ hy k₀' h₀ h₁ a₀ a₁ b₀ b₁))
  refine R.congr fun x => ?_
  unfold «GL» Gx
  rw [sub_sub_cancel];ring
theorem rate_HL (he : ε = 1 ∨ ε = -1) (I : Set ℝ) (k₀' : 0 ≤ k) : Rate ε I 1.5 (fun x => Hx k (y-x)) :=
  Rate.refl (rate_H (flip_sign he) univ k₀')
theorem rate_Z (he : ε = 1 ∨ ε = -1) (I : Set ℝ) : Rate ε I 4 Zf :=
  ((Rate.const ε I (show (0:ℝ) ≤ 0.0315 by norm_num)).mul (Rate.expo ε I (-4))).mono (by rcases he with h|h <;> rw [h] <;> norm_num)
theorem rate_EL (he : ε = 1 ∨ ε = -1) (I : Set ℝ) (k₀' : 0 ≤ k) : Rate ε I 4 (EL k) := by
  have h := ((Rate.const ε I (show 0 ≤ k*0.65 by positivity)).mul (Rate.expo ε I (-1))).mono (s:=4) (by rcases he with h|h <;> rw [h] <;> norm_num)
  refine (h.add (rate_Z he I)).congr fun x => ?_
  unfold EL hC
  rw [neg_one_mul];ring

theorem rateL_left (hy : 4.2 ≤ y) (k₀' : 0 ≤ k) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (hm : m ≤ 3) (l₀ : 0 ≤ l) (l₁ : l ≤ 1)
    (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) {X : ℝ} (hX : X ≤ 0.86*y-4.5) (hI : ∀ x ∈ I, x ≤ X) (ht : ∀ x ∈ I, β+y*x-y^2/2 ≤ -8) :
    Rate (-1) I (-(0.1375*y)) (fun x => fvL k l c₀ c₁ k₀ κ m y x (β+y*x-y^2/2)*nd x) := by
  have y₀ : 0 ≤ y := by linarith only [hy]
  have G := rate_GL (.inr rfl) I hy k₀' h₀ h₁ a₀ a₁ b₀ b₁
  have H := rate_HL (y:=y) (.inr rfl) I k₀'
  have E := rate_EL (.inr rfl) I k₀'
  have Z := rate_Z (.inr rfl) I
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
  have t₁ := (G.mul (M 2 1 (by norm_num) (by norm_num))).mono (s:=-(0.1375*y)-X) (by push_cast;linarith only [hX,hy])
  have t₂ := (E.mul (M 1 1 (by norm_num) (by norm_num))).mono (s:=-(0.1375*y)-X) (by push_cast;linarith only [hX,hy])
  have M' (j : ℕ) (hj : j ≤ 4) : Rate (-1) I (-(0.9976*(2*y))) (fun x => mono (j+2) 0 (β+y*x-y^2/2)) :=
    (M (j+2) 0 (by omega) (by omega)).mono (by push_cast;linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) y₀])
  have t₃ := (H.mul (((cc (1-l) (sub_nonneg.mpr l₁)).mul (M' m (by omega))).add ((cc l l₀).mul (M' (m+1) (by omega))))).mono (s:=-(0.1375*y)-X) (by linarith only [hX,hy])
  have t₄ := (Z.mul (M 2 0 (by norm_num) (by norm_num))).mono (s:=-(0.1375*y)-X) (by push_cast;linarith only [hX,hy])
  have := (((cc y y₀).mul (((t₁.add t₂).add t₃).add t₄)).mul n).mono (s:=-(0.1375*y)) (by linarith only)
  exact this

theorem rateL_right (hy : 4.2 ≤ y) (hy' : y ≤ 12.1) (k₀' : 0 ≤ k) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (hm : m ≤ 3) (l₀ : 0 ≤ l) (l₁ : l ≤ 1)
    (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) (hI : ∀ x ∈ I, 7 ≤ x) (ht : ∀ x ∈ I, 3 ≤ β+y*x-y^2/2) :
    Rate 1 I (-1) (fun x => fvL k l c₀ c₁ k₀ κ m y x (β+y*x-y^2/2)*nd x) := by
  have y₀ : 0 ≤ y := by linarith only [hy]
  have G := rate_GL (.inl rfl) I hy k₀' h₀ h₁ a₀ a₁ b₀ b₁
  have H := rate_HL (y:=y) (.inl rfl) I k₀'
  have E := rate_EL (.inl rfl) I k₀'
  have Z := rate_Z (.inl rfl) I
  have n := rate_nd (I:=I) 1 (-7) (fun x hx => by linarith only [hI x hx])
  have M₀ (i : ℕ) (hi : i ≤ 6) : Rate 1 I (0.581*i) (fun x => mono i 0 (β+y*x-y^2/2)) := by
    refine rate_M _ _ i 0 fun x hx => ?_
    have s := sig_big (ht x hx)
    have h₁ : slope i 0 (β+y*x-y^2/2) ≤ 0.048*i := by
      unfold slope;push_cast
      linarith only [mul_le_mul_of_nonneg_left (show 1-sig (β+y*x-y^2/2) ≤ 0.048 by linarith only [s]) (Nat.cast_nonneg (α:=ℝ) i)]
    have h₂ := mul_le_mul_of_nonneg_left h₁ y₀
    have h₃ := mul_le_mul_of_nonneg_right hy' (Nat.cast_nonneg (α:=ℝ) i)
    have i₀ := Nat.cast_nonneg (α:=ℝ) i
    linarith only [h₂,h₃,i₀]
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
  have t₁ := (G.mul (M 2 1 le_rfl le_rfl)).mono (s:=6) (by norm_num)
  have t₂ := (E.mul (M 1 1 (by norm_num) le_rfl)).mono (s:=6) (by norm_num)
  have M' (j : ℕ) (hj : j ≤ 4) : Rate 1 I 4 (fun x => mono (j+2) 0 (β+y*x-y^2/2)) :=
    (M₀ (j+2) (by omega)).mono (by have : (j:ℝ) ≤ 4 := (by exact_mod_cast hj);push_cast;linarith only [this])
  have t₃ := (H.mul (((cc (1-l) (sub_nonneg.mpr l₁)).mul (M' m (by omega))).add ((cc l l₀).mul (M' (m+1) (by omega))))).mono (s:=6) (by norm_num)
  have t₄ := (Z.mul (M₀ 2 (by norm_num))).mono (s:=6) (by norm_num)
  exact (((cc y y₀).mul (((t₁.add t₂).add t₃).add t₄)).mul n).mono (s:=-1) (by norm_num)

/-- One term of the subtracted sum. -/
def Tn (k l c₀ c₁ k₀ κ : ℝ) (m : ℕ) (y β : ℝ) (n : ℤ) : ℝ :=
  0.4/y*nd (kx y n)*fvL k l c₀ c₁ k₀ κ m y (kx y n) (β+0.4*n)

theorem fvL_nonneg (hy : 4.2 ≤ y) (k₀' : 0 ≤ k) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (l₀ : 0 ≤ l) (l₁ : l ≤ 1) (x β : ℝ) : 0 ≤ fvL k l c₀ c₁ k₀ κ m y x (β+y*x-y^2/2) := by
  rw [←Nv_eq]
  have s₀ := (sig_pos (β+y*x-y^2/2)).le
  have s₁ := (sig_lt (β+y*x-y^2/2)).le
  exact Ns_nonneg hy k₀' (Sx_nonneg h₀ h₁ _) s₀ s₁ (qm_range l₀ l₁ s₀ s₁).1

theorem low_sum (h : sharpPacket v Φ y r) (v₀ : 0 ≤ v) (hv : v < 2) (hk : v/(1-v/2) ≤ k) (hk' : k ≤ 0.0103) (hy : 4.2 ≤ y) (hy' : y ≤ 12.1)
    (hr : Real.exp β ≤ r) (hm : m ≤ 3) (l₀ : 0 ≤ l) (l₁ : l ≤ 1) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁)
    (a₀ : 0 ≤ k₀) (a₁ : k₀ ≤ 3) (b₀ : 0 ≤ κ) (b₁ : κ ≤ 3) (hc₀ : c₀ ≤ 2^16) (hc₁ : c₁*Real.exp (κ*y) ≤ 2^19)
    (hS : ∀ x, 0 ≤ x → x ≤ y → (m+l)*hiA x-y*loB x ≤ Sx c₀ c₁ k₀ κ x) (hS' : (m+l)/4+y/2 ≤ c₀) (d₀ : 0 ≤ c) (d₁ : c ≤ 1)
    (n₀ : ℤ) (N N' : ℕ) (hN : 0 < N) (e₁ : β+0.4*n₀ ≤ -8) (e₂ : kx y n₀ ≤ 0.86*y-4.5)
    (e₃ : 3 ≤ β+0.4*(n₀+N-1:ℤ)) (e₄ : 7 ≤ kx y (n₀+N-1)) :
    (2*c-c^2)*(∑ j ∈ Finset.range N', 0.4/y*nd (kx y (n₀+j))*y^2*mono 2 0 (β+0.4*(n₀+j:ℤ)))-
      2*c*((∑ j ∈ Finset.range N, Tn k l c₀ c₁ k₀ κ m y β (n₀+j))+18*Tn k l c₀ c₁ k₀ κ m y β n₀+30*Tn k l c₀ c₁ k₀ κ m y β (n₀+N-1)) ≤
      halfPaid Φ+0.1994715*y*Real.exp (2*β-y^2)+farL y+5e-10 := by
  have k₀' : 0 ≤ k := le_trans (div_nonneg v₀ (by linarith only [hv])) hk
  have y₀ : 0 < y := by linarith only [hy]
  obtain ⟨i,s,e⟩ := mesh_N (k₀:=k₀) (κ:=κ) (m:=m) hy hy' k₀' hk' h₀ h₁ hm l₀ l₁ a₀ a₁ b₀ b₁ hc₀ hc₁ β (y/2)
  obtain ⟨i',s',e'⟩ := mesh_M hy β (y/2)
  have A₀ : 0 ≤ 2*c-c^2 := by nlinarith only [d₀,d₁]
  have p := half_low (N:=Nv k l c₀ c₁ k₀ κ m y β) (A:=2*c-c^2) (B:=2*c) h hy (by nlinarith only [sq_nonneg (c-1)]) (by positivity)
    (fun x => by rw [Nv_eq];exact fvL_nonneg hy k₀' h₀ h₁ l₀ l₁ x β) i' i (fun x x₀ hx => by
      have := low_paid (m:=m) (S:=Sx c₀ c₁ k₀ κ (y-x)) h v₀ hv hk hy hy' hr x₀ hx l₀ l₁ (Sx_nonneg h₀ h₁ _) (fun d => hS _ d (by linarith only [x₀])) (fun d => by
        refine hS'.trans ?_
        have : 1 ≤ Real.exp (-k₀*(y-x)) := Real.one_le_exp (by nlinarith only [a₀,d])
        have := mul_le_mul_of_nonneg_left this h₀
        have : 0 ≤ c₁*Real.exp (κ*(y-x)) := by positivity
        unfold Sx
        linarith only [this,‹c₀*1 ≤ _›]) rfl d₀
      unfold Nv
      rw [mul_pow] at this
      exact this)
  simp only [kx_eq,kx_t y₀,Nv_eq] at s e s' e'
  simp only [Nv_eq] at p
  have hh : 0 ≤ 0.4/y := by positivity
  have hs (n : ℤ) : kx y (n+1) = kx y n+0.4/y := by unfold kx;push_cast;ring
  have hs' (n : ℤ) : kx y (n-1) = kx y n-0.4/y := by unfold kx;push_cast;ring
  have mo {a b : ℤ} (hab : a ≤ b) : kx y a ≤ kx y b := by
    unfold kx
    have : (a:ℝ) ≤ b := by exact_mod_cast hab
    gcongr
  have tx {x x' : ℝ} (hx : x ≤ x') : β+y*x-y^2/2 ≤ β+y*x'-y^2/2 := by linarith only [mul_le_mul_of_nonneg_left hx y₀.le]
  have hnn (n : ℤ) : 0 ≤ fvL k l c₀ c₁ k₀ κ m y (kx y n) (β+y*kx y n-y^2/2)*nd (kx y n) :=
    mul_nonneg (fvL_nonneg hy k₀' h₀ h₁ l₀ l₁ _ _) (nd_pos _).le
  have L := rateL_left (I:=Set.Iic (kx y n₀)) (m:=m) (β:=β) hy k₀' h₀ h₁ hm l₀ l₁ a₀ a₁ b₀ b₁ e₂ (fun x hx => hx) (fun x hx => (tx hx).trans (by rw [kx_t y₀];exact e₁))
  have R := rateL_right (I:=Set.Ici (kx y (n₀+N-1))) (m:=m) (β:=β) hy hy' k₀' h₀ h₁ hm l₀ l₁ a₀ a₁ b₀ b₁ (fun x hx => e₄.trans hx) (fun x hx => le_trans (by rw [kx_t y₀];exact e₃) (tx hx))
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
  have W := window hnn (by simpa only [kx_t y₀] using s) n₀ N hN (ρ₁:=0.947) (ρ₂:=0.9677) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun n hn => by
      rw [hs']
      refine (L.back hh (fun z hz => hz.2.trans (mo hn))).trans ?_
      exact mul_le_mul_of_nonneg_right ex₁ (hnn n))
    (fun n hn => by
      rw [hs]
      refine (R.go hh (fun z hz => (mo hn).trans hz.1)).trans ?_
      exact mul_le_mul_of_nonneg_right ex₂ (hnn n))
  have eT (n : ℤ) : Tn k l c₀ c₁ k₀ κ m y β n = 0.4/y*(fvL k l c₀ c₁ k₀ κ m y (kx y n) (β+0.4*n)*nd (kx y n)) := by unfold Tn;ring
  simp only [kx_t y₀] at W hnn
  have W' := mul_le_mul_of_nonneg_left W hh
  have w₁ := mul_le_mul_of_nonneg_right (show (0.947:ℝ)/(1-0.947) ≤ 18 by norm_num) (hnn n₀)
  have w₂ := mul_le_mul_of_nonneg_right (show (0.9677:ℝ)/(1-0.9677) ≤ 30 by norm_num) (hnn (n₀+N-1))
  have w₁ := mul_le_mul_of_nonneg_left w₁ hh
  have w₂ := mul_le_mul_of_nonneg_left w₂ hh
  have b₁' := (abs_le.mp e).1
  have b₂' := (abs_le.mp e').2
  have S₂ : ∑ j ∈ Finset.range N', sig (β+0.4*(n₀+j:ℤ))^2*nd (kx y (n₀+j)) ≤ ∑' n : ℤ, sig (β+0.4*n)^2*nd (kx y n) := by
    have := s'.sum_le_tsum ((Finset.range N').image fun j : ℕ => n₀+j) (fun n _ => mul_nonneg (sq_nonneg _) (nd_pos _).le)
    rwa [sum_image (fun a _ b _ h => by simpa using h)] at this
  have eM : ∑ j ∈ Finset.range N', 0.4/y*nd (kx y (n₀+j))*y^2*mono 2 0 (β+0.4*(n₀+j:ℤ)) = 0.4/y*(∑ j ∈ Finset.range N', sig (β+0.4*(n₀+j:ℤ))^2*nd (kx y (n₀+j)))*y^2 := by
    rw [mul_sum,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    unfold mono;ring
  rw [eM]
  simp only [eT]
  rw [←mul_sum]
  have S₃ := mul_le_mul_of_nonneg_left S₂ hh
  have u₁ : 0.4/y*(∑ j ∈ Finset.range N', sig (β+0.4*(n₀+j:ℤ))^2*nd (kx y (n₀+j))) ≤ (∫ x, sig (β+y*x-y^2/2)^2*nd x)+1.6e-17 := by linarith only [S₃,b₂']
  have y₂ : y^2 ≤ 146.41 := by nlinarith only [hy',y₀]
  have A₁ : 2*c-c^2 ≤ 1 := by nlinarith only [sq_nonneg (c-1)]
  have u₂ := mul_le_mul_of_nonneg_left u₁ (mul_nonneg A₀ (sq_nonneg y))
  have u₃ : (2*c-c^2)*y^2 ≤ 1*146.41 := mul_le_mul A₁ y₂ (sq_nonneg _) zero_le_one
  have T' : 0.4/y*(∑ j ∈ Finset.range N, fvL k l c₀ c₁ k₀ κ m y (kx y (n₀+j)) (β+0.4*(n₀+j:ℤ))*nd (kx y (n₀+j)))+18*(0.4/y*(fvL k l c₀ c₁ k₀ κ m y (kx y n₀) (β+0.4*n₀)*nd (kx y n₀)))+
      30*(0.4/y*(fvL k l c₀ c₁ k₀ κ m y (kx y (n₀+N-1)) (β+0.4*(n₀+N-1:ℤ))*nd (kx y (n₀+N-1)))) ≥ (∫ x, fvL k l c₀ c₁ k₀ κ m y x (β+y*x-y^2/2)*nd x)-2.2e-10 := by
    linarith only [W',w₁,w₂,b₁']
  have u₄ := mul_le_mul_of_nonneg_left T' (show 0 ≤ 2*c by positivity)
  linarith only [u₂,u₃,u₄,p,d₁]

end Wits.Gaussian.V14.R17
end
