/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.B5

@[expose] public section

/-! Lane B, part 6: numerical certificates, one theorem for each term of the error and each position of the cell (generated). -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan
open Real
theorem qE1 {w β M D ρ d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) (hg : 1100/135 ≤ D+ρ)
    (ho : 0.187*(β*exp (-(D^2/2+0.2001*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+13.8629438))) ≤ M) : w*(β*T1 D) ≤ 3.306e-16*M := by
  have key : 0.5-(d-1)^2/2+X1 5.7 D+(D^2/2+0.2001*D) ≤ (77:ℕ)/32-(0:ℕ) ∨ 0.5-(d-1)^2/2+X1 5.7 D+(ρ^2/2+0.2701*ρ+13.8629438) ≤ (77:ℕ)/32-(0:ℕ) := by
    by_contra h; push_neg at h; obtain ⟨a,b⟩ := h
    have hr : ρ^2 ≤ (d+0.2701)^2 := pow_le_pow_left₀ h₀ h₁ 2
    unfold X1 at a b; push_cast at a b; ring_nf at a b
    linarith [sq_nonneg (D-5.7741),sq_nonneg (D-5.7941),sq_nonneg (d-2.0840),sq_nonneg (d-2.1040)]
  have hc : (2.13343:ℝ)*(c1*((5.7+12.69)*(0.21875*(5.7+2.2858))))*(1.0317435^77*0.36788^0) ≤ 3.306e-16 := by unfold c1; norm_num
  have hC : (0:ℝ) ≤ (c1*((5.7+12.69)*(0.21875*(5.7+2.2858)))) := by unfold c1; norm_num
  rcases key with h | h
  · exact fin 77 0 hw₀ hC hβ (T1_le (a:=5.7) (by norm_num) hD) hw ho h hc
  · exact fin 77 0 hw₀ hC hβ (T1_le (a:=5.7) (by norm_num) hD) hw hv h hc
theorem qE9 {w β M D ρ d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) (hg : 1100/135 ≤ D+ρ)
    (ho : 0.187*(β*exp (-(D^2/2+0.2001*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+13.8629438))) ≤ M) : w*(β*T9 D) ≤ 2.812e-16*M := by
  have key : 0.5-(d-1)^2/2+X9 5.6 D+(D^2/2+0.2001*D) ≤ (49:ℕ)/32-(0:ℕ) ∨ 0.5-(d-1)^2/2+X9 5.6 D+(ρ^2/2+0.2701*ρ+13.8629438) ≤ (49:ℕ)/32-(0:ℕ) := by
    by_contra h; push_neg at h; obtain ⟨a,b⟩ := h
    have hr : ρ^2 ≤ (d+0.2701)^2 := pow_le_pow_left₀ h₀ h₁ 2
    unfold X9 at a b; push_cast at a b; ring_nf at a b
    linarith [sq_nonneg (D-5.7782),sq_nonneg (D-5.7982),sq_nonneg (d-2.0799),sq_nonneg (d-2.0999)]
  have hc : (2.13343:ℝ)*(c9*(5.6+12)*((5.6/4)^9/362880))*(1.0317435^49*0.36788^0) ≤ 2.812e-16 := by unfold c9; norm_num
  have hC : (0:ℝ) ≤ (c9*(5.6+12)*((5.6/4)^9/362880)) := by unfold c9; norm_num
  rcases key with h | h
  · exact fin 49 0 hw₀ hC hβ (T9_le (a:=5.6) (by norm_num) hD) hw ho h hc
  · exact fin 49 0 hw₀ hC hβ (T9_le (a:=5.6) (by norm_num) hD) hw hv h hc
theorem qE8 {w β M D ρ d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) (hg : 1100/135 ≤ D+ρ)
    (ho : 0.187*(β*exp (-(D^2/2+0.2001*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+13.8629438))) ≤ M) : w*(β*T8 D) ≤ 2.780e-17*M := by
  have key : 0.5-(d-1)^2/2+X8 5.7 D+(D^2/2+0.2001*D) ≤ (47:ℕ)/32-(0:ℕ) ∨ 0.5-(d-1)^2/2+X8 5.7 D+(ρ^2/2+0.2701*ρ+13.8629438) ≤ (47:ℕ)/32-(0:ℕ) := by
    by_contra h; push_neg at h; obtain ⟨a,b⟩ := h
    have hr : ρ^2 ≤ (d+0.2701)^2 := pow_le_pow_left₀ h₀ h₁ 2
    unfold X8 at a b; push_cast at a b; ring_nf at a b
    linarith [sq_nonneg (D-5.7109),sq_nonneg (D-5.7309),sq_nonneg (d-2.1471),sq_nonneg (d-2.1671)]
  have hc : (2.13343:ℝ)*(c9/4*((5.7/4)^8/40320))*(1.0317435^47*0.36788^0) ≤ 2.780e-17 := by unfold c9; norm_num
  have hC : (0:ℝ) ≤ (c9/4*((5.7/4)^8/40320)) := by unfold c9; norm_num
  rcases key with h | h
  · exact fin 47 0 hw₀ hC hβ (T8_le (a:=5.7) (by norm_num) hD) hw ho h hc
  · exact fin 47 0 hw₀ hC hβ (T8_le (a:=5.7) (by norm_num) hD) hw hv h hc
theorem qEt {w β M D ρ d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) (hg : 1100/135 ≤ D+ρ)
    (ho : 0.187*(β*exp (-(D^2/2+0.2001*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+13.8629438))) ≤ M) : w*(β*Tt (1.001/4096) 0.2001 D) ≤ 4.443e-16*M := by
  have key : 0.5-(d-1)^2/2+Xt 6.2 0.2001 D+(D^2/2+0.2001*D) ≤ (25:ℕ)/32-(0:ℕ) ∨ 0.5-(d-1)^2/2+Xt 6.2 0.2001 D+(ρ^2/2+0.2701*ρ+13.8629438) ≤ (25:ℕ)/32-(0:ℕ) := by
    by_contra h; push_neg at h; obtain ⟨a,b⟩ := h
    have hr : ρ^2 ≤ (d+0.2701)^2 := pow_le_pow_left₀ h₀ h₁ 2
    unfold Xt at a b; push_cast at a b; ring_nf at a b
    linarith [sq_nonneg (D-6.2461),sq_nonneg (D-6.2661),sq_nonneg (d-3.0317),sq_nonneg (d-3.0517)]
  have hc : (2.13343:ℝ)*(8.001*(1.001/4096)*(6.2+12.3)*((6.2/4)^20/2432902008176640000))*(1.0317435^25*0.36788^0) ≤ 4.443e-16 := by norm_num
  have hC : (0:ℝ) ≤ (8.001*(1.001/4096)*(6.2+12.3)*((6.2/4)^20/2432902008176640000)) := by norm_num
  rcases key with h | h
  · exact fin 25 0 hw₀ hC hβ (Tt_le (a:=6.2) (by norm_num) hD (by norm_num)) hw ho h hc
  · exact fin 25 0 hw₀ hC hβ (Tt_le (a:=6.2) (by norm_num) hD (by norm_num)) hw hv h hc
theorem qI1 {w β M D ρ d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) (hg : 880/135 ≤ D+ρ)
    (ho : 0.187*(β*exp (-(D^2/2+0.2701*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+8.3177663))) ≤ M) : w*(β*T1 D) ≤ 2.795e-16*M := by
  have key : 0.5-(d-1)^2/2+X1 4.5 D+(D^2/2+0.2701*D) ≤ (79:ℕ)/32-(0:ℕ) ∨ 0.5-(d-1)^2/2+X1 4.5 D+(ρ^2/2+0.2701*ρ+8.3177663) ≤ (79:ℕ)/32-(0:ℕ) := by
    by_contra h; push_neg at h; obtain ⟨a,b⟩ := h
    have hr : ρ^2 ≤ (d+0.2701)^2 := pow_le_pow_left₀ h₀ h₁ 2
    unfold X1 at a b; push_cast at a b; ring_nf at a b
    linarith [sq_nonneg (D-4.4111),sq_nonneg (D-4.4311),sq_nonneg (d-1.8173),sq_nonneg (d-1.8373)]
  have hc : (2.13343:ℝ)*(c1*((4.5+12.69)*(0.21875*(4.5+2.2858))))*(1.0317435^79*0.36788^0) ≤ 2.795e-16 := by unfold c1; norm_num
  have hC : (0:ℝ) ≤ (c1*((4.5+12.69)*(0.21875*(4.5+2.2858)))) := by unfold c1; norm_num
  rcases key with h | h
  · exact fin 79 0 hw₀ hC hβ (T1_le (a:=4.5) (by norm_num) hD) hw ho h hc
  · exact fin 79 0 hw₀ hC hβ (T1_le (a:=4.5) (by norm_num) hD) hw hv h hc
theorem qI9 {w β M D ρ d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) (hg : 880/135 ≤ D+ρ)
    (ho : 0.187*(β*exp (-(D^2/2+0.2701*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+8.3177663))) ≤ M) : w*(β*T9 D) ≤ 4.066e-17*M := by
  have key : 0.5-(d-1)^2/2+X9 4.8 D+(D^2/2+0.2701*D) ≤ (33:ℕ)/32-(0:ℕ) ∨ 0.5-(d-1)^2/2+X9 4.8 D+(ρ^2/2+0.2701*ρ+8.3177663) ≤ (33:ℕ)/32-(0:ℕ) := by
    by_contra h; push_neg at h; obtain ⟨a,b⟩ := h
    have hr : ρ^2 ≤ (d+0.2701)^2 := pow_le_pow_left₀ h₀ h₁ 2
    unfold X9 at a b; push_cast at a b; ring_nf at a b
    linarith [sq_nonneg (D-4.7580),sq_nonneg (D-4.7780),sq_nonneg (d-2.2502),sq_nonneg (d-2.2702)]
  have hc : (2.13343:ℝ)*(c9*(4.8+12)*((4.8/4)^9/362880))*(1.0317435^33*0.36788^0) ≤ 4.066e-17 := by unfold c9; norm_num
  have hC : (0:ℝ) ≤ (c9*(4.8+12)*((4.8/4)^9/362880)) := by unfold c9; norm_num
  rcases key with h | h
  · exact fin 33 0 hw₀ hC hβ (T9_le (a:=4.8) (by norm_num) hD) hw ho h hc
  · exact fin 33 0 hw₀ hC hβ (T9_le (a:=4.8) (by norm_num) hD) hw hv h hc
theorem qI8 {w β M D ρ d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) (hg : 880/135 ≤ D+ρ)
    (ho : 0.187*(β*exp (-(D^2/2+0.2701*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+8.3177663))) ≤ M) : w*(β*T8 D) ≤ 5.160e-18*M := by
  have key : 0.5-(d-1)^2/2+X8 4.6 D+(D^2/2+0.2701*D) ≤ (48:ℕ)/32-(0:ℕ) ∨ 0.5-(d-1)^2/2+X8 4.6 D+(ρ^2/2+0.2701*ρ+8.3177663) ≤ (48:ℕ)/32-(0:ℕ) := by
    by_contra h; push_neg at h; obtain ⟨a,b⟩ := h
    have hr : ρ^2 ≤ (d+0.2701)^2 := pow_le_pow_left₀ h₀ h₁ 2
    unfold X8 at a b; push_cast at a b; ring_nf at a b
    linarith [sq_nonneg (D-4.5863),sq_nonneg (D-4.6063),sq_nonneg (d-2.1519),sq_nonneg (d-2.1719)]
  have hc : (2.13343:ℝ)*(c9/4*((4.6/4)^8/40320))*(1.0317435^48*0.36788^0) ≤ 5.160e-18 := by unfold c9; norm_num
  have hC : (0:ℝ) ≤ (c9/4*((4.6/4)^8/40320)) := by unfold c9; norm_num
  rcases key with h | h
  · exact fin 48 0 hw₀ hC hβ (T8_le (a:=4.6) (by norm_num) hD) hw ho h hc
  · exact fin 48 0 hw₀ hC hβ (T8_le (a:=4.6) (by norm_num) hD) hw hv h hc
theorem qIt {w β M D ρ d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) (hg : 880/135 ≤ D+ρ)
    (ho : 0.187*(β*exp (-(D^2/2+0.2001*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+8.3177663))) ≤ M) : w*(β*Tt (1.001/4096) 0.2001 D) ≤ 1.488e-17*M := by
  have key : 0.5-(d-1)^2/2+Xt 5.7 0.2001 D+(D^2/2+0.2001*D) ≤ (3:ℕ)/32-(1:ℕ) ∨ 0.5-(d-1)^2/2+Xt 5.7 0.2001 D+(ρ^2/2+0.2701*ρ+8.3177663) ≤ (3:ℕ)/32-(1:ℕ) := by
    by_contra h; push_neg at h; obtain ⟨a,b⟩ := h
    have hr : ρ^2 ≤ (d+0.2701)^2 := pow_le_pow_left₀ h₀ h₁ 2
    unfold Xt at a b; push_cast at a b; ring_nf at a b
    linarith [sq_nonneg (D-5.9845),sq_nonneg (D-6.0045),sq_nonneg (d-3.7281),sq_nonneg (d-3.7481)]
  have hc : (2.13343:ℝ)*(8.001*(1.001/4096)*(5.7+12.3)*((5.7/4)^20/2432902008176640000))*(1.0317435^3*0.36788^1) ≤ 1.488e-17 := by norm_num
  have hC : (0:ℝ) ≤ (8.001*(1.001/4096)*(5.7+12.3)*((5.7/4)^20/2432902008176640000)) := by norm_num
  rcases key with h | h
  · exact fin 3 1 hw₀ hC hβ (Tt_le (a:=5.7) (by norm_num) hD (by norm_num)) hw ho h hc
  · exact fin 3 1 hw₀ hC hβ (Tt_le (a:=5.7) (by norm_num) hD (by norm_num)) hw hv h hc
theorem qet {w β M D ρ d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) (hg : 1100/135 ≤ D+ρ)
    (ho : 0.187*(β*exp (-(D^2/2+0.2701*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+0))) ≤ M) : w*(β*Tt (1.001/24) 0.2701 D) ≤ 1.283e-17*M := by
  have key : 0.5-(d-1)^2/2+Xt 5.5 0.2701 D+(D^2/2+0.2701*D) ≤ (17:ℕ)/32-(6:ℕ) ∨ 0.5-(d-1)^2/2+Xt 5.5 0.2701 D+(ρ^2/2+0.2701*ρ+0) ≤ (17:ℕ)/32-(6:ℕ) := by
    by_contra h; push_neg at h; obtain ⟨a,b⟩ := h
    have hr : ρ^2 ≤ (d+0.2701)^2 := pow_le_pow_left₀ h₀ h₁ 2
    unfold Xt at a b; push_cast at a b; ring_nf at a b
    linarith [sq_nonneg (D-5.5182),sq_nonneg (D-5.5382),sq_nonneg (d-5.1542),sq_nonneg (d-5.1742)]
  have hc : (2.13343:ℝ)*(8.001*(1.001/24)*(5.5+12.3)*((5.5/4)^20/2432902008176640000))*(1.0317435^17*0.36788^6) ≤ 1.283e-17 := by norm_num
  have hC : (0:ℝ) ≤ (8.001*(1.001/24)*(5.5+12.3)*((5.5/4)^20/2432902008176640000)) := by norm_num
  rcases key with h | h
  · exact fin 17 6 hw₀ hC hβ (Tt_le (a:=5.5) (by norm_num) hD (by norm_num)) hw ho h hc
  · exact fin 17 6 hw₀ hC hβ (Tt_le (a:=5.5) (by norm_num) hD (by norm_num)) hw hv h hc
theorem own1 {w β M D d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₁ : D ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (ho : 0.187*(β*exp (-(D^2/2+0.2701*D))) ≤ M) : w*(β*T1 D) ≤ 4.595e-17*M := by
  have key : 0.5-(d-1)^2/2+X1 2.1 D+(D^2/2+0.2701*D) ≤ (40:ℕ)/32-(0:ℕ) := by
    unfold X1; push_cast; ring_nf
    linarith [sq_nonneg (d-1.8057),sq_nonneg (d-1.8257)]
  have hc : (2.13343:ℝ)*(c1*((2.1+12.69)*(0.21875*(2.1+2.2858))))*(1.0317435^40*0.36788^0) ≤ 4.595e-17 := by unfold c1; norm_num
  have hC : (0:ℝ) ≤ (c1*((2.1+12.69)*(0.21875*(2.1+2.2858)))) := by unfold c1; norm_num
  exact fin 40 0 hw₀ hC hβ (T1_le (a:=2.1) (by norm_num) hD) hw ho key hc
theorem own9 {w β M D d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₁ : D ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (ho : 0.187*(β*exp (-(D^2/2+0.2701*D))) ≤ M) : w*(β*T9 D) ≤ 4.041e-19*M := by
  have key : 0.5-(d-1)^2/2+X9 3.9 D+(D^2/2+0.2701*D) ≤ (11:ℕ)/32-(2:ℕ) := by
    unfold X9; push_cast; ring_nf
    linarith [sq_nonneg (d-3.6932),sq_nonneg (d-3.7132)]
  have hc : (2.13343:ℝ)*(c9*(3.9+12)*((3.9/4)^9/362880))*(1.0317435^11*0.36788^2) ≤ 4.041e-19 := by unfold c9; norm_num
  have hC : (0:ℝ) ≤ (c9*(3.9+12)*((3.9/4)^9/362880)) := by unfold c9; norm_num
  exact fin 11 2 hw₀ hC hβ (T9_le (a:=3.9) (by norm_num) hD) hw ho key hc
theorem own8 {w β M D d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₁ : D ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (ho : 0.187*(β*exp (-(D^2/2+0.2701*D))) ≤ M) : w*(β*T8 D) ≤ 6.513e-20*M := by
  have key : 0.5-(d-1)^2/2+X8 3.8 D+(D^2/2+0.2701*D) ≤ (21:ℕ)/32-(2:ℕ) := by
    unfold X8; push_cast; ring_nf
    linarith [sq_nonneg (d-3.4487),sq_nonneg (d-3.4687)]
  have hc : (2.13343:ℝ)*(c9/4*((3.8/4)^8/40320))*(1.0317435^21*0.36788^2) ≤ 6.513e-20 := by unfold c9; norm_num
  have hC : (0:ℝ) ≤ (c9/4*((3.8/4)^8/40320)) := by unfold c9; norm_num
  exact fin 21 2 hw₀ hC hβ (T8_le (a:=3.8) (by norm_num) hD) hw ho key hc
theorem ownt {w β M D d : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₁ : D ≤ d+0.2701) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (ho : 0.187*(β*exp (-(D^2/2+0.2701*D))) ≤ M) : w*(β*Tt (1.001/24) 0.2701 D) ≤ 1.283e-17*M := by
  have key : 0.5-(d-1)^2/2+Xt 5.5 0.2701 D+(D^2/2+0.2701*D) ≤ (17:ℕ)/32-(6:ℕ) := by
    unfold Xt; push_cast; ring_nf
    linarith [sq_nonneg (d-5.2227),sq_nonneg (d-5.2427)]
  have hc : (2.13343:ℝ)*(8.001*(1.001/24)*(5.5+12.3)*((5.5/4)^20/2432902008176640000))*(1.0317435^17*0.36788^6) ≤ 1.283e-17 := by norm_num
  have hC : (0:ℝ) ≤ (8.001*(1.001/24)*(5.5+12.3)*((5.5/4)^20/2432902008176640000)) := by norm_num
  exact fin 17 6 hw₀ hC hβ (Tt_le (a:=5.5) (by norm_num) hD (by norm_num)) hw ho key hc
theorem far1 {w β M D Δ F : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ Δ) (h₁ : Δ+6.518 ≤ D) (hw : w ≤ 0.39895*exp 0.5)
    (hF : F-D^2/2 ≤ -3.2592*(D+Δ)+0.2701*Δ+8.3178) (ho : 0.187*(β*exp (-F)) ≤ M) : w*(β*T1 D) ≤ 7.076e-22*M := by
  have key : 0.5+X1 6.1 D+F ≤ (9:ℕ)/32-(11:ℕ) := by
    unfold X1; push_cast; ring_nf at hF ⊢
    linarith
  have hc : (2.13343:ℝ)*(c1*((6.1+12.69)*(0.21875*(6.1+2.2858))))*(1.0317435^9*0.36788^11) ≤ 7.076e-22 := by unfold c1; norm_num
  have hC : (0:ℝ) ≤ (c1*((6.1+12.69)*(0.21875*(6.1+2.2858)))) := by unfold c1; norm_num
  exact fin 9 11 hw₀ hC hβ (T1_le (a:=6.1) (by norm_num) hD) hw ho key hc
theorem far9 {w β M D Δ F : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ Δ) (h₁ : Δ+6.518 ≤ D) (hw : w ≤ 0.39895*exp 0.5)
    (hF : F-D^2/2 ≤ -3.2592*(D+Δ)+0.2701*Δ+8.3178) (ho : 0.187*(β*exp (-F)) ≤ M) : w*(β*T9 D) ≤ 1.519e-21*M := by
  have key : 0.5+X9 6.4 D+F ≤ (5:ℕ)/32-(12:ℕ) := by
    unfold X9; push_cast; ring_nf at hF ⊢
    linarith
  have hc : (2.13343:ℝ)*(c9*(6.4+12)*((6.4/4)^9/362880))*(1.0317435^5*0.36788^12) ≤ 1.519e-21 := by unfold c9; norm_num
  have hC : (0:ℝ) ≤ (c9*(6.4+12)*((6.4/4)^9/362880)) := by unfold c9; norm_num
  exact fin 5 12 hw₀ hC hβ (T9_le (a:=6.4) (by norm_num) hD) hw ho key hc
theorem far8 {w β M D Δ F : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ Δ) (h₁ : Δ+6.518 ≤ D) (hw : w ≤ 0.39895*exp 0.5)
    (hF : F-D^2/2 ≤ -3.2592*(D+Δ)+0.2701*Δ+8.3178) (ho : 0.187*(β*exp (-F)) ≤ M) : w*(β*T8 D) ≤ 1.305e-22*M := by
  have key : 0.5+X8 6.7 D+F ≤ (29:ℕ)/32-(13:ℕ) := by
    unfold X8; push_cast; ring_nf at hF ⊢
    linarith
  have hc : (2.13343:ℝ)*(c9/4*((6.7/4)^8/40320))*(1.0317435^29*0.36788^13) ≤ 1.305e-22 := by unfold c9; norm_num
  have hC : (0:ℝ) ≤ (c9/4*((6.7/4)^8/40320)) := by unfold c9; norm_num
  exact fin 29 13 hw₀ hC hβ (T8_le (a:=6.7) (by norm_num) hD) hw ho key hc
theorem fart {w β M D Δ F : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ Δ) (h₁ : Δ+6.518 ≤ D) (hw : w ≤ 0.39895*exp 0.5)
    (hF : F-D^2/2 ≤ -3.2592*(D+Δ)+0.2701*Δ+8.3178) (ho : 0.187*(β*exp (-F)) ≤ M) : w*(β*Tt (1.001/24) 0.2701 D) ≤ 2.341e-18*M := by
  have key : 0.5+Xt 6.9 0.2701 D+F ≤ (7:ℕ)/32-(12:ℕ) := by
    unfold Xt; push_cast; ring_nf at hF ⊢
    linarith
  have hc : (2.13343:ℝ)*(8.001*(1.001/24)*(6.9+12.3)*((6.9/4)^20/2432902008176640000))*(1.0317435^7*0.36788^12) ≤ 2.341e-18 := by norm_num
  have hC : (0:ℝ) ≤ (8.001*(1.001/24)*(6.9+12.3)*((6.9/4)^20/2432902008176640000)) := by norm_num
  exact fin 7 12 hw₀ hC hβ (Tt_le (a:=6.9) (by norm_num) hD (by norm_num)) hw ho key hc
end PanPlan
end
