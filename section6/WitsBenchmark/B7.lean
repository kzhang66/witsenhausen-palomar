/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.B6

@[expose] public section

/-! Lane B, part 7: the budget of a cell according to its position. `w` is the weight of a signal at distance `d`, `β` the scale of the cell, `D` its distance,
`ρ` the distance of the nearest centre, `Δ` the distance of the neighbour, `M` the mass. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan
open Real

def Kk (τ S Λ D : ℝ) : ℝ := T1 D+T9 D+T8 D+Tt τ S D+Tb Λ D
theorem Kk_mono {τ τ' S S' Λ Λ' D : ℝ} (hD : 0 ≤ D) (h₀ : 0 ≤ τ) (h₁ : τ ≤ τ') (h₂ : S ≤ S') (h₃ : Λ ≤ Λ') : Kk τ S Λ D ≤ Kk τ' S' Λ' D := by
  have hτ : 0 ≤ τ' := h₀.trans h₁
  have : S*D ≤ S'*D := mul_le_mul_of_nonneg_right h₂ hD
  unfold Kk Tt Tb; gcongr

variable {w β M D ρ d Δ F : ℝ}
theorem w_half (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) : w ≤ 0.39895*exp 0.5 :=
  hw.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [sq_nonneg (d-1)])) (by norm_num))
theorem w_rho {R : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (h₂ : ρ ≤ R) (h₃ : 1.3 ≤ R) : 0.5-(d-1)^2/2+(ρ^2/2+0.2701*ρ) ≤ 1.5402*R-0.3065 := by
  rcases le_total 1.2701 ρ with h | h
  · have : (ρ-1.2701)^2 ≤ (d-1)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  · nlinarith [sq_nonneg (d-1)]
theorem Tb_fin {W Λ c R : ℝ} (n : ℕ) (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) (hD : D ≤ R) (hw : w ≤ 0.39895*exp W) (hM : 0.187*(β*exp (-F)) ≤ M)
    (h : W+F ≤ n/32) (hc : 2.13343*(8.002*Λ*3e-28*(R+12.25))*(1.0317435^n*0.36788^0) ≤ c) : w*(β*Tb Λ D) ≤ c*M := by
  refine fin n 0 hw₀ (by positivity) hβ (E:=0) (T:=Tb Λ D) ?_ hw hM (by push_cast; linarith) hc
  rw [exp_zero,mul_one]; unfold Tb; gcongr
theorem add5 {a b c e f M : ℝ} {x₁ x₂ x₃ x₄ x₅ y : ℝ} (h₁ : w*(β*a) ≤ x₁*M) (h₂ : w*(β*b) ≤ x₂*M) (h₃ : w*(β*c) ≤ x₃*M) (h₄ : w*(β*e) ≤ x₄*M) (h₅ : w*(β*f) ≤ x₅*M)
    (hM : 0 ≤ M) (h : x₁+x₂+x₃+x₄+x₅ ≤ y) : w*(β*(a+b+c+e+f)) ≤ y*M := by
  have := mul_le_mul_of_nonneg_right h hM
  linarith
theorem weaker {F' : ℝ} (hβ : 0 ≤ β) (hM : 0.187*(β*exp (-F)) ≤ M) (h : F ≤ F') : 0.187*(β*exp (-F')) ≤ M :=
  le_trans (by have := exp_le_exp.mpr (neg_le_neg h); gcongr) hM

set_option exponentiation.threshold 2000   -- 4.36: norm_num leaves rational powers with an exponent above 256 as they are
/-- the nearest cell -/
theorem cell_p (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₁ : D ≤ d+0.2701) (h₂ : D ≤ 10.1) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (ho : 0.187*(β*exp (-(D^2/2+0.2701*D))) ≤ M) : w*(β*Kk (1.001/24) 0.2701 4.7 D) ≤ 6.6e-17*M := by
  have hM : 0 ≤ M := le_trans (by positivity) ho
  refine add5 (own1 hw₀ hβ hD h₁ hw ho) (own9 hw₀ hβ hD h₁ hw ho) (own8 hw₀ hβ hD h₁ hw ho) (ownt hw₀ hβ hD h₁ hw ho)
    (Tb_fin (c:=2.6e-18) (R:=10.1) 489 hw₀ hβ (by norm_num) (by norm_num) h₂ hw ho ?_ (by norm_num)) hM (by norm_num)
  have := w_rho (R:=10.1) hD h₁ h₂ (by norm_num)
  push_cast; linarith
/-- the second cell when the nearest one is an end -/
theorem cell_qE (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (h₂ : D ≤ 8.9) (h₃ : ρ ≤ 4.46) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (hg : 1100/135 ≤ D+ρ) (ho : 0.187*(β*exp (-(D^2/2+0.2001*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+13.8629438))) ≤ M) :
    w*(β*Kk (1.001/4096) 0.2001 1.001 D) ≤ 1.2775e-15*M := by
  have hM : 0 ≤ M := le_trans (by positivity) ho
  refine add5 (qE1 hw₀ hβ hD h₀ h₁ hw hg ho hv) (qE9 hw₀ hβ hD h₀ h₁ hw hg ho hv) (qE8 hw₀ hβ hD h₀ h₁ hw hg ho hv) (qEt hw₀ hβ hD h₀ h₁ hw hg ho hv)
    (Tb_fin (c:=8.2e-17) (R:=8.9) 654 hw₀ hβ (by norm_num) (by norm_num) h₂ hw hv ?_ (by norm_num)) hM (by norm_num)
  have := w_rho (R:=4.46) h₀ h₁ h₃ (by norm_num)
  push_cast; linarith
/-- the second cell when the nearest one is an inner cell -/
theorem cell_qI (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (h₂ : D ≤ 8.9) (h₃ : ρ ≤ 4.46) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (hg : 880/135 ≤ D+ρ) (ho : 0.187*(β*exp (-(D^2/2+0.2001*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+8.3177663))) ≤ M) :
    w*(β*Kk (1.001/4096) 0.2001 1.001 D) ≤ 3.5e-16*M := by
  have hM : 0 ≤ M := le_trans (by positivity) ho
  have ho' : 0.187*(β*exp (-(D^2/2+0.2701*D))) ≤ M := weaker hβ ho (by linarith)
  refine add5 (qI1 hw₀ hβ hD h₀ h₁ hw hg ho' hv) (qI9 hw₀ hβ hD h₀ h₁ hw hg ho' hv) (qI8 hw₀ hβ hD h₀ h₁ hw hg ho' hv) (qIt hw₀ hβ hD h₀ h₁ hw hg ho hv)
    (Tb_fin (c:=2e-18) (R:=8.9) 477 hw₀ hβ (by norm_num) (by norm_num) h₂ hw hv ?_ (by norm_num)) hM (by norm_num)
  have := w_rho (R:=4.46) h₀ h₁ h₃ (by norm_num)
  push_cast; linarith
/-- the second cell is an end -/
theorem cell_qe (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hD : 0 ≤ D) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (h₂ : D ≤ 8.9) (h₃ : ρ ≤ 4.46) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (hg : 1100/135 ≤ D+ρ) (ho : 0.187*(β*exp (-(D^2/2+0.2701*D))) ≤ M) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+0))) ≤ M) :
    w*(β*Kk (1.001/24) 0.2701 4.7 D) ≤ 3.5e-16*M := by
  have hM : 0 ≤ M := le_trans (by positivity) ho
  have hv' : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+8.3177663))) ≤ M := weaker hβ hv (by linarith)
  have hg' : 880/135 ≤ D+ρ := le_trans (by norm_num) hg
  refine add5 (qI1 hw₀ hβ hD h₀ h₁ hw hg' ho hv') (qI9 hw₀ hβ hD h₀ h₁ hw hg' ho hv') (qI8 hw₀ hβ hD h₀ h₁ hw hg' ho hv') (qet hw₀ hβ hD h₀ h₁ hw hg ho hv)
    (Tb_fin (c:=2e-18) (R:=8.9) 477 hw₀ hβ (by norm_num) (by norm_num) h₂ hw hv' ?_ (by norm_num)) hM (by norm_num)
  have := w_rho (R:=4.46) h₀ h₁ h₃ (by norm_num)
  push_cast; linarith

/-- a cell next to its neighbour: the distance of the neighbour and the ratio of the scales -/
def Step (Δ D L : ℝ) : Prop := (Δ+880/135 ≤ D ∧ L ≤ 8.3177663) ∨ (Δ+1100/135 ≤ D ∧ L ≤ 13.8629438)
theorem Step.far {Δ D L : ℝ} (h : Step Δ D L) (h₀ : 0 ≤ Δ) : Δ+6.518 ≤ D ∧ Δ^2/2+0.2701*Δ+L-D^2/2 ≤ -3.2592*(D+Δ)+0.2701*Δ+8.3178 := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · refine ⟨by linarith,?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ D+Δ by linarith)]
  · refine ⟨by linarith,?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ D+Δ by linarith)]
/-- a cell behind its neighbour; `c` is the budget of its absolute error -/
theorem cell_far {L Λ c : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (h₀ : 0 ≤ Δ) (hs : Step Δ D L) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (ho : 0.187*(β*exp (-(Δ^2/2+0.2701*Δ+L))) ≤ M) (hb : w*(β*Tb Λ D) ≤ c*M) : w*(β*Kk (1.001/24) 0.2701 Λ D) ≤ (c+2.5e-18)*M := by
  have hM : 0 ≤ M := le_trans (by positivity) ho
  obtain ⟨a,b⟩ := hs.far h₀
  have hD : 0 ≤ D := by linarith
  have hw := w_half hw
  exact add5 (far1 hw₀ hβ hD h₀ a hw b ho) (far9 hw₀ hβ hD h₀ a hw b ho) (far8 hw₀ hβ hD h₀ a hw b ho) (fart hw₀ hβ hD h₀ a hw b ho) hb hM (by linarith)
/-- behind the nearest cell -/
theorem back_p {L : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (h₂ : D ≤ 11.86) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (hL : (ρ ≤ 4.46 ∧ L ≤ 8.3177663) ∨ (ρ ≤ 3.72 ∧ L ≤ 13.8629438)) (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+L))) ≤ M) : w*(β*Tb 4.7 D) ≤ 1.6e-16*M := by
  refine Tb_fin (R:=11.86) 618 hw₀ hβ (by norm_num) (by norm_num) h₂ hw hv ?_ (by norm_num)
  rcases hL with ⟨a,b⟩ | ⟨a,b⟩
  · have := w_rho (R:=4.46) h₀ h₁ a (by norm_num)
    push_cast; linarith
  · have := w_rho (R:=3.72) h₀ h₁ a (by norm_num)
    push_cast; linarith
/-- behind the second cell, nearest cell inside -/
theorem back_qI (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (h₂ : D ≤ 11.86) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) (hΔ₀ : 0 ≤ Δ) (hΔ : Δ ≤ 5.342)
    (hv : 0.187*(β*exp (-(ρ^2/2+0.2701*ρ+16.6355326))) ≤ M) (ho : 0.187*(β*exp (-(Δ^2/2+0.2001*Δ+8.3177663))) ≤ M) : w*(β*Tb 1.001 D) ≤ 3.8e-16*M := by
  rcases le_total ρ 3.52 with h | h
  · refine Tb_fin (R:=11.86) 697 hw₀ hβ (by norm_num) (by norm_num) h₂ hw hv ?_ (by norm_num)
    have := w_rho (R:=3.52) h₀ h₁ h (by norm_num)
    push_cast; linarith
  · refine Tb_fin (R:=11.86) 697 hw₀ hβ (by norm_num) (by norm_num) h₂ hw ho ?_ (by norm_num)
    have : (2.2499:ℝ)^2 ≤ (d-1)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    push_cast; nlinarith
/-- behind the second cell, nearest cell an end -/
theorem back_qE {L Λ : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (h₀ : 3.76 ≤ ρ) (h₁ : ρ ≤ d+0.2701) (h₂ : D ≤ 11.86) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) (hΔ₀ : 0 ≤ Δ) (hΔ : Δ ≤ 5.13)
    (hL : (Λ = 1.001 ∧ L ≤ 8.3177663) ∨ (Λ = 4.7 ∧ L ≤ 0)) (ho : 0.187*(β*exp (-(Δ^2/2+0.2001*Δ+L))) ≤ M) : w*(β*Tb Λ D) ≤ 6e-17*M := by
  have h₃ : (2.4899:ℝ)^2 ≤ (d-1)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  rcases hL with ⟨rfl,a⟩ | ⟨rfl,a⟩
  · refine Tb_fin (R:=11.86) 638 hw₀ hβ (by norm_num) (by norm_num) h₂ hw ho ?_ (by norm_num)
    push_cast; nlinarith
  · refine Tb_fin (R:=11.86) 480 hw₀ hβ (by norm_num) (by norm_num) h₂ hw ho ?_ (by norm_num)
    push_cast; nlinarith

/-! ### Omitted cells -/
theorem To_fin {W S c : ℝ} (k : ℕ) (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (hw : w ≤ 0.39895*exp W) (hM : 0.187*(β*exp (-F)) ≤ M) (h : W+Xo S D+F ≤ -k)
    (hc : 2.13343*(8.001*24.3)*(1.0317435^0*0.36788^k) ≤ c) : w*(β*To S D) ≤ c*M :=
  fin 0 k hw₀ (by norm_num) hβ To_le hw hM (by push_cast; linarith) hc
/-- next to its neighbour -/
theorem omit_next {L : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (h₀ : 0 ≤ Δ) (hs : Step Δ D L) (hD : 11.85 ≤ D) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (ho : 0.187*(β*exp (-(Δ^2/2+0.2701*Δ+L))) ≤ M) : w*(β*To 0.2701 D) ≤ 2.5e-16*M := by
  refine To_fin 42 hw₀ hβ (w_half hw) ho ?_ (by norm_num)
  have e : Xo 0.2701 D = (D-12)/24.3+0.2701*D-D^2/2 := rfl
  rw [e]; push_cast
  rcases hs with ⟨a,b⟩ | ⟨a,b⟩
  · have q : Δ^2 ≤ (D-880/135)^2 := pow_le_pow_left₀ h₀ (by linarith) 2
    ring_nf at q ⊢; linarith
  · have q : Δ^2 ≤ (D-1100/135)^2 := pow_le_pow_left₀ h₀ (by linarith) 2
    ring_nf at q ⊢; linarith
/-- the same with the better bounds of inner cells -/
theorem omit_in (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (h₀ : 0 ≤ Δ) (hs : Δ+880/135 ≤ D) (hD : 11.85 ≤ D) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (ho : 0.187*(β*exp (-(Δ^2/2+0.2001*Δ+8.3177663))) ≤ M) : w*(β*To 0.2001 D) ≤ 9.2e-17*M := by
  refine To_fin 43 hw₀ hβ (w_half hw) ho ?_ (by norm_num)
  have e : Xo 0.2001 D = (D-12)/24.3+0.2001*D-D^2/2 := rfl
  rw [e]; push_cast
  have q : Δ^2 ≤ (D-880/135)^2 := pow_le_pow_left₀ h₀ (by linarith) 2
  ring_nf at q ⊢; linarith
theorem omit_end (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (h₀ : 0 ≤ Δ) (hs : Δ+880/135 ≤ D) (hD : 11.85 ≤ D) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (ho : 0.187*(β*exp (-(Δ^2/2+0.2701*Δ+0))) ≤ M) : w*(β*To 0.2701 D) ≤ 9.2e-17*M := by
  refine To_fin 43 hw₀ hβ (w_half hw) ho ?_ (by norm_num)
  have e : Xo 0.2701 D = (D-12)/24.3+0.2701*D-D^2/2 := rfl
  rw [e]; push_cast
  have q : Δ^2 ≤ (D-880/135)^2 := pow_le_pow_left₀ h₀ (by linarith) 2
  ring_nf at q ⊢; linarith
/-- at least two cells behind -/
theorem omit_far {L : ℝ} (hw₀ : 0 ≤ w) (hβ : 0 ≤ β) (h₀ : 0 ≤ Δ) (hs : Δ+1760/135 ≤ D) (hL : L ≤ 33.28) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2))
    (ho : 0.187*(β*exp (-(Δ^2/2+0.2701*Δ+L))) ≤ M) : w*(β*To 0.2701 D) ≤ 1.8e-18*M := by
  refine To_fin 47 hw₀ hβ (w_half hw) ho ?_ (by norm_num)
  have e : Xo 0.2701 D = (D-12)/24.3+0.2701*D-D^2/2 := rfl
  rw [e]; push_cast
  have q : Δ^2 ≤ (D-1760/135)^2 := pow_le_pow_left₀ h₀ (by linarith) 2
  ring_nf at q ⊢; linarith
end PanPlan
end
