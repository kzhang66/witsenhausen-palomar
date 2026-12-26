/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EB_M

@[expose] public section

set_option maxHeartbeats 4000000
set_option autoImplicit false
/-! Endpoint matrix, part 3: shares, posterior mean and the bulk derivative of a finite mixture. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
noncomputable section
theorem mean_close {ι : Type} [Fintype ι] [Nonempty ι] {w w' f f' : ι → ℝ} {ε τ ρ A' : ℝ} (hw : ∀ i, 0 < w' i)
    (h : ∀ i, |w i-w' i| ≤ ε*w' i) (h₀ : 0 ≤ ε) (hε : ε < 1) (hf : ∀ i, |f i-f' i| ≤ τ)
    (hA : A' = (∑ i, w' i*f' i)/∑ i, w' i) (hρ : ∀ i, |f' i-A'| ≤ ρ) :
    0 < ∑ i, w' i ∧ |∑ i, w i-∑ i, w' i| ≤ ε*∑ i, w' i ∧ 0 < ∑ i, w i ∧
    |(∑ i, w i*f i)/(∑ i, w i)-A'| ≤ τ+ε*ρ/(1-ε) := by
  have hW : 0 < ∑ i, w' i := sum_pos (fun i _ => hw i) univ_nonempty
  have hd : |∑ i, w i-∑ i, w' i| ≤ ε*∑ i, w' i := by
    rw [← sum_sub_distrib,mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h i)
  have hl : (1-ε)*∑ i, w' i ≤ ∑ i, w i := by linarith [(abs_le.mp hd).1]
  have hs : 0 < ∑ i, w i := lt_of_lt_of_le (mul_pos (by linarith) hW) hl
  have hwi (i : ι) : 0 ≤ w i := by nlinarith [(abs_le.mp (h i)).1,hw i]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hρ i₀)
  refine ⟨hW,hd,hs,?_⟩
  have hz : ∑ i, w' i*(f' i-A') = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    rw [hA,mul_div_cancel₀ _ hW.ne',sub_self]
  have he : (∑ i, w i*f i)/(∑ i, w i)-A' = (∑ i, w i*(f i-f' i)+∑ i, (w i-w' i)*(f' i-A'))/∑ i, w i := by
    rw [eq_div_iff hs.ne',sub_mul,div_mul_cancel₀ _ hs.ne']
    have : ∑ i, (w i-w' i)*(f' i-A') = ∑ i, w i*f' i-A'*∑ i, w i := by
      have e : ∑ i, (w i-w' i)*(f' i-A') = ∑ i, w i*f' i-A'*∑ i, w i-∑ i, w' i*(f' i-A') := by
        rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
      rw [e,hz,sub_zero]
    rw [this]; simp only [mul_sub,sum_sub_distrib]; ring
  rw [he,abs_div,abs_of_pos hs,div_le_iff₀ hs]
  have h₁ : |∑ i, w i*(f i-f' i)| ≤ τ*∑ i, w i := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul,abs_of_nonneg (hwi i),mul_comm]; exact mul_le_mul_of_nonneg_right (hf i) (hwi i)
  have h₂ : |∑ i, (w i-w' i)*(f' i-A')| ≤ ε*ρ*∑ i, w' i := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul,mul_right_comm]; exact mul_le_mul (h i) (hρ i) (abs_nonneg _) (mul_nonneg h₀ (hw i).le)
  have h₃ : ε*ρ*∑ i, w' i ≤ ε*ρ/(1-ε)*∑ i, w i := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg h₀ hρ0]
  refine (abs_add_le _ _).trans ?_
  linarith
/-- unnormalised Gaussian -/
def gg (t : ℝ) : ℝ := Real.exp (-(t^2/2))
theorem gg_pos (t : ℝ) : 0 < gg t := Real.exp_pos _
theorem gg_shift (x d : ℝ) : gg (x-d) = gg x*Real.exp (x*d-d^2/2) := by
  unfold gg; rw [← Real.exp_add]; congr 1; ring
section mix
variable (m u : Fin 13 → Fin 48 → ℝ) (C : Fin 13 → ℝ) (y : ℝ)
def Wt (c : Fin 13) : ℝ := ∑ j, m c j*gg (y-u c j)
def Dt : ℝ := ∑ c, Wt m u y c
def Mu : ℝ := (∑ c, ∑ j, m c j*gg (y-u c j)*u c j)/Dt m u y
def Sh (c : Fin 13) : ℝ := Wt m u y c/Dt m u y
def Am (c : Fin 13) : ℝ := (∑ j, m c j*gg (y-u c j)*(u c j-C c))/Wt m u y c
def Bm (c : Fin 13) : ℝ := (∑ j, m c j*gg (y-u c j)*(u c j-C c)^2)/Wt m u y c
def Nu (c : Fin 13) : ℝ := C c-Mu m u y
/-- bulk derivative of cell c over the density -/
def Jt (c : Fin 13) : ℝ := (∑ j, m c j*(gg (y-u c j)*(1+(u c j-Mu m u y)*(y-u c j))))/Dt m u y
variable {m u y}
variable (hm : ∀ c j, 0 < m c j)
include hm
theorem Wt_pos (c : Fin 13) : 0 < Wt m u y c := sum_pos (fun j _ => mul_pos (hm c j) (gg_pos _)) univ_nonempty
theorem Dt_pos : 0 < Dt m u y := sum_pos (fun c _ => Wt_pos hm c) univ_nonempty
theorem Sh_pos (c : Fin 13) : 0 < Sh m u y c := div_pos (Wt_pos hm c) (Dt_pos hm)
theorem Sh_sum : ∑ c, Sh m u y c = 1 := by
  unfold Sh; rw [← sum_div]; exact div_self (Dt_pos hm).ne'
theorem Nu_eq (l : Fin 13) : Nu m u C y l = -∑ c, Sh m u y c*(C c-C l+Am m u C y c) := by
  have hD := (Dt_pos (u:=u) (y:=y) hm).ne'
  have h (c : Fin 13) : Sh m u y c*(C c-C l+Am m u C y c) = (∑ j, m c j*gg (y-u c j)*u c j)/Dt m u y-C l*Sh m u y c := by
    have hW := (Wt_pos (u:=u) (y:=y) hm c).ne'
    have : ∑ j, m c j*gg (y-u c j)*(u c j-C c) = ∑ j, m c j*gg (y-u c j)*u c j-C c*Wt m u y c := by
      unfold Wt; rw [mul_sum,← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
    unfold Sh Am; rw [this]; field_simp; (try ring)
  rw [sum_congr rfl fun c _ => h c,sum_sub_distrib,← mul_sum,Sh_sum hm,← sum_div]
  unfold Nu Mu; ring
theorem Jt_eq (c : Fin 13) : Jt m u y c =
    Sh m u y c*(1+Nu m u C y c*(y-C c)+Am m u C y c*((y-C c)-Nu m u C y c)-Bm m u C y c) := by
  have hD := (Dt_pos (u:=u) (y:=y) hm).ne'
  have hW := (Wt_pos (u:=u) (y:=y) hm c).ne'
  have h : ∑ j, m c j*(gg (y-u c j)*(1+(u c j-Mu m u y)*(y-u c j))) =
      Wt m u y c*(1+Nu m u C y c*(y-C c))+(∑ j, m c j*gg (y-u c j)*(u c j-C c))*((y-C c)-Nu m u C y c)
        -∑ j, m c j*gg (y-u c j)*(u c j-C c)^2 := by
    unfold Wt; rw [sum_mul,sum_mul,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by unfold Nu; ring
  unfold Jt Sh Am Bm; rw [h]; field_simp; (try ring)
theorem edge_eq (c : Fin 13) (e : ℝ) {M : ℝ} (hM : 0 < M) : M*((e-Mu m u y)*gg (y-e))/Dt m u y =
    Sh m u y c*(gg (y-e)*M/Wt m u y c)*(Nu m u C y c+(e-C c)) := by
  have hD := (Dt_pos (u:=u) (y:=y) hm).ne'
  have hW := (Wt_pos (u:=u) (y:=y) hm c).ne'
  unfold Sh Nu; field_simp; (try ring)
end mix
end
end Wits.Gaussian.V14.Red.EP
