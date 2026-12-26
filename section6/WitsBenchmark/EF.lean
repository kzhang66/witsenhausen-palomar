/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EY

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
/-! Endpoint matrix, part 15: bounds far away from a cell. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
noncomputable section
theorem gg_anti {a b : ℝ} (h₀ : 0 ≤ a) (h : a ≤ b) : gg b ≤ gg a := by
  unfold gg; exact Real.exp_le_exp.mpr (by nlinarith)
theorem gg_abs (x : ℝ) : gg |x| = gg x := by unfold gg; rw [sq_abs]
theorem gg_le_one (x : ℝ) : gg x ≤ 1 := by unfold gg; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
/-- powers of two instead of the exponential -/
theorem exp_two {z : ℝ} {k : ℕ} (h : (k:ℝ)*0.69315 ≤ z+5.5451) : Real.exp (-z) ≤ 2^8/2^k := by
  have h₁ := Real.log_two_gt_d9
  have h₂ := Real.log_two_lt_d9
  have h2 : (0:ℝ) < 2 := by norm_num
  have e : (2:ℝ)^8/2^k = Real.exp (8*Real.log 2-k*Real.log 2) := by
    rw [Real.exp_sub,show (8:ℝ)*Real.log 2 = ((8:ℕ):ℝ)*Real.log 2 by norm_num,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log h2]
  rw [e]
  apply Real.exp_le_exp.mpr
  have : (k:ℝ)*Real.log 2 ≤ k*0.69315 := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  linarith
theorem exp_two' {z : ℝ} {k : ℕ} (h : z ≤ (k:ℝ)*0.693145) : Real.exp z ≤ 2^k := by
  have h₁ := Real.log_two_gt_d9
  have h2 : (0:ℝ) < 2 := by norm_num
  have e : (2:ℝ)^k = Real.exp (k*Real.log 2) := by rw [Real.exp_nat_mul,Real.exp_log h2]
  rw [e]
  apply Real.exp_le_exp.mpr
  have : (k:ℝ)*0.693145 ≤ k*Real.log 2 := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  linarith
/-- (1+90 r) exp(-r^2/2) decreases from r = 1 on -/
theorem tail_dec {r t : ℝ} (ht : 1 ≤ t) (h : t ≤ r) : (1+90*r)*gg r ≤ (1+90*t)*gg t := by
  have h₁ : gg r = gg t*Real.exp (-((r^2-t^2)/2)) := by unfold gg; rw [← Real.exp_add]; congr 1; ring
  have h₂ : 1+90*r ≤ (1+90*t)*Real.exp ((r^2-t^2)/2) := by
    have : 1+(r-t) ≤ Real.exp ((r^2-t^2)/2) := by
      have := Real.add_one_le_exp ((r^2-t^2)/2); nlinarith
    calc 1+90*r ≤ (1+90*t)*(1+(r-t)) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by linarith)
  have h₃ : Real.exp ((r^2-t^2)/2)*Real.exp (-((r^2-t^2)/2)) = 1 := by rw [← Real.exp_add]; simp
  rw [h₁]
  calc (1+90*r)*(gg t*Real.exp (-((r^2-t^2)/2))) ≤ (1+90*t)*Real.exp ((r^2-t^2)/2)*(gg t*Real.exp (-((r^2-t^2)/2))) :=
        mul_le_mul_of_nonneg_right h₂ (mul_pos (gg_pos _) (Real.exp_pos _)).le
    _ = (1+90*t)*gg t*(Real.exp ((r^2-t^2)/2)*Real.exp (-((r^2-t^2)/2))) := by ring
    _ = _ := by rw [h₃,mul_one]
section kernels
variable {y μ t t₀ : ℝ}
theorem ker_far (hμ : |t-μ| ≤ 90) (h₀ : 1 ≤ t₀) (h : t₀ ≤ |y-t|) :
    |ker y μ t| ≤ (1+90*t₀)*gg t₀ ∧ |edg y μ t| ≤ (1+90*t₀)*gg t₀ ∧ |slo y μ t| ≤ 90*((1+90*t₀)*gg t₀) := by
  have hd := tail_dec h₀ h
  rw [gg_abs] at hd
  have hg := gg_pos (y-t)
  have hr := abs_nonneg (y-t)
  have hp : |(t-μ)*(y-t)| ≤ 90*|y-t| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hμ hr
  refine ⟨?_,?_,?_⟩
  · refine le_trans ?_ hd
    unfold ker; rw [abs_mul,abs_of_pos hg]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) hg.le
    rw [abs_one]; linarith
  · refine le_trans ?_ hd
    unfold edg; rw [abs_mul,abs_of_pos hg]
    exact mul_le_mul_of_nonneg_right (by linarith) hg.le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by norm_num))
    unfold slo; rw [abs_mul,abs_mul,abs_of_pos hg,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hg.le
    refine mul_le_mul hμ ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by norm_num)
    rw [abs_one,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
theorem ker_near (hμ : |t-μ| ≤ 90) : |ker y μ t| ≤ 91 ∧ |edg y μ t| ≤ 91 := by
  have hg := gg_pos (y-t)
  have hr := abs_nonneg (y-t)
  have h₁ : |y-t| *gg (y-t) ≤ 1 := by
    have h₂ : |y-t| ≤ Real.exp ((y-t)^2/2) := by
      have := Real.add_one_le_exp ((y-t)^2/2); nlinarith [sq_abs (y-t),sq_nonneg (|y-t|-1)]
    have h₃ : Real.exp ((y-t)^2/2)*gg (y-t) = 1 := by unfold gg; rw [← Real.exp_add]; simp
    rw [← h₃]; exact mul_le_mul_of_nonneg_right h₂ hg.le
  have h₄ := gg_le_one (y-t)
  constructor
  · unfold ker; rw [abs_mul,abs_of_pos hg]
    have : |1+(t-μ)*(y-t)| ≤ 1+90*|y-t| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one,abs_mul]; linarith [mul_le_mul_of_nonneg_right hμ hr]
    calc _ ≤ (1+90*|y-t|)*gg (y-t) := mul_le_mul_of_nonneg_right this hg.le
      _ = gg (y-t)+90*(|y-t| *gg (y-t)) := by ring
      _ ≤ _ := by linarith
  · unfold edg; rw [abs_mul,abs_of_pos hg]
    calc _ ≤ 90*1 := mul_le_mul hμ h₄ hg.le (by norm_num)
      _ ≤ _ := by norm_num
end kernels
variable {m u μ d : Fin 13 → Fin 48 → ℝ} {C M σ UL UR : Fin 13 → ℝ} {y : ℝ}
theorem u_near (h : Src m u μ d C M σ) (c : Fin 13) (j : Fin 48) : |u c j-C c| ≤ 0.1375 := by
  have := abs_add_le (u c j-C c-d c j) (d c j)
  rw [sub_add_cancel] at this
  linarith [h.dd c j,h.du c j]
theorem Mu_hull (h : Src m u μ d C M σ) : |Mu m u y| ≤ 44.8875 := by
  have hD := Dt_pos (u:=u) (y:=y) h.m0
  unfold Mu; rw [abs_div,abs_of_pos hD,div_le_iff₀ hD]
  unfold Dt Wt
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have hp := mul_pos (h.m0 c j) (gg_pos (y-u c j))
  rw [abs_mul,abs_of_pos hp,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hp.le
  have := abs_add_le (u c j-C c) (C c)
  rw [sub_add_cancel] at this
  linarith [h.hull c,u_near h c j]
theorem to_mu (h : Src m u μ d C M σ) {c : Fin 13} {t : ℝ} (ht : |t-C c| ≤ 0.1375) : |t-Mu m u y| ≤ 90 := by
  have h₁ := abs_add_le (t-C c) (C c)
  rw [sub_add_cancel] at h₁
  have := abs_sub t (Mu m u y)
  linarith [h.hull c,Mu_hull (y:=y) h]
section weights
variable (h : Src m u μ d C M σ) (hμ : ∀ c, |∑ j, μ c j-1| ≤ 1/10^6)
include h hμ
theorem Wt_le {c : Fin 13} {a : ℝ} (ha : 0 ≤ a) (hy : a+0.1375 ≤ |y-C c|) : Wt m u y c ≤ 1.0048*M c*gg a := by
  have hM := h.M0 c
  have h₁ : Wt m u y c ≤ ∑ j, 1.00471*M c*gg a*μ c j := by
    unfold Wt
    refine sum_le_sum fun j _ => ?_
    have hg : gg (y-u c j) ≤ gg a := by
      rw [← gg_abs]; refine gg_anti ha ?_
      have := abs_sub_abs_le_abs_sub (y-C c) (u c j-C c)
      rw [show y-C c-(u c j-C c) = y-u c j by ring] at this
      linarith [u_near h c j]
    have hm : m c j ≤ 1.00471*(M c*μ c j) := by have := (abs_le.mp (h.dm c j)).2; linarith
    have hp := mul_pos hM (h.μ0 c j)
    calc _ ≤ 1.00471*(M c*μ c j)*gg a := mul_le_mul hm hg (gg_pos _).le (by positivity)
      _ = _ := by ring
  rw [← mul_sum] at h₁
  refine h₁.trans ?_
  have hs := (abs_le.mp (hμ c)).2
  have hG := gg_pos a
  have hp : 0 < M c*gg a := mul_pos hM hG
  nlinarith
theorem Wt_ge {c : Fin 13} {b : ℝ} (hy : |y-C c|+0.1375 ≤ b) : 0.9952*M c*gg b ≤ Wt m u y c := by
  have hM := h.M0 c
  have h₁ : ∑ j, 0.99529*M c*gg b*μ c j ≤ Wt m u y c := by
    unfold Wt
    refine sum_le_sum fun j _ => ?_
    have hg : gg b ≤ gg (y-u c j) := by
      rw [← gg_abs (y-u c j)]; refine gg_anti (abs_nonneg _) ?_
      have := abs_sub (y-C c) (u c j-C c)
      rw [show y-C c-(u c j-C c) = y-u c j by ring] at this
      linarith [u_near h c j]
    have hm : 0.99529*(M c*μ c j) ≤ m c j := by have := (abs_le.mp (h.dm c j)).1; linarith
    calc 0.99529*M c*gg b*μ c j = 0.99529*(M c*μ c j)*gg b := by ring
      _ ≤ _ := mul_le_mul hm hg (gg_pos _).le (h.m0 c j).le
  rw [← mul_sum] at h₁
  refine le_trans ?_ h₁
  have hs := (abs_le.mp (hμ c)).1
  have hG := gg_pos b
  have hp : 0 < M c*gg b := mul_pos hM hG
  nlinarith
/-- share of a far cell, and the same bound for its edges -/
theorem share_far {c q : Fin 13} {a b E : ℝ} (ha : 0 ≤ a) (hy : a+0.1375 ≤ |y-C c|) (hb : |y-C q|+0.1375 ≤ b) (hE : Real.exp (-((a^2-b^2)/2)) ≤ E) :
    Sh m u y c ≤ 1.02*(M c/M q)*E ∧ ∀ e, |e-C c| ≤ 0.1375 → M c*gg (y-e)/Dt m u y ≤ 1.02*(M c/M q)*E := by
  have hMc := h.M0 c
  have hMq := h.M0 q
  have h₁ := Wt_le h hμ ha hy
  have h₂ := Wt_ge h hμ hb
  have hD : Wt m u y q ≤ Dt m u y := by
    unfold Dt; exact single_le_sum (f:=fun c => Wt m u y c) (fun c _ => (Wt_pos h.m0 c).le) (mem_univ q)
  have hD0 := Dt_pos (u:=u) (y:=y) h.m0
  have hgb := gg_pos b
  have hga := gg_pos a
  have e : gg a = gg b*Real.exp (-((a^2-b^2)/2)) := by unfold gg; rw [← Real.exp_add]; congr 1; ring
  have key : 1.0048*M c*gg a ≤ 1.02*(M c/M q)*E*Dt m u y := by
    have hE0 : 0 < E := (Real.exp_pos _).trans_le hE
    calc 1.0048*M c*gg a = 1.0048*M c*(gg b*Real.exp (-((a^2-b^2)/2))) := by rw [e]
      _ ≤ 1.0048*M c*(gg b*E) := by gcongr
      _ ≤ 1.02*(M c/M q)*E*(0.9952*M q*gg b) := by
        rw [show 1.02*(M c/M q)*E*(0.9952*M q*gg b) = 1.02*0.9952*M c*(gg b*E) by field_simp; (try ring)]
        have : 0 < M c*(gg b*E) := by positivity
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (h₂.trans hD) (by positivity)
  constructor
  · unfold Sh; rw [div_le_iff₀ hD0]; exact h₁.trans key
  · intro t ht
    rw [div_le_iff₀ hD0]
    refine le_trans ?_ key
    have : gg (y-t) ≤ gg a := by
      rw [← gg_abs]; refine gg_anti ha ?_
      have := abs_sub_abs_le_abs_sub (y-C c) (t-C c)
      rw [show y-C c-(t-C c) = y-t by ring] at this
      linarith
    nlinarith [mul_le_mul_of_nonneg_left this hMc.le,mul_pos hMc hga]
omit hμ
/-- the three functionals of a far cell -/
theorem fnc_far {c : Fin 13} {E r : ℝ} (hL : |UL c-C c| ≤ 0.1375) (hR : |UR c-C c| ≤ 0.1375) (hr : |y-C c|+0.1375 ≤ r)
    (hE : Sh m u y c ≤ E ∧ ∀ e, |e-C c| ≤ 0.1375 → M c*gg (y-e)/Dt m u y ≤ E) :
    |fnc m u M UL UR y c 0| ≤ E*(1+90*r) ∧ |fnc m u M UL UR y c 1| ≤ 90*E ∧ |fnc m u M UL UR y c 2| ≤ 90*E := by
  have hD0 := Dt_pos (u:=u) (y:=y) h.m0
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have edge (e : ℝ) (he : |e-C c| ≤ 0.1375) : |M c*((e-Mu m u y)*gg (y-e))/Dt m u y| ≤ 90*E := by
    rw [show M c*((e-Mu m u y)*gg (y-e))/Dt m u y = (e-Mu m u y)*(M c*gg (y-e)/Dt m u y) by ring,abs_mul]
    have hp : 0 ≤ M c*gg (y-e)/Dt m u y := div_nonneg (mul_pos (h.M0 c) (gg_pos _)).le hD0.le
    rw [abs_of_nonneg hp]
    exact mul_le_mul (to_mu h he) (hE.2 e he) hp (by norm_num)
  refine ⟨?_,edge _ hL,edge _ hR⟩
  change |Jt m u y c| ≤ _
  have : |Jt m u y c| ≤ Sh m u y c*(1+90*r) := by
    unfold Jt Sh
    rw [abs_div,abs_of_pos hD0,div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hD0.le
    unfold Wt; rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    have hp := mul_pos (h.m0 c j) (gg_pos (y-u c j))
    rw [← mul_assoc,abs_mul,abs_of_pos hp]
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_mul]
    have h₁ := to_mu (y:=y) h (u_near h c j)
    have h₂ : |y-u c j| ≤ r := by
      have := abs_sub (y-C c) (u c j-C c)
      rw [show y-C c-(u c j-C c) = y-u c j by ring] at this
      linarith [u_near h c j]
    linarith [mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)]
  exact this.trans (mul_le_mul_of_nonneg_right hE.1 (by linarith))
end weights
end
end Wits.Gaussian.V14.Red.EP
