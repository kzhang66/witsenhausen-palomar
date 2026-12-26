/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EB_M
public import WitsBenchmark.DE

@[expose] public section

/-! Lane D, real part B: one mesh point of a row. -/
set_option autoImplicit false
namespace PanD.R
open Real Finset
open PanD (FC PC shR)

/-- the two row polynomials of one mesh point -/
noncomputable def fj (T : ℕ → ℝ) (β β2 ξ : ℝ) : ℝ := ∑ i ∈ range 20, FC (fun n => T n*β) (fun n => if n = 20 then 0 else T n*β2) T i*ξ^i
noncomputable def pj (T : ℕ → ℝ) (β β2 ξ : ℝ) : ℝ := ∑ i ∈ range 20, PC (fun n => T n*β) (fun n => if n = 20 then 0 else T n*β2) T i*ξ^i

theorem fj_eq (τ β β2 ξ : ℝ) : fj (fun n => τ^n/n.factorial) β β2 ξ = 8*ξ^2*β*eT 18 (ξ*τ)+256*β2*τ*eT 19 (ξ*τ)+16*(2*ξ*eT 19 (ξ*τ)+ξ^2*τ*eT 18 (ξ*τ))
    -128*β*(eT 20 (ξ*τ)+ξ*τ*eT 19 (ξ*τ))-16*ξ*β2*eT 19 (ξ*τ)-ξ^3*eT 17 (ξ*τ) := by
  unfold fj eT FC shR
  simp only [sum_range_succ,sum_range_zero,Nat.factorial]
  norm_num
  ring
theorem pj_eq (τ β β2 ξ : ℝ) : pj (fun n => τ^n/n.factorial) β β2 ξ = 16*β2*eT 20 (ξ*τ)+ξ^2*eT 18 (ξ*τ)-8*ξ*β*eT 19 (ξ*τ) := by
  unfold pj eT PC shR
  simp only [sum_range_succ,sum_range_zero,Nat.factorial]
  norm_num
  ring

theorem shR_lin (w : ℝ) (T T' : ℕ → ℝ) (n k : ℕ) : shR (fun n => T n-w*T' n) n k = shR T n k-w*shR T' n k := by
  unfold shR; split_ifs <;> ring
theorem shR_mul (T : ℕ → ℝ) (β : ℝ) (n k : ℕ) : shR (fun n => T n*β) n k = shR T n k*β := by
  unfold shR; split_ifs <;> ring
theorem fj_sub (w : ℝ) (T T' : ℕ → ℝ) (β β2 ξ : ℝ) : fj T β β2 ξ-w*fj T' β β2 ξ = fj (fun n => T n-w*T' n) β β2 ξ := by
  unfold fj
  rw [mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold FC
  simp only [shR_mul,shR_lin]
  by_cases h : i+1 = 20
  · have h' : i ≠ 20 := by omega
    have e : ∀ T : ℕ → ℝ, shR (fun n => if n = 20 then 0 else T n*β2) i 1 = shR T i 1*β2 := fun T => by
      unfold shR; by_cases c : i < 1
      · rw [if_pos c,if_pos c,zero_mul]
      · rw [if_neg c,if_neg c]; (try dsimp only); rw [if_neg (by omega)]
    simp only [e,shR_lin]; rw [if_pos h,if_pos h,if_pos h]; ring
  · by_cases h2 : i = 21
    · subst h2; unfold shR; norm_num; ring
    have e : ∀ T : ℕ → ℝ, shR (fun n => if n = 20 then 0 else T n*β2) i 1 = shR T i 1*β2 := fun T => by
      unfold shR; by_cases c : i < 1
      · rw [if_pos c,if_pos c,zero_mul]
      · rw [if_neg c,if_neg c]; (try dsimp only); rw [if_neg (by omega)]
    simp only [e,shR_lin]; rw [if_neg h,if_neg h,if_neg h]; ring
theorem pj_sub (w : ℝ) (T T' : ℕ → ℝ) (β β2 ξ : ℝ) : pj T β β2 ξ-w*pj T' β β2 ξ = pj (fun n => T n-w*T' n) β β2 ξ := by
  unfold pj
  rw [mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  unfold PC
  simp only [shR_mul,shR_lin]
  have h : i ≠ 20 := by have := mem_range.mp hi; omega
  rw [if_neg h,if_neg h,if_neg h]; ring

theorem shR_le {T : ℕ → ℝ} {η : ℝ} (h : ∀ n < 20, |T n| ≤ η) (hη : 0 ≤ η) {i : ℕ} (hi : i < 20) (k : ℕ) : |shR T i k| ≤ η := by
  unfold shR; split_ifs
  · simpa using hη
  · exact h _ (by omega)
theorem pow_xi {ξ : ℝ} (hξ : |ξ| ≤ 1.081) {i : ℕ} (hi : i < 20) : |ξ^i| ≤ 4.4 := by
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) hξ i).trans ((pow_le_pow_right₀ (by norm_num) (by omega : i ≤ 19)).trans (by norm_num))
theorem fj_small {T : ℕ → ℝ} {η β β2 ξ : ℝ} (h : ∀ n < 20, |T n| ≤ η) (hη : 0 ≤ η) (hξ : |ξ| ≤ 1.081) :
    |fj T β β2 ξ| ≤ 88*(5136* |β2|+2568* |β|+321)*η := by
  unfold fj
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => (5136* |β2|+2568* |β|+321)*η*4.4) fun i hi => ?_).trans (by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; linarith))
  have hi := mem_range.mp hi
  rw [abs_mul]
  refine mul_le_mul ?_ (pow_xi hξ hi) (abs_nonneg _) (by positivity)
  have nr : ((i:ℝ)+1) ≤ 20 := by exact_mod_cast hi
  have nr0 : (0:ℝ) ≤ (i:ℝ)+1 := by positivity
  have a₁ := shR_le h hη hi 2
  have a₂ := shR_le h hη hi 1
  have a₃ := shR_le h hη hi 3
  have a₄ := h i hi
  have a₅ : |(if i+1 = 20 then (0:ℝ) else T (i+1)*β2)| ≤ |β2| *η := by
    split_ifs with c
    · simpa using mul_nonneg (abs_nonneg β2) hη
    · rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_left (h _ (by omega)) (abs_nonneg _)
  have a₆ : |shR (fun n => if n = 20 then 0 else T n*β2) i 1| ≤ |β2| *η := by
    unfold shR; split_ifs with c
    · simpa using mul_nonneg (abs_nonneg β2) hη
    · (try dsimp only)
      rw [if_neg (by omega)]
      rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_left (h _ (by omega)) (abs_nonneg _)
  unfold FC
  rw [shR_mul]
  (try dsimp only)
  generalize (if i+1 = 20 then (0:ℝ) else T (i+1)*β2) = P at *
  generalize shR (fun n => if n = 20 then 0 else T n*β2) i 1 = Q at *
  have b₁ : |8*(shR T i 2*β)| ≤ 8*(η* |β|) := by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8)]; gcongr
  have b₂ : |256*((i:ℝ)+1)*P| ≤ 256*20*(|β2| *η) := by rw [abs_mul,abs_of_nonneg (by positivity)]; gcongr
  have b₃ : |16*((i:ℝ)+1)*shR T i 1| ≤ 16*20*η := by rw [abs_mul,abs_of_nonneg (by positivity)]; gcongr
  have b₄ : |128*((i:ℝ)+1)*(T i*β)| ≤ 128*20*(η* |β|) := by rw [abs_mul,abs_of_nonneg (by positivity),abs_mul]; gcongr
  have b₅ : |16*Q| ≤ 16*(|β2| *η) := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 16)]; gcongr
  rw [abs_le] at *
  constructor <;> nlinarith [b₁.1,b₁.2,b₂.1,b₂.2,b₃.1,b₃.2,b₄.1,b₄.2,b₅.1,b₅.2,a₃.1,a₃.2]
theorem pj_small {T : ℕ → ℝ} {η β β2 ξ : ℝ} (h : ∀ n < 20, |T n| ≤ η) (hη : 0 ≤ η) (hξ : |ξ| ≤ 1.081) :
    |pj T β β2 ξ| ≤ 88*(16* |β2|+8* |β|+1)*η := by
  unfold pj
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => (16* |β2|+8* |β|+1)*η*4.4) fun i hi => ?_).trans (by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; linarith))
  have hi := mem_range.mp hi
  rw [abs_mul]
  refine mul_le_mul ?_ (pow_xi hξ hi) (abs_nonneg _) (by positivity)
  have a₁ := shR_le h hη hi 2
  have a₂ := shR_le h hη hi 1
  have a₄ := h i hi
  unfold PC
  (try dsimp only)
  rw [shR_mul,if_neg (by omega : i ≠ 20)]
  have b₁ : |8*(shR T i 1*β)| ≤ 8*(η* |β|) := by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8)]; gcongr
  have b₂ : |16*(T i*β2)| ≤ 16*(η* |β2|) := by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 16)]; gcongr
  rw [abs_le] at *
  constructor <;> nlinarith [b₁.1,b₁.2,b₂.1,b₂.2,a₁.1,a₁.2]

/-! ### The remainder of the series -/
theorem exp_half : exp (1/2:ℝ) ≤ 1.6488 := by
  have h := Real.exp_one_lt_d9
  have h' : exp (1/2:ℝ)^2 = exp 1 := by rw [←Real.exp_nat_mul]; norm_num
  nlinarith [exp_pos (1/2:ℝ)]
theorem gauss_pow {ξ τ : ℝ} (hξ : |ξ| ≤ 1.081) (m : ℕ) : exp (-(8*τ^2))*exp |ξ*τ| *(ξ*τ)^(2*m) ≤ 1.6488*(m.factorial/6.34^m) := by
  set x := ξ*τ with hx
  have h₁ : x^2 ≤ 1.169*τ^2 := by
    have : ξ^2 ≤ 1.081^2 := by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hξ 2
    rw [hx,mul_pow]; nlinarith [sq_nonneg τ]
  have h₂ : exp (-(8*τ^2))*exp |x| ≤ 1.6488*exp (-(6.34*x^2)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right exp_half (exp_pos _).le)
    rw [←exp_add,←exp_add]; refine exp_le_exp.mpr ?_
    nlinarith [sq_nonneg (|x|-1),sq_abs x]
  have h₃ : x^(2*m) ≤ m.factorial/6.34^m*exp (6.34*x^2) := by
    have := Real.pow_div_factorial_le_exp (6.34*x^2) (by positivity) m
    rw [div_le_iff₀ (by positivity),mul_pow,←pow_mul] at this
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]; linarith
  calc _ ≤ 1.6488*exp (-(6.34*x^2))*(m.factorial/6.34^m*exp (6.34*x^2)) := mul_le_mul h₂ h₃ (by rw [pow_mul]; positivity) (by positivity)
    _ = 1.6488*(m.factorial/6.34^m)*(exp (-(6.34*x^2))*exp (6.34*x^2)) := by ring
    _ = _ := by rw [←exp_add,neg_add_cancel,exp_zero,mul_one]
/-- weighted remainders -/
def Rem (w ξ τ r₁ r₂ r₃ r₄ : ℝ) : Prop := w* |exp (ξ*τ)-eT 17 (ξ*τ)| ≤ r₁ ∧ w* |exp (ξ*τ)-eT 18 (ξ*τ)| ≤ r₂ ∧ w* |exp (ξ*τ)-eT 19 (ξ*τ)| ≤ r₃ ∧ w* |exp (ξ*τ)-eT 20 (ξ*τ)| ≤ r₄
theorem rem_near {ξ τ : ℝ} (hξ : |ξ| ≤ 1.081) : Rem (exp (-(8*τ^2))) ξ τ 8.9e-17 5.8e-18 4e-19 2.5e-20 := by
  have g₈ := gauss_pow (τ:=τ) hξ 8
  have g₉ := gauss_pow (τ:=τ) hξ 9
  have g₀ := gauss_pow (τ:=τ) hξ 10
  have key : ∀ (n : ℕ) (A : ℝ), exp (-(8*τ^2))*exp |ξ*τ| * |ξ*τ|^n ≤ A → exp (-(8*τ^2))* |exp (ξ*τ)-eT n (ξ*τ)| ≤ A/n.factorial := fun n A hA => by
    refine (mul_le_mul_of_nonneg_left (eT_err n (ξ*τ)) (exp_pos _).le).trans ?_
    rw [show exp (-(8*τ^2))*(|ξ*τ|^n/n.factorial*exp |ξ*τ|) = exp (-(8*τ^2))*exp |ξ*τ| * |ξ*τ|^n/n.factorial by ring]
    exact div_le_div_of_nonneg_right hA (by positivity)
  have hW : 0 ≤ exp (-(8*τ^2))*exp |ξ*τ| := by positivity
  generalize exp (-(8*τ^2))*exp |ξ*τ| = W at *
  have hy := abs_nonneg (ξ*τ)
  have e : ∀ m : ℕ, (ξ*τ)^(2*m) = |ξ*τ|^(2*m) := fun m => by rw [pow_mul,pow_mul,sq_abs]
  rw [e] at g₈
  rw [e] at g₉
  rw [e] at g₀
  generalize |ξ*τ| = y at *
  norm_num [Nat.factorial] at g₈ g₉ g₀
  have a₁ : W*y^17 ≤ (W*y^16+W*y^18)/2 := by nlinarith [mul_nonneg hW (mul_nonneg (pow_nonneg hy 16) (sq_nonneg (y-1)))]
  have a₂ : W*y^19 ≤ (W*y^18+W*y^20)/2 := by nlinarith [mul_nonneg hW (mul_nonneg (pow_nonneg hy 18) (sq_nonneg (y-1)))]
  refine ⟨(key 17 _ (a₁.trans (div_le_div_of_nonneg_right (add_le_add g₈ g₉) (by norm_num)))).trans ?_,(key 18 _ g₉).trans ?_,
    (key 19 _ (a₂.trans (div_le_div_of_nonneg_right (add_le_add g₉ g₀) (by norm_num)))).trans ?_,(key 20 _ g₀).trans ?_⟩ <;> norm_num [Nat.factorial]
theorem exp28 : exp (-28.125:ℝ) ≤ 6.2e-13 := by
  have h := Real.exp_one_gt_d9
  have h₂ : (2.7182818283:ℝ)^28 ≤ exp 28 := by
    have := pow_le_pow_left₀ (by norm_num) h.le 28
    rwa [←Real.exp_nat_mul,show ((28:ℕ):ℝ)*1 = 28 by norm_num] at this
  have h₃ := Real.add_one_le_exp (0.125:ℝ)
  rw [exp_neg]
  refine inv_le_of_inv_le₀ (by norm_num) ?_
  rw [show (28.125:ℝ) = 28+0.125 by norm_num,exp_add]
  refine le_trans ?_ (mul_le_mul h₂ h₃ (by norm_num) (exp_pos _).le)
  norm_num
theorem rem_far {ξ τ : ℝ} (hξ : |ξ| ≤ 1.081) (h₁ : 1.875 ≤ |τ|) (h₂ : |τ| ≤ 2.521) : Rem (exp (-(8*τ^2))) ξ τ 7e-19 1.1e-19 1.5e-20 2.1e-21 := by
  have hx : |ξ*τ| ≤ 2.7253 := by rw [abs_mul]; exact (mul_le_mul hξ h₂ (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hw : exp (-(8*τ^2)) ≤ 6.2e-13 := le_trans (exp_le_exp.mpr (by have := pow_le_pow_left₀ (by norm_num) h₁ 2; rw [sq_abs] at this; norm_num at this ⊢; linarith)) exp28
  have he : exp |ξ*τ| ≤ 15.3 := by
    refine (exp_le_exp.mpr hx).trans ?_
    have h := Real.exp_one_lt_d9
    have h₃ : exp (2.75:ℝ) = exp 1^2*exp (3/4) := by rw [←Real.exp_nat_mul,←exp_add]; norm_num
    have b := Real.exp_bound' (x:=0.2747) (by norm_num) (by norm_num) (n:=4) (by norm_num)
    norm_num [sum_range_succ,Nat.factorial] at b
    have h₄ : exp (2.7253:ℝ) = exp 1^3*(exp (0.2747))⁻¹ := by rw [←Real.exp_nat_mul,←exp_neg,←exp_add]; norm_num
    have h₅ : 1+0.2747+0.2747^2/2+0.2747^3/6 ≤ exp (0.2747:ℝ) := by
      have := Real.sum_le_exp_of_nonneg (x:=0.2747) (by norm_num) 4
      norm_num [sum_range_succ,Nat.factorial] at this ⊢; linarith
    rw [h₄]
    have h₆ : exp 1^3 ≤ (2.7182818286:ℝ)^3 := pow_le_pow_left₀ (exp_pos _).le h.le 3
    refine (mul_le_mul h₆ (inv_anti₀ (by norm_num) h₅) (by positivity) (by norm_num)).trans (by norm_num)
  have key : ∀ (n : ℕ), exp (-(8*τ^2))* |exp (ξ*τ)-eT n (ξ*τ)| ≤ 6.2e-13*(2.7253^n/n.factorial*15.3) := fun n => by
    refine mul_le_mul hw ((eT_err n (ξ*τ)).trans ?_) (abs_nonneg _) (by norm_num)
    exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx n) (by positivity)) he (exp_pos _).le (by positivity)
  refine ⟨(key 17).trans ?_,(key 18).trans ?_,(key 19).trans ?_,(key 20).trans ?_⟩ <;> norm_num [Nat.factorial]
end PanD.R
