/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP49Basis_M
public import WitsBenchmark.C0_M

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

@[expose] public section

/-! Lane A, file 2: Chebyshev polynomials: product formula, orthogonality, bounds of the coefficients from a bound of the function, sizes on
`[-1.05,1.05]` and `[-1.15,1.15]`. -/
set_option autoImplicit false
noncomputable section
namespace PanPlan.A
open Real Finset
open Wits.Gaussian.V14.Outer (cheb evaluate recur cheb_majorant cheb_progress)

theorem cheb_T (n : ℕ) (x : ℝ) : cheb n x = (Polynomial.Chebyshev.T ℝ n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more n ih ik =>
    rw [recur,ih,ik]; push_cast
    rw [Polynomial.Chebyshev.T_add_two]; simp
theorem cheb_mul (m d : ℕ) (x : ℝ) : cheb (m+(m+d)) x = 2*(cheb m x*cheb (m+d) x)-cheb d x := by
  have h := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.T_mul_T ℝ ((m+d:ℕ):ℤ) (m:ℤ))
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat] at h
  rw [cheb_T,cheb_T m,cheb_T (m+d),cheb_T d]
  rw [show (((m+(m+d):ℕ)):ℤ) = ((m+d:ℕ):ℤ)+(m:ℤ) by push_cast; ring]
  rw [show ((m+d:ℕ):ℤ)-(m:ℤ) = (d:ℤ) by push_cast; ring] at h
  linarith
theorem cheb_cos (n : ℕ) (θ : ℝ) : cheb n (cos θ) = cos (n*θ) := by
  rw [cheb_T,Polynomial.Chebyshev.T_real_cos]; push_cast; rfl

theorem int_cos (k : ℤ) (hk : k ≠ 0) : ∫ θ in (0:ℝ)..π, cos (k*θ) = 0 := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hk',integral_cos,mul_zero,sin_zero,sub_zero,sin_int_mul_pi,smul_zero]
theorem orth (m n : ℕ) : ∫ θ in (0:ℝ)..π, cos (m*θ)*cos (n*θ) = if m = n then (if n = 0 then π else π/2) else 0 := by
  have e : ∀ θ : ℝ, cos (m*θ)*cos (n*θ) = (cos (((m-n:ℤ):ℝ)*θ)+cos (((m+n:ℤ):ℝ)*θ))/2 := fun θ => by
    push_cast; rw [sub_mul,add_mul,cos_sub,cos_add]; ring
  have hc : ∀ k : ℤ, IntervalIntegrable (fun θ : ℝ => cos ((k:ℝ)*θ)) MeasureTheory.volume 0 π := fun k => (by fun_prop : Continuous fun θ : ℝ => cos ((k:ℝ)*θ)).intervalIntegrable _ _
  simp only [e]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add (hc _) (hc _)]
  have h1 : (∫ θ in (0:ℝ)..π, cos (((0:ℤ):ℝ)*θ)) = π := by simp
  split_ifs with h h'
  · subst h; subst h'; simp
  · subst h; rw [sub_self,h1,int_cos _ (by omega)]; ring
  · rw [int_cos _ (by omega),int_cos _ (by omega)]; ring

/-- **coefficients from a bound on `[-1,1]`** -/
theorem coeff_bound {N : ℕ} {a : ℕ → ℝ} {B : ℝ} (h : ∀ x : ℝ, |x| ≤ 1 → |∑ n ∈ range N, cheb n x*a n| ≤ B) {n : ℕ} (hn : n < N) : |a n| ≤ 2*B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 0 (by simp))
  have h1 : ∫ θ in (0:ℝ)..π, (∑ k ∈ range N, cheb k (cos θ)*a k)*cos (n*θ) = a n*(if n = 0 then π else π/2) := by
    simp only [cheb_cos,sum_mul]
    rw [intervalIntegral.integral_finsetSum fun (k:ℕ) _ => (by fun_prop : Continuous fun θ : ℝ => cos ((k:ℝ)*θ)*a k*cos ((n:ℝ)*θ)).intervalIntegrable _ _]
    have e : ∀ k ∈ range N, ∫ θ in (0:ℝ)..π, cos (k*θ)*a k*cos (n*θ) = if k = n then a n*(if n = 0 then π else π/2) else 0 := fun k _ => by
      have : ∀ θ : ℝ, cos (k*θ)*a k*cos (n*θ) = a k*(cos (k*θ)*cos (n*θ)) := fun θ => by ring
      simp only [this]
      rw [intervalIntegral.integral_const_mul,orth]
      by_cases hk : k = n
      · subst hk; simp
      · simp [hk]
    rw [sum_congr rfl e,sum_ite_eq',if_pos (mem_range.mpr hn)]
  have h2 : |∫ θ in (0:ℝ)..π, (∑ k ∈ range N, cheb k (cos θ)*a k)*cos (n*θ)| ≤ B*π := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π) (C := B) (f := fun θ => (∑ k ∈ range N, cheb k (cos θ)*a k)*cos (n*θ)) fun θ _ => by
      rw [norm_eq_abs,abs_mul]
      exact (mul_le_mul (h _ (abs_cos_le_one θ)) (abs_cos_le_one _) (abs_nonneg _) hB).trans (by rw [mul_one])
    rwa [norm_eq_abs,sub_zero,abs_of_pos pi_pos] at this
  rw [h1,abs_mul] at h2
  have hp := pi_pos
  have h3 : π/2 ≤ |(if n = 0 then π else π/2)| := by split_ifs <;> rw [abs_of_pos (by positivity)]; linarith
  have h4 := (mul_le_mul_of_nonneg_left h3 (abs_nonneg (a n))).trans h2
  refine le_of_not_gt fun hh => ?_
  have := mul_lt_mul_of_pos_right hh (half_pos hp)
  linarith

theorem evaluate_sum {α : Type} (x : ℝ) (u : α → ℝ) (d : α) (xs : List α) : ∀ k, evaluate x u k xs = ∑ n ∈ range xs.length, cheb (k+n) x*u (xs.getD n d) := by
  induction xs with
  | nil => intro k; simp [evaluate]
  | cons c cs ih =>
    intro k; rw [evaluate,ih,List.length_cons,sum_range_succ']
    simp only [List.getD_cons_succ,List.getD_cons_zero,Nat.add_zero]
    rw [add_comm]; congr 1; exact sum_congr rfl fun n _ => by rw [show k+1+n = k+(n+1) by omega]

/-- upper bounds of `T_n(1.05)` and of the error of the computed values in units `2^-104` -/
def F5 : ℕ → ℝ := fun n => ([1,1.05,1.205,1.4805,1.905,2.52,3.387,4.594,6.26,8.55,11.7,16.02,21.95,30.09,41.3,56.6,77.6,106.4,146,200,275].getD n 0)
theorem cheb5 {x : ℝ} (hx : |x| ≤ 1.05) {n : ℕ} (hn : n < 21) : |cheb n x| ≤ F5 n := by
  refine (cheb_majorant (by norm_num) hx n).trans ?_
  have h0 : cheb 0 (1.05:ℝ) = 1 := rfl
  have h1 : cheb 1 (1.05:ℝ) = 1.05 := rfl
  have h2 : cheb 2 (1.05:ℝ) = 2*1.05*1.05-1 := by rw [recur,h0,h1]
  have ST : ∀ m d (A B D E : ℝ), cheb m (1.05:ℝ) ≤ A → cheb (m+d) (1.05:ℝ) ≤ B → D ≤ cheb d (1.05:ℝ) → 2*(A*B)-D ≤ E → cheb (m+(m+d)) (1.05:ℝ) ≤ E := by
    intro m d A B D E ha hb hd he
    have p : 0 ≤ cheb (m+d) (1.05:ℝ) := zero_le_one.trans (cheb_progress (by norm_num) _).1
    have q : 0 ≤ cheb m (1.05:ℝ) := zero_le_one.trans (cheb_progress (by norm_num) _).1
    rw [cheb_mul]; have := mul_le_mul ha hb p (q.trans ha); linarith
  have l0 : (1:ℝ) ≤ cheb 0 (1.05:ℝ) := h0.ge
  have l1 : (1.05:ℝ) ≤ cheb 1 (1.05:ℝ) := h1.ge
  have u2 : cheb 2 (1.05:ℝ) ≤ 1.205 := by rw [h2]; norm_num
  have u3 := ST 1 1 1.05 1.205 1.05 1.4805 h1.le u2 l1 (by norm_num)
  have u4 := ST 2 0 1.205 1.205 1 1.90405 u2 u2 l0 (by norm_num)
  have u5 := ST 2 1 1.205 1.4805 1.05 2.51801 u2 u3 l1 (by norm_num)
  have u6 := ST 3 0 1.4805 1.4805 1 3.3838 u3 u3 l0 (by norm_num)
  have u7 := ST 3 1 1.4805 1.90405 1.05 4.588 u3 u4 l1 (by norm_num)
  have u8 := ST 4 0 1.90405 1.90405 1 6.251 u4 u4 l0 (by norm_num)
  have u9 := ST 4 1 1.90405 2.51801 1.05 8.539 u4 u5 l1 (by norm_num)
  have u10 := ST 5 0 2.51801 2.51801 1 11.681 u5 u5 l0 (by norm_num)
  have u11 := ST 5 1 2.51801 3.3838 1.05 15.992 u5 u6 l1 (by norm_num)
  have u12 := ST 6 0 3.3838 3.3838 1 21.901 u6 u6 l0 (by norm_num)
  have u13 := ST 6 1 3.3838 4.588 1.05 30.001 u6 u7 l1 (by norm_num)
  have u14 := ST 7 0 4.588 4.588 1 41.1 u7 u7 l0 (by norm_num)
  have u15 := ST 7 1 4.588 6.251 1.05 56.31 u7 u8 l1 (by norm_num)
  have u16 := ST 8 0 6.251 6.251 1 77.16 u8 u8 l0 (by norm_num)
  have u17 := ST 8 1 6.251 8.539 1.05 105.71 u8 u9 l1 (by norm_num)
  have u18 := ST 9 0 8.539 8.539 1 144.83 u9 u9 l0 (by norm_num)
  have u19 := ST 9 1 8.539 11.681 1.05 198.45 u9 u10 l1 (by norm_num)
  have u20 := ST 10 0 11.681 11.681 1 271.9 u10 u10 l0 (by norm_num)
  norm_num at u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20
  interval_cases n <;> simp only [F5,List.getD_cons_zero,List.getD_cons_succ]
  · exact h0.le
  · exact h1.le
  · exact u2
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

theorem cheb15 {z : ℝ} (hz : |z| ≤ 1.15) {n : ℕ} (hn : n < 11) : |cheb n z| ≤ (Pan.TW15.getD n 0:ℕ)/1024 := by
  refine (cheb_majorant (by norm_num) hz n).trans ?_
  have h0 : cheb 0 (1.15:ℝ) = 1 := rfl
  have h1 : cheb 1 (1.15:ℝ) = 1.15 := rfl
  have h2 : cheb 2 (1.15:ℝ) = 1.645 := by rw [recur,h0,h1]; norm_num
  have h3 : cheb 3 (1.15:ℝ) = 2.6335 := by rw [recur,h2,h1]; norm_num
  have h4 : cheb 4 (1.15:ℝ) = 4.41205 := by rw [recur,h3,h2]; norm_num
  have h5 : cheb 5 (1.15:ℝ) = 7.514215 := by rw [recur,h4,h3]; norm_num
  have h6 : cheb 6 (1.15:ℝ) = 12.8706445 := by rw [recur,h5,h4]; norm_num
  have h7 : cheb 7 (1.15:ℝ) = 22.08826735 := by rw [recur,h6,h5]; norm_num
  have h8 : cheb 8 (1.15:ℝ) = 37.932370405 := by rw [recur,h7,h6]; norm_num
  have h9 : cheb 9 (1.15:ℝ) = 65.1561845815 := by rw [recur,h8,h7]; norm_num
  have h10 : cheb 10 (1.15:ℝ) = 111.92685413245 := by rw [recur,h9,h8]; norm_num
  interval_cases n <;> simp only [Pan.TW15,List.getD_cons_zero,List.getD_cons_succ,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10] <;> norm_num
end PanPlan.A
end
