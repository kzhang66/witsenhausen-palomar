/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndLevelMesh

@[expose] public section

/-! ### TblMesh_T -/
section
/-! Trapezoidal mesh `1/M` with an analytic strip of width `1/A`, `M` and `A` independent. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.MapTable
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option autoImplicit false
open Parameters V13.Text V13.Discrete Reference.Rule
open Complex (I)

section strip
variable {F : ℂ → ℂ} {A B D M : ℝ}

def leak (M A : ℝ) := Real.exp (2*Real.pi*M/A)-1

theorem leak_pos (ha : 0 < A) (hm : 0 < M) : 0 < leak M A :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (by have := Real.pi_pos; positivity))

theorem free_step (ha : 0 < A) (n : ℤ) :
    ∃ c : ℝ, |c| ≤ 1/A ∧ omega M n * c = (n.natAbs:ℝ)*(-(2*Real.pi*M/A)) := by
  have hp : 0 < 1/A := by positivity
  rw [Nat.cast_natAbs,Int.cast_abs]
  rcases le_total (0:ℝ) n with h|h
  · refine ⟨-(1/A),by rw [abs_neg,abs_of_pos hp],?_⟩
    rw [abs_of_nonneg h,omega]
    ring
  · refine ⟨1/A,by rw [abs_of_pos hp],?_⟩
    rw [abs_of_nonpos h,omega]
    ring

theorem free_bound (h : Band F A B D) (hm : 0 < M) (n : ℤ) :
    ‖∫ x : ℝ, tilt F (omega M n) x‖ ≤ B * Real.exp (-(2*Real.pi*M/A)) ^ n.natAbs := by
  have ha : 0 < A := lt_of_lt_of_le one_pos h.large
  obtain ⟨c,hc,he⟩ := free_step (M:=M) ha n
  have hs : omega M n * c ≤ 0 := by
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (neg_nonpos.mpr (by have := Real.pi_pos; positivity))
  simpa only [he,Real.exp_nat_mul] using damp h hc hs

theorem free_pair (ha : 0 < A) (hm : 0 < M) (B : ℝ) :
    HasSum (fun n : ℤ => B*Real.exp (-(2*Real.pi*M/A))^n.natAbs) (B + 2*B/leak M A) := by
  have hl := leak_pos ha hm
  have hq : Real.exp (-(2*Real.pi*M/A)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by have := Real.pi_pos; positivity))
  convert geometric_pair B _ (Real.exp_pos _).le hq using 1
  unfold leak at hl ⊢
  rw [Real.exp_neg] at hq ⊢
  have hs := Real.exp_pos (2*Real.pi*M/A)
  have h₁ : 0 < 1-(Real.exp (2*Real.pi*M/A))⁻¹ := sub_pos.mpr hq
  field_simp
  ring

theorem free_error (h : Band F A B D) (hm : 0 < M) :
    ‖periodicSum F M 0 - ∫ x : ℝ, F x‖ ≤ 2*B/leak M A := by
  have ha : 0 < A := lt_of_lt_of_le one_pos h.large
  have hr (n : ℤ) : ‖fourierCoeff (circleSum h hm) n‖ ≤
      B * Real.exp (-(2*Real.pi*M/A))^n.natAbs := by
    rw [coefficient]; exact free_bound h hm n
  have hp := free_pair ha hm B
  have hc := Summable.of_norm_bounded hp.summable hr
  have ht := has_pointwise_sum_fourier_series_of_summable (f:=circleSum h hm) hc
    ((0:ℝ):UnitAddCircle)
  have ht' : HasSum (fourierCoeff (circleSum h hm)) (periodicSum F M 0) := by
    simpa only [circle_coe,fourier_coe_apply,Complex.ofReal_zero,mul_zero,zero_div,
      Complex.exp_zero,smul_eq_mul,mul_one] using ht
  rw [←zero_coefficient h hm]
  have hs := ht'.sub (hasSum_ite_eq (0:ℤ) (fourierCoeff (circleSum h hm) 0))
  have hb := hp.sub (hasSum_ite_eq (0:ℤ) B)
  rw [add_sub_cancel_left] at hb
  refine hs.norm_le_of_bounded hb fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simpa [hn] using hr n

theorem free_mesh (h : Band F A B D) (hm : 0 < M) {f : ℝ → ℝ} (he : ∀ x : ℝ, F x = (f x:ℂ)) :
    Summable (fun n : ℤ => f (n/M)) ∧ |mesh M f - ∫ x, f x| ≤ 2*B/leak M A := by
  have hs := grid_series h hm 0
  simp only [V13.Discrete.scale,zero_add,he] at hs
  have hc : (M:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hh := hs.mul_left (M:ℂ)
  simp only [mul_inv_cancel_left₀ hc] at hh
  have hg : periodicSum F M 0 = (mesh M f : ℂ) := by
    simp only [periodicSum,V13.Discrete.scale,zero_add,he,mesh,Complex.ofReal_mul,Complex.ofReal_inv,
      Complex.ofReal_tsum,tsum_mul_left]
  refine ⟨?_,?_⟩
  · apply Summable.of_norm
    simpa only [Complex.norm_real] using hh.norm
  · have hb := free_error h hm
    rw [hg] at hb
    simp_rw [he] at hb
    rw [integral_complex_ofReal,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hb
    exact hb

end strip






end Wits.Gaussian.V14.MapTable
end
end

/-! ### V13EndNodeSeries -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

def polynomial (n : ℕ) (x : ℝ) := ∑ k ∈ Finset.range n, (-x)^k / (k.factorial:ℝ)
def remainder (n : ℕ) (x : ℝ) := (-1:ℝ)^n * (Real.exp (-x) - polynomial n x)

theorem term_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (-y)^(k+1) / ((k+1).factorial:ℝ))
      (-((-x)^k / (k.factorial:ℝ))) x := by
  have hp : 0 < (k.factorial:ℝ) := by positivity
  refine HasDerivAt.congr_deriv (by simpa only [] using! ((hasDerivAt_id' x).fun_neg.fun_pow (k+1)).div_const ((k+1).factorial:ℝ)) (Eq.symm ?_)
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  field_simp

theorem polynomial_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (polynomial (n+1)) (-polynomial n x) x := by
  have he : polynomial (n+1) = fun t => (∑ k ∈ Finset.range n,
      (-t)^(k+1)/((k+1).factorial:ℝ)) + 1 := by
    funext t
    rw [polynomial,Finset.sum_range_succ']
    simp
  rw [he,polynomial,←Finset.sum_neg_distrib]
  exact (HasDerivAt.fun_sum (u:=Finset.range n)
    (A:=fun k y => (-y)^(k+1)/((k+1).factorial:ℝ)) (fun k _ => term_deriv k x)).add_const 1

theorem remainder_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (remainder (n+1)) (remainder n x) x := by
  refine HasDerivAt.congr_deriv ((((hasDerivAt_id' x).fun_neg.exp).fun_sub (polynomial_deriv n x)).const_mul
    ((-1:ℝ)^(n+1))) (Eq.symm ?_)
  rw [remainder,pow_succ]
  ring

theorem remainder_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ remainder n x := by
  induction n generalizing x with
  | zero => simp [remainder,polynomial,(Real.exp_pos _).le]
  | succ n ih =>
    have hc : Continuous (remainder (n+1)) :=
      continuous_iff_continuousAt.mpr fun t => (remainder_deriv n t).continuousAt
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ)) hc.continuousOn
      (f':=remainder n) (fun t _ => (remainder_deriv n t).hasDerivWithinAt)
      (fun _ ht => ih (interior_subset ht))
    have he : remainder (n+1) 0 = 0 := by
      rw [remainder,polynomial,Finset.sum_range_succ']
      simp
    exact he.ge.trans (hm (self_mem_Ici) hx hx)

theorem odd_lower (n : ℕ) (hn : Even n) {x : ℝ} (hx : 0 ≤ x) :
    polynomial n x ≤ Real.exp (-x) := by
  have hh := remainder_nonneg n hx
  rw [remainder,hn.neg_pow,one_pow,one_mul] at hh
  exact sub_nonneg.mp hh

theorem even_upper (n : ℕ) (hn : Odd n) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ polynomial n x := by
  have hh := remainder_nonneg n hx
  rw [remainder,hn.neg_pow,one_pow,neg_one_mul] at hh
  exact sub_nonpos.mp (neg_nonneg.mp hh)

theorem printed_degrees {x : ℝ} (hx : 0 ≤ x) :
    polynomial 16 x ≤ Real.exp (-x) ∧ polynomial 1490 x ≤ Real.exp (-x) ∧
    Real.exp (-x) ≤ polynomial 1489 x :=
  ⟨odd_lower 16 (by decide) hx,odd_lower 1490 (by decide) hx,even_upper 1489 (by decide) hx⟩

end Wits.Gaussian.V13.Discrete
end
end
