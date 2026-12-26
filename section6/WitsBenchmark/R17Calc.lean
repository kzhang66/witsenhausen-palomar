/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17Wave
public import WitsBenchmark.E17RiskEdge

@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 2: analytic majorants of the four one-variable
constants `hiA`, `loA`, `hiB`, `loB`, and their logarithmic derivatives. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.R17
open Adjacent
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {x y z u w L a b c r s t : ℝ}

/-! ### Tangents of the exponential -/
theorem tan_exp (hz : 0 ≤ z) (h : z ≤ Real.exp L) (w : ℝ) : z*(1+w-L) ≤ Real.exp w := by
  have h₁ := Real.add_one_le_exp (w-L)
  have h₂ : Real.exp w = Real.exp L*Real.exp (w-L) := by rw [←Real.exp_add];ring_nf
  rcases le_total 0 (1+w-L) with h₃|h₃
  · rw [h₂]
    exact mul_le_mul h (by linarith only [h₁]) h₃ (Real.exp_pos _).le
  exact (mul_nonpos_of_nonneg_of_nonpos hz h₃).trans (Real.exp_pos _).le

/-- The cubic Taylor polynomial is a lower bound everywhere. -/
theorem cubic_exp (d : ℝ) : 1+d+d^2/2+d^3/6 ≤ Real.exp d := by
  have h₂ (t : ℝ) (ht : 0 ≤ t) : 1+t+t^2/2 ≤ Real.exp t := Real.quadratic_le_exp_of_nonneg ht
  rcases le_total 0 d with h|h
  · have := Real.sum_le_exp_of_nonneg h 4
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial] at this
    norm_num at this
    linarith only [this]
  by_contra hc
  push_neg at hc
  -- the difference has derivative `1+d+d^2/2-exp d`, nonnegative for `d ≤ 0`
  let f : ℝ → ℝ := fun d => Real.exp d-(1+d+d^2/2+d^3/6)
  have hd (t : ℝ) : HasDerivAt f (Real.exp t-(1+t+t^2/2)) t := by
    have h₁ : HasDerivAt (fun d : ℝ => 1+d+d^2/2+d^3/6) (1+t+t^2/2) t := by
      have := (((hasDerivAt_id' t).const_add 1).fun_add ((hasDerivAt_pow 2 t).div_const 2)).fun_add ((hasDerivAt_pow 3 t).div_const 6)
      refine HasDerivAt.congr_deriv this ?_
      norm_num
      ring
    exact (Real.hasDerivAt_exp t).fun_sub h₁
  have ha : AntitoneOn f (Iic 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    intro t ht
    rw [interior_Iic] at ht
    rw [(hd t).deriv]
    linarith only [exp_neg_quad (s:=t) (le_of_lt ht)]
  have := ha (mem_Iic.mpr h) (mem_Iic.mpr le_rfl) h
  simp only [f,Real.exp_zero] at this
  norm_num at this
  linarith only [this,hc]

theorem low_exp (n : ℕ) (hx : 0 ≤ x) (hn : 0 < n) : (1+x/n+(x/n)^2/2)^n ≤ Real.exp x := by
  have h₀ : 0 ≤ x/n := div_nonneg hx (Nat.cast_nonneg n)
  have h := pow_le_pow_left₀ (by positivity) (Real.quadratic_le_exp_of_nonneg h₀) n
  rwa [←Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at h

theorem num_exp {p L : ℝ} (n : ℕ) (hn : 0 < n) (h₀ : 0 ≤ 1+L/n+(L/n)^2/2+(L/n)^3/6)
    (h : p ≤ (1+L/n+(L/n)^2/2+(L/n)^3/6)^n) : p ≤ Real.exp L := by
  refine h.trans ?_
  have := pow_le_pow_left₀ h₀ (cubic_exp (L/n)) n
  rwa [←Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at this
macro "pexp" : tactic => `(tactic| (refine num_exp 48 (by norm_num) ?_ ?_ <;> norm_num))

/-- `exp (-1/8)`. -/
theorem e8_range : 0.8824 ≤ Real.exp (-(1/8)) ∧ Real.exp (-(1/8)) ≤ 0.8825 := by
  constructor
  · have := cubic_exp (-(1/8))
    norm_num at this ⊢
    linarith only [this]
  have h : 1.133145 ≤ Real.exp (1/8) := by pexp
  have h₁ : Real.exp (-(1/8))*Real.exp (1/8) = 1 := by rw [←Real.exp_add];norm_num
  have h₂ := Real.exp_pos (-(1/8))
  nlinarith only [h,h₁,h₂]

/-! ### The majorants -/
def hA (z : ℝ) := 1.765*Real.exp (z/2)-2+0.65*Real.exp (-(z/2))
def hB (z : ℝ) := 3.53*Real.exp (z/2)-4-2*z+3.5*Real.exp (-z)
def hC (z : ℝ) := 0.65*Real.exp (-z)
/-- Minus the limit form of `loA`. -/
def hD (z : ℝ) := 1.765*Real.exp (-(z/2))-2

theorem half_e (z : ℝ) : Real.exp (z/2-1/8) = Real.exp (-(1/8))*Real.exp (z/2) := by
  rw [←Real.exp_add];ring_nf
theorem sq_e (z : ℝ) : Real.exp z = Real.exp (z/2)^2 := by rw [←Real.exp_nat_mul];congr 1;push_cast;ring
theorem inv_e (z : ℝ) : Real.exp (z/2)*Real.exp (-(z/2)) = 1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]

theorem amgm {A B C p q : ℝ} (hA : 0 < A) (h : p*q=1) (hd : C^2 ≤ 4*A*B) (hp : 0 < p) : C ≤ A*p+B*q := by
  have hq : 0 < q := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos hp.le (not_lt.mp hc)
    linarith only [this,h]
  have h₁ : 0 ≤ A*p^2-C*p+B := by nlinarith only [sq_nonneg (2*A*p-C),hA,hd]
  have h₂ : 0 ≤ (A*p^2-C*p+B)*q := mul_nonneg h₁ hq.le
  have h₃ : (A*p^2-C*p+B)*q = A*p-C+B*q := by linear_combination (A*p-C)*h
  linarith only [h₂,h₃]

theorem hA_low (z : ℝ) : 0.142 ≤ hA z := by
  have := amgm (A:=1.765) (B:=0.65) (C:=2.142) (by norm_num) (inv_e z) (by norm_num) (Real.exp_pos _)
  unfold hA
  linarith only [this]

theorem hiA_le (z : ℝ) : hiA z ≤ hA z := by
  have p := Real.exp_pos (z/2)
  have q := Real.exp_pos (-(z/2))
  refine max_le ?_ ?_
  · unfold hA
    rcases le_total z (0.67) with hz|hz
    · have t0 := tan_exp (z:=1.3909) (L:=0.33) (by norm_num) (by pexp) (z/2)
      have t1 := tan_exp (z:=0.7189) (L:=-0.33) (by norm_num) (by pexp) (-(z/2))
      linarith only [t0,t1,hz]
    · have t0 := tan_exp (z:=1.4049) (L:=0.34) (by norm_num) (by pexp) (z/2)
      have t1 := tan_exp (z:=0.7117) (L:=-0.34) (by norm_num) (by pexp) (-(z/2))
      linarith only [t0,t1,hz]
  rw [half_e]
  unfold hA
  have := mul_le_mul_of_nonneg_right e8_range.2 p.le
  linarith only [this,q]

theorem hC_pos (z : ℝ) : 0 < hC z := by unfold hC;positivity

/-- `hiA (-z)` below both ends of the segment from `hC z` to `hC z+hD z`. -/
theorem hiA_C (z : ℝ) : hiA (-z) ≤ hC z := by
  have p := Real.exp_pos (-(z/2))
  refine max_le ?_ ?_
  · unfold hC
    have h₁ := tan_exp (z:=1.4) (L:=0.35) (by norm_num) (by have := cubic_exp 0.35;norm_num at this ⊢;linarith only [this]) (-z)
    have h₂ := tan_exp (z:=1.6) (L:=0.5) (by norm_num) (by have := cubic_exp 0.5;norm_num at this ⊢;linarith only [this]) (-z)
    linarith only [h₁,h₂]
  rw [show -z/2-1/8 = -(z/2)-1/8 by ring,sub_eq_add_neg (-(z/2)),Real.exp_add]
  unfold hC
  rw [show -z = -(z/2)+-(z/2) by ring,Real.exp_add (-(z/2)) (-(z/2))]
  have := mul_le_mul_of_nonneg_right e8_range.2 p.le
  nlinarith only [this,sq_nonneg (Real.exp (-(z/2))-1.3576923)]
theorem hiA_D (z : ℝ) : hiA (-z) ≤ hC z+hD z := by
  have p := Real.exp_pos (-(z/2))
  refine max_le ?_ ?_
  · unfold hC hD
    rcases le_total z (0.62) with hz|hz
    · have t0 := tan_exp (z:=0.7371) (L:=-0.305) (by norm_num) (by pexp) (-(z/2))
      have t1 := tan_exp (z:=0.5433) (L:=-0.61) (by norm_num) (by pexp) (-z)
      linarith only [t0,t1,hz]
    · have t0 := tan_exp (z:=0.7297) (L:=-0.315) (by norm_num) (by pexp) (-(z/2))
      have t1 := tan_exp (z:=0.5325) (L:=-0.63) (by norm_num) (by pexp) (-z)
      linarith only [t0,t1,hz]
  rw [show -z/2-1/8 = -(z/2)-1/8 by ring,sub_eq_add_neg (-(z/2)),Real.exp_add]
  unfold hD
  have := mul_le_mul_of_nonneg_right e8_range.2 p.le
  linarith only [this,hC_pos z]
/-- Every mixture. -/
theorem hiA_mix (z : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : hiA (-z) ≤ hC z+t*hD z := by
  have := add_le_add (mul_le_mul_of_nonneg_left (hiA_C z) (sub_nonneg.mpr h₁)) (mul_le_mul_of_nonneg_left (hiA_D z) h₀)
  linarith only [this]

theorem hB_low (z : ℝ) : 1.07 ≤ hB z := by
  unfold hB
  rcases le_total z (1.14) with hz|hz
  · have t0 := tan_exp (z:=1.7594) (L:=0.565) (by norm_num) (by pexp) (z/2)
    have t1 := tan_exp (z:=0.3230) (L:=-1.13) (by norm_num) (by pexp) (-z)
    linarith only [t0,t1,hz]
  · have t0 := tan_exp (z:=1.7771) (L:=0.575) (by norm_num) (by pexp) (z/2)
    have t1 := tan_exp (z:=0.3166) (L:=-1.15) (by norm_num) (by pexp) (-z)
    linarith only [t0,t1,hz]

theorem hB_up (z : ℝ) : 0 ≤ 8.825*Real.exp (z/2)+3.5*Real.exp (-z)-10.96-4*z := by
  rcases le_total z (0.59) with hz|hz
  · have t0 := tan_exp (z:=1.3364) (L:=0.29) (by norm_num) (by pexp) (z/2)
    have t1 := tan_exp (z:=0.5598) (L:=-0.58) (by norm_num) (by pexp) (-z)
    linarith only [t0,t1,hz]
  · have t0 := tan_exp (z:=1.3498) (L:=0.3) (by norm_num) (by pexp) (z/2)
    have t1 := tan_exp (z:=0.5488) (L:=-0.6) (by norm_num) (by pexp) (-z)
    linarith only [t0,t1,hz]
theorem hB_dn (z : ℝ) : 0 ≤ 5.295*Real.exp (z/2)+10.5*Real.exp (-z)-6.96-4*z := by
  rcases le_total z (1.65) with hz|hz
  · have t0 := tan_exp (z:=2.2704) (L:=0.82) (by norm_num) (by pexp) (z/2)
    have t1 := tan_exp (z:=0.1939) (L:=-1.64) (by norm_num) (by pexp) (-z)
    linarith only [t0,t1,hz]
  · have t0 := tan_exp (z:=2.2933) (L:=0.83) (by norm_num) (by pexp) (z/2)
    have t1 := tan_exp (z:=0.1901) (L:=-1.66) (by norm_num) (by pexp) (-z)
    linarith only [t0,t1,hz]
theorem hB_two (z : ℝ) : 0 ≤ 16.7675*Real.exp (z/2)+14*Real.exp (-z)-22.4-10*z := by
  rcases le_total z (1.11) with hz|hz
  · have t0 := tan_exp (z:=1.7332) (L:=0.55) (by norm_num) (by pexp) (z/2)
    have t1 := tan_exp (z:=0.3328) (L:=-1.1) (by norm_num) (by pexp) (-z)
    linarith only [t0,t1,hz]
  · have t0 := tan_exp (z:=1.7506) (L:=0.56) (by norm_num) (by pexp) (z/2)
    have t1 := tan_exp (z:=0.3262) (L:=-1.12) (by norm_num) (by pexp) (-z)
    linarith only [t0,t1,hz]

/-- Four times the limit of `loA` is below `4.2*hB`. -/
theorem hD_hB (z : ℝ) : 4*(-hD z) ≤ 4.2*hB z := by
  unfold hD hB
  rcases le_total z (1.3) with hz|hz
  · have t0 := tan_exp (z:=1.9059) (L:=0.645) (by norm_num) (by pexp) (z/2)
    have t1 := tan_exp (z:=0.2752) (L:=-1.29) (by norm_num) (by pexp) (-z)
    have t2 := tan_exp (z:=0.5246) (L:=-0.645) (by norm_num) (by pexp) (-(z/2))
    linarith only [t0,t1,t2,hz]
  · have t0 := tan_exp (z:=1.9251) (L:=0.655) (by norm_num) (by pexp) (z/2)
    have t1 := tan_exp (z:=0.2698) (L:=-1.31) (by norm_num) (by pexp) (-z)
    have t2 := tan_exp (z:=0.5194) (L:=-0.655) (by norm_num) (by pexp) (-(z/2))
    linarith only [t0,t1,t2,hz]

theorem tan3_exp (hz : 0 ≤ z) (h : z ≤ Real.exp L) (w : ℝ) :
    z*(1+(w-L)+(w-L)^2/2+(w-L)^3/6) ≤ Real.exp w := by
  have h₁ := cubic_exp (w-L)
  have h₂ : Real.exp w = Real.exp L*Real.exp (w-L) := by rw [←Real.exp_add];ring_nf
  rcases le_total 0 (1+(w-L)+(w-L)^2/2+(w-L)^3/6) with h₃|h₃
  · rw [h₂]
    exact mul_le_mul h h₁ h₃ (Real.exp_pos _).le
  exact (mul_nonpos_of_nonneg_of_nonpos hz h₃).trans (Real.exp_pos _).le

theorem hiB_pos (hz : 0 ≤ z) : hiB z ≤ hB z := by
  have p := Real.exp_pos (z/2)
  have q := Real.exp_pos (-z)
  unfold hB
  refine max_le ?_ ?_
  · have h₁ := tan3_exp (z:=2.7182) (L:=1) (by norm_num) (by pexp) (z/2)
    have h₂ := tan3_exp (z:=0.1353) (L:=-2) (by norm_num) (by pexp) (-z)
    nlinarith only [h₁,h₂,mul_nonneg hz (sq_nonneg (z-1.96)),sq_nonneg (z-1.96)]
  rw [half_e]
  have := mul_le_mul_of_nonneg_right e8_range.2 p.le
  linarith only [this,q]

theorem hiB_neg (hz : 0 ≤ z) (hz' : z ≤ 1.65) : hiB z ≤ hB (-z) := by
  have p := Real.exp_pos (z/2)
  have h₁ := Real.add_one_le_exp (-z/2)
  have h₂ := Real.add_one_le_exp z
  unfold hB
  rw [neg_neg]
  refine max_le ?_ ?_
  · nlinarith only [h₁,h₂,mul_nonneg hz (sub_nonneg.mpr hz')]
  rw [half_e,sq_e z]
  have := mul_le_mul_of_nonneg_right e8_range.2 p.le
  nlinarith only [this,h₁,hz,sq_nonneg (Real.exp (z/2)-0.5043)]

theorem hiB_le (h : -1.65 ≤ z) : max (hiB |z|) 0 ≤ hB z := by
  refine max_le ?_ (by linarith only [hB_low z])
  rcases le_total 0 z with k|k
  · rw [abs_of_nonneg k];exact hiB_pos k
  rw [abs_of_nonpos k]
  have := hiB_neg (z:=-z) (by linarith only [k]) (by linarith only [h])
  rwa [neg_neg] at this

/-! ### Logarithmic derivatives of `hA` -/
theorem hA_up (z : ℝ) : 0 ≤ 1.765*Real.exp (z/2)-3+1.3*Real.exp (-(z/2)) := by
  have := amgm (A:=1.765) (B:=1.3) (C:=3) (by norm_num) (inv_e z) (by norm_num) (Real.exp_pos _)
  linarith only [this]
theorem hA_dn (z : ℝ) : 0 ≤ 3.53*Real.exp (z/2)-3+0.65*Real.exp (-(z/2)) := by
  have := amgm (A:=3.53) (B:=0.65) (C:=3) (by norm_num) (inv_e z) (by norm_num) (Real.exp_pos _)
  linarith only [this]

end Wits.Gaussian.V14.R17
end
