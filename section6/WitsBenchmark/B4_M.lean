/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PanStatements

@[expose] public section

/-! ### B4 -/
section
/-! Lane B, part 4: the error of the sums of one cell at one mesh point. -/
set_option autoImplicit false
noncomputable section
namespace PanPlan
open Finset Real

theorem exp_tail {y : ℝ} (hy : 0 ≤ y) (n : ℕ) : exp y-∑ m ∈ Finset.range n, y^m/m.factorial ≤ y^n/n.factorial*exp y := by
  have hs := Real.summable_pow_div_factorial y
  have he : exp y = ∑' m : ℕ, y^m/m.factorial := by rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  have h₁ : exp y-∑ m ∈ Finset.range n, y^m/m.factorial = ∑' m : ℕ, y^(m+n)/(m+n).factorial := by
    rw [he,←hs.sum_add_tsum_nat_add n]; ring
  have hs' := (summable_nat_add_iff n).mpr hs
  rw [h₁]
  conv_rhs => rw [he,←tsum_mul_left]
  refine hs'.tsum_le_tsum (fun m => ?_) (hs.mul_left _)
  have h₂ : (m.factorial*n.factorial:ℝ) ≤ (m+n).factorial := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add m n)
  have h₃ : (0:ℝ) < m.factorial*n.factorial := by positivity
  calc y^(m+n)/(m+n).factorial ≤ y^(m+n)/(m.factorial*n.factorial) := div_le_div_of_nonneg_left (by positivity) h₃ h₂
    _ = _ := by rw [pow_add]; field_simp; (try ring)
theorem exp_rem (u : ℝ) (n : ℕ) : |exp u-∑ m ∈ Finset.range n, u^m/m.factorial| ≤ |u|^n/n.factorial*exp |u| := by
  have h := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (u:ℂ) n
  have e : Complex.exp (u:ℂ)-∑ m ∈ Finset.range n, (u:ℂ)^m/m.factorial = ((exp u-∑ m ∈ Finset.range n, u^m/m.factorial:ℝ):ℂ) := by push_cast; rfl
  rw [e,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at h
  exact h.trans (exp_tail (abs_nonneg _) n)

section
variable {ι : Type*} [Fintype ι] {m o : ι → ℝ} {S K L x : ℝ}
/-- moment `n` and the two exact sums; `L = l/135` is the distance to the centre, `x = l/540` -/
def mom (K : ℝ) (m o : ι → ℝ) (n : ℕ) : ℝ := K*∑ j, m j*exp (-(o j^2/2))*(4*o j)^n
def wex (K : ℝ) (m o : ι → ℝ) (L : ℝ) (q : ℕ) : ℝ := K*∑ j, m j*exp (-((L-o j)^2/2))*(4*o j)^q

theorem mom_even (hK : 0 ≤ K) (hm : ∀ j, 0 ≤ m j) {n : ℕ} (hn : Even n) : 0 ≤ mom K m o n :=
  mul_nonneg hK (sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hm j) (exp_pos _).le) (hn.pow_nonneg _))
theorem mom_abs (hK : 0 ≤ K) (hm : ∀ j, 0 ≤ m j) (ho : ∀ j, |o j| ≤ S) (n : ℕ) : |mom K m o n| ≤ (4*S)^n*mom K m o 0 := by
  rw [mom,mom,abs_mul,abs_of_nonneg hK,mul_left_comm,mul_sum]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)) hK
  have h₀ : 0 ≤ m j*exp (-(o j^2/2)) := mul_nonneg (hm j) (exp_pos _).le
  rw [abs_mul,abs_of_nonneg h₀,pow_zero,mul_one,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ h₀
  rw [abs_pow,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact pow_le_pow_left₀ (by positivity) (by linarith [ho j]) n
/-- Taylor sum of the exact sum -/
theorem wex_taylor (hK : 0 ≤ K) (hm : ∀ j, 0 ≤ m j) (ho : ∀ j, |o j| ≤ S) (hx : L = 4*x) (q : ℕ) :
    |wex K m o L q-exp (-(L^2/2))*∑ n ∈ Finset.range 20, x^n/n.factorial*mom K m o (n+q)| ≤
      exp (-(L^2/2))*(|x|^20/Nat.factorial 20*exp (4*S*|x|))*(4*S)^q*mom K m o 20 := by
  have e₁ : exp (-(L^2/2))*∑ n ∈ Finset.range 20, x^n/n.factorial*mom K m o (n+q) =
      K*∑ j, m j*exp (-(o j^2/2))*(4*o j)^q*exp (-(L^2/2))*∑ n ∈ Finset.range 20, (x*(4*o j))^n/n.factorial := by
    simp only [mom,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun n _ => ?_
    rw [mul_pow,pow_add]; ring
  have e₂ : wex K m o L q = K*∑ j, m j*exp (-(o j^2/2))*(4*o j)^q*exp (-(L^2/2))*exp (x*(4*o j)) := by
    rw [wex]; congr 1
    refine sum_congr rfl fun j _ => ?_
    have : exp (-((L-o j)^2/2)) = exp (-(o j^2/2))*exp (-(L^2/2))*exp (x*(4*o j)) := by
      rw [←exp_add,←exp_add]; congr 1; rw [hx]; ring
    rw [this]; ring
  have e₃ : exp (-(L^2/2))*(|x|^20/Nat.factorial 20*exp (4*S*|x|))*(4*S)^q*mom K m o 20 =
      K*∑ j, m j*exp (-(o j^2/2))*exp (-(L^2/2))*((4*S)^q*(|x|^20/Nat.factorial 20*(4*o j)^20*exp (4*S*|x|))) := by
    rw [mom]; simp only [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [e₁,e₂,e₃,←mul_sub,←sum_sub_distrib,abs_mul,abs_of_nonneg hK]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)) hK
  have h₀ : 0 ≤ m j*exp (-(o j^2/2))*exp (-(L^2/2)) := mul_nonneg (mul_nonneg (hm j) (exp_pos _).le) (exp_pos _).le
  have hS : 0 ≤ S := (abs_nonneg _).trans (ho j)
  have h₄ : |4*o j| ≤ 4*S := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith [ho j]
  rw [←mul_sub,show m j*exp (-(o j^2/2))*(4*o j)^q*exp (-(L^2/2)) = m j*exp (-(o j^2/2))*exp (-(L^2/2))*(4*o j)^q by ring,abs_mul,abs_mul,abs_of_nonneg h₀,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h₀
  rw [abs_pow]
  refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h₄ q) ((exp_rem _ 20).trans ?_) (abs_nonneg _) (by positivity)
  have h₅ : |x*(4*o j)|^20 = |x|^20*(4*o j)^20 := by rw [abs_mul,mul_pow,Even.pow_abs (by decide : Even 20) (4*o j)]
  have h₆ : exp |x*(4*o j)| ≤ exp (4*S*|x|) := exp_le_exp.mpr (by rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_right h₄ (abs_nonneg _))
  rw [h₅,show |x|^20*(4*o j)^20/(Nat.factorial 20:ℝ) = |x|^20/Nat.factorial 20*(4*o j)^20 by ring]
  exact mul_le_mul_of_nonneg_left h₆ (mul_nonneg (by positivity) (Even.pow_nonneg (by decide) _))
end

/-- the errors of the literal moments in a sum -/
def Pm (x : ℝ) (q : ℕ) : ℝ := ∑ n ∈ Finset.range 20, x^n/n.factorial*momErr (n+q)
theorem momErr_nonneg (n : ℕ) : 0 ≤ momErr n := by
  unfold momErr; split_ifs with h
  · positivity
  · have : (8:ℝ) ≤ n := by exact_mod_cast (not_le.mp h).le
    exact div_nonneg (by linarith) (by positivity)
theorem momErr_le {n : ℕ} (hn : n ≤ 20) : momErr n ≤ 1/2^57 := by
  unfold momErr; interval_cases n <;> norm_num

/-- the computed sums: digits `d` of the table row, moments `a` -/
theorem cell_error {ι : Type*} [Fintype ι] {m o : ι → ℝ} {S K L x Λ θ : ℝ} (hK : 0 ≤ K) (hm : ∀ j, 0 ≤ m j) (ho : ∀ j, |o j| ≤ S) (hx : L = 4*x)
    {d a : ℕ → ℝ} {s : ℝ} (hs : s = 1 ∨ s = -1) (hxs : x = s*|x|)
    (hd : ∑ n ∈ Finset.range 20, |d n-exp (-(L^2/2))*|x|^n/n.factorial| ≤ θ) (ha : ∀ n ≤ 20, |mom K m o n-a n| ≤ momErr n)
    (hΛ : ∀ n ≤ 20, (4*S)^n ≤ Λ) {q : ℕ} (hq : q ≤ 1) :
    |∑ n ∈ Finset.range 20, s^n*d n*a (n+q)-wex K m o L q| ≤ exp (-(L^2/2))*Pm |x| q+θ*(Λ*mom K m o 0+1/2^57)+
      exp (-(L^2/2))*(|x|^20/Nat.factorial 20*exp (4*S*|x|))*(4*S)^q*mom K m o 20 := by
  have h₀ := mom_even (o:=o) hK hm (n:=0) (by decide)
  have hsn : ∀ n : ℕ, |s^n| = 1 := fun n => by rcases hs with rfl | rfl <;> simp
  have hxn : ∀ n : ℕ, x^n = s^n*|x|^n := fun n => by rw [←mul_pow,←hxs]
  have hA : ∀ n ≤ 20, |a n| ≤ Λ*mom K m o 0+1/2^57 := fun n hn => by
    have h₁ := (mom_abs hK hm ho n).trans (mul_le_mul_of_nonneg_right (hΛ n hn) h₀)
    have h₂ := (ha n hn).trans (momErr_le hn)
    have := abs_sub_abs_le_abs_sub (a n) (mom K m o n)
    rw [abs_sub_comm] at h₂
    linarith
  have h₁ : |∑ n ∈ Finset.range 20, s^n*d n*a (n+q)-exp (-(L^2/2))*∑ n ∈ Finset.range 20, x^n/n.factorial*mom K m o (n+q)| ≤
      exp (-(L^2/2))*Pm |x| q+θ*(Λ*mom K m o 0+1/2^57) := by
    have hB : 0 ≤ Λ*mom K m o 0+1/2^57 := (abs_nonneg _).trans (hA 0 (by norm_num))
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_right hd hB) _)
    rw [Pm,mul_sum,mul_sum,sum_mul,←sum_sub_distrib,←sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
    have hn : n+q ≤ 20 := by have := Finset.mem_range.mp hn; omega
    have e : s^n*d n*a (n+q)-exp (-(L^2/2))*(x^n/n.factorial*mom K m o (n+q)) =
        s^n*(exp (-(L^2/2))*(|x|^n/n.factorial)*(a (n+q)-mom K m o (n+q))+(d n-exp (-(L^2/2))*|x|^n/n.factorial)*a (n+q)) := by rw [hxn]; ring
    rw [e,abs_mul,hsn,one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (by positivity),mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (exp_pos _).le
      rw [abs_sub_comm]; exact ha _ hn
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hA _ hn) (abs_nonneg _)
  have h₂ := wex_taylor (q:=q) hK hm ho hx
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
end PanPlan
end
end

/-! ### CS2 -/
section
/-! Lane C, analytic part: the mass at a mesh point, its size in terms of the nearest cell, and the error of one receiver value. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan
open Real Finset
open Wits.Gaussian (unitFactor)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff discreteW nodes_checked)
open Wits.Gaussian.V13.Flow (gauss)
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables (Family)

/-! ### Numbers -/
def K5 : ℝ := 5*√(2*π)
theorem sq2pi : √(2*π)*√(2*π) = 2*π := Real.mul_self_sqrt (by positivity)
theorem K5_pos : 0 < K5 := by unfold K5; positivity
theorem root_bd : 2.5066 ≤ √(2*π) ∧ √(2*π) ≤ 2.5067 := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_d6])
  · exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_d6]⟩
theorem K5_bd : 12.533 ≤ K5 ∧ K5 ≤ 12.5335 := by unfold K5; constructor <;> linarith [root_bd.1, root_bd.2]
theorem uf_eq : unitFactor = 1/√(2*π) := by unfold unitFactor; simp
theorem uf_K5 : 10*π*unitFactor = K5 := by
  have h : 0 < √(2*π) := by positivity
  rw [uf_eq, K5, mul_one_div, div_eq_iff h.ne', mul_assoc, sq2pi]; ring
theorem uf_pos : 0 < unitFactor := by rw [uf_eq]; positivity
theorem uf_le : unitFactor ≤ 0.39895 := by
  rw [uf_eq, div_le_iff₀ (by positivity)]; linarith [root_bd.1]

theorem exp_nat_le (n : ℕ) : exp n ≤ 2.7182818286^n := by
  rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_d9.le n
theorem exp_neg_nat_le (n : ℕ) : exp (-n) ≤ (1/2.7182818283)^n := by
  rw [Real.exp_neg, ← Real.exp_one_pow, ← inv_pow, one_div]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) Real.exp_one_gt_d9.le) n
theorem exp_small {x : ℝ} (hx : x < 1) : exp x ≤ 1/(1-x) := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h
  rw [le_div_iff₀ (by linarith)]
  have h0 := exp_pos x
  have h2 : exp x*(-x+1) ≤ exp x*(exp x)⁻¹ := mul_le_mul_of_nonneg_left h h0.le
  rw [mul_inv_cancel₀ h0.ne'] at h2; linarith
theorem e42 : exp (-42) ≤ 5.76e-19 := (exp_neg_nat_le 42).trans (by norm_num)
theorem e626 : exp 6.2664 ≤ 550 := by
  rw [show (6.2664:ℝ) = ((6:ℕ):ℝ)+0.2664 by norm_num, Real.exp_add]
  exact (mul_le_mul (exp_nat_le 6) (exp_small (by norm_num)) (exp_pos _).le (by positivity)).trans (by norm_num)
theorem e54 : exp 5.4832 ≤ 243 := by
  rw [show (5.4832:ℝ) = ((5:ℕ):ℝ)+((16:ℕ):ℝ)*0.0302 by norm_num, Real.exp_add, Real.exp_nat_mul]
  exact (mul_le_mul (exp_nat_le 5) (pow_le_pow_left₀ (exp_pos _).le (exp_small (by norm_num)) 16) (by positivity) (by positivity)).trans (by norm_num)
theorem e65 : exp 6.5632 ≤ 730 := by
  rw [show (6.5632:ℝ) = ((6:ℕ):ℝ)+((8:ℕ):ℝ)*0.0704 by norm_num, Real.exp_add, Real.exp_nat_mul]
  exact (mul_le_mul (exp_nat_le 6) (pow_le_pow_left₀ (exp_pos _).le (exp_small (by norm_num)) 8) (by positivity) (by positivity)).trans (by norm_num)
theorem e24 : exp 2.41 ≤ 20.1 := (exp_le_exp.mpr (by norm_num : (2.41:ℝ) ≤ ((3:ℕ):ℝ))).trans ((exp_nat_le 3).trans (by norm_num))
theorem e53 : (1:ℝ)/2^76*(1/5) ≤ exp (-53.55) := by
  have h1 : (0.35:ℝ) ≤ exp (-0.55+1)*exp (-1) := by
    rw [← Real.exp_add]; have := Real.add_one_le_exp (-0.55:ℝ); norm_num at this ⊢; linarith
  have h2 : exp (-53.55) = exp (-0.55)*(exp ((53:ℕ):ℝ))⁻¹ := by rw [← Real.exp_neg, ← Real.exp_add]; norm_num
  have h3 : (1/2.7182818286^53:ℝ) ≤ (exp ((53:ℕ):ℝ))⁻¹ := by rw [one_div]; exact inv_anti₀ (exp_pos _) (exp_nat_le 53)
  have h4 : (0.45:ℝ) ≤ exp (-0.55) := by have := Real.add_one_le_exp (-0.55:ℝ); linarith
  rw [h2]; exact le_trans (by norm_num) (mul_le_mul h4 h3 (by positivity) (exp_pos _).le)

/-! ### Contributions of the cells -/
variable {m : ℕ} (D : Desc m)
def ctr (i : Fin (m+1)) : ℝ := ((D.C i:ℝ)-8100)/135
/-- contribution of a cell to the mass, up to a constant -/
def part (i : Fin (m+1)) (y v : ℝ) : ℝ := ∑ j, (D.F v).nodeMass i j*exp (-((y-(D.F v).r i (ruleNode j))^2/2))
def tot (y v : ℝ) : ℝ := ∑ i, part D i y v
def p0 (i : Fin (m+1)) (v : ℝ) : ℝ := ∑ j, (D.F v).nodeMass i j*exp (-(D.off i (ruleNode j) v^2/2))

theorem r_off (i : Fin (m+1)) (y z v : ℝ) : y-(D.F v).r i z = (y-ctr D i)-D.off i z v := by unfold Desc.off ctr; ring
theorem total_eq (y v : ℝ) : (D.F v).gridTotal y = unitFactor*tot D y v := by
  rw [Family.gridTotal, tot, mul_sum]; refine sum_congr rfl fun i _ => ?_
  rw [discreteW, part, mul_sum]; refine sum_congr rfl fun j _ => ?_
  rw [Family.joint, Family.nodeMass, gauss]; ring
theorem moment_eq (y v : ℝ) : (D.F v).gridMoment y-y*(D.F v).gridTotal y =
    unitFactor*∑ i, ∑ j, (D.F v).nodeMass i j*exp (-((y-(D.F v).r i (ruleNode j))^2/2))*((D.F v).r i (ruleNode j)-y) := by
  rw [Family.gridMoment, Family.gridTotal, mul_sum, mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun i _ => ?_
  rw [discreteW, discreteW, mul_sum, mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun j _ => ?_
  rw [Family.joint, Family.nodeMass, gauss]; ring
theorem massAt_eq (hm : ℕ) (y v : ℝ) : massAt D hm y v = 2^hm/2^16*K5*tot D y v := by
  rw [massAt, total_eq, ← uf_K5]; ring
theorem amp_eq (i : Fin (m+1)) (v : ℝ) : D.amp i 0 v = 2^(D.sh i)/2^16*K5*p0 D i v := by
  rw [Desc.amp, K5, p0]; simp

variable {D}
/-- what is used of `Good` at a phase of the panel -/
structure At (D : Desc m) (v : ℝ) : Prop where
  pos : ∀ i j, 0 < (D.F v).nodeMass i j
  lim : ∀ i j, |(D.F v).r i (ruleNode j)| ≤ 45
  total : ∑ i, ∑ j, (D.F v).nodeMass i j ≤ 1.01
theorem at_of (h : D.Good) {v : ℝ} (hv : |v| ≤ 1) : At D v :=
  ⟨fun i j => (h.cloud _ (h.range v hv)).positive (i,j), fun i j => (h.cloud _ (h.range v hv)).limits (i,j), h.total _ (h.range v hv)⟩
theorem off_le (hs : Sizes D) (i : Fin (m+1)) {z v : ℝ} (hz : |z| ≤ 1.15) (hv : |v| ≤ 1) : |D.off i z v| ≤ 0.2701 := (hs.off i z v hz hv).1
theorem node_le (j : Fin 48) : |ruleNode j| ≤ 1.15 := (nodes_checked j).2.le.trans (by norm_num)

theorem part_pos {v : ℝ} (h : At D v) (i : Fin (m+1)) (y : ℝ) : 0 < part D i y v :=
  sum_pos (fun j _ => mul_pos (h.pos i j) (exp_pos _)) univ_nonempty
theorem tot_pos {v : ℝ} (h : At D v) (y : ℝ) : 0 < tot D y v := sum_pos (fun i _ => part_pos h i y) univ_nonempty
theorem part_le_tot {v : ℝ} (h : At D v) (i : Fin (m+1)) (y : ℝ) : part D i y v ≤ tot D y v :=
  single_le_sum (f := fun i => part D i y v) (fun i _ => (part_pos h i y).le) (mem_univ i)

theorem exp_two {x o : ℝ} (ho : |o| ≤ 0.2701) : exp (-(x^2/2)-0.2701*|x|)*exp (-(o^2/2)) ≤ exp (-((x-o)^2/2)) ∧
    exp (-((x-o)^2/2)) ≤ exp (-(x^2/2)+0.2701*|x|)*exp (-(o^2/2)) := by
  have h1 : |x*o| ≤ |x| * 0.2701 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ho (abs_nonneg _)
  have h2 := abs_le.mp h1
  rw [← Real.exp_add, ← Real.exp_add]
  constructor <;> refine exp_le_exp.mpr ?_ <;> nlinarith [h2.1, h2.2]

theorem part_two (hs : Sizes D) {v : ℝ} (hv : |v| ≤ 1) (h : At D v) (i : Fin (m+1)) (y : ℝ) :
    exp (-((y-ctr D i)^2/2)-0.2701*|y-ctr D i|)*p0 D i v ≤ part D i y v ∧ part D i y v ≤ exp (-((y-ctr D i)^2/2)+0.2701*|y-ctr D i|)*p0 D i v := by
  rw [p0, part, mul_sum, mul_sum]
  constructor <;> refine sum_le_sum fun j _ => ?_ <;> rw [r_off, mul_left_comm]
  · exact mul_le_mul_of_nonneg_left (exp_two (off_le hs i (node_le j) hv)).1 (h.pos i j).le
  · exact mul_le_mul_of_nonneg_left (exp_two (off_le hs i (node_le j) hv)).2 (h.pos i j).le

theorem p0_two (hs : Sizes D) {v : ℝ} (hv : |v| ≤ 1) (i : Fin (m+1)) : 0.187/(2^(D.sh i)*K5) ≤ p0 D i v ∧ p0 D i v ≤ 8.001/(2^(D.sh i)*K5) := by
  have h := hs.mass i v hv
  rw [amp_eq] at h
  have hK : (0:ℝ) < 2^(D.sh i)*K5 := mul_pos (by positivity) K5_pos
  have e : 2^(D.sh i)/2^16*K5*p0 D i v = p0 D i v*(2^(D.sh i)*K5)/2^16 := by ring
  rw [e] at h
  constructor
  · rw [div_le_iff₀ hK]; exact (div_le_div_iff_of_pos_right (by positivity)).mp h.1
  · rw [le_div_iff₀ hK]; exact (div_le_div_iff_of_pos_right (by positivity)).mp h.2

/-- `n` is the cell whose centre is nearest to `y`; far cells are much farther -/
structure Near (D : Desc m) (y : ℝ) (n : Fin (m+1)) : Prop where
  dist : |y-ctr D n| ≤ 1361/135
  all : ∀ i, |y-ctr D n| ≤ |y-ctr D i|+0.0075 ∧ (11.6 < |y-ctr D i| → |y-ctr D n|+6.29 ≤ |y-ctr D i|)
  ex : D.sh n ≤ 48

theorem dist_lo (hs : Sizes D) {v z y : ℝ} (hv : |v| ≤ 1) (hz : |z| ≤ 1.15) (i : Fin (m+1)) : |y-ctr D i|-0.2701 ≤ |y-(D.F v).r i z| := by
  rw [r_off]; have := abs_sub_abs_le_abs_sub (y-ctr D i) (D.off i z v); linarith [off_le hs i hz hv]
theorem dist_hi (hs : Sizes D) {v z y : ℝ} (hv : |v| ≤ 1) (hz : |z| ≤ 1.15) (i : Fin (m+1)) : |y-(D.F v).r i z| ≤ |y-ctr D i|+0.2701 := by
  rw [r_off]; have := abs_sub (y-ctr D i) (D.off i z v); linarith [off_le hs i hz hv]

/-- signals of far cells -/
theorem far_term {u d : ℝ} (hu : 0 ≤ u) (h1 : 11.3299 ≤ d) (h2 : u+5.7498 ≤ d) : exp (-(d^2/2))*(1+d) ≤ 2*exp (-42)*exp (-(u^2/2)) := by
  have h3 : 1+d ≤ 2*exp (d/2) := by linarith [Real.add_one_le_exp (d/2)]
  have h4 : u^2 ≤ (d-5.7498)^2 := pow_le_pow_left₀ hu (by linarith) 2
  calc exp (-(d^2/2))*(1+d) ≤ exp (-(d^2/2))*(2*exp (d/2)) := mul_le_mul_of_nonneg_left h3 (exp_pos _).le
    _ = 2*exp (-(d^2/2)+d/2) := by rw [Real.exp_add]; ring
    _ ≤ 2*exp (-42+-(u^2/2)) := by refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num); nlinarith
    _ = _ := by rw [Real.exp_add]; ring

theorem far_sum (hs : Sizes D) {v y : ℝ} (hv : |v| ≤ 1) (h : At D v) {n : Fin (m+1)} (hn : Near D y n) :
    ∑ i, (if |y-ctr D i| ≤ 11.6 then 0 else ∑ j, (D.F v).nodeMass i j*(exp (-((y-(D.F v).r i (ruleNode j))^2/2))*(1+|y-(D.F v).r i (ruleNode j)|))) ≤ 0.03*part D n y v := by
  set u := |y-ctr D n|+0.2701 with hu
  have hu0 : 0 ≤ u := by positivity
  have h1 : ∀ i, (if |y-ctr D i| ≤ 11.6 then 0 else ∑ j, (D.F v).nodeMass i j*(exp (-((y-(D.F v).r i (ruleNode j))^2/2))*(1+|y-(D.F v).r i (ruleNode j)|))) ≤
      (∑ j, (D.F v).nodeMass i j)*(2*exp (-42)*exp (-(u^2/2))) := by
    intro i
    split_ifs with hi
    · exact mul_nonneg (sum_nonneg fun j _ => (h.pos i j).le) (by positivity)
    · rw [sum_mul]; refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (h.pos i j).le
      have h2 := dist_lo hs hv (node_le j) i (y := y)
      have h3 := (hn.all i).2 (not_le.mp hi)
      rw [← sq_abs (y-(D.F v).r i (ruleNode j))]
      exact far_term hu0 (by linarith [not_le.mp hi]) (by rw [hu]; linarith)
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [← sum_mul]
  have h2 := (part_two hs hv h n y).1
  have h3 := (p0_two hs hv n).1
  have h4 : 0.187/(2^48*K5) ≤ p0 D n v := le_trans (div_le_div_of_nonneg_left (by norm_num) (mul_pos (by positivity) K5_pos)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn.ex) K5_pos.le)) h3
  have h5 : exp (-(u^2/2)) ≤ exp (-((y-ctr D n)^2/2)-0.2701*|y-ctr D n|) := by
    refine exp_le_exp.mpr ?_; rw [hu]; nlinarith [sq_abs (y-ctr D n)]
  have h6 : (5.2e-17:ℝ) ≤ 0.187/(2^48*K5) := by
    rw [le_div_iff₀ (mul_pos (by positivity) K5_pos)]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left K5_bd.2 (by positivity)) (by norm_num)) (by norm_num)
  have h7 : exp (-(u^2/2))*5.2e-17 ≤ part D n y v :=
    (mul_le_mul h5 (h6.trans h4) (by norm_num) (exp_pos _).le).trans h2
  have h8 := exp_pos (-(u^2/2))
  calc (∑ i, ∑ j, (D.F v).nodeMass i j)*(2*exp (-42)*exp (-(u^2/2))) ≤ 1.01*(2*5.76e-19*exp (-(u^2/2))) := by
        refine mul_le_mul h.total ?_ (by positivity) (by norm_num)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e42 (by norm_num)) h8.le
    _ ≤ 0.03*(exp (-(u^2/2))*5.2e-17) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by norm_num)

theorem far_part (hs : Sizes D) {v y : ℝ} (hv : |v| ≤ 1) (h : At D v) {n : Fin (m+1)} (hn : Near D y n) :
    ∑ i, (if |y-ctr D i| ≤ 11.6 then 0 else part D i y v) ≤ 0.03*part D n y v := by
  refine (sum_le_sum fun i _ => ?_).trans (far_sum hs hv h hn)
  split_ifs
  · exact le_rfl
  · refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (h.pos i j).le
    exact le_mul_of_one_le_right (exp_pos _).le (by linarith [abs_nonneg (y-(D.F v).r i (ruleNode j))])

/-- the mass at the centre of the panel is not much larger than at any other phase -/
theorem tot_ratio (hs : Sizes D) {v y : ℝ} (hv : |v| ≤ 1) (h : At D v) (h0 : At D 0) {n : Fin (m+1)} (hn : Near D y n) : tot D y 0 ≤ 2^15*tot D y v := by
  have hv0 : |(0:ℝ)| ≤ 1 := by norm_num
  have key : ∀ i, |y-ctr D i| ≤ 11.6 → part D i y 0 ≤ 23540*part D i y v := by
    intro i hi
    have a1 := (part_two hs hv0 h0 i y).2
    have a2 := (part_two hs hv h i y).1
    have a3 := (p0_two hs hv0 i).2
    have a4 := (p0_two hs hv i).1
    have hK : (0:ℝ) < 2^(D.sh i)*K5 := mul_pos (by positivity) K5_pos
    have a5 : p0 D i 0 ≤ 42.8*p0 D i v := by
      refine a3.trans (le_trans ?_ (mul_le_mul_of_nonneg_left a4 (by norm_num)))
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) hK.le
    have hp : 0 ≤ p0 D i v := le_trans (by positivity) a4
    have a6 : exp (-((y-ctr D i)^2/2)+0.2701*|y-ctr D i|) ≤ 550*exp (-((y-ctr D i)^2/2)-0.2701*|y-ctr D i|) := by
      rw [show -((y-ctr D i)^2/2)+0.2701*|y-ctr D i| = 0.5402*|y-ctr D i|+(-((y-ctr D i)^2/2)-0.2701*|y-ctr D i|) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right ((exp_le_exp.mpr (by linarith)).trans e626) (exp_pos _).le
    calc part D i y 0 ≤ _ := a1
      _ ≤ (550*exp (-((y-ctr D i)^2/2)-0.2701*|y-ctr D i|))*(42.8*p0 D i v) := mul_le_mul a6 a5 (le_trans (by positivity) (p0_two hs hv0 i).1) (by positivity)
      _ = 23540*(exp (-((y-ctr D i)^2/2)-0.2701*|y-ctr D i|)*p0 D i v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a2 (by norm_num)
  have hf := far_part hs hv0 h0 hn
  have hn1 := key n (hn.dist.trans (by norm_num))
  have hsum : tot D y 0 = ∑ i, (if |y-ctr D i| ≤ 11.6 then part D i y 0 else 0)+∑ i, (if |y-ctr D i| ≤ 11.6 then 0 else part D i y 0) := by
    rw [tot, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by split_ifs <;> simp
  have h1 : ∑ i, (if |y-ctr D i| ≤ 11.6 then part D i y 0 else 0) ≤ 23540*tot D y v := by
    rw [tot, mul_sum]; refine sum_le_sum fun i _ => ?_
    split_ifs with hi
    · exact key i hi
    · exact mul_nonneg (by norm_num) (part_pos h i y).le
  have h2 := part_le_tot h n y
  rw [hsum]; linarith [tot_pos h y]

/-- the receiver is within 12 of the mesh point -/
theorem grid_close (hs : Sizes D) {v y : ℝ} (hv : |v| ≤ 1) (h : At D v) {n : Fin (m+1)} (hn : Near D y n) : |(D.F v).grid y-y| ≤ 12 := by
  have hp : 0 < (D.F v).gridTotal y := by rw [total_eq]; exact mul_pos uf_pos (tot_pos h y)
  have e : (D.F v).grid y-y = ((D.F v).gridMoment y-y*(D.F v).gridTotal y)/(D.F v).gridTotal y := by rw [Family.grid]; field_simp; (try ring)
  rw [e, moment_eq, total_eq, mul_div_mul_left _ _ uf_pos.ne', abs_div, abs_of_pos (tot_pos h y), div_le_iff₀ (tot_pos h y)]
  have h1 : ∀ i, |∑ j, (D.F v).nodeMass i j*exp (-((y-(D.F v).r i (ruleNode j))^2/2))*((D.F v).r i (ruleNode j)-y)| ≤
      11.8701*part D i y v+(if |y-ctr D i| ≤ 11.6 then 0 else ∑ j, (D.F v).nodeMass i j*(exp (-((y-(D.F v).r i (ruleNode j))^2/2))*(1+|y-(D.F v).r i (ruleNode j)|))) := by
    intro i
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h2 : ∀ j, |(D.F v).nodeMass i j*exp (-((y-(D.F v).r i (ruleNode j))^2/2))*((D.F v).r i (ruleNode j)-y)| =
        (D.F v).nodeMass i j*exp (-((y-(D.F v).r i (ruleNode j))^2/2))*|y-(D.F v).r i (ruleNode j)| := fun j => by
      rw [abs_mul, abs_of_pos (mul_pos (h.pos i j) (exp_pos _)), abs_sub_comm]
    simp only [h2]
    split_ifs with hi
    · rw [add_zero, part, mul_sum]; refine sum_le_sum fun j _ => ?_
      rw [mul_comm (11.8701:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith [dist_hi hs hv (node_le j) i (y := y)]) (mul_pos (h.pos i j) (exp_pos _)).le
    · refine le_trans (sum_le_sum fun j _ => ?_) (le_add_of_nonneg_left (mul_nonneg (by norm_num) (part_pos h i y).le))
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le) (h.pos i j).le
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h1 i).trans ?_)
  rw [sum_add_distrib, ← mul_sum]
  have h3 := far_sum hs hv h hn
  have h4 := part_le_tot h n y
  have h5 := tot_pos h y
  show 11.8701*tot D y v+_ ≤ _
  linarith

/-- from one mesh point to the next -/
theorem tot_step {v y : ℝ} (h : At D v) (hy : |y| ≤ 56) : 1/4*tot D y v ≤ tot D (y+1/135) v := by
  rw [tot, tot, mul_sum]; refine sum_le_sum fun i _ => ?_
  rw [part, part, mul_sum]; refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ (h.pos i j).le
  set d := y-(D.F v).r i (ruleNode j) with hd
  have h1 : |d| ≤ 101 := (abs_sub _ _).trans (by linarith [h.lim i j])
  rw [show y+1/135-(D.F v).r i (ruleNode j) = d+1/135 by rw [hd]; ring]
  have h2 : (1/4:ℝ) ≤ exp (-0.75) := by have := Real.add_one_le_exp (-0.75:ℝ); linarith
  refine (mul_le_mul_of_nonneg_right h2 (exp_pos _).le).trans ?_
  rw [← Real.exp_add]; refine exp_le_exp.mpr ?_
  nlinarith [(abs_le.mp h1).2]

/-! ### The size of the density against the mass -/
theorem expo_end {x d : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1361/135) (h : x-0.2776 ≤ d) : x^2/2+0.2701*x-d^2/2 ≤ 5.4832 := by
  by_cases hc : 0.2776 ≤ x
  · have : (x-0.2776)^2 ≤ d^2 := pow_le_pow_left₀ (by linarith) h 2
    nlinarith
  · nlinarith [sq_nonneg d]
theorem expo_in {x d : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 40/9) (h : x-0.2776 ≤ d) : x^2/2+0.2701*x-d^2/2+d ≤ 6.5632 := by
  by_cases hc : 1.2776 ≤ x
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ d+(x-0.2776)-2 by linarith)]
  · nlinarith [sq_nonneg (d-1)]
theorem expo_in' {x d : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 40/9) (h : x-0.2776 ≤ d) : x^2/2+0.2701*x-d^2/2 ≤ 2.41 := by
  by_cases hc : 0.2776 ≤ x
  · have : (x-0.2776)^2 ≤ d^2 := pow_le_pow_left₀ (by linarith) h 2
    nlinarith
  · nlinarith [sq_nonneg d]

/-- the mass of the block at a point from its nearest cell -/
theorem mass_lo (hs : Sizes D) {v y : ℝ} (hv : |v| ≤ 1) (h : At D v) (n : Fin (m+1)) (hm : ℕ) :
    2^hm/2^16*0.187/2^(D.sh n)*exp (-((y-ctr D n)^2/2)-0.2701*|y-ctr D n|) ≤ massAt D hm y v := by
  have h1 := (part_two hs hv h n y).1.trans (part_le_tot h n y)
  have h2 := (p0_two hs hv n).1
  have h3 := (mul_le_mul_of_nonneg_left h2 (exp_pos (-((y-ctr D n)^2/2)-0.2701*|y-ctr D n|)).le).trans h1
  rw [massAt_eq]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (show 0 ≤ (2:ℝ)^hm/2^16*K5 from mul_nonneg (by positivity) K5_pos.le))
  have := K5_pos; field_simp; (try ring)

/-- density times tolerance against the mass: `X` bounds the exponent -/
theorem dens_le (hs : Sizes D) {v y z X w : ℝ} (hv : |v| ≤ 1) (h : At D v) {n i : Fin (m+1)} {hm t0 τ : ℕ}
    (ht : t0+D.sh n ≤ hm+τ)
    (hX : |y-ctr D n|^2/2+0.2701*|y-ctr D n|-|y-(D.F v).r i z|^2/2+w ≤ X) :
    gauss (y-(D.F v).r i z)*(48*2^t0*2^20/2^208/540) ≤ 0.1897*2^τ/2^172*exp X*exp (-w)*massAt D hm y v := by
  have h1 := mass_lo hs hv h n hm (y := y)
  have h2 : (2:ℝ)^t0 ≤ 2^hm*2^τ/2^(D.sh n) := by
    rw [le_div_iff₀ (by positivity), ← pow_add, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) ht
  set x := y-ctr D n
  set d := y-(D.F v).r i z
  have h3 : exp (-(d^2/2)) ≤ exp X*exp (-w)*exp (-(x^2/2)-0.2701*|x|) := by
    rw [← Real.exp_add, ← Real.exp_add]; refine exp_le_exp.mpr ?_
    rw [sq_abs, sq_abs] at hX; linarith
  have h4 : 0 ≤ massAt D hm y v := le_trans (by positivity) h1
  set A := (2:ℝ)^hm/2^(D.sh n)*exp (-(x^2/2)-0.2701*|x|) with hA
  have hA0 : 0 ≤ A := by positivity
  have h5 : A*(0.187/2^16) ≤ massAt D hm y v := by refine le_trans (le_of_eq ?_) h1; rw [hA]; ring
  have h6 : exp (-(d^2/2))*2^t0 ≤ exp X*exp (-w)*2^τ*A := by
    refine (mul_le_mul h3 h2 (by positivity) (by positivity)).trans (le_of_eq ?_); rw [hA]; ring
  have hE : 0 ≤ exp X*exp (-w)*2^τ := by positivity
  rw [gauss]
  calc unitFactor*exp (-(d^2/2))*(48*2^t0*2^20/2^208/540) = unitFactor*(48*2^20/2^208/540)*(exp (-(d^2/2))*2^t0) := by ring
    _ ≤ 0.39895*(48*2^20/2^208/540)*(exp X*exp (-w)*2^τ*A) := mul_le_mul (mul_le_mul_of_nonneg_right uf_le (by positivity)) h6 (by positivity) (by positivity)
    _ = exp X*exp (-w)*2^τ*(A*(0.187/2^16))*(0.39895*48/540/0.187/2^172) := by ring
    _ ≤ exp X*exp (-w)*2^τ*massAt D hm y v*(0.1897/2^172) := mul_le_mul (mul_le_mul_of_nonneg_left h5 hE) (by norm_num) (by positivity) (mul_nonneg hE h4)
    _ = _ := by ring

/-- the four admitted cases -/
inductive Tol (x : ℝ) (τ : ℕ) (κ : ℝ) : Prop
  | endC : x ≤ 1361/135 → τ ≤ 117 → κ = 2e-15 → Tol x τ κ
  | endF : x ≤ 1361/135 → τ ≤ 103 → κ = 8e-20 → Tol x τ κ
  | inC : x ≤ 40/9 → τ ≤ 120 → κ = 2e-15 → Tol x τ κ
  | inF : x ≤ 40/9 → τ ≤ 110 → κ = 8e-20 → Tol x τ κ

theorem resid_le (hs : Sizes D) {v y z κ : ℝ} (hv : |v| ≤ 1) (hz : |z| ≤ 1.15) (h : At D v) {n i : Fin (m+1)} (hn : Near D y n) {hm t0 τ : ℕ}
    (ht : t0+D.sh n ≤ hm+τ) (hc : Tol |y-ctr D n| τ κ) :
    gauss (y-(D.F v).r i z)*(48*2^t0*2^20/2^208/540) ≤ (0.9e-16*exp (-|y-(D.F v).r i z|)+0.99*κ)*massAt D hm y v := by
  have hM : 0 ≤ massAt D hm y v := le_trans (by positivity) (mass_lo hs hv h n hm (y := y))
  have hx := abs_nonneg (y-ctr D n)
  have hxd : |y-ctr D n|-0.2776 ≤ |y-(D.F v).r i z| := by linarith [(hn.all i).1, dist_lo hs hv hz i (y := y)]
  have pw : ∀ {a b : ℕ}, a ≤ b → (2:ℝ)^a ≤ 2^b := fun h => pow_le_pow_right₀ (by norm_num) h
  have hE := exp_pos (-|y-(D.F v).r i z|)
  rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine (dens_le hs hv h ht (X := 5.4832) (w := 0) (by linarith [expo_end hx h1 hxd])).trans (mul_le_mul_of_nonneg_right ?_ hM)
    rw [h3, neg_zero, Real.exp_zero, mul_one]
    refine le_trans (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pw h2) (by norm_num)) (by positivity)) e54 (exp_pos _).le (by positivity)) ?_
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity)); norm_num
  · refine (dens_le hs hv h ht (X := 5.4832) (w := 0) (by linarith [expo_end hx h1 hxd])).trans (mul_le_mul_of_nonneg_right ?_ hM)
    rw [h3, neg_zero, Real.exp_zero, mul_one]
    refine le_trans (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pw h2) (by norm_num)) (by positivity)) e54 (exp_pos _).le (by positivity)) ?_
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity)); norm_num
  · refine (dens_le hs hv h ht (X := 2.41) (w := 0) (by linarith [expo_in' hx h1 hxd])).trans (mul_le_mul_of_nonneg_right ?_ hM)
    rw [h3, neg_zero, Real.exp_zero, mul_one]
    refine le_trans (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pw h2) (by norm_num)) (by positivity)) e24 (exp_pos _).le (by positivity)) ?_
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity)); norm_num
  · refine (dens_le hs hv h ht (X := 6.5632) (w := |y-(D.F v).r i z|) (by linarith [expo_in hx h1 hxd])).trans (mul_le_mul_of_nonneg_right ?_ hM)
    rw [h3]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pw h2) (by norm_num)) (by positivity)) e65 (exp_pos _).le (by positivity)) hE.le) ?_
    refine le_trans (mul_le_mul_of_nonneg_right (show _ ≤ (0.9e-16:ℝ) by norm_num) hE.le) (le_add_of_nonneg_right (by norm_num))

theorem gauss_le (x : ℝ) : 0 ≤ gauss x ∧ gauss x ≤ 0.39895 := by
  rw [gauss]; refine ⟨mul_nonneg uf_pos.le (exp_pos _).le, ?_⟩
  refine (mul_le_mul uf_le (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])) (exp_pos _).le (by norm_num)).trans (by norm_num)

/-- **error of one receiver value**; `θ`, `ν` mass and moment, `β = 540 (b+60)` -/
theorem point_near (hs : Sizes D) {v y z κ θ ν β : ℝ} (hv : |v| ≤ 1) (hz : |z| ≤ 1.15) (h : At D v) (h0 : At D 0) {n i : Fin (m+1)} (hn : Near D y n) {hm t0 τ μ : ℕ}
    (ht : t0+D.sh n ≤ hm+τ) (hc : Tol |y-ctr D n| τ κ)
    (h1 : |θ-massAt D hm y v| ≤ 1e-3*massAt D hm y v)
    (h2 : gauss (y-(D.F v).r i z)*|ν/540-(60+(D.F v).grid y)*θ| ≤ 1.5e-15*exp (-|y-(D.F v).r i z|)*massAt D hm y v)
    (h3 : |θ*2^μ/2^20*β-ν*2^μ/2^20| ≤ 48*2^(t0+μ)/2^208+24/2^104*(|β|+1))
    (h4 : 0.49 ≤ 2^(hm+μ)/2^20*massAt D 0 y 0) (h5 : |β| ≤ 66560) :
    gauss (y-(D.F v).r i z)*|(β/540-60)-(D.F v).grid y| ≤ 1.6e-15*exp (-|y-(D.F v).r i z|)+κ := by
  have hr := resid_le hs hv hz h hn ht hc (i := i)
  have hg := gauss_le (y-(D.F v).r i z)
  set g := gauss (y-(D.F v).r i z)
  set E := exp (-|y-(D.F v).r i z|)
  have hE : 0 < E := exp_pos _
  set M := massAt D hm y v with hMd
  set G := (D.F v).grid y
  have hκ : 0 ≤ κ := by rcases hc with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> rw [h3] <;> norm_num
  have hκ' : 8e-20 ≤ κ := by rcases hc with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> rw [h3] <;> norm_num
  have hM : 0 < M := by rw [hMd, massAt_eq]; exact mul_pos (mul_pos (by positivity) K5_pos) (tot_pos h y)
  have hμ : (0:ℝ) < 2^μ := by positivity
  -- the mass after the shift is not small
  have k1 : 15 ≤ 2^μ*M := by
    have a1 : massAt D 0 y 0 ≤ 2^15*massAt D 0 y v := by
      rw [massAt_eq, massAt_eq, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (tot_ratio hs hv h h0 hn) (mul_nonneg (by positivity) K5_pos.le)
    have a2 : M = 2^hm*massAt D 0 y v := by rw [hMd, massAt_eq, massAt_eq]; ring
    have a3 := h4.trans (mul_le_mul_of_nonneg_left a1 (show (0:ℝ) ≤ 2^(hm+μ)/2^20 by positivity))
    have a4 : (2:ℝ)^(hm+μ)/2^20*(2^15*massAt D 0 y v) = 2^μ*M/32 := by rw [a2, pow_add]; ring
    rw [a4] at a3; linarith
  have k2 : |θ*β-ν| ≤ 48*2^t0*2^20/2^208+24/2^104*66561*2^20/2^μ := by
    have a1 : θ*2^μ/2^20*β-ν*2^μ/2^20 = (θ*β-ν)*(2^μ/2^20) := by ring
    rw [a1, abs_mul, abs_of_pos (show (0:ℝ) < 2^μ/2^20 by positivity), ← le_div_iff₀ (by positivity)] at h3
    refine h3.trans ?_
    have a2 : (48*2^(t0+μ)/2^208+24/2^104*(|β|+1))/(2^μ/2^20) = 48*2^t0*2^20/2^208+24/2^104*(|β|+1)*2^20/2^μ := by rw [pow_add]; field_simp; (try ring)
    rw [a2]; gcongr; linarith
  have k3 : 24/2^104*66561*2^20/2^μ ≤ (1.1e-20:ℝ)*M := by
    rw [div_le_iff₀ hμ]
    refine le_trans (show _ ≤ (1.1e-20:ℝ)*15 by norm_num) ?_
    nlinarith
  have k4 : θ*((β/540-60)-G) = (θ*β-ν)/540+(ν/540-(60+G)*θ) := by ring
  have hθ : (1-1e-3)*M ≤ θ := by linarith [(abs_le.mp h1).1]
  have hθ0 : 0 < θ := lt_of_lt_of_le (by nlinarith) hθ
  have k5 : g*|(β/540-60)-G| * θ ≤ (1.59e-15*E+0.99*κ+1e-23)*M := by
    have a1 : |(β/540-60)-G| * θ = |(θ*β-ν)/540+(ν/540-(60+G)*θ)| := by rw [← k4, abs_mul, abs_of_pos hθ0, mul_comm]
    rw [mul_assoc, a1]
    have a2 : |(θ*β-ν)/540| ≤ 48*2^t0*2^20/2^208/540+1.1e-20*M/540 := by
      rw [abs_div, abs_of_pos (show (0:ℝ) < 540 by norm_num), ← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
    calc _ ≤ g*(|(θ*β-ν)/540|+|ν/540-(60+G)*θ|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hg.1
      _ ≤ g*(48*2^t0*2^20/2^208/540+1.1e-20*M/540)+g*|ν/540-(60+G)*θ| := by rw [mul_add]; exact add_le_add_left (mul_le_mul_of_nonneg_left a2 hg.1) _
      _ = g*(48*2^t0*2^20/2^208/540)+g*(1.1e-20*M/540)+g*|ν/540-(60+G)*θ| := by ring
      _ ≤ (0.9e-16*E+0.99*κ)*M+0.39895*(1.1e-20*M/540)+1.5e-15*E*M := add_le_add (add_le_add hr (mul_le_mul_of_nonneg_right hg.2 (by positivity))) h2
      _ ≤ _ := by nlinarith
  have k6 : g*|(β/540-60)-G| * ((1-1e-3)*M) ≤ (1.59e-15*E+0.99*κ+1e-23)*M :=
    (mul_le_mul_of_nonneg_left hθ (mul_nonneg hg.1 (abs_nonneg _))).trans k5
  have k7 : g*|(β/540-60)-G| * (1-1e-3) ≤ 1.59e-15*E+0.99*κ+1e-23 := by
    refine le_of_mul_le_mul_right ?_ hM; rw [mul_assoc]; exact k6
  have k8 : 0 ≤ g*|(β/540-60)-G| := mul_nonneg hg.1 (abs_nonneg _)
  by_contra hh
  have hh' := not_le.mp hh
  have hκ2 : 1e-23 ≤ 0.009*κ := by linarith
  nlinarith [hE]

/-- the arithmetic of `hbig` in lane C's `step_ok` with 1e-3 -/
theorem big_of {T X Y hmW : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hT : |T-hmW| ≤ 1e-3*hmW) (hW : 0 < hmW)
    (p1 : T*X ≤ (1+1e-3)*(hmW*X)) (hI : 1/32 ≤ hmW*Y) (hex : min 1 (16*(T*Y)) ≤ T*X) : 0.49 ≤ hmW*X := by
  have h₁ := abs_le.mp hT
  have h₂ : (1-1e-3)*hmW ≤ T := by linarith
  have h₃ : (1-1e-3)*(1/32) ≤ T*Y := by nlinarith
  rcases min_le_iff.mp hex with q | q <;> nlinarith
end PanPlan
end
end

/-! ### CSa -/
section
/-! Lane C, packed part: digits, the shift to the common scale, the range test. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 200000
namespace Pan
open Polynomial Finset
open PanPlan (Wide)

variable {w : ℕ}
theorem c_pf_add {n : ℕ} : ∀ {f g : ℕ → ℕ}, pf w n f + pf w n g = pf w n (fun k => f k + g k) := by
  induction n with
  | zero => intros; rfl
  | succ n ih => intro f g; simp only [pf]; rw [← ih (f := fun k => f (k+1)) (g := fun k => g (k+1))]; ring
theorem c_pf_lt {n : ℕ} : ∀ {f : ℕ → ℕ}, (∀ k < n, f k < 2^w) → pf w n f < 2^(w*n) := by
  induction n with
  | zero => intros; simp [pf]
  | succ n ih =>
    intro f h; simp only [pf]
    have h1 := ih (f := fun k => f (k+1)) fun k hk => h (k+1) (by omega)
    have h0 := h 0 (by omega)
    have h2 : 2^w * pf w n (fun k => f (k+1)) + 2^w ≤ 2^w * 2^(w*n) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
    rw [show w*(n+1) = w+w*n by ring, pow_add]; omega
theorem pf_dig {n : ℕ} : ∀ x : ℕ, x % 2^(w*n) = pf w n (fun k => x/2^(w*k)%2^w) := by
  induction n with
  | zero => intro x; simp [pf, Nat.mod_one]
  | succ n ih =>
    intro x; simp only [pf]
    rw [show w*(n+1) = w+w*n by ring, pow_add, Nat.mod_mul, ih (x/2^w)]
    congr 1
    · simp
    · congr 1; refine pf_congr fun k _ => ?_
      rw [Nat.div_div_eq_div_mul, ← pow_add, show w+w*k = w*(k+1) by ring]

theorem Bs_eq : Bs = pf 256 24 (fun _ => 2^254) := by decide +kernel
theorem R24_eq : R24 = pf 256 24 (fun _ => 1) := by decide +kernel
theorem RF24_eq : RF24 = pf 256 24 (fun _ => 2^256) := by decide +kernel
theorem M0_eq : M0 = pf 256 24 (fun _ => 2^125-1) := by decide +kernel
theorem R48_eq : R48 = pf 256 48 (fun _ => 1) := by decide +kernel
theorem RF_eq : RF = pf 256 48 (fun _ => 2^256) := by decide +kernel
theorem Nsq_eq : Nsq = N0*N0+PP := by decide +kernel
theorem N8_eq : N8 = N0*2^104 := by decide +kernel
def bbd (k : ℕ) : ℕ := if k = 0 then 2^255-2^124 else 2^255-2^124+2^(114-k)
def tbd (k : ℕ) : ℕ := if k = 0 then 2^256-2^120 else 2^256-2^(115-k)
theorem Bb_eq : Bb = pf 256 24 bbd := by decide +kernel
theorem Tbb_eq : Tbb = pf 256 24 tbd := by decide +kernel
theorem Pbb_eq : Pbb = pf 256 24 (fun _ => 2^255) := by decide +kernel

/-- digits of a number with bias -/
theorem of_digits {n : ℕ} {f : ℕ → ℤ} {x : ℕ} (h0 : ∀ k < n, 0 ≤ f k) (hx : (x:ℤ) = ∑ k ∈ Finset.range n, f k*2^(256*k)) : x = pf 256 n (fun k => (f k).toNat) := by
  have h := pf_int (w := 256) n f h0
  have : (x:ℤ) = (pf 256 n (fun k => (f k).toNat) : ℕ) := by
    rw [h, hx]; exact sum_congr rfl fun k _ => by rw [pow_mul]
  exact_mod_cast this

theorem wide_digits {a : ℕ} {T : ℤ[X]} (h : Wide a T) : a = pf 256 24 (fun k => (T.coeff k+2^255).toNat) :=
  of_digits (fun k _ => by have := abs_le.mp (h.2.1 k); norm_num at *; linarith) h.2.2

/-- **shift to the common scale** -/
theorem lift_ok {s a : ℕ} {T : ℤ[X]} {k : ℕ → St} (hs : s ≤ 124) (hT : Wide a T) :
    lift s (Nat.shiftLeft R24 (Nat.add s 124)) (Nat.sub RF24 (Nat.shiftLeft (Nat.shiftLeft R24 (Nat.add s 124)) 1)) (Nat.shiftLeft M0 s) a k = .bad ∨
    ∃ U p, lift s (Nat.shiftLeft R24 (Nat.add s 124)) (Nat.sub RF24 (Nat.shiftLeft (Nat.shiftLeft R24 (Nat.add s 124)) 1)) (Nat.shiftLeft M0 s) a k = k U ∧
      Pol U p ∧ ∀ k < 24, p.coeff k = T.coeff k / 2^s := by
  have hs1 : (2:ℕ)^(s+124) ≤ 2^248 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hs0 : (0:ℕ) < 2^(s+124) := by positivity
  have hr : Nat.shiftLeft R24 (Nat.add s 124) = pf 256 24 (fun _ => 2^(s+124)) := by
    show R24 <<< (s+124) = _
    rw [Nat.shiftLeft_eq, R24_eq, mul_comm, ← pf_mul]; exact pf_congr fun _ _ => mul_one _
  have hMk : Nat.sub RF24 (Nat.shiftLeft (Nat.shiftLeft R24 (Nat.add s 124)) 1) = pf 256 24 (fun _ => 2^256-2^(s+125)) := by
    rw [hr]; show RF24 - (pf 256 24 (fun _ => 2^(s+124))) <<< 1 = _
    rw [Nat.shiftLeft_eq, mul_comm, ← pf_mul]
    refine Nat.sub_eq_of_eq_add ?_
    rw [c_pf_add, RF24_eq]; refine pf_congr fun _ _ => ?_
    have : (2:ℕ)^(s+125) = 2^1*2^(s+124) := by rw [← pow_add]; congr 1; omega
    omega
  have hMe : Nat.shiftLeft M0 s = pf 256 24 (fun _ => 2^s*(2^125-1)) := by
    show M0 <<< s = _; rw [Nat.shiftLeft_eq, M0_eq, mul_comm, ← pf_mul]
  have hb := fun k => abs_le.mp (hT.2.1 k)
  set e : ℕ → ℕ := fun k => (T.coeff k + ((2^(s+124)+2^254 : ℕ):ℤ)).toNat with he
  have hee : ∀ k, (e k : ℤ) = T.coeff k + ((2^(s+124)+2^254 : ℕ):ℤ) := fun k => by
    refine Int.toNat_of_nonneg ?_
    have h1 := (hb k).1; have h2 : (0:ℤ) ≤ 2^(s+124) := by positivity
    push_cast; linarith
  have hs1' : (2:ℤ)^(s+124) ≤ 2^248 := by exact_mod_cast hs1
  have hlt : ∀ k, e k < 2^256 := fun k => by
    have h1 := hee k; have h2 := (hb k).2
    have : (e k : ℤ) < 2^256 := by rw [h1]; push_cast; norm_num at h2 hs1' ⊢; linarith
    exact_mod_cast this
  have hE : Nat.sub (Nat.add a (Nat.shiftLeft R24 (Nat.add s 124))) Bs = pf 256 24 e := by
    rw [hr]; show a + pf 256 24 (fun _ => 2^(s+124)) - Bs = _
    refine Nat.sub_eq_of_eq_add ?_
    rw [wide_digits hT, Bs_eq, c_pf_add, c_pf_add]; refine pf_congr fun k _ => ?_
    have h1 := hee k; have h2 : ((T.coeff k+2^255).toNat:ℤ) = T.coeff k+2^255 := Int.toNat_of_nonneg (by have h0 := (hb k).1; norm_num at h0 ⊢; linarith)
    zify; rw [h1, h2]; push_cast; ring
  clear_value e
  rw [lift, fc_eq, gd_eq, hE, hMk, hMe]
  by_cases hc : Nat.beq (Nat.land (pf 256 24 e) (pf 256 24 (fun _ => 2^256-2^(s+125)))) Bs = true
  swap
  · left; rw [if_neg hc]
  right; rw [if_pos hc, fc_eq]
  have hdig : ∀ k < 24, 2^254 ≤ e k ∧ e k < 2^254+2^(s+125) := by
    intro k hk
    have h1 : pf 256 24 e &&& pf 256 24 (fun _ => 2^256-2^(s+125)) = Bs := Nat.eq_of_beq_eq_true hc
    rw [Bs_eq, pf_land (fun k _ => hlt k) (fun _ _ => Nat.sub_lt (by positivity) (by positivity))] at h1
    exact digit_test (by omega) (hlt k) (pf_inj (fun k _ => lt_of_le_of_lt Nat.and_le_left (hlt k)) (fun k _ => by norm_num) h1 k hk)
  have hU : Nat.shiftRight (Nat.land (pf 256 24 e) (pf 256 24 (fun _ => 2^s*(2^125-1)))) s = pf 256 24 (fun k => e k / 2^s % 2^125) := by
    have h1 : pf 256 24 e &&& pf 256 24 (fun _ => 2^s*(2^125-1)) = 2^s * pf 256 24 (fun k => e k / 2^s % 2^125) := by
      rw [pf_land (fun k _ => hlt k), ← pf_mul]
      · exact pf_congr fun k hk => mask_mid
      · intro k _
        calc 2^s*(2^125-1) < 2^s*2^125 := Nat.mul_lt_mul_of_pos_left (by norm_num) (by positivity)
          _ = 2^(s+125) := (pow_add _ _ _).symm
          _ ≤ 2^256 := Nat.pow_le_pow_right (by norm_num) (by omega)
    show (_ &&& _) >>> s = _
    rw [h1, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by positivity)]
  set p : ℤ[X] := ∑ k ∈ Finset.range 24, C (T.coeff k / 2^s) * X^k with hp
  have hpc : ∀ k, p.coeff k = if k < 24 then T.coeff k / 2^s else 0 := by
    intro k; simp [hp, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  clear_value p
  have hspos : (0:ℤ) < 2^s := by positivity
  have hqb : ∀ k < 24, -2^(s+124) ≤ T.coeff k ∧ T.coeff k < 2^(s+124) := by
    intro k hk; have h1 := hdig k hk; have h2 := hee k; push_cast at h2
    have h3 : (2^254:ℤ) ≤ e k := by exact_mod_cast h1.1
    have h4 : (e k:ℤ) < 2^254+2^(s+125) := by exact_mod_cast h1.2
    have h5 : (2:ℤ)^(s+125) = 2*2^(s+124) := by ring
    constructor <;> linarith
  have hpb : ∀ k, -2^124 ≤ p.coeff k ∧ p.coeff k < 2^124 := by
    intro k; rw [hpc]; split_ifs with hk
    · have h := hqb k hk; rw [pow_add] at h
      exact ⟨(Int.le_ediv_iff_mul_le hspos).mpr (by linarith [h.1]), Int.ediv_lt_of_lt_mul hspos (by linarith [h.2])⟩
    · norm_num
  refine ⟨_, p, rfl, ⟨fun k hk => by rw [hpc, if_neg (by omega)], fun k => (hpb k).1, fun k => (hpb k).2, ?_⟩, fun k hk => by rw [hpc, if_pos hk]⟩
  rw [hU, N0_eq, ← pk_eq (n := 24) (by norm_num) (fun k hk => by rw [hpc, if_neg (by omega)]) (fun k _ => by push_cast; linarith [(hpb k).1])]
  refine congrArg (Nat.cast : ℕ → ℤ) (pf_congr fun k hk => ?_)
  have h1 := hdig k hk
  have h3 := dig_res (by omega) h1.1 h1.2 (hee k)
  have h4 : ((e k / 2^s % 2^125 : ℕ) : ℤ) = p.coeff k + ((2^124 : ℕ) : ℤ) := by rw [h3, hpc, if_pos hk, Nat.cast_pow, Nat.cast_ofNat]
  beta_reduce
  exact toNat_res h4

/-- values after the shift -/
theorem lift_val {s : ℕ} {T p : ℤ[X]} (hT : ∀ k, 24 ≤ k → T.coeff k = 0) (hp : ∀ k, 24 ≤ k → p.coeff k = 0) (h : ∀ k < 24, p.coeff k = T.coeff k / 2^s)
    {v : ℝ} (hv : |v| ≤ 1) : |aeval v T/2^s-aeval v p| ≤ 24 := by
  rw [aeval_eq (n := 24) (by norm_num) hT, aeval_eq (n := 24) (by norm_num) hp, sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 1) fun k hk => ?_).trans (by simp))
  rw [h k (mem_range.mp hk)]
  have hs : (0:ℤ) < 2^s := by positivity
  have e1 := Int.emod_add_mul_ediv (T.coeff k) (2^s)
  have e2 := Int.emod_nonneg (T.coeff k) hs.ne'
  have e3 := Int.emod_lt_of_pos (T.coeff k) hs
  set m := T.coeff k % 2^s
  set d := T.coeff k / 2^s
  have e4 : (T.coeff k : ℝ) = m + 2^s * d := by rw [← e1]; push_cast; ring
  have e5 : (0:ℝ) ≤ m := by exact_mod_cast e2
  have e6 : (m:ℝ) ≤ 2^s := by exact_mod_cast e3.le
  have : (T.coeff k : ℝ) * v^k / 2^s - (d:ℝ) * v^k = (m / 2^s) * v^k := by rw [e4]; field_simp; (try ring)
  rw [this, abs_mul, abs_of_nonneg (div_nonneg e5 (by positivity)), abs_pow]
  exact mul_le_one₀ ((div_le_one (by positivity)).mpr e6) (by positivity) (pow_le_one₀ (abs_nonneg _) hv)

/-- a masked number is a polynomial with bias -/
theorem pol_mask (x : ℕ) : ∃ B, Pol (Nat.land x M0) B := by
  set d : ℕ → ℕ := fun k => x/2^(256*k)%2^256 with hd
  have hdl : ∀ k, d k < 2^256 := fun k => Nat.mod_lt _ (by positivity)
  have h1 : Nat.land x M0 = pf 256 24 (fun k => d k % 2^125) := by
    show x &&& M0 = _
    have hM : M0 < 2^(256*24) := by rw [M0_eq]; exact c_pf_lt fun _ _ => by norm_num
    have h2 : x &&& M0 = (x % 2^(256*24)) &&& M0 := by
      have h3 := land_step (i := 256*24) (a := x % 2^(256*24)) (b := x / 2^(256*24)) (c := M0) (d := 0) (Nat.mod_lt _ (by positivity)) hM
      rw [Nat.mod_add_div, mul_zero, add_zero, Nat.and_zero, mul_zero, add_zero] at h3; exact h3
    rw [h2, pf_dig, M0_eq, pf_land (fun k _ => hdl k) (fun _ _ => by norm_num)]
    exact pf_congr fun k _ => Nat.and_two_pow_sub_one_eq_mod _ _
  set p : ℤ[X] := ∑ k ∈ Finset.range 24, C (((d k % 2^125 : ℕ):ℤ)-2^124) * X^k with hp
  have hpc : ∀ k, p.coeff k = if k < 24 then ((d k % 2^125 : ℕ):ℤ)-2^124 else 0 := by
    intro k; simp only [hp, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_range]
  clear_value p
  have hb : ∀ k, (0:ℤ) ≤ ((d k % 2^125 : ℕ):ℤ) ∧ ((d k % 2^125 : ℕ):ℤ) < 2^125 := fun k =>
    ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.mod_lt (d k) (show 0 < 2^125 by positivity)⟩
  have hpb : ∀ k, -2^124 ≤ p.coeff k ∧ p.coeff k < 2^124 := by
    intro k; rw [hpc]; split_ifs
    · have := hb k; norm_num at this ⊢; constructor <;> linarith [this.1, this.2]
    · norm_num
  refine ⟨p, fun k hk => by rw [hpc, if_neg (by omega)], fun k => (hpb k).1, fun k => (hpb k).2, ?_⟩
  rw [h1, N0_eq, ← pk_eq (n := 24) (by norm_num) (fun k hk => by rw [hpc, if_neg (by omega)]) (fun k _ => by push_cast; linarith [(hpb k).1])]
  refine congrArg (Nat.cast : ℕ → ℤ) (pf_congr fun k hk => ?_)
  beta_reduce
  exact toNat_res (by rw [hpc, if_pos hk]; push_cast; ring)

theorem Pol.digits {U : ℕ} {p : ℤ[X]} (h : Pol U p) : U = pf 256 24 (fun k => (p.coeff k+2^124).toNat) := by
  have h1 := pk_eq (n := 24) (by norm_num) h.deg (b := fun _ => 2^124) (fun k _ => by push_cast; linarith [h.lo k])
  rw [← N0_eq, ← h.eq] at h1; push_cast at h1; exact (by exact_mod_cast h1.symm)

/-- the range test -/
theorem range_ok {b : ℕ} {B : ℤ[X]} (hB : Pol b B) (h : range b = true) : (0 ≤ B.coeff 0 ∧ B.coeff 0 ≤ 2^120) ∧ ∀ k, 1 ≤ k → k < 24 → |B.coeff k| ≤ 2^(114-k) := by
  set e : ℕ → ℕ := fun k => (B.coeff k+2^124).toNat + bbd k with he
  have hd : ∀ k, ((B.coeff k+2^124).toNat:ℤ) = B.coeff k+2^124 := fun k => Int.toNat_of_nonneg (by linarith [hB.lo k])
  have hbb : ∀ k, bbd k ≤ 2^255 := by
    intro k; unfold bbd; split_ifs
    · exact Nat.sub_le _ _
    · have : (2:ℕ)^(114-k) ≤ 2^114 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : (2:ℕ)^114 ≤ 2^124 := by norm_num
      have h3 : (2:ℕ)^124 ≤ 2^255 := by norm_num
      omega
  have hlt : ∀ k, e k < 2^256 := fun k => by
    have h1 := hd k; have h2 := hB.hi k; have h3 := hbb k
    have h4 : ((B.coeff k+2^124).toNat:ℤ) < 2^125 := by rw [h1]; norm_num at *; linarith
    have h5 : (B.coeff k+2^124).toNat < 2^125 := by exact_mod_cast h4
    have h6 : (2:ℕ)^125 ≤ 2^255 := by norm_num
    have h7 : (2:ℕ)^256 = 2*2^255 := by norm_num
    show (B.coeff k+2^124).toNat + bbd k < _
    omega
  have hE : pf 256 24 e &&& pf 256 24 tbd = pf 256 24 (fun _ => 2^255) := by
    have := Nat.eq_of_beq_eq_true h
    rw [← Pbb_eq, ← this, ← Tbb_eq]; show _ = (b+Bb) &&& Tbb
    conv_rhs => rw [hB.digits, Bb_eq, c_pf_add]
  have htl : ∀ k, tbd k < 2^256 := by intro k; unfold tbd; split_ifs <;> exact Nat.sub_lt (by positivity) (by positivity)
  rw [pf_land (fun k _ => hlt k) (fun k _ => htl k)] at hE
  have hg := pf_inj (fun k _ => lt_of_le_of_lt Nat.and_le_left (hlt k)) (fun k _ => by norm_num) hE
  have key : ∀ {d j : ℕ}, j ≤ 255 → d < 2^256 → d &&& (2^256-2^j) = 2^255 → 2^255 ≤ d ∧ d < 2^255+2^j := by
    intro d j hj hd h
    rw [mask_high (by omega) hd] at h
    have h1 := Nat.mod_add_div d (2^j)
    have h2 := Nat.mod_lt d (show 0 < 2^j by positivity)
    omega
  clear_value e
  constructor
  · have h1 := hg 0 (by norm_num); beta_reduce at h1; rw [tbd, if_pos rfl] at h1
    have h2 := key (by norm_num) (hlt 0) h1
    have h3 := hd 0
    have h4 := congrFun he 0; beta_reduce at h4; rw [bbd, if_pos rfl] at h4
    have h5 : (2:ℕ)^124 ≤ 2^255 := by norm_num
    constructor
    · have : 2^124 ≤ (B.coeff 0+2^124).toNat := by omega
      have : (2^124:ℤ) ≤ ((B.coeff 0+2^124).toNat:ℤ) := by exact_mod_cast this
      linarith
    · have : (B.coeff 0+2^124).toNat ≤ 2^124+2^120 := by omega
      have : ((B.coeff 0+2^124).toNat:ℤ) ≤ 2^124+2^120 := by exact_mod_cast this
      linarith
  · intro k hk hk'
    have hk0 : ¬ k = 0 := Nat.one_le_iff_ne_zero.mp hk
    have hk1 : 115-k ≤ 255 := le_trans (Nat.sub_le _ _) (by norm_num)
    have h6 : (2:ℤ)^(115-k) = 2*2^(114-k) := by
      have h0 : 115-k = (114-k)+1 := by clear * - hk'; omega
      rw [h0, pow_succ']
    have h7 : ((bbd k:ℕ):ℤ) = 2^255-2^124+2^(114-k) := by
      rw [bbd, if_neg hk0, Nat.cast_add, Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by norm_num))]; simp only [Nat.cast_pow, Nat.cast_ofNat]
    have h1 := hg k hk'; beta_reduce at h1; rw [tbd, if_neg hk0] at h1
    have h2 := key hk1 (hlt k) h1
    have h4 := congrFun he k; beta_reduce at h4
    have h5 : (e k:ℤ) = B.coeff k+2^124+(2^255-2^124+2^(114-k)) := by rw [h4, Nat.cast_add, hd k, h7]
    have h8 : (2^255:ℤ) ≤ e k := by exact_mod_cast h2.1
    have h9 : (e k:ℤ) < 2^255+2^(115-k) := by exact_mod_cast h2.2
    rw [h6] at h9
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Pan
end

/-! ### FO -/
section
/-! Lane D: the force of a panel from its rows (`ForceLayer`). -/
set_option autoImplicit false
noncomputable section
namespace PanPlan
open Real Finset
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables (Family physicalEll cutPos)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff discreteW)

theorem material_term {m : ℕ} (g : Family (m+1)) (h : ℝ → ℝ) (i : Fin (m+1)) (j : Fin 48) :
    ruleCoeff j*g.trialTest false h i (ruleNode j) = g.nodeMass i j*(2*(g.pointG h i (ruleNode j)*
      physicalEll g.phase g.rate (ruleNode j) (g.cuts i.castSucc) (g.cuts i.succ) (g.cells i))) := by
  have e : g.trialTest false h i (ruleNode j) = Wits.Gaussian.V14.Interpolation.Bernstein.Tables.density (cutPos g.phase (g.cuts i.castSucc))
      (cutPos g.phase (g.cuts i.succ)) (ruleNode j)*(2*g.pointG h i (ruleNode j)*
        physicalEll g.phase g.rate (ruleNode j) (g.cuts i.castSucc) (g.cuts i.succ) (g.cells i)) := rfl
  rw [e,Family.nodeMass]
  ring

/-- **Layer 6** -/
theorem force_layer : ForceLayer := by
  intro m D v W U hD hR hv hW
  have hx := hD.range v hv
  obtain ⟨n,E,B,hok⟩ := hD.ok _ hx
  have hF := (hD.charges _ hx).force
  have hn := hR.nodes v hv
  have hj := hR.jump v hv
  have hf := hR.free v hv
  change |(D.F v).continuousForce-(D.F v).gridForce| < 1e-31 at hF
  change (D.F v).ok n E B at hok
  generalize D.F v = g at *
  have hm : ∀ i j, 0 ≤ g.nodeMass i j := fun i j => (hok.mass_bound i j).1.le
  have hc : ∀ i, 0 ≤ g.cutWeight i := fun i => by
    have h := g.edge_limits i.castSucc 1
    rw [(g.common_weight i).1] at h
    exact h.1.le
  have h₁ : |g.material false g.grid| ≤ ∑ i, W i*(D.eN i+D.δ) := by
    rw [Family.material]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    have h₀ : 0 ≤ D.eN i+D.δ := (abs_nonneg _).trans (hn i ⟨0,by norm_num⟩)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hW.1 i) h₀)
    rw [discreteW,sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [material_term,abs_mul,abs_of_nonneg (hm i j),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hm i j)
    rw [abs_mul,abs_mul,abs_two,mul_comm (|g.pointG _ _ _|),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hn i j) (abs_nonneg _)) (by norm_num)
  have h₂ : |g.boundary false univ g.grid-val D.G v| ≤ ∑ i, (if i = D.k then 0 else U i*(D.eJ i+2*D.δ))+(D.eF+D.δ/3) := by
    rw [Family.boundary,←sum_erase_add _ _ (mem_univ D.k),←sum_erase_add (f:=fun i => if i = D.k then (0:ℝ) else _) _ (mem_univ D.k),if_pos rfl,add_zero,add_sub_assoc]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)) hf)
    have hi := (mem_erase.mp hi).1
    rw [if_neg hi,Family.edgeTerm,if_neg (by simp),←mul_assoc,abs_mul,abs_mul,abs_of_nonneg (hc i)]
    have h₀ : 0 ≤ D.eJ i+2*D.δ := (abs_nonneg _).trans (hj i hi)
    exact mul_le_mul (hW.2 i) (hj i hi) (abs_nonneg _) ((mul_nonneg (hc i) (abs_nonneg _)).trans (hW.2 i))
  have e : g.continuousForce-val D.G v = (g.continuousForce-g.gridForce)+(g.material false g.grid+(g.boundary false univ g.grid-val D.G v)) := by
    rw [Family.gridForce]; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add hF.le ((abs_add_le _ _).trans (add_le_add h₁ h₂))).trans (le_of_eq ?_))
  ring
end PanPlan
end
end

/-! ### LECurve -/
section
/-! Lane E, layer 8 (`CurveLayer`): second derivatives from bounds of the force on one interval of phases, by interpolation of the difference
between the force and the measured polynomial `val G` on an ellipse. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan
open Real Finset Filter Topology
open Wits.Gaussian.V14.Interpolation
open Wits.Gaussian.V14.Interpolation.Extension (jouk_parts jouk_box box box_open arcX wideX pin_pos arcTrial wideTrial arc_good wide_good arc_omitted
  wide_omitted arcX_rate wideX_rate arc_range wide_range)
open Wits.Gaussian.V14.Interpolation.Extension.Assembly (arc_deriv wide_deriv)
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables (arcFamily wideFamily)

/-- the polynomial `val G` at a complex argument -/
def valC (G : ℕ) (w : ℂ) : ℂ := ∑ n ∈ range 24, (dig G n:ℂ)*w^n
theorem valC_real (G : ℕ) (v : ℝ) : valC G v = (val G v:ℂ) := by simp [valC,val]
theorem valC_diff (G : ℕ) : Differentiable ℂ (valC G) := by unfold valC; fun_prop
theorem val_diff (G : ℕ) : Differentiable ℝ (val G) := by unfold val; fun_prop
theorem valC_bound {G : ℕ} (hG : ∀ n < 24, |dig G n| ≤ 1e-6) {w : ℂ} (hw : ‖w‖ ≤ 3) : ‖valC G w‖ ≤ 1e9 := by
  have h (n : ℕ) (hn : n ∈ range 24) : ‖(dig G n:ℂ)*w^n‖ ≤ 1e-6*3^23 := by
    have hn' := Finset.mem_range.mp hn
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    refine mul_le_mul (hG n hn') ((pow_le_pow_left₀ (norm_nonneg _) hw n).trans ?_) (by positivity) (by norm_num)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine (norm_sum_le_of_le _ h).trans ?_
  rw [sum_const,card_range]
  norm_num

theorem jouk_norm {z : ℂ} {r : ℝ} (hz : ‖z‖ ∈ Set.Icc 1 r) : ‖jouk z‖ ≤ (r+1)/2 := by
  rw [jouk,norm_div,Complex.norm_ofNat]
  have h := norm_add_le z z⁻¹
  rw [norm_inv] at h
  have := inv_le_one_of_one_le₀ hz.1
  linarith [hz.2]

theorem weighted_zero (n : ℕ) (h : ℝ) : weighted n h 0 = 0 := by simp [weighted,coeff]

/-- **The interpolation step**: `Φ` is the truncated force at complex phases, `f` the real force. -/
theorem curve_core {U : Set ℂ} (hU : IsOpen U) {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ U) (hb : ∀ x ∈ U, ‖Φ x‖ ≤ 1e12) {f : ℝ → ℝ}
    {G n : ℕ} {c H r x₀ h E L x : ℝ} (hG : ∀ n < 24, |dig G n| ≤ 1e-6) (hn : 0 < n) (hH : 0 < H) (hh : 0 < h) (hr : 1 < r) (hE : 0 ≤ E)
    (hL : ∀ t ∈ Set.Icc (0:ℝ) π, lebesgue n t ≤ L)
    (hin : ∀ z : ℂ, ‖z‖ ∈ Set.Icc 1 r → (c:ℂ)+H*jouk z ∈ U) (hw : |c-x₀|+H*((r+1)/2) ≤ 3*h) (hl : x₀-h ≤ c-H) (hu : c+H ≤ x₀+h)
    (hf : ∀ v, |v| ≤ 1 → |f (x₀+h*v)-val G v| ≤ E) (hc : ∀ y, |y-c| ≤ H → |f y-(Φ y).re| ≤ 1e-32)
    (hx : |x-c| ≤ 0.8*H) (he : ∃ e, |e| ≤ 1e-32 ∧ HasDerivAt (fun t : ℝ => f t-(Φ t).re) e x) :
    ∃ D, HasDerivAt f D x ∧ |D-deriv (val G) ((x-x₀)/h)/h| ≤ L*(E+1e-32)*n/(0.6*H)+diffTail 1.001e12 r n H+1e-32 := by
  have hh' : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  let F : ℂ → ℂ := fun τ => Φ (c+H*τ)-valC G ((c+H*τ-x₀)/h)
  let g : ℝ → ℝ := fun y => (Φ y).re-val G ((y-x₀)/h)
  have hFg (t : ℝ) : (F (cos t:ℝ)).re = g (c+H*cos t) := by
    have e : ((c:ℂ)+H*((cos t:ℝ):ℂ)-x₀)/h = (((c+H*cos t-x₀)/h:ℝ):ℂ) := by push_cast; rfl
    simp only [F,g]
    rw [e,valC_real,Complex.sub_re,Complex.ofReal_re]
    push_cast
    rfl
  have hEl : Ellipse 1.001e12 r F := by
    refine ⟨hr,fun z hz => ?_,fun z hz => ?_⟩
    · refine DifferentiableAt.sub ?_ ?_
      · exact (hd.differentiableAt (hU.mem_nhds (hin z hz))).comp (jouk z) (f := fun τ : ℂ => (c:ℂ)+H*τ) (by fun_prop)
      · exact ((valC_diff G) _).comp (jouk z) (f := fun τ : ℂ => ((c:ℂ)+H*τ-x₀)/h) (by fun_prop)
    · have hz' : ‖z‖ ∈ Set.Icc 1 r := ⟨by rw [hz]; exact hr.le,hz.le⟩
      have h₁ := hb _ (hin z hz')
      have h₂ : ‖((c:ℂ)+H*jouk z-x₀)/h‖ ≤ 3 := by
        rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,div_le_iff₀ hh]
        refine le_trans ?_ hw
        rw [show (c:ℂ)+H*jouk z-x₀ = ((c-x₀:ℝ):ℂ)+(H:ℂ)*jouk z by push_cast; ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hH]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (jouk_norm hz') hH.le)
      refine (norm_sub_le _ _).trans ((add_le_add h₁ (valC_bound hG h₂)).trans (by norm_num))
  have hX : Expansion 1.001e12 r (fun t => g (c+H*cos t)) := by
    have := hEl.expands
    simp only [hFg,←Complex.ofReal_cos] at this
    exact this
  have hx' : x ∈ Set.Icc (c-H) (c+H) := by
    have := abs_le.mp hx
    constructor <;> linarith
  -- the real function is differentiable
  obtain ⟨e,he₁,he₂⟩ := he
  have hxU : (x:ℂ) ∈ U := by
    have hz : ‖circleMap 0 1 (arccos ((x-c)/H))‖ ∈ Set.Icc (1:ℝ) r := by
      rw [norm_circleMap_zero,abs_one]; exact ⟨le_rfl,hr.le⟩
    have := hin _ hz
    rw [jouk_angle,to_phase hH hx'] at this
    convert this using 1
    push_cast
    have : (H:ℂ) ≠ 0 := by exact_mod_cast hH.ne'
    field_simp; (try ring)
  have hΦ : HasDerivAt (fun t : ℝ => (Φ t).re) (deriv Φ x).re x := (hd.differentiableAt (hU.mem_nhds hxU)).hasDerivAt.real_of_complex
  have hv : HasDerivAt (fun y => val G ((y-x₀)/h)) (deriv (val G) ((x-x₀)/h)/h) x := by
    have := ((val_diff G) ((x-x₀)/h)).hasDerivAt.comp x (((hasDerivAt_id' x).sub_const x₀).div_const h)
    simpa [Function.comp_def,div_eq_mul_inv] using this
  have hg : HasDerivAt g ((deriv Φ x).re-deriv (val G) ((x-x₀)/h)/h) x := hΦ.sub hv
  have hs := (analytic_samples (z := 0) (W := 0) (E := E+1e-32) hn (by norm_num) hr hH hX hx' hg hL (by positivity) (fun j hj => ?_)
    (weighted_zero n H).le).1 (by rw [abs_div,abs_of_pos hH,div_le_iff₀ hH]; exact hx)
  · refine ⟨e+(deriv Φ x).re,?_,?_⟩
    · have := he₂.add hΦ
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp
    · rw [zero_add] at hs
      have h₁ := abs_le.mp hs
      have h₂ := abs_le.mp he₁
      rw [abs_le]
      constructor <;> linarith
  · set y := c+H*cos (node n j) with hy
    have k := abs_le.mp (abs_cos_le_one (node n j))
    have h₁ : |y-c| ≤ H := by
      rw [hy,add_sub_cancel_left,abs_mul,abs_of_pos hH]
      exact mul_le_of_le_one_right hH.le (abs_cos_le_one _)
    have h₂ := abs_le.mp h₁
    have h₃ : |(y-x₀)/h| ≤ 1 := by
      rw [abs_div,abs_of_pos hh,div_le_one hh,abs_le]
      constructor <;> linarith
    have h₄ := hf _ h₃
    rw [show x₀+h*((y-x₀)/h) = y by field_simp; (try ring)] at h₄
    have h₅ := hc y h₁
    have h₆ : values g n c H j-(0:ℕ → ℝ) j = (Φ y).re-val G ((y-x₀)/h) := by simp [values,g,hy]
    rw [h₆]
    rw [abs_le] at *
    constructor <;> linarith

/-! ### The two families -/
theorem arc_real_close {y : ℝ} (hy : |y| < 1.05) : |(arcFamily y).continuousForce-(arcTrial.shape.force 56 y).re| ≤ 1e-32 := by
  have h := (Complex.abs_re_le_norm _).trans (arc_omitted hy).1
  rwa [Complex.sub_re,Complex.ofReal_re] at h
theorem arc_real_deriv {y : ℝ} (hy : |y| < 1.05) :
    ∃ e, |e| ≤ 1e-32 ∧ HasDerivAt (fun t : ℝ => (arcFamily t).continuousForce-(arcTrial.shape.force 56 t).re) e y := by
  obtain ⟨-,e,he,hd⟩ := arc_omitted hy
  refine ⟨e.re,(Complex.abs_re_le_norm e).trans he,?_⟩
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hd
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp
theorem wide_real_close {y : ℝ} (hy : |y| < 1.13) : |(wideFamily y).continuousForce-(wideTrial.shape.force 60 y).re| ≤ 1e-32 := by
  have h := (Complex.abs_re_le_norm _).trans (wide_omitted hy).1
  rwa [Complex.sub_re,Complex.ofReal_re] at h
theorem wide_real_deriv {y : ℝ} (hy : |y| < 1.13) :
    ∃ e, |e| ≤ 1e-32 ∧ HasDerivAt (fun t : ℝ => (wideFamily t).continuousForce-(wideTrial.shape.force 60 t).re) e y := by
  obtain ⟨-,e,he,hd⟩ := wide_omitted hy
  refine ⟨e.re,(Complex.abs_re_le_norm e).trans he,?_⟩
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hd
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp

theorem phase_angle (t : ℝ) : π/2*(1+arcX t) = Wits.Gaussian.V14.PhasePrices.ω*t := by
  have e : Wits.Gaussian.V14.PhasePrices.ω = π/pin := rfl
  have hp : pin ≠ 0 := pin_pos.ne'
  rw [e,arcX]
  field_simp
  (try ring)

open Wits.Gaussian.V14.InnerPaper.Near.TrialGrid (arcCost wideCost)
/-- from the derivative of the force in `x` to the test of the cost in `t` -/
theorem arc_to_test {t D R Q ρ : ℝ} (ht : t ∈ Set.Icc 0 (pin+0.07)) (hD : HasDerivAt (fun x => (arcFamily x).continuousForce) D (arcX t))
    (h₁ : |D-Q| ≤ R) (h₂ : |Q*(2/pin)+2.24e-7*cos (π/2*(1+arcX t))*(π/pin)| ≤ 1e-9) (h₃ : R*(2/pin)+1e-9 ≤ ρ) :
    Wits.Gaussian.V14.PhasePrices.Test arcCost t ρ := by
  have hd := arc_deriv ht
  have hs : HasDerivAt (deriv arcCost) (D*(2/pin)) t := by
    refine (hD.comp t (arcX_rate t)).congr_of_eventuallyEq ?_
    filter_upwards [hd] with s hs
    exact hs.deriv
  refine ⟨hd.self_of_nhds.differentiableAt,hs.differentiableAt,?_⟩
  rw [hs.deriv]
  rw [phase_angle] at h₂
  have e : Wits.Gaussian.V14.PhasePrices.ω = π/pin := rfl
  have hp : 0 < 2/pin := div_pos (by norm_num) pin_pos
  have h₄ : |(D-Q)*(2/pin)| ≤ R*(2/pin) := by
    rw [abs_mul,abs_of_pos hp]; exact mul_le_mul_of_nonneg_right h₁ hp.le
  rw [←e] at h₂
  rw [show D*(2/pin)+2.24e-7*cos (Wits.Gaussian.V14.PhasePrices.ω*t)*Wits.Gaussian.V14.PhasePrices.ω =
    (D-Q)*(2/pin)+(Q*(2/pin)+2.24e-7*cos (Wits.Gaussian.V14.PhasePrices.ω*t)*Wits.Gaussian.V14.PhasePrices.ω) by ring]
  exact ((abs_add_le _ _).trans (add_le_add h₄ h₂)).trans h₃

theorem curve_first (G : ℕ) (hG : ∀ n < 24, |dig G n| ≤ 1e-6)
    (hf : ∀ v, |v| ≤ 1 → |(arcFamily (239/250+153/2000*v)).continuousForce-val G v| ≤ 1.6e-12)
    (hs : ∀ v, |v| ≤ 1 → |deriv (val G) v/(153/2000)*(2/pin)+2.24e-7*cos (π/2*(1+(239/250+153/2000*v)))*(π/pin)| ≤ 1e-9) :
    ∀ t ∈ Set.Icc Wits.Gaussian.V14.Split.cut Wits.Gaussian.V14.Outer.Debit.phase, Wits.Gaussian.V14.PhasePrices.Test arcCost t 1.7e-8 := by
  intro t ht
  have hc : Wits.Gaussian.V14.Split.cut = 3.177 := rfl
  have hq : Wits.Gaussian.V14.Outer.Debit.phase = pin := rfl
  have hp : pin = 3.29462462351828166 := rfl
  rw [hc,hq] at ht
  have hX : 0.9285 ≤ arcX t ∧ arcX t ≤ 1 := by
    unfold arcX
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ pin_pos,hp]; linarith [ht.1]
    · rw [sub_le_iff_le_add,div_le_iff₀ pin_pos]; linarith [ht.2]
  obtain ⟨D,hD,hB⟩ := curve_core (U := box 1.06 0.0445) (Φ := arcTrial.shape.force 56) (f := fun x => (arcFamily x).continuousForce)
    (c := 0.9643) (H := 0.06) (r := 1.95) (x₀ := 239/250) (h := 153/2000) (E := 1.6e-12) (L := 4.1) (n := 110) (x := arcX t) (box_open _ _)
    arc_good.force_diff (fun x hx => arc_good.force_bound hx) hG (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => (norm110 ht).le) (fun z hz => jouk_box (P := 1.2315) (Q := 0.7186) hz (by norm_num) (by norm_num) (by norm_num) (by norm_num [abs_of_pos]) (by norm_num))
    (by norm_num [abs_of_pos]) (by norm_num) (by norm_num) hf
    (fun y hy => arc_real_close (by rw [abs_le] at hy; rw [abs_lt]; constructor <;> linarith [hy.1,hy.2]))
    (by rw [abs_le]; constructor <;> linarith [hX.1,hX.2]) (arc_real_deriv (by rw [abs_lt]; constructor <;> linarith [hX.1,hX.2]))
  have hv : |(arcX t-239/250)/(153/2000)| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 153/2000),div_le_one (by norm_num),abs_le]; constructor <;> linarith [hX.1,hX.2]
  have h₂ := hs _ hv
  rw [show 239/250+153/2000*((arcX t-239/250)/(153/2000)) = arcX t by ring] at h₂
  refine arc_to_test ⟨by linarith [ht.1],by linarith [ht.2]⟩ hD hB h₂ ?_
  have hT := diff_le (r := 1.95) (M := 1.001e12) (h := 0.06) (n := 110) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT' : diffTail 1.001e12 1.95 110 0.06 ≤ 1e-13 := hT.trans (by norm_num)
  have hp' : 0 < 2/pin := div_pos (by norm_num) pin_pos
  refine (add_le_add (mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl hT') le_rfl) hp'.le) le_rfl).trans ?_
  rw [hp]; norm_num

theorem curve_next (G : ℕ) (hG : ∀ n < 24, |dig G n| ≤ 1e-6)
    (hf : ∀ v, |v| ≤ 1 → |(arcFamily (39/40+187/2500*v)).continuousForce-val G v| ≤ 3.1e-12)
    (hs : ∀ v, |v| ≤ 1 → |deriv (val G) v/(187/2500)*(2/pin)+2.24e-7*cos (π/2*(1+(39/40+187/2500*v)))*(π/pin)| ≤ 1e-9) :
    ∀ t ∈ Set.Icc Wits.Gaussian.V14.Outer.Debit.phase 3.348, Wits.Gaussian.V14.PhasePrices.Test arcCost t 2.8e-8 := by
  intro t ht
  have hq : Wits.Gaussian.V14.Outer.Debit.phase = pin := rfl
  have hp : pin = 3.29462462351828166 := rfl
  rw [hq] at ht
  have hX : 1 ≤ arcX t ∧ arcX t ≤ 1.0325 := by
    unfold arcX
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ pin_pos]; linarith [ht.1]
    · rw [sub_le_iff_le_add,div_le_iff₀ pin_pos,hp]; linarith [ht.2]
  obtain ⟨D,hD,hB⟩ := curve_core (U := box 1.06 0.0445) (Φ := arcTrial.shape.force 56) (f := fun x => (arcFamily x).continuousForce)
    (c := 0.994) (H := 0.0548) (r := 1.87) (x₀ := 39/40) (h := 187/2500) (E := 3.1e-12) (L := 4.1) (n := 110) (x := arcX t) (box_open _ _)
    arc_good.force_diff (fun x hx => arc_good.force_bound hx) hG (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => (norm110 ht).le) (fun z hz => jouk_box (P := 1.2024) (Q := 0.6677) hz (by norm_num) (by norm_num) (by norm_num) (by norm_num [abs_of_pos]) (by norm_num))
    (by norm_num [abs_of_pos]) (by norm_num) (by norm_num) hf
    (fun y hy => arc_real_close (by rw [abs_le] at hy; rw [abs_lt]; constructor <;> linarith [hy.1,hy.2]))
    (by rw [abs_le]; constructor <;> linarith [hX.1,hX.2]) (arc_real_deriv (by rw [abs_lt]; constructor <;> linarith [hX.1,hX.2]))
  have hv : |(arcX t-39/40)/(187/2500)| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 187/2500),div_le_one (by norm_num),abs_le]; constructor <;> linarith [hX.1,hX.2]
  have h₂ := hs _ hv
  rw [show 39/40+187/2500*((arcX t-39/40)/(187/2500)) = arcX t by ring] at h₂
  refine arc_to_test ⟨pin_pos.le.trans ht.1,ht.2.trans (by rw [hp]; norm_num)⟩ hD hB h₂ ?_
  have hT := diff_le (r := 1.87) (M := 1.001e12) (h := 0.0548) (n := 110) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT' : diffTail 1.001e12 1.87 110 0.0548 ≤ 1e-11 := hT.trans (by norm_num)
  have hp' : 0 < 2/pin := div_pos (by norm_num) pin_pos
  refine (add_le_add (mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl hT') le_rfl) hp'.le) le_rfl).trans ?_
  rw [hp]; norm_num

theorem curve_wide (G : ℕ) (hG : ∀ n < 24, |dig G n| ≤ 1e-6)
    (hf : ∀ v, |v| ≤ 1 → |(wideFamily (0+1/5*v)).continuousForce-val G v| ≤ 6e-13)
    (hs : ∀ v, |v| ≤ 1 → |deriv (val G) v/(1/5)/0.16-2.1275e-7| ≤ 2e-10) :
    ∀ t, |t-Wits.Gaussian.V14.Outer.Debit.phase| ≤ 0.021 → DifferentiableAt ℝ wideCost t ∧
      DifferentiableAt ℝ (deriv wideCost) t ∧ |deriv (deriv wideCost) t-2.1275e-7| ≤ 9e-9 := by
  intro t ht
  have hq : Wits.Gaussian.V14.Outer.Debit.phase = pin := rfl
  rw [hq] at ht
  have hX : |wideX t| ≤ 0.14 := by
    rw [wideX,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_le_iff₀ (by norm_num)]
    exact ht.trans (by norm_num)
  obtain ⟨D,hD,hB⟩ := curve_core (U := box 1.134 0.43) (Φ := wideTrial.shape.force 60) (f := fun x => (wideFamily x).continuousForce)
    (c := 0) (H := 0.2) (r := 4) (x₀ := 0) (h := 1/5) (E := 6e-13) (L := 3.6) (n := 55) (x := wideX t) (box_open _ _)
    wide_good.force_diff (fun x hx => wide_good.force_bound hx) hG (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => (norm55 ht).le) (fun z hz => jouk_box (P := 2.125) (Q := 1.875) hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) hf
    (fun y hy => wide_real_close (by rw [sub_zero] at hy; linarith))
    (by rw [sub_zero]; linarith) (wide_real_deriv (by linarith))
  have hv : |(wideX t-0)/(1/5)| ≤ 1 := by
    rw [sub_zero,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 1/5),div_le_one (by norm_num)]; linarith
  have h₂ := hs _ hv
  have hd := wide_deriv (θ := t) (ht.trans (by norm_num))
  have hd' : HasDerivAt (deriv wideCost) (D*wideTrial.rate) t := by
    refine (hD.comp t (wideX_rate t)).congr_of_eventuallyEq ?_
    filter_upwards [hd] with s hs
    exact hs.deriv
  refine ⟨hd.self_of_nhds.differentiableAt,hd'.differentiableAt,?_⟩
  rw [hd'.deriv,show wideTrial.rate = 6.25 from rfl]
  have hT := diff_le (r := 4) (M := 1.001e12) (h := 0.2) (n := 55) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT' : diffTail 1.001e12 4 55 0.2 ≤ 1e-13 := hT.trans (by norm_num)
  have h₃ := hB.trans (add_le_add (add_le_add le_rfl hT') le_rfl)
  norm_num at h₃ h₂ ⊢
  rw [abs_le] at *
  constructor <;> linarith [h₃.1,h₃.2,h₂.1,h₂.2]

/-- **Layer 8** -/
theorem curveLayer : CurveLayer := ⟨curve_first,curve_next,curve_wide⟩
end PanPlan
end
end

/-! ### LEScore -/
section
/-! Lane E, layer 9 (`ScoreLayer`): squared score, jumps and the slope on the enlarged cells, from bounds at one phase. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan
open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open Wits.Gaussian Wits.Gaussian.V14 Wits.Gaussian.V14.Interpolation Wits.Gaussian.V14.Interpolation.Extension
open Wits.Gaussian.V14.Outer.Debit
open Wits.Gaussian.V14.Interpolation.Bernstein (Arithmetic.normal_pos Arithmetic.normal_cap)
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family (Charges extensionError freeCuts boundary edgeTerm material exactMaterial etaSq zetaSq
  arc_charges wide_charges arc_extension_error wide_extension_error arc_total wide_total arc_minimum wide_minimum)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff discreteW)
open Wits.Gaussian.V14.Outer.Debit.Moving Wits.Gaussian.V14.Outer.Debit.Moving.Trial
open Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Static (jumpSum place inside arc_length wide_length)
open Wits.Gaussian.V14.InnerPaper.Near.TrialGrid

variable {m : ℕ}
theorem material_eq (g : Family (m+1)) (h : ℝ → ℝ) : g.material true h = ∑ i, ∑ j, g.nodeMass i j*(g.pointG h i (ruleNode j))^2 := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  show ruleCoeff j*(_*_) = ruleCoeff j*_*_
  rw [←mul_assoc]
  rfl

theorem eta_bound {g : Family (m+1)} {e : ℝ} (he : 0 ≤ e) (hc : g.Charges 1e-26) (ht : ∑ i, ∑ j, g.nodeMass i j ≤ 1.01)
    (hm : ∀ i j, 0 ≤ g.nodeMass i j) (h : ∀ i j, |g.pointG g.grid i (ruleNode j)| ≤ e) : g.etaSq ≤ (1.01*e+1e-12)^2 := by
  have h₁ : g.material true g.grid ≤ 1.01*e^2 := by
    rw [material_eq]
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (show _ ≤ e^2 by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2) (hm i j)).trans ?_
    simp only [←sum_mul]
    exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)
  have h₂ := (abs_lt.mp hc.eta).2
  have h₃ : g.etaSq = g.exactMaterial true g.fit := rfl
  rw [h₃]
  nlinarith only [h₁,h₂,he,sq_nonneg e]

theorem zeta_bound {g : Family (m+1)} {k : Fin m} {J : ℝ} (hJ : 0 ≤ J) (hm : m ≤ 12) (hc : g.Charges 1e-26)
    (h : ∀ i, i ≠ k → |g.jump g.grid i| ≤ J) : g.zetaSq k ≤ (J+1e-12)^2 := by
  have h₀ (i : Fin m) : 0 ≤ g.cutWeight i ∧ g.cutWeight i ≤ 0.08 := by
    unfold Family.cutWeight
    have a := Arithmetic.normal_pos (cutPos g.phase (g.cuts i.castSucc.succ)/5)
    have b := Arithmetic.normal_cap (cutPos g.phase (g.cuts i.castSucc.succ)/5)
    constructor <;> linarith
  have h₁ : g.boundary true (freeCuts k) g.grid ≤ J^2 := by
    have : g.boundary true (freeCuts k) g.grid ≤ ∑ i ∈ freeCuts k, 0.08*J^2 := by
      refine sum_le_sum fun i hi => ?_
      have hi' : i ≠ k := (mem_filter.mp hi).2
      show g.cutWeight i*(g.jump g.grid i)^2 ≤ _
      exact mul_le_mul (h₀ i).2 (by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i hi') 2) (sq_nonneg _) (by norm_num)
    refine this.trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hs : ((freeCuts k).card:ℝ) ≤ 12 := by
      have : (freeCuts k).card ≤ m := by simpa using card_le_univ (freeCuts k)
      exact_mod_cast this.trans hm
    nlinarith only [hs,sq_nonneg J]
  have h₂ := (abs_lt.mp (hc.zeta (freeCuts k))).2
  have h₃ : g.zetaSq k = g.boundary true (freeCuts k) g.fit := rfl
  rw [h₃]
  nlinarith only [h₁,h₂,hJ]

section rows
variable {q : Force.Family m} {t : Trial m} {X : ℝ → ℝ} {I : Set ℝ} {u₁ u₂ B θ : ℝ} {A E K L V R : ℕ}

/-- the slope at one point of an enlarged cell, from 25 points of the cell coordinate -/
theorem strip_core (hq : Match q t X) {hg : t.shape.Good (box u₁ u₂) B} (hi : hg.Inner I) (hx : X θ ∈ I)
    (hc : t.check A E K L V = true) (hs : Scale t A E K L V u₁ u₂ B) {i : Fin (m+1)}
    (hk : stripCheck t.a t.b A R (t.cells i) = true) (hR : (R:ℝ)/10+14.4 ≤ B) (hu : u₂ ≤ 0.8) {p S : ℝ} (hp : 1.14 ≤ p) (hp' : p ≤ 1.15)
    (hS : 0 ≤ S) (he : (t.family (X θ)).extensionError)
    (h : ∀ l : ℕ, l ≤ 24 → |(t.family (X θ)).pointG (t.family (X θ)).grid i (p*cos (node 24 l))| ≤ S)
    (hw : 6.5 < q.nodes θ i.succ-q.nodes θ i.castSucc) {x : ℝ}
    (hxx : x ∈ Set.Icc (q.nodes θ i.castSucc-0.45) (q.nodes θ i.succ+0.45)) : |q.slope θ i x| ≤ 3.1*S+1e-12 := by
  obtain ⟨z,hz,rfl⟩ := inside hw hp hxx
  rw [place_blend,hq.slope hi hx]
  have hpa : |p| ≤ 1.15 := by rw [abs_of_nonneg (by linarith)]; exact hp'
  have hz' (z : ℝ) : |p*cos z| ≤ 1.15 := by
    rw [abs_mul]
    exact (mul_le_mul hpa (abs_cos_le_one z) (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
  let ρ : ℝ → ℝ := fun z => givenRow true (t.family (X θ)).fit (X θ) (t.family (X θ)).shift (t.cuts i.castSucc) (t.cuts i.succ) (t.cells i) (p*cos z)
  let g : ℝ → ℝ := fun z => (t.shape.rowT B i (X θ) (p*cos z)).re
  have hd (z : ℝ) : |ρ z-g z| ≤ 1e-37 := by
    have h₁ := (Complex.abs_re_le_norm _).trans (Trial.strip_omitted hc hs hg hk hR hu hi hx (hz' z))
    rw [t.row_real,Complex.sub_re,Complex.ofReal_re] at h₁
    exact h₁
  have hU : ((X θ:ℝ):ℂ) ∈ box u₁ u₂ := hi.mem hx
  have hX : Expansion 1e5 5.8 g := by
    have h₁ : Ellipse 1e5 5.8 (fun ζ => t.rowZ B i (X θ) (p*ζ)) := by
      refine ⟨by norm_num,fun z _ => ?_,fun z hz => ?_⟩
      · exact ((Trial.rowZ_diff hg i hU).comp ((differentiable_const _).mul differentiable_id)) (jouk z)
      exact Trial.strip_cell_bound hc hs hg hk hR hu hU (jouk_cell hpa ⟨by rw [hz]; norm_num,hz.le⟩)
    refine Eq.mp (congrArg _ (funext fun z => ?_)) h₁.expands
    simp only [g]
    rw [←Complex.ofReal_mul,t.rowZ_real]
  have hn (j : ℕ) (hj : j ≤ 24) : |g (node 24 j)| ≤ S+5e-14 := by
    have a := abs_le.mp (h j hj)
    have b := abs_lt.mp (he i _ (hz' (node 24 j)))
    have c := abs_le.mp (hd (node 24 j))
    have d : ρ (node 24 j) = (t.family (X θ)).pointG (t.family (X θ)).fit i (p*cos (node 24 j)) := rfl
    rw [d] at c
    rw [abs_le]
    constructor <;> linarith [a.1,a.2,b.1,b.2,c.1,c.2]
  have hT := transfer (norm24 hz) (by linarith) hn (error_from_modes (by norm_num) hz (by norm_num) (by norm_num) hX) (hd z)
  exact hT.trans (by linarith [remainder5_24])

/-- all three rows at one phase, in the form with every cut -/
theorem rows_core (hq : Match q t X) {hg : t.shape.Good (box u₁ u₂) B} (hi : hg.Inner I) (hx : X θ ∈ I) (hm : m ≤ 12) {k : Fin m} {e J : ℝ}
    (he : 0 ≤ e) (hJ : 0 ≤ J) (hc : (t.family (X θ)).Charges 1e-26) (ht : ∑ i, ∑ j, (t.family (X θ)).nodeMass i j ≤ 1.01)
    (hp : ∀ i j, 0 ≤ (t.family (X θ)).nodeMass i j) (h₁ : ∀ i j, |(t.family (X θ)).pointG (t.family (X θ)).grid i (ruleNode j)| ≤ e)
    (h₂ : ∀ i, i ≠ k → |(t.family (X θ)).jump (t.family (X θ)).grid i| ≤ J) :
    Outer.Debit.TrialCost.score Reference.classical q.level (basic (q.nodes θ) q.coeff (q.arg θ)) ≤ 1.01*e+1e-12 ∧
      jumpSum q.level q.nodes q.coeff q.arg k θ ≤ (J+1e-12)^2 := by
  constructor
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [hq.score hi hx]
    exact eta_bound he hc ht hp h₁
  · rw [hq.jumps hi hx]
    exact zeta_bound hJ hm hc h₂
end rows

/-- the cuts that are free are among all cuts but one -/
theorem select_sum {m n : ℕ} {L J : ℝ} {a : ℝ → Fin (m+2) → ℝ} {P : Fin (m+1) → Outer.Polynomial} {u : ℝ → ℝ} {k : Fin m}
    {θ : ℝ} {sel : Fin n → Fin m} {c : Fin n → ℝ} (hi : Function.Injective sel) (hp : ∀ j, sel j ≠ k)
    (hc : ∀ j, c j = a θ (idx sel j)) (h : jumpSum L a P u k θ ≤ J) :
    (∑ i, Central.dens Reference.classical (c i)*(staticJump Reference.classical L (a θ) P (u θ) (sel i))^2) ≤ J := by
  let f (i : Fin m) := if i = k then 0 else
    Central.dens Reference.classical (a θ i.succ.castSucc)*staticJump Reference.classical L (a θ) P (u θ) i^2
  have hh : (∑ i ∈ univ.image sel, f i) ≤ ∑ i, f i := by
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => ?_
    unfold f
    split
    · exact le_rfl
    exact mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)
  rw [sum_image hi.injOn] at hh
  refine le_trans (sum_le_sum fun j _ => ?_) (hh.trans h)
  unfold f
  rw [if_neg (hp j),hc j]
  exact le_rfl

/-- `Small` with the 25 strip points only (in `Small` the binder `l ≤ 24` of the strip runs over the reals) -/
structure SmallN {m : ℕ} (g : Family (m+1)) (k : Fin m) (track : Fin (m+1) → Prop) (q e J S : ℝ) : Prop where
  nodes : ∀ i j, |g.pointG g.grid i (ruleNode j)| ≤ e
  jump : ∀ i, i ≠ k → |g.jump g.grid i| ≤ J
  strip : ∀ i, track i → ∀ l : ℕ, l ≤ 24 → |g.pointG g.grid i (q*cos (node 24 l))| ≤ S
theorem Small.nat {m : ℕ} {g : Family (m+1)} {k : Fin m} {track : Fin (m+1) → Prop} {q e J S : ℝ} (h : Small g k track q e J S) :
    SmallN g k track q e J S := ⟨h.nodes,h.jump,fun i hi l hl => h.strip i hi l (by exact_mod_cast hl)⟩

theorem score_arc (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (pin+0.07)) (e J S : ℝ) (he : 0 ≤ e) (hJ : 0 ≤ J) (hS : 0 ≤ S)
    (h : SmallN (arcFamily (arcX t)) 5 (fun i => i ≠ 0 ∧ i ≠ 11) 1.14 e J S) : Split.Rows t (1.01*e+1e-12) (J+1e-12) (3.1*S+1e-12) := by
  have hx : |arcX t| < 1.05 := arc_range ht
  have hq := arc_match (w := Outer.Arc.Endpoint.Right.model) rfl rfl rfl
  have hc := arc_charges hx.le
  have hE := arc_extension_error hx.le
  have hT := arc_total hx.le
  have hM (i : Fin 12) (j : Fin 48) : 0 ≤ (arcFamily (arcX t)).nodeMass i j := le_trans (by norm_num) (arc_minimum hx.le i j).le
  have h₁ := h.nodes
  have h₂ := h.jump
  have h₃ := h.strip
  rw [←arc_family] at hc hE hT hM h₁ h₂ h₃
  obtain ⟨r₁,r₂⟩ := rows_core hq arc_inner (θ := t) hx (by norm_num) he hJ hc hT hM h₁ h₂
  refine ⟨r₁,?_,fun i hi x hxx => ?_⟩
  · have hi : ∀ i j, shortSel i = shortSel j → i = j := by decide +kernel
    have hj : ∀ i, Outer.Rows.Twelve.free i = idx shortSel i := by decide +kernel
    exact select_sum (a := short) (sel := shortSel) (c := shortCuts t) (fun i j => hi i j) (by decide +kernel) (fun i => congrArg (short t) (hj i)) r₂
  · have hi' := (short_mobile i).mp hi
    exact strip_core hq arc_inner (θ := t) hx arc_check arc_scale (arc_strips i hi') (by norm_num) (by norm_num) le_rfl (by norm_num) hS hE
      (h₃ i hi') (arc_length (show t ∈ Set.Icc (0:ℝ) (Outer.Debit.phase+0.070) from ⟨ht.1,ht.2.trans (by norm_num [pin,Outer.Debit.phase])⟩) i hi') hxx

theorem score_wide (t : ℝ) (ht : |t-Outer.Debit.phase| ≤ 0.032) (e J S : ℝ) (he : 0 ≤ e) (hJ : 0 ≤ J) (hS : 0 ≤ S) (hS' : 3.1*S+1e-12 ≤ 5e-11)
    (h : SmallN (wideFamily (wideX t)) 6 (fun _ => True) 1.15 e J S) :
    StaticChecks Reference.classical 49.4 (Outer.Debit.Moving.Trial.wide t) Outer.Wide13.cells (Outer.Wide13.argument t) longSel (wideCuts t)
      (1.01*e+1e-12) (J+1e-12) := by
  have hy : |wideX t| ≤ 1.05 := by
    rw [wideX,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_le_iff₀ (by norm_num)]
    exact (show |t-pin| ≤ 0.032 from ht).trans (by norm_num)
  have hx : |wideX t| < 1.13 := hy.trans_lt (by norm_num)
  have hq := wide_match (w := Outer.Wide13.Decoder.model) rfl rfl rfl
  have hc := wide_charges hy
  have hE := wide_extension_error hy
  have hT := wide_total hy
  have hM (i : Fin 13) (j : Fin 48) : 0 ≤ (wideFamily (wideX t)).nodeMass i j := le_trans (by norm_num) (wide_minimum hy i j).le
  have h₁ := h.nodes
  have h₂ := h.jump
  have h₃ := h.strip
  rw [←wide_family] at hc hE hT hM h₁ h₂ h₃
  obtain ⟨r₁,r₂⟩ := rows_core hq wide_inner (θ := t) hx (by norm_num) he hJ hc hT hM h₁ h₂
  refine ⟨r₁,?_,fun i _ x hxx => ?_⟩
  · exact select_sum (a := Outer.Debit.Moving.Trial.wide) (sel := longSel) (c := wideCuts t) long_inj (by decide +kernel)
      (fun i => congrArg (Outer.Debit.Moving.Trial.wide t) (long_indices i)) r₂
  · refine le_trans ?_ hS'
    exact strip_core hq wide_inner (θ := t) hx wide_check wide_scale (wide_strips i) (by norm_num) (by norm_num) (by norm_num) le_rfl hS hE
      (h₃ i trivial) (wide_length (ht.trans (by norm_num)) i) hxx

/-- **Layer 9** -/
theorem scoreLayer : ScoreLayer := ⟨fun t ht e J S he hJ hS h => score_arc t ht e J S he hJ hS h.nat,fun t ht e J S he hJ hS hS' h => score_wide t ht e J S he hJ hS hS' h.nat⟩
end PanPlan
end
end
