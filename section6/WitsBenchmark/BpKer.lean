/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpTau
public import WitsBenchmark.NatLit
public meta import WitsBenchmark.NatLit
public meta import WitsBenchmark.BpTau

@[expose] public section

/-! One table entry against the kernel `c * exp (-t²/2) * exp (t d)`. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
/-- the constant of the table -/
def CC (c : ℝ) : Prop := 0 < c ∧ c ≤ 0.4 ∧ 0.39 ≤ c ∧ |(F0:ℝ)-c*2^264| ≤ 4
noncomputable def G (c t : ℝ) : ℝ := c*Real.exp (-(t^2/2))
theorem F0_eq : F0 = (1106135170572500695891942218396651242823468309379380347383926950216250597869443342636461845530322797379299938479018464551288855599*2^264)/2^430 := by decide +kernel
theorem G0_err : |(G0:ℝ)-Real.exp (-(1/36450))*2^264| ≤ 2 := by
  have h := Real.exp_bound (x:=-(1/36450)) (by rw [abs_neg,abs_of_nonneg] <;> norm_num) (n:=22) (by norm_num)
  rw [abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/36450)] at h
  have e : (G0:ℝ) = lit% G0 := rfl
  rw [e]
  norm_num [sum_range_succ,Nat.factorial] at h ⊢
  rw [abs_le] at h ⊢
  constructor <;> nlinarith [h.1,h.2]
theorem G1_err : |(G1:ℝ)-Real.exp (-(1/18225))*2^264| ≤ 2 := by
  have h := Real.exp_bound (x:=-(1/18225)) (by rw [abs_neg,abs_of_nonneg] <;> norm_num) (n:=22) (by norm_num)
  rw [abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/18225)] at h
  have e : (G1:ℝ) = lit% G1 := rfl
  rw [e]
  norm_num [sum_range_succ,Nat.factorial] at h ⊢
  rw [abs_le] at h ⊢
  constructor <;> nlinarith [h.1,h.2]
/-- a rounded product at scale `Q` -/
theorem mul_floor {Q a b : ℕ} (hQ : 0 < Q) {x y e f X Y : ℝ} (ha : |(a:ℝ)-x*Q| ≤ e) (hb : |(b:ℝ)-y*Q| ≤ f)
    (hx : |x| ≤ X) (hY : (b:ℝ) ≤ Y*Q) : |((a*b/Q:ℕ):ℝ)-x*y*Q| ≤ e*Y+X*f+1 := by
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have h := fdiv (a*b) hQ
  have k : ((a*b:ℕ):ℝ)/Q-x*y*Q = ((a:ℝ)-x*Q)*(b/Q)+x*(b-y*Q) := by
    push_cast
    field_simp
    (try ring)
  have h1 : |((a:ℝ)-x*Q)*(b/Q)| ≤ e*Y := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (b:ℝ)/Q)]
    exact mul_le_mul ha ((div_le_iff₀ hq).mpr hY) (by positivity) ((abs_nonneg _).trans ha)
  have h2 : |x*(b-y*Q)| ≤ X*f := by
    rw [abs_mul]
    exact mul_le_mul hx hb (abs_nonneg _) ((abs_nonneg _).trans hx)
  have h3 := abs_add_le (((a:ℝ)-x*Q)*(b/Q)) (x*(b-y*Q))
  rw [←k] at h3
  rw [abs_le] at h3 ⊢
  constructor <;> linarith [h.1,h.2,h3.1,h3.2]
theorem castQ (n : ℕ) : ((2^n:ℕ):ℝ) = 2^n := by rw [Nat.cast_pow,Nat.cast_ofNat]
theorem phiS_err {c : ℝ} (hc : CC c) (j : ℕ) (hj : j ≤ 2400) :
    |((phiS j).2:ℝ)-Real.exp (-((2*j+1)/36450))*2^264| ≤ 3*(j:ℝ)+3 ∧ |((phiS j).1:ℝ)-G c (j/135)*2^264| ≤ 8000*(j:ℝ)+4 := by
  obtain ⟨c0,c1,_,c3⟩ := hc
  induction j with
  | zero =>
    constructor
    · refine le_trans (le_of_eq ?_) (G0_err.trans (by norm_num))
      norm_num [phiS]
    · refine le_trans (le_of_eq ?_) (c3.trans (by norm_num))
      norm_num [phiS,G]
  | succ j ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    have hj' : (j:ℝ) ≤ 2400 := by exact_mod_cast (by omega : j ≤ 2400)
    have hj0 : (0:ℝ) ≤ j := by positivity
    have le1 {z : ℝ} (hz : 0 ≤ z) : |Real.exp (-z)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hG1 : (G1:ℝ) ≤ 1*((2^264:ℕ):ℝ) := by
      rw [one_mul]
      exact_mod_cast (by decide +kernel : G1 ≤ 2^264)
    have hr : ((phiS j).2:ℝ) ≤ 1*((2^264:ℕ):ℝ) := by
      rw [one_mul]
      have : ∀ j, (phiS j).2 ≤ 2^264 := by
        intro j
        induction j with
        | zero => decide +kernel
        | succ j ih =>
          change (phiS j).2*G1/2^264 ≤ 2^264
          exact Nat.div_le_of_le_mul (Nat.mul_le_mul ih (by decide +kernel))
      exact_mod_cast this j
    have a1 := mul_floor (Q:=2^264) (by positivity) (a:=(phiS j).2) (b:=G1) (e:=3*(j:ℝ)+3) (f:=2) (x:=Real.exp (-((2*j+1)/36450))) (y:=Real.exp (-(1/18225)))
      (by rw [castQ];exact h1) (by rw [castQ];exact G1_err) (le1 (by positivity)) hG1
    have a2 := mul_floor (Q:=2^264) (by positivity) (a:=(phiS j).1) (b:=(phiS j).2) (e:=8000*(j:ℝ)+4) (f:=3*(j:ℝ)+3) (x:=G c (j/135)) (y:=Real.exp (-((2*j+1)/36450)))
      (by rw [castQ];exact h2) (by rw [castQ];exact h1) (X:=0.4) (by
        rw [G,abs_mul,abs_of_pos c0]
        exact (mul_le_mul c1 (le1 (by positivity)) (abs_nonneg _) (by norm_num)).trans (by norm_num)) hr
    constructor
    · change |((((phiS j).2*G1/2^264:ℕ):ℝ))-_| ≤ _
      rw [←Real.exp_add] at a1
      rw [castQ] at a1
      rw [Nat.cast_add j 1,Nat.cast_one]
      rw [show -((2*((j:ℝ)+1)+1)/36450) = -((2*j+1)/36450)+-(1/18225) by ring]
      linarith
    · change |((((phiS j).1*(phiS j).2/2^264:ℕ):ℝ))-_| ≤ _
      rw [G,mul_assoc c,←Real.exp_add] at a2
      rw [castQ] at a2
      rw [Nat.cast_add j 1,Nat.cast_one]
      rw [G,show -((((j:ℝ)+1)/135)^2/2) = -((j/135)^2/2)+-((2*j+1)/36450) by ring]
      linarith
theorem p0_err {c : ℝ} (hc : CC c) {j : ℕ} (hj : j < 2350) : |(tau j 0:ℝ)-G c (j/135)*2^224| ≤ 2 := by
  have h := (phiS_err hc j (by omega)).2
  have h2 := fdiv (phiS j).1 (b:=2^40) (by positivity)
  have hj' : (j:ℝ) ≤ 2350 := by exact_mod_cast hj.le
  rw [tau,if_pos hj,pr]
  rw [abs_le] at h ⊢
  push_cast at h2 ⊢
  constructor <;> linarith [h.1,h.2,h2.1,h2.2]
theorem G_exp {c : ℝ} (hc : CC c) (t : ℝ) : G c t*Real.exp t ≤ 0.67 := by
  have h : Real.exp (-(t^2/2))*Real.exp t ≤ 1.65 := by
    rw [←Real.exp_add]
    refine (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t-1)] : _ ≤ (1/2:ℝ))).trans ?_
    have h1 : Real.exp (1/2)*Real.exp (1/2) = Real.exp 1 := by rw [←Real.exp_add];norm_num
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos (1/2)]
  rw [G,mul_assoc]
  exact (mul_le_mul hc.2.1 h (by positivity) (by norm_num)).trans (by norm_num)
theorem exp_nat (n : ℕ) : Real.exp n ≤ 2.7183^n := by
  rw [←mul_one (n:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
theorem exp_neg_nat (n : ℕ) : Real.exp (-n) ≤ (2.718:ℝ)⁻¹^n := by
  rw [Real.exp_neg,inv_pow]
  refine inv_anti₀ (by positivity) ?_
  rw [←mul_one (n:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) ((by norm_num : (2.718:ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le) _
theorem tau_lt {c : ℝ} (hc : CC c) (j r : ℕ) : tau j r < 2^224 := by
  by_cases hj : j < 2350
  · have h0 := (abs_le.mp (p0_err hc hj)).2
    have h := pr_le ((phiS j).1/2^40) j r
    have e0 : tau j 0 = (phiS j).1/2^40 := by rw [tau,if_pos hj,pr]
    rw [←e0] at h
    have ht : (0:ℝ) ≤ (j:ℝ)/135 := by positivity
    have ht' : (j:ℝ)/135 ≤ (18:ℕ) := by
      have : (j:ℝ) ≤ 2350 := by exact_mod_cast hj.le
      push_cast
      linarith
    have h1 : ((j:ℝ)/135)^r/r.factorial ≤ Real.exp ((j:ℝ)/135) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg ht (r+1))
      exact single_le_sum (f:=fun s => ((j:ℝ)/135)^s/s.factorial) (fun s _ => by positivity) (mem_range.mpr (Nat.lt_succ_self r))
    have h2 := (Real.exp_le_exp.mpr ht').trans (exp_nat 18)
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) (tau j 0))
    have h4 := mul_le_mul_of_nonneg_right h0 (Real.exp_pos ((j:ℝ)/135)).le
    have h5 := G_exp hc ((j:ℝ)/135)
    have : (tau j r:ℝ) < 2^224 := by
      rw [tau,if_pos hj,←e0]
      norm_num at h2
      have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : (0:ℝ) ≤ 2^224)
      linarith
    exact_mod_cast this
  · rw [tau,if_neg hj]
    positivity
/-- the kernel sum at a real shift -/
theorem ker_real {c : ℝ} (hc : CC c) (j : ℕ) {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 0.35) :
    |(∑ r ∈ range 52, (tau j r:ℝ)*d^r)-G c (j/135)*Real.exp (j/135*d)*2^224| ≤ 3e-32*(G c (j/135)*Real.exp (j/135*d)*2^224)+14000 := by
  have ht : (0:ℝ) ≤ (j:ℝ)/135 := by positivity
  have hG : 0 ≤ G c (j/135) := by rw [G];exact mul_nonneg hc.1.le (Real.exp_pos _).le
  by_cases hj : j < 2350
  · set x := (j:ℝ)/135*d with hx
    have hx0 : 0 ≤ x := by positivity
    have ht' : (j:ℝ)/135 ≤ 17.41 := by
      have : (j:ℝ) ≤ 2350 := by exact_mod_cast hj.le
      linarith
    have hx6 : x ≤ 6.1 := by nlinarith
    obtain ⟨s1,s2⟩ := pr_sum ((phiS j).1/2^40) j h0 (h1.trans (by norm_num)) 52 0
    have e0 : tau j 0 = (phiS j).1/2^40 := by rw [tau,if_pos hj,pr]
    have es : ∑ r ∈ range 52, (pr ((phiS j).1/2^40) j (0+r):ℝ)*d^r = ∑ r ∈ range 52, (tau j r:ℝ)*d^r :=
      sum_congr rfl fun r _ => by rw [tau,if_pos hj,zero_add]
    rw [es,pr,←e0,←hx] at s1 s2
    have hp := abs_le.mp (p0_err hc hj)
    have hE := exp_tail hx0 52
    rw [←Ex_zero] at hE
    have hE1 := Ex_le hx0 0 52
    have hE0 := Ex_nonneg hx0 0 52
    have hX := (Real.exp_le_exp.mpr (hx6.trans (by norm_num : (6.1:ℝ) ≤ (7:ℕ)))).trans (exp_nat 7)
    norm_num at hX
    have hgeo : ∑ r ∈ range 52, d^r ≤ 1.55 := by
      have := geom_sum_eq (x:=d) (by linarith) 52
      rw [this,show (d^52-1)/(d-1) = (1-d^52)/(1-d) by rw [←neg_sub,←neg_sub 1 d,neg_div_neg_eq],div_le_iff₀ (by linarith)]
      have : 0 ≤ d^52 := by positivity
      linarith
    have hep := Real.exp_pos x
    have hg := mul_le_mul_of_nonneg_left hgeo hep.le
    set E := Ex x 0 52
    set g := G c (j/135) with hgdef
    have key : g*2^224*(x^52/(52:ℕ).factorial*Real.exp x) ≤ 3e-32*(g*Real.exp x*2^224)+1 := by
      rcases le_total x 5 with h5|h5
      · have : x^52/(52:ℕ).factorial ≤ 3e-32 := by
          rw [div_le_iff₀ (by positivity)]
          refine (pow_le_pow_left₀ hx0 h5 _).trans ?_
          norm_num [Nat.factorial]
        have := mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ g*2^224*Real.exp x)
        linarith
      · have hh : x^52/(52:ℕ).factorial*Real.exp x ≤ 2e-24 := by
          have h6 : x^52/(52:ℕ).factorial ≤ 1e-27 := by
            rw [div_le_iff₀ (by positivity)]
            refine (pow_le_pow_left₀ hx0 hx6 _).trans ?_
            norm_num [Nat.factorial]
          exact (mul_le_mul h6 hX hep.le (by norm_num)).trans (by norm_num)
        have htt : 14.28 ≤ (j:ℝ)/135 := by
          by_contra hn
          push_neg at hn
          have : x ≤ 14.28*0.35 := mul_le_mul hn.le h1 h0 (by norm_num)
          linarith
        have hgg : g ≤ 0.4*(2.718:ℝ)⁻¹^101 := by
          rw [hgdef,G]
          refine mul_le_mul hc.2.1 ((Real.exp_le_exp.mpr ?_).trans (exp_neg_nat 101)) (Real.exp_pos _).le (by norm_num)
          push_cast
          nlinarith
        have a1 : g*2^224 ≤ 0.4*(2.718:ℝ)⁻¹^101*2^224 := mul_le_mul_of_nonneg_right hgg (by positivity)
        have a2 := mul_le_mul a1 hh (by positivity) (by positivity)
        have a3 : 0.4*(2.718:ℝ)⁻¹^101*2^224*2e-24 ≤ 1 := by norm_num
        have : 0 ≤ g*Real.exp x*2^224 := by positivity
        linarith
    have b1 := mul_le_mul_of_nonneg_right hp.2 hE0
    have b2 := mul_le_mul_of_nonneg_right hp.1 hE0
    have b3 := mul_le_mul_of_nonneg_left hE1 (by positivity : (0:ℝ) ≤ g*2^224)
    have b4 := mul_le_mul_of_nonneg_left hE (by positivity : (0:ℝ) ≤ g*2^224)
    rw [abs_le]
    constructor
    · linarith
    · have : 0 ≤ g*Real.exp x*2^224 := by positivity
      linarith
  · have h2 : (2350:ℝ) ≤ j := by exact_mod_cast not_lt.mp hj
    have e : ∑ r ∈ range 52, (tau j r:ℝ)*d^r = 0 := sum_eq_zero fun r _ => by rw [tau,if_neg hj];simp
    have h3 : G c (j/135)*Real.exp (j/135*d) ≤ 0.4*(2.718:ℝ)⁻¹^145 := by
      rw [G,mul_assoc,←Real.exp_add]
      refine mul_le_mul hc.2.1 ((Real.exp_le_exp.mpr ?_).trans (exp_neg_nat 145)) (Real.exp_pos _).le (by norm_num)
      push_cast
      have h4 : (17.407:ℝ) ≤ (j:ℝ)/135 := by linarith
      nlinarith
    have h5 : 0 ≤ G c (j/135)*Real.exp (j/135*d)*2^224 := by positivity
    have h6 := mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ 2^224)
    have h7 : 0.4*(2.718:ℝ)⁻¹^145*2^224 ≤ 14000 := by norm_num
    rw [e,zero_sub,abs_neg,abs_of_nonneg h5]
    linarith
end Bp
