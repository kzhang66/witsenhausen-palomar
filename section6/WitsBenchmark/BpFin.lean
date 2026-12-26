/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpChk

@[expose] public section

/-! From the windowed sums with computed receivers to the full lattice sums with the true receiver. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
/-- a term of the slope row under small changes -/
theorem f1_change {c : ℝ} (hc : CC c) {w w' v v' a η B : ℝ} (hη : |v-v'| ≤ η) (hη1 : η ≤ 1e-60) (hw : |w| ≤ 110) (hw' : |w'| ≤ 110) (hv : |v'| ≤ 12)
    (ha : |w-w'| ≤ a) (hB : G c v'*a ≤ B) : |G c v*f1 w v-G c v'*f1 w' v'| ≤ 2650*B+1e-50 ∧ |G c v*w^2-G c v'*w'^2| ≤ 220*B+1e-50 := by
  have g0 := G_pos hc v'
  have g1 := G_le hc v'
  have lip := (G_lip hc v v').trans (mul_le_mul_of_nonneg_left (hη.trans hη1) (by norm_num))
  have a0 : 0 ≤ a := (abs_nonneg _).trans ha
  have w2 : w^2 ≤ 12100 := by rw [←sq_abs];have := pow_le_pow_left₀ (abs_nonneg w) hw 2;linarith
  have w20 : 0 ≤ w^2 := sq_nonneg w
  have sm : |w+w'| ≤ 220 := (abs_add_le _ _).trans (by linarith)
  have dsq : |w^2-w'^2| ≤ 220*a := by
    rw [show w^2-w'^2 = (w+w')*(w-w') by ring,abs_mul]
    exact mul_le_mul sm ha (abs_nonneg _) (by norm_num)
  have hv1 : |v| ≤ 13 := by
    have := abs_add_le (v-v') v'
    rw [sub_add_cancel] at this
    linarith
  constructor
  · have e : G c v*f1 w v-G c v'*f1 w' v' = (G c v-G c v')*(2*w+w^2*v)+G c v'*(w^2*(v-v'))+G c v'*(2*(w-w')+(w^2-w'^2)*v') := by
      rw [f1,f1];ring
    have t1 : |(G c v-G c v')*(2*w+w^2*v)| ≤ 0.4*1e-60*160000 := by
      rw [abs_mul]
      refine mul_le_mul lip ?_ (abs_nonneg _) (by norm_num)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_nonneg w20]
      have := mul_le_mul w2 hv1 (abs_nonneg _) (by norm_num)
      linarith
    have t2 : |G c v'*(w^2*(v-v'))| ≤ 0.4*(12100*1e-60) := by
      rw [abs_mul,abs_mul,abs_of_pos g0,abs_of_nonneg w20]
      exact mul_le_mul g1 (mul_le_mul w2 (hη.trans hη1) (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)
    have t3 : |G c v'*(2*(w-w')+(w^2-w'^2)*v')| ≤ 2650*B := by
      rw [abs_mul,abs_of_pos g0]
      have h1 : |2*(w-w')+(w^2-w'^2)*v'| ≤ 2650*a := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
        have := mul_le_mul dsq hv (abs_nonneg _) (by positivity)
        linarith
      refine (mul_le_mul_of_nonneg_left h1 g0.le).trans ?_
      linarith
    rw [e]
    refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add t1 t2) t3).trans ?_)
    norm_num
    linarith
  · have e : G c v*w^2-G c v'*w'^2 = (G c v-G c v')*w^2+G c v'*(w^2-w'^2) := by ring
    have t1 : |(G c v-G c v')*w^2| ≤ 0.4*1e-60*12100 := by
      rw [abs_mul,abs_of_nonneg w20]
      exact mul_le_mul lip w2 w20 (by norm_num)
    have t3 : |G c v'*(w^2-w'^2)| ≤ 220*B := by
      rw [abs_mul,abs_of_pos g0]
      refine (mul_le_mul_of_nonneg_left dsq g0.le).trans ?_
      linarith
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add t1 t3).trans ?_)
    norm_num
    linarith
/-- a term far from the point -/
theorem far_term {c : ℝ} (hc : CC c) {w v : ℝ} (hw : |w| ≤ 110) (m : ℕ) (hv : 11.5+(m:ℝ)/135 ≤ |v|) :
    |G c v*f1 w v| ≤ 1.3e-24*0.923^m ∧ |G c v*w^2| ≤ 1.3e-24*0.923^m := by
  have g0 := G_pos hc v
  have w2 : w^2 ≤ 12100 := by rw [←sq_abs];have := pow_le_pow_left₀ (abs_nonneg w) hw 2;linarith
  have w20 : 0 ≤ w^2 := sq_nonneg w
  set V := |v| with hV
  have hm : (0:ℝ) ≤ (m:ℝ)/135 := by positivity
  have main : G c v*(220+12100*V) ≤ 1.3e-24*0.923^m := by
    have h1 : G c v ≤ 0.4*Real.exp (-(66.125+11.5*(V-11.5))) := by
      rw [G,←sq_abs,←hV]
      refine mul_le_mul hc.2.1 (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num)
      nlinarith [sq_nonneg (V-11.5)]
    have h2 : 220+12100*V ≤ 139370*Real.exp (0.1*(V-11.5)) := by
      have := Real.add_one_le_exp (0.1*(V-11.5))
      have : 0 ≤ V-11.5 := by linarith
      linarith
    have h3 : Real.exp (-(66.125+11.5*(V-11.5)))*Real.exp (0.1*(V-11.5)) ≤ (2.718:ℝ)⁻¹^66*0.923^m := by
      rw [←Real.exp_add]
      have h4 : -(66.125+11.5*(V-11.5))+0.1*(V-11.5) ≤ -((66:ℕ):ℝ)+m*(-(11.4/135)) := by
        push_cast
        linarith
      refine (Real.exp_le_exp.mpr h4).trans ?_
      rw [Real.exp_add,Real.exp_nat_mul]
      refine mul_le_mul (exp_neg_nat 66) (pow_le_pow_left₀ (Real.exp_pos _).le ?_ m) (by positivity) (by positivity)
      rw [Real.exp_neg]
      refine inv_le_of_inv_le₀ (by norm_num) ?_
      refine le_trans ?_ (Real.add_one_le_exp _)
      norm_num
    calc G c v*(220+12100*V) ≤ (0.4*Real.exp (-(66.125+11.5*(V-11.5))))*(139370*Real.exp (0.1*(V-11.5))) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 0.4*139370*(Real.exp (-(66.125+11.5*(V-11.5)))*Real.exp (0.1*(V-11.5))) := by ring
      _ ≤ 0.4*139370*((2.718:ℝ)⁻¹^66*0.923^m) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = 0.4*139370*(2.718:ℝ)⁻¹^66*0.923^m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [abs_mul,abs_mul,abs_of_pos g0,abs_of_nonneg w20]
  constructor
  · refine (mul_le_mul_of_nonneg_left ?_ g0.le).trans main
    rw [f1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_nonneg w20,←hV]
    have := mul_le_mul_of_nonneg_right w2 (abs_nonneg v)
    linarith
  · refine (mul_le_mul_of_nonneg_left ?_ g0.le).trans main
    have : 11.5 ≤ V := by linarith
    linarith
theorem geo_sum (n : ℕ) : ∑ m ∈ range n, (0.923:ℝ)^m ≤ 13 := by
  rw [geom_sum_eq (by norm_num),show ((0.923:ℝ)^n-1)/(0.923-1) = (1-0.923^n)/0.077 by ring_nf,div_le_iff₀ (by norm_num)]
  have : (0:ℝ) ≤ 0.923^n := by positivity
  linarith
/-- the window against the whole lattice -/
theorem window {F E : ℕ → ℝ} {a b A B : ℕ} (hAa : A ≤ a) (hab : a ≤ b) (hbB : b ≤ B) {e : ℝ} (he : 0 ≤ e) (hn : b-a ≤ 3200) (hin : ∀ n ∈ Ico a b, |E n-F n| ≤ e)
    (hr : ∀ m, b+m < B → |F (b+m)| ≤ 1.3e-24*0.923^m) (hl : ∀ m, m < a-A → |F (a-1-m)| ≤ 1.3e-24*0.923^m) :
    |∑ n ∈ Ico a b, E n-∑ n ∈ Ico A B, F n| ≤ 3200*e+3.4e-23 := by
  have h1 : ∑ n ∈ Ico A B, F n = ∑ n ∈ Ico A a, F n+∑ n ∈ Ico a b, F n+∑ n ∈ Ico b B, F n := by
    rw [sum_Ico_consecutive _ hAa hab,sum_Ico_consecutive _ (hAa.trans hab) hbB]
  have h2 : |∑ n ∈ Ico a b, E n-∑ n ∈ Ico a b, F n| ≤ 3200*e := by
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ e hin).trans ?_)
    rw [Nat.card_Ico,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) he
  have h3 : |∑ n ∈ Ico b B, F n| ≤ 1.3e-24*13 := by
    rw [sum_Ico_eq_sum_range]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun m hm => hr m (by have := mem_range.mp hm;omega)).trans ?_)
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (geo_sum _) (by norm_num)
  have h4 : |∑ n ∈ Ico A a, F n| ≤ 1.3e-24*13 := by
    rw [sum_Ico_eq_sum_range,←sum_range_reflect]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun m => 1.3e-24*0.923^m) fun m hm => ?_).trans ?_)
    · have hm := mem_range.mp hm
      rw [show A+(a-A-1-m) = a-1-m by omega]
      exact hl m hm
    · rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (geo_sum _) (by norm_num)
  rw [h1,abs_le]
  rw [abs_le] at h2 h3 h4
  constructor <;> linarith [h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]
/-- the kernel at a row point against the mass -/
theorem near_mass {c : ℝ} (hc : CC c) {D g y U Ur : ℝ} (hD : 9e-26*G c (y-U) ≤ D) (hg : |Ur-U| ≤ 0.038) (hy : |y-Ur| ≤ 11.86) (hgg : g = G c (y-Ur)) :
    g ≤ 1.8e25*D ∧ 5e-57 ≤ D := by
  have h1 : G c (y-Ur) ≤ 1.6*G c (y-U) := by
    have e : G c (y-Ur) = G c (y-U)*Real.exp ((Ur-U)*(2*y-Ur-U)/2) := by
      rw [G,G,mul_assoc,←Real.exp_add]
      congr 2
      ring
    have h2 : (Ur-U)*(2*y-Ur-U)/2 ≤ 0.46 := by
      have h3 : |2*y-Ur-U| ≤ 23.8 := by
        have : 2*y-Ur-U = 2*(y-Ur)+(Ur-U) := by ring
        rw [this]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
        linarith
      have h4 := le_abs_self ((Ur-U)*(2*y-Ur-U))
      rw [abs_mul] at h4
      have h5 := mul_le_mul hg h3 (abs_nonneg _) (by norm_num)
      linarith
    have h6 : Real.exp 0.46 ≤ 1.6 := by
      have h7 : Real.exp 0.46^2 = Real.exp 0.92 := by rw [←Real.exp_nat_mul];norm_num
      have h8 : Real.exp 0.92*Real.exp 0.08 = Real.exp 1 := by rw [←Real.exp_add];norm_num
      have h9 := Real.add_one_le_exp (0.08:ℝ)
      have h10 := Real.exp_one_lt_d9
      have h11 := Real.exp_pos (0.92:ℝ)
      have h12 := Real.exp_pos (0.46:ℝ)
      have : Real.exp 0.92 ≤ 2.52 := by nlinarith
      nlinarith
    rw [e,mul_comm 1.6]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr h2).trans h6) (G_pos hc _).le
  have h2 : 6e-32 ≤ G c (y-U) := by
    have h3 : |y-U| ≤ 11.9 := by
      have := abs_add_le (y-Ur) (Ur-U)
      rw [sub_add_sub_cancel] at this
      linarith
    have h4 : (y-U)^2/2 ≤ 70.81 := by
      rw [←sq_abs]
      have := pow_le_pow_left₀ (abs_nonneg _) h3 2
      linarith
    have h5 : (2.7183:ℝ)⁻¹^70*0.4 ≤ Real.exp (-((y-U)^2/2)) := by
      have h6 : Real.exp (-(((70:ℕ):ℝ))+-0.81) ≤ Real.exp (-((y-U)^2/2)) := Real.exp_le_exp.mpr (by push_cast;linarith)
      refine le_trans ?_ h6
      rw [Real.exp_add]
      refine mul_le_mul ?_ ?_ (by norm_num) (Real.exp_pos _).le
      · rw [Real.exp_neg,inv_pow]
        exact inv_anti₀ (Real.exp_pos _) (exp_nat 70)
      · have h7 : Real.exp (-0.81)*Real.exp 0.81 = 1 := by rw [←Real.exp_add];norm_num
        have h8 : Real.exp 0.81 ≤ 2.5 := by
          have h9 : Real.exp 0.81*Real.exp 0.19 = Real.exp 1 := by rw [←Real.exp_add];norm_num
          have := Real.add_one_le_exp (0.19:ℝ)
          have := Real.exp_one_lt_d9
          have := Real.exp_pos (0.81:ℝ)
          nlinarith
        have := Real.exp_pos (-0.81:ℝ)
        nlinarith
    rw [G]
    refine le_trans ?_ (mul_le_mul hc.2.2.1 h5 (by positivity) hc.1.le)
    norm_num
  constructor
  · rw [hgg]
    linarith
  · linarith
end Bp
