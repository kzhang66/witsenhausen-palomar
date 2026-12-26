/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpAll

@[expose] public section

/-! One side of a row: the packed sums over the table against the real sums. Real errors. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
def t2 (j r : ℕ) : ℕ := tau j r/2^116
noncomputable def kap (c : ℝ) (j : ℕ) (δ : ℝ) : ℝ := G c (j/135)*Real.exp (j/135*δ)
theorem Ex_tail {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 6) (n m : ℕ) (hm : 31 ≤ m) : Ex x m n ≤ 1.25 := by
  induction n generalizing m with
  | zero => rw [Ex];norm_num
  | succ n ih =>
    have h1 := ih (m+1) (by omega)
    have h2 : (31:ℝ) ≤ m := by exact_mod_cast hm
    have h3 : x/(m+1) ≤ 0.1875 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [Ex]
    have := mul_le_mul h3 h1 (Ex_nonneg hx _ _) (by norm_num)
    linarith
theorem gauss_pow (t : ℝ) : Real.exp (-(t^2/2))*t^32 ≤ 2^16*(16:ℕ).factorial := by
  have h0 : (0:ℝ) ≤ t^2/2 := by positivity
  have h1 : (t^2/2)^16/(16:ℕ).factorial ≤ Real.exp (t^2/2) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg h0 17)
    exact single_le_sum (f:=fun s => (t^2/2)^s/s.factorial) (fun s _ => by positivity) (by norm_num : 16 ∈ range 17)
  rw [div_le_iff₀ (by positivity)] at h1
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  have e : t^32 = 2^16*(t^2/2)^16 := by ring
  rw [e]
  nlinarith
theorem dp_unit {d : ℕ} (hd : d ≤ 2^224) (r : ℕ) : (dp d r:ℝ)/2^224 ≤ ((d:ℝ)/2^224)^r :=
  (div_le_iff₀ (by positivity)).mpr (dp_err hd r).2
theorem geo {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 0.35) (n : ℕ) : ∑ r ∈ range n, δ^r ≤ 1.55 := by
  rw [geom_sum_eq (x:=δ) (by linarith),show (δ^n-1)/(δ-1) = (1-δ^n)/(1-δ) by rw [←neg_sub,←neg_sub 1 δ,neg_div_neg_eq],div_le_iff₀ (by linarith)]
  have : 0 ≤ δ^n := by positivity
  linarith
theorem small_d {d : ℕ} (hd : (d:ℝ) ≤ 0.35*2^224) : d ≤ 2^224 := by
  have : (d:ℝ) ≤ 2^224 := hd.trans (by norm_num)
  exact_mod_cast this
theorem tail_term {T D S t δ P F F0 : ℝ} {m r : ℕ} (hS : 0 < S) (hP : 0 ≤ P) (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hF : 0 < F) (hF0 : 0 < F0)
    (hT : T ≤ P*(t^(m+r)/F)) (hD : D ≤ δ^(m+r)) (hD0 : 0 ≤ D) : T/S*D ≤ P/S*((t*δ)^m/F0)*((t*δ)^r*(F0/F)) := by
  refine (mul_le_mul (div_le_div_of_nonneg_right hT hS.le) hD hD0 (by positivity)).trans (le_of_eq ?_)
  rw [mul_pow,mul_pow,pow_add,pow_add]
  field_simp
  (try ring)
theorem p0_tail {g t δ p : ℝ} (hg0 : 0 ≤ g) (hp : p ≤ g+2/2^224) (hp0 : 0 ≤ p) (ht : 0 ≤ t) (ht' : t ≤ 12) (h0 : 0 ≤ δ) (h1 : δ ≤ 0.35)
    (hg : g*t^32 ≤ 0.4*(2^16*(16:ℕ).factorial)) : p*((t*δ)^32/(32:ℕ).factorial) ≤ 6e-33 := by
  have h7 : (t*δ)^32 ≤ t^32*0.35^32 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 _) (by positivity)
  have h9 : t^32 ≤ 12^32 := pow_le_pow_left₀ ht ht' _
  have hf : (0:ℝ) < (32:ℕ).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [←mul_div_assoc,div_le_iff₀ hf]
  have a1 : p*(t*δ)^32 ≤ (g+2/2^224)*(t^32*0.35^32) := mul_le_mul hp h7 (by positivity) (add_nonneg hg0 (by positivity))
  have a2 : (g+2/2^224)*(t^32*0.35^32) = (g*t^32+2/2^224*t^32)*0.35^32 := by ring
  have a3 : (g*t^32+2/2^224*t^32)*0.35^32 ≤ (0.4*(2^16*(16:ℕ).factorial)+2/2^224*12^32)*0.35^32 :=
    mul_le_mul_of_nonneg_right (add_le_add hg (mul_le_mul_of_nonneg_left h9 (by positivity))) (by positivity)
  refine a1.trans (a2.le.trans (a3.trans ?_))
  norm_num [Nat.factorial]
/-- the shortened entry: 32 digits of 108 bits -/
theorem t2_err {c : ℝ} (hc : CC c) {j : ℕ} (hj : j < 1600) {d : ℕ} (hd : (d:ℝ) ≤ 0.35*2^224) :
    |∑ r ∈ range 32, (t2 j r:ℝ)/2^108*((dp d r:ℝ)/2^224)-kap c j ((d:ℝ)/2^224)| ≤ 2.7e-32 := by
  have hdn := small_d hd
  set δ := (d:ℝ)/2^224 with hδ
  have hδ1 : δ ≤ 0.35 := (div_le_iff₀ (by positivity)).mpr hd
  have hδ0 : 0 ≤ δ := by positivity
  have hs : (0:ℝ) < 2^224 := by positivity
  have h1 := Kh_err hc j hd
  have hk0 : 0 ≤ kap c j δ := mul_nonneg (G_pos hc _).le (Real.exp_pos _).le
  have hk1 : kap c j δ ≤ 0.45 := by
    have h2 := G_mul c (j/135) δ
    have h3 := G_le hc (j/135-δ)
    rw [←h2] at h3
    have h4 := Real.add_one_le_exp (-(δ^2/2))
    have h5 : 0.9 ≤ Real.exp (-(δ^2/2)) := by nlinarith
    rw [kap] at hk0 ⊢
    nlinarith
  have a1 : |(Kh j d:ℝ)/2^224/2^224-kap c j δ| ≤ 1.36e-32 := by
    have e : (Kh j d:ℝ)/2^224/2^224-kap c j δ = ((Kh j d:ℝ)/2^224-kap c j δ*2^224)/2^224 := by
      rw [sub_div,mul_div_cancel_right₀ _ hs.ne']
    rw [e,abs_div,abs_of_pos hs,div_le_iff₀ hs]
    refine h1.trans ?_
    change 3e-32*(kap c j δ*2^224)+15400 ≤ _
    have := mul_le_mul_of_nonneg_right hk1 hs.le
    norm_num at this ⊢
    linarith
  have e0 : tau j 0 = (phiS j).1/2^40 := by rw [tau,if_pos (by omega),pr]
  have ht : (0:ℝ) ≤ (j:ℝ)/135 := by positivity
  have ht' : (j:ℝ)/135 ≤ 12 := by
    have : (j:ℝ) ≤ 1600 := by exact_mod_cast hj.le
    linarith
  set x := (j:ℝ)/135*δ with hx
  have hx0 : 0 ≤ x := by positivity
  have hx6 : x ≤ 6 := by nlinarith
  have hsplit : (Kh j d:ℝ)/2^224/2^224 = (∑ r ∈ range 32, (tau j r:ℝ)/2^224*((dp d r:ℝ)/2^224))+∑ r ∈ range 20, (tau j (32+r):ℝ)/2^224*((dp d (32+r):ℝ)/2^224) := by
    rw [←sum_range_add (fun r => (tau j r:ℝ)/2^224*((dp d r:ℝ)/2^224)) 32 20,Kh,Nat.cast_sum,sum_div,sum_div]
    refine sum_congr rfl fun r _ => ?_
    rw [Nat.cast_mul]
    ring
  have a2 : |∑ r ∈ range 32, (tau j r:ℝ)/2^224*((dp d r:ℝ)/2^224)-∑ r ∈ range 32, (t2 j r:ℝ)/2^108*((dp d r:ℝ)/2^224)| ≤ 4.8e-33 := by
    rw [←sum_sub_distrib]
    have h2 : ∀ r ∈ range 32, |(tau j r:ℝ)/2^224*((dp d r:ℝ)/2^224)-(t2 j r:ℝ)/2^108*((dp d r:ℝ)/2^224)| ≤ 1/2^108*δ^r := by
      intro r _
      have h3 := fdiv (tau j r) (b:=2^116) (by positivity)
      rw [castQ] at h3
      rw [←sub_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (dp d r:ℝ)/2^224)]
      refine mul_le_mul ?_ (dp_unit hdn r) (by positivity) (by positivity)
      have e : (tau j r:ℝ)/2^224-(t2 j r:ℝ)/2^108 = ((tau j r:ℝ)/2^116-((tau j r/2^116:ℕ):ℝ))/2^108 := by
        rw [t2]
        field_simp
        (try ring)
      rw [e,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^108)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [abs_le]
      constructor <;> linarith [h3.1,h3.2]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h2).trans ?_)
    rw [←mul_sum]
    refine (mul_le_mul_of_nonneg_left (geo hδ0 hδ1 32) (by positivity)).trans ?_
    norm_num
  have a3 : ∑ r ∈ range 20, (tau j (32+r):ℝ)/2^224*((dp d (32+r):ℝ)/2^224) ≤ 7.5e-33 := by
    have h2 : ∀ r ∈ range 20, (tau j (32+r):ℝ)/2^224*((dp d (32+r):ℝ)/2^224) ≤ (tau j 0:ℝ)/2^224*(x^32/(32:ℕ).factorial)*(x^r*((32:ℕ).factorial/(32+r).factorial)) := by
      intro r _
      have h3 := pr_le ((phiS j).1/2^40) j (32+r)
      rw [←e0] at h3
      have h4 : (tau j (32+r):ℝ) ≤ tau j 0*(((j:ℝ)/135)^(32+r)/(32+r).factorial) := by
        rw [tau,if_pos (by omega),←e0]
        exact h3
      exact tail_term hs (Nat.cast_nonneg _) ht hδ0 (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _)) h4 (dp_unit hdn (32+r)) (div_nonneg (Nat.cast_nonneg _) hs.le)
    refine (sum_le_sum h2).trans ?_
    rw [←mul_sum,←Ex_closed]
    have h3 := Ex_tail hx0 hx6 20 32 (by norm_num)
    have h4 : (tau j 0:ℝ)/2^224*(x^32/(32:ℕ).factorial) ≤ 6e-33 := by
      have h5 := (abs_le.mp (p0_err hc (j:=j) (by omega))).2
      have h6 : (tau j 0:ℝ)/2^224 ≤ G c (j/135)+2/2^224 := by
        rw [div_le_iff₀ hs,add_mul,div_mul_cancel₀ _ hs.ne']
        linarith
      have h8 : G c (j/135)*((j:ℝ)/135)^32 ≤ 0.4*(2^16*(16:ℕ).factorial) := by
        rw [G,mul_assoc]
        exact mul_le_mul hc.2.1 (gauss_pow _) (by positivity) (by norm_num)
      exact p0_tail (G_pos hc _).le h6 (div_nonneg (Nat.cast_nonneg _) hs.le) ht ht' hδ0 hδ1 h8
    refine (mul_le_mul h4 h3 (Ex_nonneg hx0 _ _) (by norm_num)).trans (by norm_num)
  have a4 : 0 ≤ ∑ r ∈ range 20, (tau j (32+r):ℝ)/2^224*((dp d (32+r):ℝ)/2^224) :=
    sum_nonneg fun r _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) hs.le) (div_nonneg (Nat.cast_nonneg _) hs.le)
  rw [hsplit] at a1
  rw [abs_le] at a1 a2 ⊢
  constructor <;> linarith [a1.1,a1.2,a2.1,a2.2]
/-- a digit vector of a sum over the table, evaluated at a point -/
noncomputable def dv (A : ℕ → ℕ) (d : ℕ) : ℕ := (∑ r ∈ range 32, A r*dp d r)/2^108
theorem dv_err {c : ℝ} (hc : CC c) {J : Finset ℕ} (hJ : ∀ j ∈ J, j < 1600) {d : ℕ} (hd : (d:ℝ) ≤ 0.35*2^224) (f : ℕ → ℕ) (m : ℕ) {F : ℝ}
    (hF : ∀ j ∈ J, (f j:ℝ)/2^m ≤ F) (hF1 : 1 ≤ F) :
    |(dv (fun r => (∑ j ∈ J, t2 j r*f j)/2^m) d:ℝ)/2^224-∑ j ∈ J, kap c j ((d:ℝ)/2^224)*((f j:ℝ)/2^m)| ≤ 4.4e-29*F := by
  have hdn := small_d hd
  have hs : (0:ℝ) < 2^224 := by positivity
  have hJ' : J.card ≤ 1600 := by
    have : J ⊆ range 1600 := fun j hj => mem_range.mpr (hJ j hj)
    simpa using card_le_card this
  have hJr : (J.card:ℝ) ≤ 1600 := by exact_mod_cast hJ'
  set A : ℕ → ℕ := fun r => (∑ j ∈ J, t2 j r*f j)/2^m with hA
  have a1 : |(dv A d:ℝ)/2^224-∑ r ∈ range 32, (A r:ℝ)/2^108*((dp d r:ℝ)/2^224)| ≤ 1/2^224 := by
    have h := fdiv (∑ r ∈ range 32, A r*dp d r) (b:=2^108) (by positivity)
    rw [castQ] at h
    have e : ∑ r ∈ range 32, (A r:ℝ)/2^108*((dp d r:ℝ)/2^224) = ((∑ r ∈ range 32, A r*dp d r:ℕ):ℝ)/2^108/2^224 := by
      rw [Nat.cast_sum,sum_div,sum_div]
      refine sum_congr rfl fun r _ => ?_
      rw [Nat.cast_mul]
      ring
    rw [e,←sub_div,abs_div,abs_of_pos hs]
    refine div_le_div_of_nonneg_right ?_ hs.le
    rw [dv,abs_le]
    constructor <;> linarith [h.1,h.2]
  have a2 : |∑ r ∈ range 32, (A r:ℝ)/2^108*((dp d r:ℝ)/2^224)-∑ j ∈ J, (∑ r ∈ range 32, (t2 j r:ℝ)/2^108*((dp d r:ℝ)/2^224))*((f j:ℝ)/2^m)| ≤ 1e-31 := by
    have e : ∑ j ∈ J, (∑ r ∈ range 32, (t2 j r:ℝ)/2^108*((dp d r:ℝ)/2^224))*((f j:ℝ)/2^m) =
        ∑ r ∈ range 32, ((∑ j ∈ J, t2 j r*f j:ℕ):ℝ)/2^m/2^108*((dp d r:ℝ)/2^224) := by
      rw [sum_congr rfl fun j _ => sum_mul ..,sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [Nat.cast_sum,sum_div,sum_div,sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.cast_mul]
      ring
    rw [e,←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (1/2^108) fun r _ => ?_).trans (by rw [card_range,nsmul_eq_mul];norm_num))
    have h := fdiv (∑ j ∈ J, t2 j r*f j) (b:=2^m) (by positivity)
    rw [castQ] at h
    have h2 : (dp d r:ℝ)/2^224 ≤ 1 := (div_le_one hs).mpr (by exact_mod_cast dp_le hdn r)
    rw [←sub_mul,←sub_div,abs_mul,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^108),abs_of_nonneg (by positivity : (0:ℝ) ≤ (dp d r:ℝ)/2^224)]
    refine (mul_le_mul (div_le_div_of_nonneg_right (?_ : _ ≤ (1:ℝ)) (by positivity)) h2 (by positivity) (by positivity)).trans (by rw [mul_one])
    rw [abs_le]
    constructor <;> linarith [h.1,h.2]
  have a3 : |∑ j ∈ J, (∑ r ∈ range 32, (t2 j r:ℝ)/2^108*((dp d r:ℝ)/2^224))*((f j:ℝ)/2^m)-∑ j ∈ J, kap c j ((d:ℝ)/2^224)*((f j:ℝ)/2^m)| ≤ 1600*(2.7e-32*F) := by
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2.7e-32*F) fun j hj => ?_).trans ?_)
    · have h0 : (0:ℝ) ≤ (f j:ℝ)/2^m := by positivity
      rw [←sub_mul,abs_mul,abs_of_nonneg h0]
      exact mul_le_mul (t2_err hc (hJ j hj) hd) (hF j hj) h0 (by norm_num)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hJr (by linarith)
  have a4 : (1:ℝ)/2^224 ≤ 1e-60 := by norm_num
  rw [abs_le] at a1 a2 a3 ⊢
  constructor <;> linarith [a1.1,a1.2,a2.1,a2.2,a3.1,a3.2]
end Bp
