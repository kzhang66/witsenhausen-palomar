/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpNode

@[expose] public section

/-! The packed sums of all cells at one lattice point and the receiver. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
/-! ### Integers -/
noncomputable def md (be d : ℕ → ℕ) (r : ℕ) : ℕ := (∑ j ∈ range 48, be j*dp (d j) r)/2^224
theorem Xb_eq : Xb = 2^512 := rfl
theorem mP_eq : mP = vs 52 fun _ => 2^512-2^224 := by
  have : mP = rep (2^512-2^224) 52 := by decide +kernel
  rw [this,rep_eq]
theorem md_vs {be d : ℕ → ℕ} (hb : ∀ j < 48, be j ≤ 2^233) (hd : ∀ j < 48, d j ≤ 2^224) :
    fl mP 224 (∑ j ∈ range 48, be j*dvec 52 (d j) one 0) = vs 52 fun r => md be d (51-r) := by
  have h1 : ∑ j ∈ range 48, be j*dvec 52 (d j) one 0 = vs 52 fun r => ∑ j ∈ range 48, be j*dp (d j) (51-r) := by
    rw [←vs_sum]
    exact sum_congr rfl fun j _ => by rw [dvec_eq,vs_mul]
  have h2 : ∀ r < 52, ∑ j ∈ range 48, be j*dp (d j) (51-r) < Xb := by
    intro r _
    refine lt_of_le_of_lt (sum_le_card_nsmul _ _ (2^233*2^224) fun j hj => Nat.mul_le_mul (hb j (mem_range.mp hj)) (dp_le (hd j (mem_range.mp hj)) _)) ?_
    rw [card_range,Xb_eq]
    norm_num
  rw [h1,mP_eq]
  refine (fl_vs (n:=52) (n':=52) (b:=224) (h:=512) le_rfl (by norm_num) le_rfl h2).trans (vs_congr fun r hr => ?_)
  have h3 := h2 r hr
  rw [Xb_eq] at h3
  rw [Nat.mod_eq_of_lt h3,md]
theorem md_le {be d : ℕ → ℕ} (hb : ∀ j < 48, be j ≤ 2^233) (hd : ∀ j < 48, d j ≤ 2^224) (r : ℕ) : md be d r ≤ 2^239 := by
  refine Nat.div_le_of_le_mul ((sum_le_card_nsmul _ _ (2^233*2^224) fun j hj => Nat.mul_le_mul (hb j (mem_range.mp hj)) (dp_le (hd j (mem_range.mp hj)) _)).trans ?_)
  rw [card_range]
  norm_num
noncomputable def KD (be d : ℕ → ℕ) (t : ℕ) : ℕ := ∑ r ∈ range 52, tau t r*md be d r
theorem KD_le {c : ℝ} (hc : CC c) {be d : ℕ → ℕ} (hb : ∀ j < 48, be j ≤ 2^233) (hd : ∀ j < 48, d j ≤ 2^224) (t : ℕ) : KD be d t ≤ 2^469 := by
  refine (sum_le_card_nsmul _ _ (2^224*2^239) fun r _ => Nat.mul_le_mul (tau_lt hc t r).le (md_le hb hd r)).trans ?_
  rw [card_range]
  norm_num
set_option maxRecDepth 20000 in
theorem con_eq {c : ℝ} (hc : CC c) {be bu d : ℕ → ℕ} (hb : ∀ j < 48, be j ≤ 2^233) (hb' : ∀ j < 48, bu j ≤ 2^233) (hd : ∀ j < 48, d j ≤ 2^224) (t : ℕ) :
    con table (pk2 (∑ j ∈ range 48, be j*dvec 52 (d j) one 0) (∑ j ∈ range 48, bu j*dvec 52 (d j) one 0)) t = KD be d t*Xb^51+KD bu d t*Xb^103 := by
  have hs : (2:ℕ)^26624 = Xb^52 := by rw [Xb_pow]
  unfold con pk2
  rw [table_get,md_vs hb hd,md_vs hb' hd,shl,addE,hs,mul_comm (vs 52 _) (Xb^52)]
  refine dot2_eq (A:=2^224) (B:=2^239) ?_ (fun r _ => (tau_lt hc t r).le) (fun r _ => md_le hb hd r) (fun r _ => md_le hb' hd r)
  rw [Xb_eq]
  norm_num
theorem m1_eq : m1 = 2^512-1 := by decide +kernel
theorem quo_eq {D N : ℕ} (hD : D < Xb) : quo (D*Xb^51+N*Xb^103) = N*2^96/D := by
  have h1 : (2:ℕ)^52736 = Xb^103 := by rw [Xb_pow]
  have h2 : (2:ℕ)^26112 = Xb^51 := by rw [Xb_pow]
  have h3 : D*Xb^51+N*Xb^103 = (D+Xb*(N*Xb^51))*Xb^51 := by ring
  have h4 : (D*Xb^51+N*Xb^103)/Xb^103 = N := by
    rw [Nat.add_mul_div_right _ _ (pow_pos Xb_pos _),Nat.div_eq_of_lt,zero_add]
    calc D*Xb^51 < Xb*Xb^51 := Nat.mul_lt_mul_of_pos_right hD (pow_pos Xb_pos _)
      _ = Xb^52 := by ring
      _ ≤ _ := Nat.pow_le_pow_right Xb_pos (by norm_num)
  rw [quo,shl,shr,shr,h1,h2,h4,h3,Nat.mul_div_cancel _ (pow_pos Xb_pos _),divE]
  congr 1
  change (D+Xb*(N*Xb^51))&&&m1 = D
  rw [m1_eq,Nat.and_two_pow_sub_one_eq_mod,←Xb_eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hD]
/-! ### One cell against the real sums -/
theorem KD_real {c : ℝ} (hc : CC c) (be d : ℕ → ℕ) (t : ℕ) :
    |(KD be d t:ℝ)/2^224-∑ j ∈ range 48, (be j:ℝ)*Kh t (d j)/2^224/2^224| ≤ 52 := by
  have e1 : ∑ j ∈ range 48, (be j:ℝ)*Kh t (d j)/2^224/2^224 = ∑ r ∈ range 52, (tau t r:ℝ)/2^224*(((∑ j ∈ range 48, be j*dp (d j) r:ℕ):ℝ)/2^224) := by
    have e2 (j : ℕ) : (be j:ℝ)*Kh t (d j)/2^224/2^224 = ∑ r ∈ range 52, (tau t r:ℝ)/2^224*((be j:ℝ)*dp (d j) r/2^224) := by
      rw [Kh,Nat.cast_sum,mul_sum,sum_div,sum_div]
      refine sum_congr rfl fun r _ => ?_
      push_cast
      ring
    rw [sum_congr rfl fun j _ => e2 j,sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [←mul_sum,Nat.cast_sum,sum_div]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [e1,KD,Nat.cast_sum,sum_div,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun r _ => ?_).trans (by simp))
  have h := fdiv (∑ j ∈ range 48, be j*dp (d j) r) (b:=2^224) (by positivity)
  rw [castQ] at h
  have ht : (tau t r:ℝ) ≤ 2^224 := by exact_mod_cast (tau_lt hc t r).le
  have e : ((tau t r*md be d r:ℕ):ℝ)/2^224-(tau t r:ℝ)/2^224*(((∑ j ∈ range 48, be j*dp (d j) r:ℕ):ℝ)/2^224) =
      (tau t r:ℝ)/2^224*(((md be d r:ℕ):ℝ)-((∑ j ∈ range 48, be j*dp (d j) r:ℕ):ℝ)/2^224) := by
    rw [Nat.cast_mul]
    ring
  rw [e,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (tau t r:ℝ)/2^224)]
  refine (mul_le_mul ((div_le_one (by positivity)).mpr ht) (?_ : _ ≤ (1:ℝ)) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [md,abs_le]
  constructor <;> linarith [h.1,h.2]
theorem Kh_le {c : ℝ} (hc : CC c) (t : ℕ) {d : ℕ} (hd : d ≤ 2^224) : (Kh t d:ℝ)/2^224/2^224 ≤ 52 := by
  have : Kh t d ≤ 52*(2^224*2^224) := by
    refine (sum_le_card_nsmul _ _ (2^224*2^224) fun r _ => Nat.mul_le_mul (tau_lt hc t r).le (dp_le hd r)).trans ?_
    rw [card_range,smul_eq_mul]
  have h : (Kh t d:ℝ) ≤ 52*(2^224*2^224) := by exact_mod_cast this
  rw [div_div,div_le_iff₀ (by positivity)]
  exact h
theorem sum48 {W f g : ℕ → ℝ} {η E S : ℝ} (hh : ∀ j < 48, |f j-g j*S| ≤ η*(W j*S)+E) :
    |(∑ j ∈ range 48, f j)-(∑ j ∈ range 48, g j)*S| ≤ η*((∑ j ∈ range 48, W j)*S)+48*E := by
  rw [sum_mul,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => hh j (mem_range.mp hj)).trans (le_of_eq ?_))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_mul,mul_sum]
  norm_num
theorem mom_step {S V M u w y K : ℝ} (hS : 0 < S) (hV : |V-w*S| ≤ 4e-32*(w*S)+30000) (u0 : 0 ≤ u/S) (u1 : u/S ≤ 110) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hy : |u-y*S| ≤ 20000) (hK : |M-V*(u/S)| ≤ K) : |M-w*y*S| ≤ 110*4e-32*(w*S)+(110*30000+20000+K) := by
  have a6 : |(V-w*S)*(u/S)| ≤ (4e-32*(w*S)+30000)*110 := by
    rw [abs_mul,abs_of_nonneg u0]
    exact mul_le_mul hV u1 u0 ((abs_nonneg _).trans hV)
  have a7 : |w*(u-y*S)| ≤ 1*20000 := by
    rw [abs_mul,abs_of_nonneg hw]
    exact mul_le_mul hw1 hy (abs_nonneg _) (by norm_num)
  have e : M-w*y*S = (M-V*(u/S))+(V-w*S)*(u/S)+w*(u-y*S) := by
    field_simp
    (try ring)
  rw [e]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add hK a6) a7).trans (le_of_eq ?_))
  ring
theorem mu_step' {b u : ℕ} {K S : ℝ} (hS : 0 < S) (h0 : 0 ≤ K) (h1 : K/S/S ≤ 52)
    (h : |(mu b u:ℝ)*(K/S/S)-(b:ℝ)*(K/S/S)*((u:ℝ)/S)| ≤ 52) : |(mu b u:ℝ)*K/S/S-(b:ℝ)*K/S/S*((u:ℝ)/S)| ≤ 52 := by
  have e : (mu b u:ℝ)*K/S/S-(b:ℝ)*K/S/S*((u:ℝ)/S) = (mu b u:ℝ)*(K/S/S)-(b:ℝ)*(K/S/S)*((u:ℝ)/S) := by ring
  rwa [e]
theorem mu_step {b u : ℕ} {K : ℝ} (h0 : 0 ≤ K) (h1 : K ≤ 52) : |(mu b u:ℝ)*K-(b:ℝ)*K*((u:ℝ)/2^224)| ≤ 52 := by
  have a2 := fdiv (b*u) (b:=2^224) (by positivity)
  rw [castQ,←mu_eq,Nat.cast_mul] at a2
  have e : (mu b u:ℝ)*K-(b:ℝ)*K*((u:ℝ)/2^224) = ((mu b u:ℝ)-(b:ℝ)*u/2^224)*K := by ring
  rw [e,abs_mul,abs_of_nonneg h0]
  refine (mul_le_mul (?_ : _ ≤ (1:ℝ)) h1 h0 (by norm_num)).trans (by norm_num)
  rw [abs_le]
  constructor <;> linarith [a2.1,a2.2]
/-- mass and first moment of a cell; `W j`, `Y j`: true weight times kernel, true signal plus 64 -/
theorem cell_err {c : ℝ} (hc : CC c) {be u d : ℕ → ℕ} (hd : ∀ j < 48, d j ≤ 2^224) (hu : ∀ j < 48, (u j:ℝ) ≤ 110*2^224) (t : ℕ) {W Y : ℕ → ℝ}
    (hW : ∀ j < 48, 0 ≤ W j ∧ W j ≤ 1) (huy : ∀ j < 48, |(u j:ℝ)-Y j*2^224| ≤ 20000)
    (h : ∀ j < 48, |(be j:ℝ)*Kh t (d j)/2^224/2^224-W j*2^224| ≤ 4e-32*(W j*2^224)+30000) :
    |(KD be d t:ℝ)/2^224-(∑ j ∈ range 48, W j)*2^224| ≤ 4e-32*((∑ j ∈ range 48, W j)*2^224)+1500000 ∧
    |(KD (fun j => mu (be j) (u j)) d t:ℝ)/2^224-(∑ j ∈ range 48, W j*Y j)*2^224| ≤ 110*(4e-32*((∑ j ∈ range 48, W j)*2^224)+1500000) := by
  constructor
  · have h1 := KD_real hc be d t
    have h2 := sum48 h
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
  · have h1 := KD_real hc (fun j => mu (be j) (u j)) d t
    have hh : ∀ j < 48, |(mu (be j) (u j):ℝ)*Kh t (d j)/2^224/2^224-W j*Y j*2^224| ≤ 110*4e-32*(W j*2^224)+(110*30000+20000+52) := by
      intro j hj
      have k0 : (0:ℝ) < 2^224 := by positivity
      have k1 : (0:ℝ) ≤ (u j:ℝ)/2^224 := div_nonneg (Nat.cast_nonneg _) k0.le
      have k2 : (u j:ℝ)/2^224 ≤ 110 := (div_le_iff₀ k0).mpr (hu j hj)
      refine mom_step (S:=2^224) (V:=(be j:ℝ)*Kh t (d j)/2^224/2^224) (M:=(mu (be j) (u j):ℝ)*Kh t (d j)/2^224/2^224) (u:=(u j:ℝ)) (w:=W j) (y:=Y j) (K:=52)
        k0 (h j hj) k1 k2 (hW j hj).1 (hW j hj).2 (huy j hj) ?_
      have a3 := Kh_le (d:=d j) hc t (hd j hj)
      have a4 : (0:ℝ) ≤ (Kh t (d j):ℝ) := Nat.cast_nonneg _
      generalize (Kh t (d j):ℝ) = K at a3 a4 ⊢
      exact mu_step' k0 a4 a3 (mu_step (div_nonneg (div_nonneg a4 k0.le) k0.le) a3)
    have h2 := sum48 hh
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
/-- the quotient -/
theorem quot_err {A B : ℕ} {a b h E : ℝ} (hA : |(A:ℝ)/2^224-a| ≤ 4e-32*a+E) (hB : |(B:ℝ)/2^224-b| ≤ 110*(4e-32*a+E)) (hh : b = h*a)
    (h0 : 0 ≤ h) (h1 : h ≤ 109) (hE : 0 ≤ E) (ha : 1000*E ≤ a) (ha0 : 0 < a) :
    |((B*2^96/A:ℕ):ℝ)/2^96-h| ≤ 1/2^96+440*(4e-32+E/a) := by
  have hA' := abs_le.mp hA
  have hA1 : a/2 ≤ (A:ℝ)/2^224 := by linarith
  have hAp : 0 < (A:ℝ)/2^224 := by linarith
  have hAn : 0 < A := by
    rcases Nat.eq_zero_or_pos A with hz|hz
    · rw [hz] at hAp;norm_num at hAp
    · exact hz
  have h2 := fdiv (B*2^96) hAn
  have e1 : ((B*2^96:ℕ):ℝ)/A = (B:ℝ)/2^224/((A:ℝ)/2^224)*2^96 := by
    rw [Nat.cast_mul,castQ]
    field_simp
  rw [e1] at h2
  set P := (A:ℝ)/2^224
  set Q := (B:ℝ)/2^224
  have h3 : |Q/P-h| ≤ 440*(4e-32+E/a) := by
    have e : Q/P-h = ((Q-b)-h*(P-a))/P := by
      rw [hh]
      field_simp
      (try ring)
    rw [e,abs_div,abs_of_pos hAp,div_le_iff₀ hAp]
    have h4 : |h*(P-a)| ≤ 110*(4e-32*a+E) := by
      rw [abs_mul,abs_of_nonneg h0]
      exact mul_le_mul (by linarith) hA (abs_nonneg _) (by norm_num)
    refine (abs_sub _ _).trans ((add_le_add hB h4).trans ?_)
    have h5 : 440*(4e-32+E/a)*(a/2) = 110*(4e-32*a+E)+110*(4e-32*a+E) := by
      field_simp
      (try ring)
    rw [←h5]
    exact mul_le_mul_of_nonneg_left hA1 (by positivity)
  have h6 : |((B*2^96/A:ℕ):ℝ)/2^96-Q/P| ≤ 1/2^96 := by
    rw [abs_le]
    have a1 := div_le_div_of_nonneg_right h2.1 (by positivity : (0:ℝ) ≤ 2^96)
    have a2 := div_le_div_of_nonneg_right h2.2 (by positivity : (0:ℝ) ≤ 2^96)
    rw [mul_div_cancel_right₀ _ (by positivity : (2:ℝ)^96 ≠ 0)] at a2
    rw [sub_div,mul_div_cancel_right₀ _ (by positivity : (2:ℝ)^96 ≠ 0)] at a1
    constructor
    · linarith
    · have : (0:ℝ) ≤ 1/2^96 := by positivity
      linarith
  have := abs_add_le (((B*2^96/A:ℕ):ℝ)/2^96-Q/P) (Q/P-h)
  rw [sub_add_sub_cancel] at this
  linarith
end Bp
