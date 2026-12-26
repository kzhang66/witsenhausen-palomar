/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.RC

@[expose] public section

/-! Lane D, real part D: the sums over the window and outside. -/
set_option autoImplicit false
namespace PanD.R
open Real Finset
open PanD (FC PC shR)

noncomputable def uf : ℝ := 1/√(2*π)
theorem uf_pos : 0 < uf := by unfold uf; positivity
theorem uf_le : uf ≤ 0.4 := by
  unfold uf
  rw [div_le_iff₀ (by positivity)]
  have h : (2.5:ℝ) ≤ √(2*π) := Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_d2])
  linarith
theorem uf_ge : 0.39 ≤ uf := by
  unfold uf
  rw [le_div_iff₀ (by positivity)]
  have h : √(2*π) ≤ 2.55 := Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [Real.pi_lt_d2]⟩
  linarith
theorem exp_low (n : ℕ) : (1/2.7182818286:ℝ)^n ≤ exp (-(n:ℝ)) := by
  rw [one_div,inv_pow,exp_neg]
  refine inv_anti₀ (exp_pos _) ?_
  have := pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_d9.le n
  rwa [←Real.exp_nat_mul,mul_one] at this
theorem exp_high (n : ℕ) : exp (-(n:ℝ)) ≤ (1/2.7182818283:ℝ)^n := by
  rw [one_div,inv_pow,exp_neg]
  refine inv_anti₀ (by positivity) ?_
  have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n
  rwa [←Real.exp_nat_mul,mul_one] at this

variable {t β β2 γ o s κ : ℝ}
/-- receiver error at a point -/
def Nr (t o β γ κ : ℝ) : Prop := uf*exp (-((t-o)^2/2))* |β-γ| ≤ 1.6e-15*exp (-|t-o|)+κ
theorem nr_abs (hκ : 0 ≤ κ ∧ κ ≤ 2e-15) (h : Nr t o β γ κ) {n : ℕ} (hd : (t-o)^2/2 ≤ n) {A : ℝ} (hA : 3.6e-15 ≤ A*(0.39*(1/2.7182818286)^n)) : |β-γ| ≤ A := by
  unfold Nr at h
  have h₁ : exp (-|t-o|) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have h₂ : 0.39*(1/2.7182818286:ℝ)^n ≤ uf*exp (-((t-o)^2/2)) := mul_le_mul uf_ge ((exp_low n).trans (exp_le_exp.mpr (by linarith))) (by positivity) uf_pos.le
  have h₃ := abs_nonneg (β-γ)
  have h₄ : (0:ℝ) < 0.39*(1/2.7182818286:ℝ)^n := by positivity
  generalize uf*exp (-((t-o)^2/2)) = W at *
  generalize 0.39*(1/2.7182818286:ℝ)^n = V at *
  by_contra hc
  push_neg at hc
  have : A*V < |β-γ| *W := by
    have h₅ := mul_le_mul_of_nonneg_left h₂ h₃
    have h₆ := mul_lt_mul_of_pos_right hc h₄
    linarith
  linarith [hκ.2]
theorem nr_close (hκ : 0 ≤ κ ∧ κ ≤ 2e-15) (h : Nr t o β γ κ) (hd : |t-o| ≤ 6) : |β-γ| ≤ 1e-6 :=
  nr_abs hκ h (n:=18) (by have := pow_le_pow_left₀ (abs_nonneg _) hd 2; rw [sq_abs] at this; push_cast; linarith) (by norm_num)
theorem nr_beta (hκ : 0 ≤ κ ∧ κ ≤ 2e-15) (h : Nr t o β γ κ) (ho : |o| ≤ 0.2701) (hγ : |γ-t| ≤ 12) (ht : |t| ≤ 7.5) : |β| ≤ 21.1 := by
  have hd : |t-o| ≤ 7.8 := (abs_sub _ _).trans (by linarith)
  have := nr_abs hκ h (n:=31) (A:=0.5) (by have := pow_le_pow_left₀ (abs_nonneg _) hd 2; rw [sq_abs] at this; push_cast; linarith) (by norm_num)
  rw [show β = (β-γ)+(γ-t)+t by ring]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add this hγ)) ht).trans (by norm_num))

/-- the exchange of the receiver at one point, for any polynomial factor -/
theorem ex_gen {Y P0 P1 P2 Q0 Q1 q1 : ℝ} (hκ : 0 ≤ κ ∧ κ ≤ 2e-15) (h : Nr t o β γ κ) (hd : |t-o| ≤ 10.4) (hb : |β-γ| ≤ 110) (h0 : 0 ≤ P0) (h1 : 0 ≤ P1) (h2 : 0 ≤ P2)
    (hq0 : 0 ≤ Q0) (hq1 : 0 ≤ q1)
    (hY : Y ≤ exp (-((t-o)^2/2))* |β-γ| *(P0+P1* |t-o|+P2* |t-o|^2+ |β-γ| *(Q0+q1* |t-o|))) (hQ : Q1 = 110*q1)
    (hM : P0+P1*10.4+P2*10.4^2+110*(Q0+q1*10.4) ≤ 810) (hs : 1e-6*(Q0+q1*6) ≤ 1e-5) :
    uf*Y ≤ 1.6e-15*(exp (-|t-o|)*(P0+1e-5+P1* |t-o|+P2* |t-o|^2))+(if 6 < |t-o| then 1.6e-15*(exp (-|t-o|)*(110*Q0+Q1* |t-o|)) else 0)+810*κ := by
  unfold Nr at h
  have hd0 := abs_nonneg (t-o)
  have hΔ := abs_nonneg (β-γ)
  have he := exp_pos (-|t-o|)
  have h₁ : uf*Y ≤ (1.6e-15*exp (-|t-o|)+κ)*(P0+P1* |t-o|+P2* |t-o|^2+ |β-γ| *(Q0+q1* |t-o|)) := by
    refine (mul_le_mul_of_nonneg_left hY uf_pos.le).trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h (by positivity)))
  have hK : κ*(P0+P1* |t-o|+P2* |t-o|^2+ |β-γ| *(Q0+q1* |t-o|)) ≤ 810*κ := by
    rw [mul_comm 810]; refine mul_le_mul_of_nonneg_left (le_trans ?_ hM) hκ.1
    gcongr
  refine h₁.trans ?_
  rw [add_mul]
  refine add_le_add ?_ hK
  split_ifs with hc
  · have : |β-γ| *(Q0+q1* |t-o|) ≤ 110*Q0+Q1* |t-o| := by
      refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans (le_of_eq (by rw [hQ]; ring))
    have h3 : 1.6e-15*exp (-|t-o|)*(P0+P1* |t-o|+P2* |t-o|^2+ |β-γ| *(Q0+q1* |t-o|)) ≤ 1.6e-15*exp (-|t-o|)*(P0+1e-5+P1* |t-o|+P2* |t-o|^2+(110*Q0+Q1* |t-o|)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine h3.trans (le_of_eq (by ring))
  · push_neg at hc
    have h4 := nr_close hκ h hc
    have : |β-γ| *(Q0+q1* |t-o|) ≤ 1e-5 := le_trans (mul_le_mul h4 (by gcongr) (by positivity) (by norm_num)) hs
    have h3 : 1.6e-15*exp (-|t-o|)*(P0+P1* |t-o|+P2* |t-o|^2+ |β-γ| *(Q0+q1* |t-o|)) ≤ 1.6e-15*exp (-|t-o|)*(P0+1e-5+P1* |t-o|+P2* |t-o|^2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine h3.trans (le_of_eq (by ring))
theorem exF (hκ : 0 ≤ κ ∧ κ ≤ 2e-15) (h : Nr t o β γ κ) (hd : |t-o| ≤ 10.4) (hb : |β-γ| ≤ 110) (hγ : |γ-t| ≤ 12) :
    uf* |φF t o β-φF t o γ| ≤ 1.6e-15*(exp (-|t-o|)*(1+1e-5+12* |t-o|+1* |t-o|^2))+(if 6 < |t-o| then 1.6e-15*(exp (-|t-o|)*(110*0+55* |t-o|)) else 0)+810*κ :=
  ex_gen (q1:=1/2) hκ h hd hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ((φF_ex hγ).trans (le_of_eq (by ring))) (by norm_num) (by norm_num) (by norm_num)
theorem exP (hκ : 0 ≤ κ ∧ κ ≤ 2e-15) (h : Nr t o β γ κ) (hd : |t-o| ≤ 10.4) (hb : |β-γ| ≤ 110) (hγ : |γ-t| ≤ 12) :
    uf* |φP t o β-φP t o γ| ≤ 1.6e-15*(exp (-|t-o|)*(24+1e-5+2* |t-o|+0* |t-o|^2))+(if 6 < |t-o| then 1.6e-15*(exp (-|t-o|)*(110*1+0* |t-o|)) else 0)+810*κ :=
  ex_gen (q1:=0) hκ h hd hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ((φP_ex hγ).trans (le_of_eq (by ring))) (by norm_num) (by norm_num) (by norm_num)

/-! ### Sums over the window -/
abbrev Win : Finset ℤ := Icc (-1361:ℤ) 1361
theorem win_card : ((Win.card:ℕ):ℝ) = 2723 := by
  have : Win.card = 2723 := by rw [Int.card_Icc]; rfl
  rw [this]; norm_num
theorem win_t {j : ℤ} (hj : j ∈ Win) : |(j:ℝ)/135| ≤ 10.084 := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  have a : (-1361:ℝ) ≤ j := by exact_mod_cast h₁
  have b : (j:ℝ) ≤ 1361 := by exact_mod_cast h₂
  rw [abs_le]; constructor <;> [rw [le_div_iff₀ (by norm_num)]; rw [div_le_iff₀ (by norm_num)]] <;> linarith
theorem exp6 : exp (-6:ℝ) ≤ 0.00248 := by
  have := exp_high 6; push_cast at this; exact this.trans (by norm_num)
theorem sum_window {f : ℤ → ℝ} {o c P0 P1 P2 Q0 Q1 : ℝ} (h0 : 0 ≤ P0) (h1 : 0 ≤ P1) (h2 : 0 ≤ P2) (hq0 : 0 ≤ Q0) (hq1 : 0 ≤ Q1)
    (h : ∀ j ∈ Win, |f j| ≤ 1/135*(c+(1.6e-15*(exp (-|(j:ℝ)/135-o|)*(P0+P1* |(j:ℝ)/135-o|+P2* |(j:ℝ)/135-o|^2))+
      (if 6 < |(j:ℝ)/135-o| then 1.6e-15*(exp (-|(j:ℝ)/135-o|)*(Q0+Q1* |(j:ℝ)/135-o|)) else 0)))) :
    |∑ j ∈ Win, f j| ≤ 2723/135*c+1.6e-15*(2.032*(P0+P1+2*P2)+0.00248*(2.032*(Q0+Q1*7))) := by
  classical
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  have a := exp_sum Win o h0 h1 h2
  have b := exp_tail (Win.filter fun j : ℤ => 6 < |(j:ℝ)/135-o|) o (D:=6) (by norm_num) hq0 hq1 (fun j hj => (mem_filter.mp hj).2.le)
  have b' : exp (-6:ℝ)*(2.032*(Q0+Q1*(6+1))) ≤ 0.00248*(2.032*(Q0+Q1*7)) := by
    rw [show (6:ℝ)+1 = 7 by norm_num]; exact mul_le_mul_of_nonneg_right exp6 (by positivity)
  rw [sum_filter] at b
  have e : ∑ j ∈ Win, 1/135*(c+(1.6e-15*(exp (-|(j:ℝ)/135-o|)*(P0+P1* |(j:ℝ)/135-o|+P2* |(j:ℝ)/135-o|^2))+
      (if 6 < |(j:ℝ)/135-o| then 1.6e-15*(exp (-|(j:ℝ)/135-o|)*(Q0+Q1* |(j:ℝ)/135-o|)) else 0))) =
      2723/135*c+1.6e-15*(∑ j ∈ Win, 1/135*(exp (-|(j:ℝ)/135-o|)*(P0+P1* |(j:ℝ)/135-o|+P2* |(j:ℝ)/135-o|^2)))+
        1.6e-15*(∑ j ∈ Win, if 6 < |(j:ℝ)/135-o| then 1/135*(exp (-|(j:ℝ)/135-o|)*(Q0+Q1* |(j:ℝ)/135-o|)) else 0) := by
    have k : (2723/135*c:ℝ) = ∑ _j ∈ Win, 1/135*c := by rw [sum_const,nsmul_eq_mul,win_card]; ring
    rw [k,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [e]
  linarith

/-- the data of a row -/
structure Rw (T : ℤ → ℕ → ℝ) (β β2 γ : ℤ → ℝ) : Prop where
  pt : ∀ j ∈ Win, Jd ((j:ℝ)/135) (T j) (β j) (β2 j)
  cl : ∀ j ∈ Win, |γ j-(j:ℝ)/135| ≤ 12
  df : ∀ j ∈ Win, |β j-γ j| ≤ 110
variable {T : ℤ → ℕ → ℝ} {b b2 g : ℤ → ℝ}
theorem win_d {j : ℤ} (hj : j ∈ Win) (ho : |o| ≤ 0.2701) : |(j:ℝ)/135-o| ≤ 10.4 := (abs_sub _ _).trans (by linarith [win_t hj])
/-- **force** -/
theorem Rw.force (h : Rw T b b2 g) (hκ : 0 ≤ κ ∧ κ ≤ 2e-15) (ho : |o| ≤ 0.2701) (hs : |s-o| ≤ 1/2^66) (hn : ∀ j ∈ Win, Nr ((j:ℝ)/135) o (b j) (g j) κ) :
    |exp (-(s^2/2))*(uf/(128*135)*∑ j ∈ Win, fj (T j) (b j) (b2 j) (4*s))-∑ j ∈ Win, 1/135*(uf*φF ((j:ℝ)/135) o (g j))| ≤ 8e-14+2e4*κ := by
  have hs' : |s| ≤ 0.2702 := by
    have := abs_sub_abs_le_abs_sub s o; have := hs.trans (show (1:ℝ)/2^66 ≤ 0.0001 by norm_num); linarith
  rw [mul_sum,mul_sum,←sum_sub_distrib]
  refine (sum_window (o:=o) (c:=0.4*(2.2e-13/128+1.3e4*(1/2^66))+810*κ) (P0:=1+1e-5) (P1:=12) (P2:=1) (Q0:=110*0) (Q1:=55) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun j hj => ?_).trans ?_
  · have a₁ := (h.pt j hj).forceS hs'
    have a₂ := φF_lip (t:=(j:ℝ)/135) (h.pt j hj).b (show |s| ≤ 0.28 by linarith) (show |o| ≤ 0.28 by linarith)
    have a₃ := exF hκ (hn j hj) (win_d hj ho) (h.df j hj) (h.cl j hj)
    have a₄ : 1.3e4* |s-o| ≤ 1.3e4*(1/2^66) := by linarith
    have e : exp (-(s^2/2))*(uf/(128*135)*fj (T j) (b j) (b2 j) (4*s))-1/135*(uf*φF ((j:ℝ)/135) o (g j)) =
      1/135*(uf*((exp (-(s^2/2))*fj (T j) (b j) (b2 j) (4*s)-128*φF ((j:ℝ)/135) s (b j))/128+(φF ((j:ℝ)/135) s (b j)-φF ((j:ℝ)/135) o (b j)))+
        uf*(φF ((j:ℝ)/135) o (b j)-φF ((j:ℝ)/135) o (g j))) := by ring
    rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/135)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by norm_num)
    rw [abs_mul uf,abs_mul uf,abs_of_pos uf_pos]
    have a₅ : |(exp (-(s^2/2))*fj (T j) (b j) (b2 j) (4*s)-128*φF ((j:ℝ)/135) s (b j))/128+(φF ((j:ℝ)/135) s (b j)-φF ((j:ℝ)/135) o (b j))| ≤ 2.2e-13/128+1.3e4*(1/2^66) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ (a₂.trans a₄))
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 128)]; exact div_le_div_of_nonneg_right a₁ (by norm_num)
    have a₆ := mul_le_mul uf_le a₅ (abs_nonneg _) (by norm_num)
    linarith
  · norm_num; linarith [hκ.1]
/-- **price** -/
theorem Rw.price (h : Rw T b b2 g) (hκ : 0 ≤ κ ∧ κ ≤ 2e-15) (ho : |o| ≤ 0.2701) (hs : |s-o| ≤ 1/2^66) (hn : ∀ j ∈ Win, Nr ((j:ℝ)/135) o (b j) (g j) κ) :
    |exp (-(s^2/2))*(uf/(16*135)*∑ j ∈ Win, pj (T j) (b j) (b2 j) (4*s))-∑ j ∈ Win, 1/135*(uf*φP ((j:ℝ)/135) o (g j))| ≤ 9e-14+2e4*κ := by
  have hs' : |s| ≤ 0.2702 := by
    have := abs_sub_abs_le_abs_sub s o; have := hs.trans (show (1:ℝ)/2^66 ≤ 0.0001 by norm_num); linarith
  rw [mul_sum,mul_sum,←sum_sub_distrib]
  refine (sum_window (o:=o) (c:=0.4*(5e-16/16+1.3e4*(1/2^66))+810*κ) (P0:=24+1e-5+0.562) (P1:=2) (P2:=0) (Q0:=110*1) (Q1:=0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun j hj => ?_).trans ?_
  · have a₁ := (h.pt j hj).priceS hs'
    have a₂ := φP_lip (t:=(j:ℝ)/135) (h.pt j hj).b (show |s| ≤ 0.28 by linarith) (show |o| ≤ 0.28 by linarith)
    have a₃ := exP hκ (hn j hj) (win_d hj ho) (h.df j hj) (h.cl j hj)
    have a₄ : 1.3e4* |s-o| ≤ 1.3e4*(1/2^66) := by linarith
    have a₇ : exp (-|(j:ℝ)/135-s|) ≤ 1.0002*exp (-|(j:ℝ)/135-o|) := by
      have k₁ : exp (0.0001:ℝ) ≤ 1.0002 := by
        have := Real.exp_bound' (x:=0.0001) (by norm_num) (by norm_num) (n:=1) (by norm_num)
        norm_num at this ⊢; linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_right k₁ (exp_pos _).le)
      rw [←exp_add]; refine exp_le_exp.mpr ?_
      have := abs_sub_abs_le_abs_sub ((j:ℝ)/135-o) ((j:ℝ)/135-s)
      rw [show (j:ℝ)/135-o-((j:ℝ)/135-s) = s-o by ring] at this
      have := hs.trans (show (1:ℝ)/2^66 ≤ 0.0001 by norm_num); linarith
    have e : exp (-(s^2/2))*(uf/(16*135)*pj (T j) (b j) (b2 j) (4*s))-1/135*(uf*φP ((j:ℝ)/135) o (g j)) =
      1/135*(uf*((exp (-(s^2/2))*pj (T j) (b j) (b2 j) (4*s)-16*φP ((j:ℝ)/135) s (b j))/16+(φP ((j:ℝ)/135) s (b j)-φP ((j:ℝ)/135) o (b j)))+
        uf*(φP ((j:ℝ)/135) o (b j)-φP ((j:ℝ)/135) o (g j))) := by ring
    rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/135)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by norm_num)
    rw [abs_mul uf,abs_mul uf,abs_of_pos uf_pos]
    have hE := exp_pos (-|(j:ℝ)/135-o|)
    have a₅ : |(exp (-(s^2/2))*pj (T j) (b j) (b2 j) (4*s)-16*φP ((j:ℝ)/135) s (b j))/16+(φP ((j:ℝ)/135) s (b j)-φP ((j:ℝ)/135) o (b j))| ≤
        5e-16/16+1.3e4*(1/2^66)+1.36e-15*1.6488*1.0002*exp (-|(j:ℝ)/135-o|) := by
      refine (abs_add_le _ _).trans ?_
      have k : |(exp (-(s^2/2))*pj (T j) (b j) (b2 j) (4*s)-16*φP ((j:ℝ)/135) s (b j))/16| ≤ 5e-16/16+1.36e-15*1.6488*1.0002*exp (-|(j:ℝ)/135-o|) := by
        rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 16),div_le_iff₀ (by norm_num)]
        refine a₁.trans ?_
        have := mul_le_mul_of_nonneg_left a₇ (show (0:ℝ) ≤ 16*1.36e-15*1.6488 by norm_num)
        linarith
      linarith [a₂.trans a₄]
    have a₆ := mul_le_mul uf_le a₅ (abs_nonneg _) (by norm_num)
    have a₈ : (0.4:ℝ)*(1.36e-15*1.6488*1.0002*exp (-|(j:ℝ)/135-o|)) ≤ 1.6e-15*(0.562*exp (-|(j:ℝ)/135-o|)) := by
      have : (0.4:ℝ)*(1.36e-15*1.6488*1.0002) ≤ 1.6e-15*0.562 := by norm_num
      have := mul_le_mul_of_nonneg_right this hE.le
      linarith
    linarith
  · norm_num; linarith [hκ.1]

/-! ### Size of the polynomials -/
theorem φ_size (h : |t| ≤ 7.5 → |β| ≤ 21.1) (hb : |β| ≤ 110) (ht : |t| ≤ 10.084) (hs : |s| ≤ 0.2702) : |φF t s β| ≤ 260 ∧ |φP t s β| ≤ 460 := by
  have he := exp_pos (-((t-s)^2/2))
  have key : ∀ X : ℝ, |s-β| ≤ X → exp (-((t-s)^2/2))*(X+X^2* |t-s|/2) ≤ 260 → exp (-((t-s)^2/2))*X^2 ≤ 460 → |φF t s β| ≤ 260 ∧ |φP t s β| ≤ 460 := by
    intro X hX h₁ h₂
    have q := pow_le_pow_left₀ (abs_nonneg _) hX 2
    have hX0 := (abs_nonneg _).trans hX
    constructor
    · unfold φF; rw [abs_mul,abs_of_pos he]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ he.le) h₁
      rw [show (s-β)*(1+(s-β)*(t-s)/2) = (s-β)+(s-β)^2*(t-s)/2 by ring]
      refine (abs_add_le _ _).trans (add_le_add hX ?_)
      rw [abs_div,abs_mul,abs_pow,abs_two]; gcongr
    · unfold φP; rw [abs_mul,abs_of_pos he,abs_pow]
      exact le_trans (mul_le_mul_of_nonneg_left q he.le) h₂
  have b₁ := bell_1 (t-s)
  have b₂ := bell_le (t-s)
  rcases le_total |t| 7.5 with ht' | ht'
  · refine key 21.4 ((abs_sub _ _).trans (by linarith [h ht'])) ?_ ?_
    · have : exp (-((t-s)^2/2))*(21.4+21.4^2* |t-s|/2) = 21.4*exp (-((t-s)^2/2))+21.4^2/2*(|t-s| *exp (-((t-s)^2/2))) := by ring
      rw [this]; linarith
    · linarith
  · have hd : 7.2 ≤ |t-s| := by have := abs_sub_abs_le_abs_sub t s; linarith
    have hd' : |t-s| ≤ 10.4 := (abs_sub _ _).trans (by linarith)
    have e₁ : exp (-((t-s)^2/2)) ≤ 1e-10 := by
      have q := pow_le_pow_left₀ (by norm_num) hd 2
      rw [sq_abs] at q
      have := exp_high 25
      refine (exp_le_exp.mpr (?_ : -((t-s)^2/2) ≤ -((25:ℕ):ℝ))).trans (this.trans (by norm_num))
      push_cast; linarith
    refine key 110.4 ((abs_sub _ _).trans (by linarith)) ?_ ?_
    · refine (mul_le_mul e₁ (show 110.4+110.4^2* |t-s|/2 ≤ 110.4+110.4^2*10.4/2 by gcongr) (by positivity) (by norm_num)).trans (by norm_num)
    · refine (mul_le_mul_of_nonneg_right e₁ (by positivity)).trans (by norm_num)
theorem un_exp (s : ℝ) (hs : |s| ≤ 0.2702) {A B : ℝ} (hA : |exp (-(s^2/2))*A| ≤ B) : |A| ≤ 1.04*B := by
  have h₁ : A = exp (s^2/2)*(exp (-(s^2/2))*A) := by rw [←mul_assoc,←exp_add,add_neg_cancel,exp_zero,one_mul]
  have h₂ : exp (s^2/2) ≤ 1.04 := by
    have q := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at q
    refine (exp_le_exp.mpr (show s^2/2 ≤ 0.0366 by linarith)).trans ?_
    have := Real.exp_bound' (x:=0.0366) (by norm_num) (by norm_num) (n:=2) (by norm_num)
    norm_num [sum_range_succ,Nat.factorial] at this ⊢; linarith
  rw [h₁,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul h₂ hA (abs_nonneg _) (by norm_num)
theorem Rw.sizeF (h : Rw T b b2 g) (hs : |s| ≤ 0.2702) : |uf/(128*135)*∑ j ∈ Win, fj (T j) (b j) (b2 j) (4*s)| ≤ 2^14 := by
  have k : ∀ j ∈ Win, |fj (T j) (b j) (b2 j) (4*s)| ≤ 1.04*(128*260+1) := fun j hj => un_exp s hs (by
    have a := (h.pt j hj).forceS hs
    have c := (φ_size (h.pt j hj).b' (h.pt j hj).b (h.pt j hj).ht hs).1
    have := abs_sub_abs_le_abs_sub (exp (-(s^2/2))*fj (T j) (b j) (b2 j) (4*s)) (128*φF ((j:ℝ)/135) s (b j))
    rw [abs_mul 128,abs_of_pos (by norm_num : (0:ℝ) < 128)] at this
    linarith [show (2.2e-13:ℝ) ≤ 1 by norm_num])
  have l := (abs_sum_le_sum_abs _ _).trans (sum_le_sum k)
  rw [sum_const,nsmul_eq_mul,win_card] at l
  rw [abs_mul,abs_of_pos (div_pos uf_pos (by norm_num))]
  refine (mul_le_mul (div_le_div_of_nonneg_right uf_le (by norm_num)) l (abs_nonneg _) (by norm_num)).trans (by norm_num)
theorem Rw.sizeP (h : Rw T b b2 g) (hs : |s| ≤ 0.2702) : |uf/(16*135)*∑ j ∈ Win, pj (T j) (b j) (b2 j) (4*s)| ≤ 2^14 := by
  have k : ∀ j ∈ Win, |pj (T j) (b j) (b2 j) (4*s)| ≤ 1.04*(16*460+1) := fun j hj => un_exp s hs (by
    have a := (h.pt j hj).priceS hs
    have c := (φ_size (h.pt j hj).b' (h.pt j hj).b (h.pt j hj).ht hs).2
    have := abs_sub_abs_le_abs_sub (exp (-(s^2/2))*pj (T j) (b j) (b2 j) (4*s)) (16*φP ((j:ℝ)/135) s (b j))
    rw [abs_mul 16,abs_of_pos (by norm_num : (0:ℝ) < 16)] at this
    have c' : exp (-|(j:ℝ)/135-s|) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
    have : 5e-16+16*1.36e-15*1.6488*exp (-|(j:ℝ)/135-s|) ≤ 1 := by
      refine (add_le_add_right (mul_le_mul_of_nonneg_left c' (by norm_num)) _).trans (by norm_num)
    linarith)
  have l := (abs_sum_le_sum_abs _ _).trans (sum_le_sum k)
  rw [sum_const,nsmul_eq_mul,win_card] at l
  rw [abs_mul,abs_of_pos (div_pos uf_pos (by norm_num))]
  refine (mul_le_mul (div_le_div_of_nonneg_right uf_le (by norm_num)) l (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-! ### Outside the window -/
theorem outside {S : Finset ℤ} (hS : ∀ j ∈ S, j ∉ Win) (ho : |o| ≤ 0.2701) (hg : ∀ j ∈ S, |g j| ≤ 90.5) :
    |∑ j ∈ S, 1/135*(uf*φF ((j:ℝ)/135) o (g j))| ≤ 1e-15 ∧ |∑ j ∈ S, 1/135*(uf*φP ((j:ℝ)/135) o (g j))| ≤ 1e-15 := by
  have hd : ∀ j ∈ S, 9.8 ≤ |(j:ℝ)/135-o| := fun j hj => by
    have h₁ := hS j hj
    have h₂ : 1362 ≤ |(j:ℝ)| := by
      rw [mem_Icc,not_and_or] at h₁
      have : 1362 ≤ |j| := by rcases h₁ with h₁ | h₁ <;> [rw [abs_of_neg (by omega)]; rw [abs_of_pos (by omega)]] <;> omega
      rw [←Int.cast_abs]; exact_mod_cast this
    have h₃ := abs_sub_abs_le_abs_sub ((j:ℝ)/135) o
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 135)] at h₃
    have : (10.08:ℝ) ≤ |(j:ℝ)|/135 := by rw [le_div_iff₀ (by norm_num)]; linarith
    linarith
  have he : ∀ j ∈ S, exp (-(((j:ℝ)/135-o)^2/2)) ≤ exp (-38)*exp (-|(j:ℝ)/135-o|) := fun j hj => by
    rw [←exp_add]; refine exp_le_exp.mpr ?_
    have := hd j hj
    nlinarith [sq_abs ((j:ℝ)/135-o)]
  have hx : ∀ j ∈ S, |o-g j| ≤ 91 := fun j hj => (abs_sub _ _).trans (by linarith [hg j hj])
  have tl := exp_tail S o (D:=9.8) (P0:=8281) (P1:=4141) (by norm_num) (by norm_num) (by norm_num) hd
  have hE : exp (-38:ℝ)*(exp (-9.8)*(2.032*(8281+4141*(9.8+1)))) ≤ 2.5e-15 := by
    have h₁ := exp_high 47
    rw [←mul_assoc,←exp_add]
    refine (mul_le_mul_of_nonneg_right ((exp_le_exp.mpr (by norm_num : (-38:ℝ)+ -9.8 ≤ -((47:ℕ):ℝ))).trans h₁) (by norm_num)).trans (by norm_num)
  have fin : ∀ f : ℤ → ℝ, (∀ j ∈ S, |f j| ≤ exp (-(((j:ℝ)/135-o)^2/2))*(8281+4141* |(j:ℝ)/135-o|)) → |∑ j ∈ S, 1/135*(uf*f j)| ≤ 1e-15 := fun f hf => by
    have l : ∑ j ∈ S, |1/135*(uf*f j)| ≤ ∑ j ∈ S, 0.4*exp (-38)*(1/135*(exp (-|(j:ℝ)/135-o|)*(8281+4141* |(j:ℝ)/135-o|))) := sum_le_sum fun j hj => ?_
    refine (abs_sum_le_sum_abs _ _).trans (l.trans ?_)
    swap
    · rw [abs_mul,abs_mul,abs_of_pos uf_pos,abs_of_pos (by norm_num : (0:ℝ) < 1/135)]
      have a := (hf j hj).trans (mul_le_mul_of_nonneg_right (he j hj) (by positivity))
      have := mul_le_mul uf_le a (abs_nonneg _) (by norm_num)
      linarith
    · rw [←mul_sum]
      have := mul_le_mul_of_nonneg_left tl (show (0:ℝ) ≤ 0.4*exp (-38) by positivity)
      refine this.trans ?_
      have : (0.4:ℝ)*exp (-38)*(exp (-9.8)*(2.032*(8281+4141*(9.8+1)))) = 0.4*(exp (-38)*(exp (-9.8)*(2.032*(8281+4141*(9.8+1))))) := by ring
      rw [this]; linarith
  constructor
  · refine fin _ fun j hj => ?_
    unfold φF; rw [abs_mul,abs_of_pos (exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    have hx' := hx j hj
    have q := pow_le_pow_left₀ (abs_nonneg _) hx' 2
    rw [show (o-g j)*(1+(o-g j)*((j:ℝ)/135-o)/2) = (o-g j)+(o-g j)^2*((j:ℝ)/135-o)/2 by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_mul,abs_pow,abs_two]
    have := mul_le_mul_of_nonneg_right q (abs_nonneg ((j:ℝ)/135-o))
    have h0 := abs_nonneg ((j:ℝ)/135-o)
    linarith
  · refine fin _ fun j hj => ?_
    unfold φP; rw [abs_mul,abs_of_pos (exp_pos _),abs_pow]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    have q := pow_le_pow_left₀ (abs_nonneg _) (hx j hj) 2
    have h0 := abs_nonneg ((j:ℝ)/135-o)
    linarith
end PanD.R
