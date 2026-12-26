/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.B10

@[expose] public section

/-! Lane B, part 11: **the two claims on a mesh point** for the real sums. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan
open Real Finset Polynomial
open Wits.Gaussian.V13.FixedPath (ruleNode)
open Wits.Gaussian.V13.Flow (gauss)
open Wits.Gaussian (unitFactor)
namespace B
variable {m : ℕ} {D : Desc m} {t : ℕ → ℕ → ℕ} {P : Fin (m+1) → ℕ → ℤ[X]}

section
open scoped Classical
theorem pt (hs : Sizes D) (hT : Tame D) {j k hm : ℕ} {v : ℝ} (hv : |v| ≤ 1) (h : At D v) {w d : ℝ} (hw₀ : 0 ≤ w) (hw : w ≤ 0.39895*exp (0.5-(d-1)^2/2)) :
    PtD D j k (bt D hm) w d (massAt D hm (mesh k) v) where
  w₀ := hw₀
  w := hw
  β₀ i := (bt_pos hm i).le
  ratio i i' l hl := by
    have h₁ : (2:ℝ)^(D.sh i') ≤ 2^(D.sh i)*2^l := by rw [←pow_add]; exact pow_le_pow_right₀ (by norm_num) hl
    unfold bt
    rw [div_div,div_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ 2^hm*2^16 by positivity)
    linarith
  Δ₀ i := by positivity
  mass i := by
    have h₁ := (wx_two hs hv h i (mesh k)).1
    have h₂ := (hs.mass i v hv).1
    rw [dist k i,←sq_abs,dist k i] at h₁
    refine le_trans ?_ (mass_cell h (hm:=hm) i)
    have e : (if End i then (0.2701:ℝ) else 0.2001) = So i := rfl
    rw [e]
    set x := (xx D k i:ℝ)/135
    have h₃ : exp (-(x^2/2)-So i*x)*(0.187/2^16) ≤ wx D (mesh k) v i 0 := (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le).trans h₁
    have e' : -(x^2/2+So i*x) = -(x^2/2)-So i*x := by ring
    rw [e',bt]
    calc 0.187*(2^hm/2^(D.sh i)/2^16*exp (-(x^2/2)-So i*x)) = 2^hm/2^(D.sh i)*(exp (-(x^2/2)-So i*x)*(0.187/2^16)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)
  near i hi := by
    rw [div_le_iff₀ (by norm_num)]
    have : (xx D k i:ℝ) ≤ 1600 := by exact_mod_cast hi.2
    linarith
  exl := hT.exl
end

theorem close (hs : Sizes D) (hT : Tame D) {j k : ℕ} (hj : j ≤ m+1) (h₀ : D.K j ≤ k) (h₁ : k < D.K (j+1)) {v : ℝ} (hv : |v| ≤ 1) (h : At D v) :
    |(D.F v).grid (mesh k)-mesh k| ≤ 12 := by
  obtain ⟨p,-,p₁,p₂,-⟩ := nearest hT hj h₀ h₁
  refine grid_close hs hv h (n:=p) ⟨?_,fun i => ⟨?_,fun hi => ?_⟩,hT.exl p⟩
  · rw [dist]; exact div_le_div_of_nonneg_right (by exact_mod_cast p₁) (by norm_num)
  · rw [dist,dist]
    have : (xx D k p:ℝ)/135 ≤ xx D k i/135 := div_le_div_of_nonneg_right (by exact_mod_cast (p₂ i).1) (by norm_num)
    linarith
  · rw [dist] at hi ⊢; rw [dist]
    by_cases e : i = p
    · subst e
      have : (xx D k i:ℝ)/135 ≤ 1361/135 := div_le_div_of_nonneg_right (by exact_mod_cast p₁) (by norm_num)
      linarith
    rcases (p₂ i).2 e with q | q
    · have : (xx D k p:ℝ)/135+880/135 ≤ xx D k i/135 := by exact_mod_cast le_cast q
      linarith
    · have : (xx D k i:ℝ)/135 ≤ 1200/135 := div_le_div_of_nonneg_right (by exact_mod_cast q) (by norm_num)
      linarith

/-- the numbers of the test, as sums over all cells -/
def Ts (D : Desc m) (t : ℕ → ℕ → ℕ) (P : Fin (m+1) → ℕ → ℤ[X]) (hm j k : ℕ) (v : ℝ) : ℝ := ∑ i, 2^hm/2^(D.sh i)*Tk D t P j k v i 0
def Ns (D : Desc m) (t : ℕ → ℕ → ℕ) (P : Fin (m+1) → ℕ → ℤ[X]) (hm j k : ℕ) (v : ℝ) : ℝ :=
  ∑ i, 2^hm/2^(D.sh i)*(4*D.C i*Tk D t P j k v i 0+135*Tk D t P j k v i 1)

theorem wx_one (hs : Sizes D) {v : ℝ} (hv : |v| ≤ 1) (h : At D v) (i : Fin (m+1)) (y : ℝ) : |wx D y v i 1| ≤ 4*0.2701*wx D y v i 0 := by
  rw [wx,wx,wex,wex,abs_mul,abs_of_pos (Kc_pos i),mul_left_comm,mul_sum]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)) (Kc_pos i).le
  have h₀ : 0 ≤ ms D v i j*exp (-((y-ctr D i-os D v i j)^2/2)) := mul_nonneg (h.pos i j).le (exp_pos _).le
  rw [abs_mul,abs_of_nonneg h₀,pow_one,pow_zero,mul_one,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ h₀
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith [(os_le hs hv i j).trans (So_le i)]

section
variable (hs : Sizes D) (hL : Lit D t P) (hT : Tame D) {j k hm : ℕ} (hj : j ≤ m+1) (h₀ : D.K j ≤ k) (h₁ : k < D.K (j+1)) {v : ℝ} (hv : |v| ≤ 1) (h : At D v)
include hs hL hT hj h₀ h₁ hv h
open scoped Classical in
theorem equation_le : |Ns D t P hm j k v/540-(60+(D.F v).grid (mesh k))*Ts D t P hm j k v| ≤
    ∑ i, bt D hm i*er (fun i => End i) (Kept D j k) (fun i => (xx D k i:ℝ)/135) i := by
  have hc := close hs hT hj h₀ h₁ hv h
  have ez := exact_zero h (hm:=hm) (y:=mesh k)
  have e : Ns D t P hm j k v/540-(60+(D.F v).grid (mesh k))*Ts D t P hm j k v = ∑ i, 2^hm/2^(D.sh i)*((ctr D i-(D.F v).grid (mesh k))*(Tk D t P j k v i 0-wx D (mesh k) v i 0)+
      (Tk D t P j k v i 1-wx D (mesh k) v i 1)/4) := by
    rw [←sub_zero (Ns D t P hm j k v/540-_),←ez,Ns,Ts,sum_div,mul_sum,←sum_sub_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold ctr; ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have hb : bt D hm i = 2^hm/2^(D.sh i)/2^16 := rfl
  have hp : (0:ℝ) ≤ 2^hm/2^(D.sh i) := by positivity
  rw [abs_mul,abs_of_nonneg hp,hb,div_mul_eq_mul_div (2^hm/2^(D.sh i):ℝ) (2^16),mul_div_assoc (2^hm/2^(D.sh i):ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ hp
  rw [le_div_iff₀ (by positivity),mul_comm]
  have hG : |ctr D i-(D.F v).grid (mesh k)| ≤ xx D k i/135+12 := by
    have := abs_sub_le (ctr D i) (mesh k) ((D.F v).grid (mesh k))
    rw [abs_sub_comm (ctr D i) (mesh k),dist,abs_sub_comm (mesh k) ((D.F v).grid (mesh k))] at this
    linarith
  have a₁ : |(ctr D i-(D.F v).grid (mesh k))*(Tk D t P j k v i 0-wx D (mesh k) v i 0)+(Tk D t P j k v i 1-wx D (mesh k) v i 1)/4| ≤
      (xx D k i/135+12)*|Tk D t P j k v i 0-wx D (mesh k) v i 0|+|Tk D t P j k v i 1-wx D (mesh k) v i 1|/4 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact add_le_add (mul_le_mul_of_nonneg_right hG (abs_nonneg _)) le_rfl
  refine (mul_le_mul_of_nonneg_left a₁ (by positivity)).trans ?_
  by_cases hk : Kept D j k i
  · exact kept_er hs hL hv h hk
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (omit_er hs hv h hk)
    have e₀ : ∀ q, Tk D t P j k v i q = 0 := fun q => if_neg hk
    have a₂ := wx_one hs hv h i (mesh k)
    have a₃ := wx_nonneg h (y:=mesh k) i
    rw [e₀,e₀,zero_sub,zero_sub,abs_neg,abs_neg,abs_of_nonneg a₃]
    linarith
theorem equation (i : Fin (m+1)) {z : ℝ} (hz : |z| ≤ 1.15) : gauss (mesh k-(D.F v).r i z)*|Ns D t P hm j k v/540-(60+(D.F v).grid (mesh k))*Ts D t P hm j k v| ≤
    1.5e-15*exp (-|mesh k-(D.F v).r i z|)*massAt D hm (mesh k) v := by
  classical
  have e := equation_le (hm:=hm) hs hL hT hj h₀ h₁ hv h
  set d := mesh k-(D.F v).r i z with hd
  have hg : 0 ≤ gauss d := (gauss_le d).1
  have b := budget hT hj h₀ h₁ (pt (hm:=hm) hs hT hv h (w:=gauss d*exp |d|) (d:=|d|) (by positivity) weight_le) ⟨i,by
    have := dist_lo hs hv hz i (y:=mesh k)
    rw [dist] at this; linarith⟩
  have b' := (mul_le_mul_of_nonneg_left e (show 0 ≤ gauss d*exp |d| by positivity)).trans b
  have hE := exp_pos (-|d|)
  have h₃ := mul_le_mul_of_nonneg_left b' hE.le
  have h₄ : exp (-|d|)*exp |d| = 1 := by rw [←exp_add,neg_add_cancel,exp_zero]
  calc gauss d*|Ns D t P hm j k v/540-(60+(D.F v).grid (mesh k))*Ts D t P hm j k v|
      = exp (-|d|)*(gauss d*exp |d| * |Ns D t P hm j k v/540-(60+(D.F v).grid (mesh k))*Ts D t P hm j k v|) := by linear_combination -gauss d * |Ns D t P hm j k v/540-(60+(D.F v).grid (mesh k))*Ts D t P hm j k v| * h₄
    _ ≤ _ := h₃
    _ = _ := by ring

omit hT hj h₀ h₁ in
/-- the error of the nearest cell relative to its own mass -/
theorem own_mass {p : Fin (m+1)} (hk : Kept D j k p) (h' : xx D k p ≤ 1361) : |Tk D t P j k v p 0-wx D (mesh k) v p 0| ≤ 9e-4*wx D (mesh k) v p 0 := by
  have hx := mesh_sub (D:=D) k p
  have hs₁ := sg_or (D.C p) k
  set s := ((Pan.sg (D.C p) k:ℤ):ℝ) with hsd
  set x := (xx D k p:ℝ)/540 with hxd
  have hx₀ : 0 ≤ x := by positivity
  have hx₁ : x ≤ 2.5204 := by
    rw [hxd,div_le_iff₀ (by norm_num)]
    have : (xx D k p:ℝ) ≤ 1361 := by exact_mod_cast h'
    linarith
  have ha : |s*x| = x := by
    rw [abs_mul,abs_of_nonneg hx₀]
    rcases hs₁ with e | e <;> rw [e] <;> simp
  have hd : |mesh k-ctr D p| = 4*x := by rw [dist k p,hxd]; ring
  have hL2 : (mesh k-ctr D p)^2/2 = 8*x^2 := by rw [←sq_abs,hd]; ring
  have row : ∑ n ∈ Finset.range 20, |(t (xx D k p) n:ℝ)/2^104-exp (-((mesh k-ctr D p)^2/2))*|s*x|^n/n.factorial| ≤ 1e-23*exp (-(8*x^2)+x)+3e-28 := by
    have := hL.row _ hk.2
    rw [ha,hL2,show 8*x^2 = (xx D k p:ℝ)^2/36450 by rw [hxd]; ring]; exact this
  have c := cell_error (K:=Kc D p) (m:=ms D v p) (o:=os D v p) (S:=0.2701) (Λ:=4.7) (L:=mesh k-ctr D p) (x:=s*x) (s:=s) (d:=fun n => (t (xx D k p) n:ℝ)/2^104)
    (a:=fun n => aeval v (P p n)/2^104) (q:=0) (Kc_pos p).le (fun j => (h.pos p j).le) (fun j => (os_le hs hv p j).trans (So_le p)) hx hs₁ (by rw [ha]) row
    (fun n hn => by rw [←amp_mom]; exact hL.mom p n hn v hv) (pow_lam (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  rw [ha,hL2,←amp_mom,←amp_mom] at c
  rw [kept_val hL hk]
  refine c.trans ?_
  have w := (wx_two hs hv h p (mesh k)).1
  have hS := So_le p
  rw [hd,hL2] at w
  have a₀ := (hs.mass p v hv).1
  have a₂₀ := (hs.tail p v hv).1
  have p20 : 0 ≤ D.amp p 20 v := by rw [amp_mom]; exact mom_even (Kc_pos p).le (fun j => (h.pos p j).le) (by decide)
  set A := D.amp p 0 v
  set g := exp (-(8*x^2)) with hg
  have hg₀ : 0 < g := exp_pos _
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) a₀
  have ex : exp x ≤ 21 := (exp_le_exp.mpr (by norm_num; linarith : x ≤ ((3:ℕ):ℝ)*1)).trans (by
    rw [exp_nat_mul]; exact (pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_d9.le 3).trans (by norm_num))
  have e3 : exp (-3) ≥ 0.049 := by
    have : exp (3:ℝ) ≤ 20.1 := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ)*1 by norm_num,exp_nat_mul]; exact (pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_d9.le 3).trans (by norm_num)
    rw [exp_neg]; exact le_trans (by norm_num) (inv_anti₀ (exp_pos _) this)
  have g1 : g*0.049 ≤ exp (-(8*x^2)-So p*(4*x)) := by
    rw [show -(8*x^2)-So p*(4*x) = -(8*x^2)+-(So p*(4*x)) by ring,exp_add]
    refine mul_le_mul_of_nonneg_left (e3.le.trans (exp_le_exp.mpr ?_)) hg₀.le
    nlinarith [So_pos p]
  have g2 : (3.4e-24:ℝ) ≤ exp (-(8*x^2)-So p*(4*x)) := by
    have : exp (-((54:ℕ):ℝ)) ≤ exp (-(8*x^2)-So p*(4*x)) := exp_le_exp.mpr (by push_cast; nlinarith [So_pos p])
    refine le_trans ?_ this
    rw [exp_neg]
    refine le_trans ?_ (inv_anti₀ (exp_pos _) (exp_nat_le 54))
    norm_num
  set E := exp (-(8*x^2)-So p*(4*x))
  have q₁ : Pm x 0 ≤ 21/2^57 := by
    have : Pm x 0 ≤ (∑ n ∈ Finset.range 20, x^n/n.factorial)*(1/2^57) := by
      rw [Pm,sum_mul]; exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (momErr_le (by have := Finset.mem_range.mp hn; omega)) (by positivity)
    refine this.trans ?_
    have := (Real.sum_le_exp_of_nonneg hx₀ 20).trans ex
    linarith
  have q₂ : x^20/(Nat.factorial 20:ℝ)*exp (4*0.2701*x) ≤ 1e-9 := by
    have e₂₀ : ((Nat.factorial 20:ℕ):ℝ) = 2432902008176640000 := by norm_num [Nat.factorial]
    have : exp (4*0.2701*x) ≤ 20.1 := by
      refine (exp_le_exp.mpr (by norm_num; linarith : 4*0.2701*x ≤ ((3:ℕ):ℝ)*1)).trans ?_
      rw [exp_nat_mul]; exact (pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_d9.le 3).trans (by norm_num)
    rw [e₂₀]
    exact (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx₀ hx₁ 20) (by norm_num)) this (exp_pos _).le (by positivity)).trans (by norm_num)
  have e₁ : exp (-(8*x^2)+x) = g*exp x := exp_add _ _
  rw [e₁]
  have hR : 0 ≤ x^20/(Nat.factorial 20:ℝ)*exp (4*0.2701*x) := by positivity
  have r₁ : g*Pm x 0 ≤ 2e-9*(g*0.049*A) := by
    have : 21/2^57 ≤ 2e-9*0.049*A*(1:ℝ) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a₀ (by norm_num)) (by norm_num)); norm_num
    have := mul_le_mul_of_nonneg_left (q₁.trans this) hg₀.le
    linarith
  have r₂ : 4.7*A+1/2^57 ≤ 4.8*A := by
    have : (1:ℝ)/2^57 ≤ 0.1*(0.187/2^16) := by norm_num
    linarith
  have r₃ : (1e-23*(g*exp x)+3e-28)*(4.7*A+1/2^57) ≤ (1e-23*(g*21)+3e-28)*(4.8*A) := by gcongr
  have r₄ : g*(x^20/(Nat.factorial 20:ℝ)*exp (4*0.2701*x))*(4*0.2701)^0*D.amp p 20 v ≤ g*1e-9*(1*(1.001/24*A)) := by
    rw [pow_zero,mul_one,one_mul]; gcongr
  have r₅ : g*0.049*A ≤ E*A := mul_le_mul_of_nonneg_right g1 hA.le
  have r₆ : 3.4e-24*A ≤ E*A := mul_le_mul_of_nonneg_right g2 hA.le
  have : 9e-4*(E*A) ≤ 9e-4*wx D (mesh k) v p 0 := mul_le_mul_of_nonneg_left w (by norm_num)
  refine le_trans ?_ this
  have hgA : 0 < g*A := mul_pos hg₀ hA
  linarith

open scoped Classical in
theorem mass_le : |Ts D t P hm j k v-massAt D hm (mesh k) v| ≤ 1e-3*massAt D hm (mesh k) v := by
  obtain ⟨p,p₀,p₁,p₂,p₃⟩ := nearest hT hj h₀ h₁
  have hM := tot_pos h (mesh k)
  set M := massAt D hm (mesh k) v with hMd
  have M₀ : 0 ≤ M := by rw [hMd,massAt_eq]; exact mul_nonneg (mul_nonneg (by positivity) K5_pos.le) hM.le
  -- the error of a cell in the mass
  have cell : ∀ i, |2^hm/2^(D.sh i)*(Tk D t P j k v i 0-wx D (mesh k) v i 0)| ≤ bt D hm i*er (fun i => End i) (Kept D j k) (fun i => (xx D k i:ℝ)/135) i := fun i => by
    have hp : (0:ℝ) ≤ 2^hm/2^(D.sh i) := by positivity
    have hb : bt D hm i = 2^hm/2^(D.sh i)/2^16 := rfl
    rw [abs_mul,abs_of_nonneg hp,hb,div_mul_eq_mul_div (2^hm/2^(D.sh i):ℝ) (2^16),mul_div_assoc (2^hm/2^(D.sh i):ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ hp
    rw [le_div_iff₀ (by positivity),mul_comm]
    have hx : (0:ℝ) ≤ xx D k i/135 := by positivity
    by_cases hk : Kept D j k i
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (kept_er hs hL hv h hk)
      have a := abs_nonneg (Tk D t P j k v i 0-wx D (mesh k) v i 0)
      have b := abs_nonneg (Tk D t P j k v i 1-wx D (mesh k) v i 1)
      have := mul_nonneg hx a
      linarith
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (omit_er hs hv h hk)
      have a := wx_nonneg h (y:=mesh k) i
      rw [show Tk D t P j k v i 0 = 0 from if_neg hk,zero_sub,abs_neg,abs_of_nonneg a]
      have := mul_nonneg hx a
      linarith
  have e : Ts D t P hm j k v-M = ∑ i, 2^hm/2^(D.sh i)*(Tk D t P j k v i 0-wx D (mesh k) v i 0) := by
    rw [hMd,mass_sum,Ts,←sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rcases p₃ with p₃ | p₃
  · -- an inner point: the weighted budget with a signal at distance 4.2
    have b := budget hT hj h₀ h₁ (pt (hm:=hm) hs hT hv h (w:=0.39895*exp (0.5-(4.2-1)^2/2)) (d:=4.2) (by positivity) le_rfl) ⟨p,by
      have : (xx D k p:ℝ) ≤ 600 := by exact_mod_cast p₃
      rw [div_le_iff₀ (by norm_num)]; linarith⟩
    have w₁ : (1e-3:ℝ) ≤ 0.39895*exp (0.5-(4.2-1)^2/2) := by
      have : exp (-((5:ℕ):ℝ)) ≤ exp (0.5-(4.2-1)^2/2) := exp_le_exp.mpr (by norm_num)
      have h₅ : (0.0067:ℝ) ≤ exp (-((5:ℕ):ℝ)) := by
        rw [exp_neg]; exact le_trans (by norm_num) (inv_anti₀ (exp_pos _) (exp_nat_le 5))
      linarith
    refine (sum_le_sum fun i _ => cell i).trans ?_
    set S := ∑ i, bt D hm i*er (fun i => End i) (Kept D j k) (fun i => (xx D k i:ℝ)/135) i
    have hS : 0 ≤ S := (sum_nonneg fun i _ => abs_nonneg _).trans (sum_le_sum fun i _ => cell i)
    have := (mul_le_mul_of_nonneg_right w₁ hS).trans b
    linarith
  · -- outside of all centres
    by_cases p₄ : xx D k p ≤ 600
    · have b := budget hT hj h₀ h₁ (pt (hm:=hm) hs hT hv h (w:=0.39895*exp (0.5-(4.2-1)^2/2)) (d:=4.2) (by positivity) le_rfl) ⟨p,by
        have : (xx D k p:ℝ) ≤ 600 := by exact_mod_cast p₄
        rw [div_le_iff₀ (by norm_num)]; linarith⟩
      have w₁ : (1e-3:ℝ) ≤ 0.39895*exp (0.5-(4.2-1)^2/2) := by
        have : exp (-((5:ℕ):ℝ)) ≤ exp (0.5-(4.2-1)^2/2) := exp_le_exp.mpr (by norm_num)
        have h₅ : (0.0067:ℝ) ≤ exp (-((5:ℕ):ℝ)) := by
          rw [exp_neg]; exact le_trans (by norm_num) (inv_anti₀ (exp_pos _) (exp_nat_le 5))
        linarith
      refine (sum_le_sum fun i _ => cell i).trans ?_
      set S := ∑ i, bt D hm i*er (fun i => End i) (Kept D j k) (fun i => (xx D k i:ℝ)/135) i
      have hS : 0 ≤ S := (sum_nonneg fun i _ => abs_nonneg _).trans (sum_le_sum fun i _ => cell i)
      have := (mul_le_mul_of_nonneg_right w₁ hS).trans b
      linarith
    have q := pt (j:=j) (k:=k) (hm:=hm) hs hT hv h (w:=0.39895*exp (0.5-(1-1)^2/2)) (d:=1) (by positivity) le_rfl
    have w₁ : (0.39:ℝ) ≤ 0.39895*exp (0.5-(1-1)^2/2) := by
      have : (1:ℝ) ≤ exp (0.5-(1-1)^2/2) := one_le_exp (by norm_num)
      linarith
    have oth : ∀ i, i ≠ p → |2^hm/2^(D.sh i)*(Tk D t P j k v i 0-wx D (mesh k) v i 0)| ≤ 1e-15*M := fun i hi => by
      have hfar : 1600 < xx D k i := by rcases p₃ i hi with a | a <;> omega
      have hk : ¬Kept D j k i := fun hk => by have := hk.2; omega
      have hD := far_cast hfar
      have b : 0.39895*exp (0.5-(1-1)^2/2)*(bt D hm i*er (fun i => End i) (Kept D j k) (fun i => (xx D k i:ℝ)/135) i) ≤ 2.5e-16*M := by
        rcases p₃ i hi with ⟨a,a'⟩ | a
        · have hS : Step ((xx D k p:ℝ)/135) ((xx D k i:ℝ)/135) 13.8629438 := Or.inr ⟨by exact_mod_cast le_cast a,le_rfl⟩
          exact scale q (er_omit q.Δ₀ hk) (omit_next q.w₀ (q.β₀ i) (q.Δ₀ p) hS hD q.w (q.via i p a' (by norm_num) (S_le p)))
        · exact (q.behind (k:=p) (by exact_mod_cast le_cast a) hk).trans (mul_le_mul_of_nonneg_right (by norm_num) M₀)
      have hS := (abs_nonneg _).trans (cell i)
      have := (mul_le_mul_of_nonneg_right w₁ hS).trans b
      linarith [cell i]
    have own : |2^hm/2^(D.sh p)*(Tk D t P j k v p 0-wx D (mesh k) v p 0)| ≤ 9e-4*M := by
      have hp : (0:ℝ) ≤ 2^hm/2^(D.sh p) := by positivity
      rw [abs_mul,abs_of_nonneg hp]
      have a := mul_le_mul_of_nonneg_left (own_mass hs hL hv h p₀ p₁) hp
      have b := mass_cell h (hm:=hm) (y:=mesh k) p
      linarith
    have hs' : ∀ i, |2^hm/2^(D.sh i)*(Tk D t P j k v i 0-wx D (mesh k) v i 0)| ≤ ((if i.val = p.val then 9e-4 else 0)+1e-15)*M := fun i => by
      by_cases hi : i = p
      · subst hi; rw [if_pos rfl]; linarith
      · rw [if_neg fun e => hi (Fin.ext e)]; linarith [oth i hi]
    refine (sum_le_sum fun i _ => hs' i).trans ?_
    rw [←sum_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have a := sum_one (n:=m+1) (c:=9e-4) (by norm_num) p.val
    have b : ((m+1:ℕ):ℝ) ≤ 13 := by exact_mod_cast (by have := hT.two.2; omega : m+1 ≤ 13)
    refine mul_le_mul_of_nonneg_right ?_ M₀
    linarith
end
end B
end PanPlan
end
