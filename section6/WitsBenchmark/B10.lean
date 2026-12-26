/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.B9

@[expose] public section

/-! Lane B, part 10: the sums of the test at a mesh point against mass and first moment of the family. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan
open Real Finset Polynomial
open Wits.Gaussian.V13.FixedPath (ruleNode)
open Wits.Gaussian.V13.Flow (gauss)
open Wits.Gaussian (unitFactor)
namespace B
variable {m : ℕ} {D : Desc m}

/-! ### The cells in the scale of the test -/
def Kc (D : Desc m) (i : Fin (m+1)) : ℝ := 2^(D.sh i)/2^16*(5*√(2*π))
theorem Kc_pos (i : Fin (m+1)) : 0 < Kc D i := by unfold Kc; positivity
def os (D : Desc m) (v : ℝ) (i : Fin (m+1)) (j : Fin 48) : ℝ := D.off i (ruleNode j) v
def ms (D : Desc m) (v : ℝ) (i : Fin (m+1)) (j : Fin 48) : ℝ := (D.F v).nodeMass i j
theorem amp_mom (i : Fin (m+1)) (n : ℕ) (v : ℝ) : D.amp i n v = mom (Kc D i) (ms D v i) (os D v i) n := rfl
/-- the exact sums of a cell -/
def wx (D : Desc m) (y v : ℝ) (i : Fin (m+1)) (q : ℕ) : ℝ := wex (Kc D i) (ms D v i) (os D v i) (y-ctr D i) q
theorem wx_part (y v : ℝ) (i : Fin (m+1)) : wx D y v i 0 = Kc D i*part D i y v := by
  rw [wx,wex,part]; congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [r_off,pow_zero,mul_one]; rfl
/-- offsets of the two types of cells -/
def So (i : Fin (m+1)) : ℝ := by classical exact if End i then 0.2701 else 0.2001
theorem So_pos (i : Fin (m+1)) : 0 ≤ So i := by unfold So; split_ifs <;> norm_num
theorem So_le (i : Fin (m+1)) : So i ≤ 0.2701 := by unfold So; split_ifs <;> norm_num
theorem os_le (hs : Sizes D) {v : ℝ} (hv : |v| ≤ 1) (i : Fin (m+1)) (j : Fin 48) : |os D v i j| ≤ So i := by
  have := hs.off i (ruleNode j) v (node_le j) hv
  unfold So; split_ifs with h
  · exact this.1
  · exact this.2 h
theorem exp_S {x o S : ℝ} (ho : |o| ≤ S) : exp (-(x^2/2)-S*|x|)*exp (-(o^2/2)) ≤ exp (-((x-o)^2/2)) ∧
    exp (-((x-o)^2/2)) ≤ exp (-(x^2/2)+S*|x|)*exp (-(o^2/2)) := by
  have h1 : |x*o| ≤ |x| * S := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ho (abs_nonneg _)
  have h2 := abs_le.mp h1
  rw [←exp_add,←exp_add]
  constructor <;> refine exp_le_exp.mpr ?_ <;> nlinarith [h2.1,h2.2]
theorem wx_two (hs : Sizes D) {v : ℝ} (hv : |v| ≤ 1) (h : At D v) (i : Fin (m+1)) (y : ℝ) :
    exp (-((y-ctr D i)^2/2)-So i*|y-ctr D i|)*D.amp i 0 v ≤ wx D y v i 0 ∧ wx D y v i 0 ≤ exp (-((y-ctr D i)^2/2)+So i*|y-ctr D i|)*D.amp i 0 v := by
  rw [amp_mom,mom,wx,wex]
  have e : ∀ E : ℝ, E*(Kc D i*∑ j, ms D v i j*exp (-(os D v i j^2/2))*(4*os D v i j)^0) = Kc D i*∑ j, ms D v i j*(E*exp (-(os D v i j^2/2))) := fun E => by
    rw [mul_left_comm,mul_sum]; congr 1; exact sum_congr rfl fun j _ => by ring
  rw [e,e]
  have hK := (Kc_pos (D:=D) i).le
  constructor <;> refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) hK <;> rw [pow_zero,mul_one] <;>
    refine mul_le_mul_of_nonneg_left ?_ (h.pos i j).le
  · exact (exp_S (os_le hs hv i j)).1
  · exact (exp_S (os_le hs hv i j)).2
theorem wx_nonneg {y v : ℝ} (h : At D v) (i : Fin (m+1)) : 0 ≤ wx D y v i 0 := by
  rw [wx_part]; exact mul_nonneg (Kc_pos i).le (part_pos h i y).le

/-- scale of a cell in a block -/
def bt (D : Desc m) (hm : ℕ) (i : Fin (m+1)) : ℝ := 2^hm/2^(D.sh i)/2^16
theorem bt_pos (hm : ℕ) (i : Fin (m+1)) : 0 < bt D hm i := by unfold bt; positivity
theorem mass_sum (hm : ℕ) (y v : ℝ) : massAt D hm y v = ∑ i, 2^hm/2^(D.sh i)*wx D y v i 0 := by
  rw [massAt_eq,tot,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [wx_part,Kc,K5]
  have : (2:ℝ)^(D.sh i) ≠ 0 := by positivity
  field_simp; (try ring)
theorem mass_cell {hm : ℕ} {y v : ℝ} (h : At D v) (i : Fin (m+1)) : 2^hm/2^(D.sh i)*wx D y v i 0 ≤ massAt D hm y v := by
  rw [mass_sum]
  exact single_le_sum (f:=fun i => 2^hm/2^(D.sh i)*wx D y v i 0) (fun i _ => mul_nonneg (by positivity) (wx_nonneg h i)) (mem_univ i)

/-- the exact numbers satisfy the equation of the receiver -/
theorem exact_zero {hm : ℕ} {y v : ℝ} (h : At D v) : ∑ i, 2^hm/2^(D.sh i)*((ctr D i-(D.F v).grid y)*wx D y v i 0+wx D y v i 1/4) = 0 := by
  have hp : 0 < (D.F v).gridTotal y := by rw [total_eq]; exact mul_pos uf_pos (tot_pos h y)
  have hg : (D.F v).gridMoment y-(D.F v).grid y*(D.F v).gridTotal y = 0 := by rw [Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family.grid,div_mul_cancel₀ _ hp.ne',sub_self]
  have hm' := moment_eq (D:=D) y v
  have e : unitFactor*∑ i, ((ctr D i-(D.F v).grid y)*part D i y v+∑ j, (D.F v).nodeMass i j*exp (-((y-(D.F v).r i (ruleNode j))^2/2))*os D v i j) = 0 := by
    have q : ∀ i, (ctr D i-(D.F v).grid y)*part D i y v+∑ j, (D.F v).nodeMass i j*exp (-((y-(D.F v).r i (ruleNode j))^2/2))*os D v i j =
        ∑ j, (D.F v).nodeMass i j*exp (-((y-(D.F v).r i (ruleNode j))^2/2))*((D.F v).r i (ruleNode j)-y)+(y-(D.F v).grid y)*part D i y v := fun i => by
      rw [part,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have : (D.F v).r i (ruleNode j) = ctr D i+os D v i j := by have := r_off (D:=D) i y (ruleNode j) v; unfold os; linarith
      rw [this]; ring
    rw [sum_congr rfl fun i _ => q i,sum_add_distrib,mul_add,←hm',←mul_sum]
    have := total_eq (D:=D) y v
    rw [tot] at this
    linear_combination hg-(y-(D.F v).grid y)*this
  have e' := (mul_eq_zero.mp e).resolve_left uf_pos.ne'
  have q : ∀ i, 2^hm/2^(D.sh i)*((ctr D i-(D.F v).grid y)*wx D y v i 0+wx D y v i 1/4) =
      2^hm/2^16*(5*√(2*π))*((ctr D i-(D.F v).grid y)*part D i y v+∑ j, (D.F v).nodeMass i j*exp (-((y-(D.F v).r i (ruleNode j))^2/2))*os D v i j) := fun i => by
    have : wx D y v i 1/4 = Kc D i*∑ j, (D.F v).nodeMass i j*exp (-((y-(D.F v).r i (ruleNode j))^2/2))*os D v i j := by
      rw [wx,wex,mul_div_assoc,sum_div]; congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [r_off]; show ms D v i j*exp (-((y-ctr D i-os D v i j)^2/2))*(4*os D v i j)^1/4 = ms D v i j*exp (-((y-ctr D i-os D v i j)^2/2))*os D v i j
      ring
    rw [this,wx_part,Kc]
    have : (2:ℝ)^(D.sh i) ≠ 0 := by positivity
    field_simp; (try ring)
  rw [sum_congr rfl fun i _ => q i,←mul_sum,e',mul_zero]

/-! ### The numbers of the test -/
/-- what the table and the moments give -/
structure Lit (D : Desc m) (t : ℕ → ℕ → ℕ) (P : Fin (m+1) → ℕ → ℤ[X]) : Prop where
  row : ∀ l ≤ 1600, ∑ n ∈ Finset.range 20, |(t l n:ℝ)/2^104-exp (-((l:ℝ)^2/36450))*((l:ℝ)/540)^n/n.factorial| ≤ 1e-23*exp (-((l:ℝ)^2/36450)+(l:ℝ)/540)+3e-28
  mom : ∀ i, ∀ n ≤ 20, ∀ v : ℝ, |v| ≤ 1 → |D.amp i n v-aeval v (P i n)/2^104| ≤ momErr n
/-- the sums of the test, 0 for omitted cells -/
def Tk (D : Desc m) (t : ℕ → ℕ → ℕ) (P : Fin (m+1) → ℕ → ℤ[X]) (j k : ℕ) (v : ℝ) (i : Fin (m+1)) (q : ℕ) : ℝ := by
  classical exact if Kept D j k i then Pan.Tc t (P i) (D.C i) k q v/2^208 else 0
variable {t : ℕ → ℕ → ℕ} {P : Fin (m+1) → ℕ → ℤ[X]}

theorem mesh_sub (k : ℕ) (i : Fin (m+1)) : mesh k-ctr D i = 4*((Pan.sg (D.C i) k:ℝ)*((xx D k i:ℝ)/540)) := by
  have : (Pan.sg (D.C i) k:ℝ)*(xx D k i:ℝ) = (k:ℝ)-D.C i := by
    unfold Pan.sg xx Pan.dis; split_ifs with h
    · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]; simp
    · have h := (not_le.mp h).le
      rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]; push_cast; ring
  rw [mesh,ctr]; linear_combination -1/135*this
theorem sg_or (c k : ℕ) : ((Pan.sg c k:ℤ):ℝ) = 1 ∨ ((Pan.sg c k:ℤ):ℝ) = -1 := by unfold Pan.sg; split_ifs <;> simp

/-- hypotheses of `kept_bd` and `cell_error` for one cell -/
theorem kept_val (hL : Lit D t P) {j k : ℕ} {i : Fin (m+1)} (hk : Kept D j k i) (v : ℝ) (q : ℕ) :
    Tk D t P j k v i q = ∑ n ∈ Finset.range 20, ((Pan.sg (D.C i) k:ℤ):ℝ)^n*((t (xx D k i) n:ℝ)/2^104)*(aeval v (P i (n+q))/2^104) := by
  have hd : Pan.dis (D.C i) k ≤ 1600 := hk.2
  rw [Tk,if_pos hk,Pan.Tc,if_pos hd,sum_div]
  exact sum_congr rfl fun n _ => by unfold xx; ring
theorem pow_lam {S Λ : ℝ} (h₀ : 0 ≤ S) (h₁ : 1 ≤ Λ) (h₂ : (4*S)^20 ≤ Λ) : ∀ n ≤ 20, (4*S)^n ≤ Λ := fun n hn => by
  rcases le_total (4*S) 1 with h | h
  · exact (pow_le_one₀ (by positivity) h).trans h₁
  · exact (pow_le_pow_right₀ h hn).trans h₂

section
variable (hs : Sizes D) (hL : Lit D t P) {j k : ℕ} {v : ℝ} (hv : |v| ≤ 1) (h : At D v)
include hs hL hv h
open scoped Classical in
/-- the error of a kept cell -/
theorem kept_er {i : Fin (m+1)} (hk : Kept D j k i) :
    2^16*((xx D k i/135+12)*|Tk D t P j k v i 0-wx D (mesh k) v i 0|+|Tk D t P j k v i 1-wx D (mesh k) v i 1|/4) ≤
      er (fun i => End i) (Kept D j k) (fun i => (xx D k i:ℝ)/135) i := by
  have hx := mesh_sub (D:=D) k i
  have hs₁ := sg_or (D.C i) k
  set s := ((Pan.sg (D.C i) k:ℤ):ℝ) with hsd
  have ha : |s*((xx D k i:ℝ)/540)| = (xx D k i:ℝ)/540 := by
    rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (xx D k i:ℝ)/540 by positivity)]
    rcases hs₁ with e | e <;> rw [e] <;> simp
  have hd : |mesh k-ctr D i| = (xx D k i:ℝ)/135 := dist k i
  have h16 : (xx D k i:ℝ) ≤ 1600 := by exact_mod_cast hk.2
  have hL2 : (mesh k-ctr D i)^2/2 = (xx D k i:ℝ)^2/36450 := by rw [←sq_abs,hd]; ring
  have row : ∑ n ∈ Finset.range 20, |(t (xx D k i) n:ℝ)/2^104-exp (-((mesh k-ctr D i)^2/2))*|s*((xx D k i:ℝ)/540)|^n/n.factorial| ≤
      1e-23*exp (-((mesh k-ctr D i)^2/2)+|s*((xx D k i:ℝ)/540)|)+3e-28 := by
    rw [ha,hL2]; exact hL.row _ hk.2
  have hms := hs.mass i v hv
  have htl := hs.tail i v hv
  have key : ∀ {S Λ τ : ℝ}, 0 ≤ S → S ≤ 0.2701 → (∀ j, |os D v i j| ≤ S) → 1 ≤ Λ → Λ ≤ 4.7 → (4*S)^20 ≤ Λ → 0 ≤ τ → D.amp i 20 v ≤ τ*D.amp i 0 v →
      2^16*((xx D k i/135+12)*|Tk D t P j k v i 0-wx D (mesh k) v i 0|+|Tk D t P j k v i 1-wx D (mesh k) v i 1|/4) ≤ Kk τ S Λ ((xx D k i:ℝ)/135) := by
    intro S Λ τ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈
    have := kept_bd (K:=Kc D i) (m:=ms D v i) (o:=os D v i) (S:=S) (Λ:=Λ) (τ:=τ) (L:=mesh k-ctr D i) (x:=s*((xx D k i:ℝ)/540)) (s:=s) (d:=fun n => (t (xx D k i) n:ℝ)/2^104)
      (a:=fun n => aeval v (P i n)/2^104) (Kc_pos i).le (fun j => (h.pos i j).le) a₁ a₂ a₃ hx (by rw [hd,div_le_iff₀ (by norm_num)]; linarith) hs₁ (by rw [ha]) row
      (fun n hn => by rw [←amp_mom]; exact hL.mom i n hn v hv) (pow_lam a₁ a₄ a₆) (by rw [←amp_mom]; exact hms.2) (by rw [←amp_mom,←amp_mom]; exact a₈) a₅ a₇
    rw [hd] at this
    rw [kept_val hL hk,kept_val hL hk]
    exact this
  rw [er,if_pos hk]
  split_ifs with e
  · exact key (S:=0.2701) (by norm_num) le_rfl (fun j => (os_le hs hv i j).trans (So_le i)) (by norm_num) le_rfl (by norm_num) (by norm_num) htl.1
  · exact key (S:=0.2001) (by norm_num) (by norm_num) (fun j => (hs.off i _ v (node_le j) hv).2 e) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ((htl.2 e).trans (le_of_eq (by norm_num)))
omit hL in
open scoped Classical in
/-- an omitted cell -/
theorem omit_er {i : Fin (m+1)} (hk : ¬Kept D j k i) :
    2^16*((xx D k i/135+12.3)*wx D (mesh k) v i 0) ≤ er (fun i => End i) (Kept D j k) (fun i => (xx D k i:ℝ)/135) i := by
  have h₁ := (wx_two hs hv h i (mesh k)).2
  have h₂ := (hs.mass i v hv).2
  rw [dist k i,←sq_abs,dist k i,exp_add] at h₁
  rw [er,if_neg hk,To]
  have e : So i = (if End i then (0.2701:ℝ) else 0.2001) := rfl
  rw [←e]
  set x := (xx D k i:ℝ)/135
  have hx : 0 ≤ x := by positivity
  have h₃ : wx D (mesh k) v i 0 ≤ exp (-(x^2/2))*exp (So i*x)*(8.001/2^16) := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  calc 2^16*((x+12.3)*wx D (mesh k) v i 0) ≤ 2^16*((x+12.3)*(exp (-(x^2/2))*exp (So i*x)*(8.001/2^16))) := by gcongr
    _ = _ := by ring
end
end B
end PanPlan
end
