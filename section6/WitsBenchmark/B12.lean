/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.B3
public import WitsBenchmark.T3

@[expose] public section

/-! Lane B, part 12: the packed sums of a segment, digit by digit. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan
open Finset Polynomial
open Pan (pf Gd Pd Cd Sg Bk K4 Dif tab Pol Has tpK tnK npK nnK)
attribute [local irreducible] Pan.pf
namespace B

/-! ### The table -/
theorem dig_of {rows : List ℕ} {l : ℕ} {d : ℕ → ℕ} (h : rows.getD l 0 = ∑ n ∈ Finset.range 24, d n*2^(256*n)) (hd : ∀ n, d n ≤ 2^105) (n : ℕ) :
    tdig rows l n = if n < 24 then d n else 0 := by
  rw [tdig,h,←Pan.pf_sum]
  exact Pan.pf_digit (w:=256) (n:=24) (fun k _ => lt_of_le_of_lt (hd k) (by norm_num)) n
theorem t_le {rows : List ℕ} (h : TableOk rows) (l n : ℕ) : tdig rows l n ≤ 2^105 := by
  rcases Nat.lt_or_ge 1600 l with hl | hl
  · have : rows.getD l 0 = 0 := by rw [List.getD_eq_default]; rw [h.1]; exact hl
    rw [tdig,this]; simp
  · obtain ⟨d,h₁,h₂,-⟩ := h.2 l hl
    rw [dig_of h₁ h₂]; split_ifs
    · exact h₂ n
    · positivity
theorem t_row {rows : List ℕ} (h : TableOk rows) {l : ℕ} (hl : l ≤ 1600) :
    ∑ n ∈ Finset.range 20, |(tdig rows l n:ℝ)/2^104-Real.exp (-((l:ℝ)^2/36450))*((l:ℝ)/540)^n/n.factorial| ≤ 1e-23*Real.exp (-((l:ℝ)^2/36450)+(l:ℝ)/540)+3e-28 := by
  obtain ⟨d,h₁,h₂,h₃⟩ := h.2 l hl
  refine le_trans ?_ h₃
  refine (sum_le_sum fun n hn => ?_).trans (sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by norm_num : 20 ≤ 24)) fun _ _ _ => abs_nonneg _)
  rw [dig_of h₁ h₂,if_pos (by have := Finset.mem_range.mp hn; omega)]
/-- sum of the digits of a row -/
theorem t_sum {rows : List ℕ} (h : TableOk rows) (l : ℕ) : ((∑ n ∈ Finset.range 20, tdig rows l n:ℕ):ℝ) ≤ 1.05*2^104 := by
  rcases Nat.lt_or_ge 1600 l with hl | hl
  · have : rows.getD l 0 = 0 := by rw [List.getD_eq_default]; rw [h.1]; exact hl
    rw [sum_eq_zero fun n _ => by rw [tdig,this]; simp]; norm_num
  have h₁ := t_row h hl
  have h₂ := mainR_le l
  unfold mainR at h₂
  have h₃ := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ (l:ℝ)/540 by positivity) 20
  have h₄ : ∑ n ∈ Finset.range 20, Real.exp (-((l:ℝ)^2/36450))*((l:ℝ)/540)^n/n.factorial ≤ 1.04 := by
    refine le_trans ?_ h₂
    rw [Real.exp_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le)
    rw [mul_sum]; exact sum_congr rfl fun n _ => by ring
  have h₅ : ∑ n ∈ Finset.range 20, (tdig rows l n:ℝ)/2^104 ≤ 1.05 := by
    have : ∑ n ∈ Finset.range 20, (tdig rows l n:ℝ)/2^104 ≤ ∑ n ∈ Finset.range 20, Real.exp (-((l:ℝ)^2/36450))*((l:ℝ)/540)^n/n.factorial+
        ∑ n ∈ Finset.range 20, |(tdig rows l n:ℝ)/2^104-Real.exp (-((l:ℝ)^2/36450))*((l:ℝ)/540)^n/n.factorial| := by
      rw [←sum_add_distrib]; exact sum_le_sum fun n _ => by linarith [le_abs_self ((tdig rows l n:ℝ)/2^104-Real.exp (-((l:ℝ)^2/36450))*((l:ℝ)/540)^n/n.factorial)]
    linarith
  rw [←sum_div,div_le_iff₀ (by positivity)] at h₅
  push_cast; exact h₅
theorem t_zero {rows : List ℕ} (h : TableOk rows) : |(tdig rows 0 0:ℝ)-2^104|+∑ n ∈ Finset.range 19, (tdig rows 0 (n+1):ℝ) ≤ 1.05*2^104 := by
  have h₁ := t_row h (l:=0) (by norm_num)
  rw [sum_range_succ'] at h₁
  have e : ∀ n : ℕ, |(tdig rows 0 (n+1):ℝ)/2^104-Real.exp (-(((0:ℕ):ℝ)^2/36450))*(((0:ℕ):ℝ)/540)^(n+1)/(n+1).factorial| = (tdig rows 0 (n+1):ℝ)/2^104 := fun n => by
    have : (0:ℝ) ≤ (tdig rows 0 (n+1):ℝ)/2^104 := by positivity
    simpa [abs_of_nonneg] using this
  have e₀ : |(tdig rows 0 0:ℝ)/2^104-Real.exp (-(((0:ℕ):ℝ)^2/36450))*(((0:ℕ):ℝ)/540)^0/(Nat.factorial 0)| = |(tdig rows 0 0:ℝ)-2^104|/2^104 := by
    rw [show |(tdig rows 0 0:ℝ)-2^104|/2^104 = |((tdig rows 0 0:ℝ)-2^104)/2^104| by rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^104)]]
    congr 1; simp; field_simp
  simp only [e] at h₁
  rw [e₀,←sum_div,←add_div,div_le_iff₀ (by positivity)] at h₁
  have : 1e-23*Real.exp (-(((0:ℕ):ℝ)^2/36450)+((0:ℕ):ℝ)/540)+3e-28 ≤ 1.05 := by simp; norm_num
  have := mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ 2^104)
  linarith

/-! ### Bounds of digits -/
variable {rows : List ℕ} {P : ℕ → ℤ[X]}
theorem sg_bound (h : TableOk rows) (hP : ∀ n < 21, ∀ k, |(P n).coeff k| ≤ 2^92) {s : ℤ} (hs : |s| = 1) {q : ℕ} (hq : q ≤ 1) (k l : ℕ) :
    |((Pan.sgS (tdig rows) P s q k l:ℤ):ℝ)| ≤ 1.05*2^196 := by
  have h₁ : |Pan.sgS (tdig rows) P s q k l| ≤ ∑ n ∈ Finset.range 20, (tdig rows l n:ℤ)*2^92 := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
    rw [abs_mul,abs_mul,abs_pow,hs,one_pow,one_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hP _ (by have := Finset.mem_range.mp hn; omega) k) (Int.natCast_nonneg _)
  have h₂ : ((|Pan.sgS (tdig rows) P s q k l|:ℤ):ℝ) ≤ ((∑ n ∈ Finset.range 20, (tdig rows l n:ℤ)*2^92:ℤ):ℝ) := by exact_mod_cast h₁
  have h₃ := t_sum h l
  simp only [Int.cast_abs,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat] at h₂
  simp only [Nat.cast_sum] at h₃
  rw [←sum_mul] at h₂
  linarith
theorem mid_bound (h : TableOk rows) (hP : ∀ n < 21, ∀ k, |(P n).coeff k| ≤ 2^92) {q : ℕ} (hq : q ≤ 1) (k : ℕ) {l : ℕ} (hl : l < 1601) :
    |((Pan.sgS (fun l => tdig rows (1600-l)) P (-1) q k l-Pan.mid P q k l:ℤ):ℝ)| ≤ 1.05*2^196 := by
  unfold Pan.mid
  split_ifs with e
  · subst e
    have h₀ := t_zero h
    have e₁ : ((Pan.sgS (fun l => tdig rows (1600-l)) P (-1) q k 1600-2^104*(P q).coeff k:ℤ):ℝ) = ((tdig rows 0 0:ℝ)-2^104)*((P q).coeff k:ℝ)+
        ∑ n ∈ Finset.range 19, (-1)^(n+1)*(tdig rows 0 (n+1):ℝ)*((P (n+1+q)).coeff k:ℝ) := by
      unfold Pan.sgS; rw [sum_range_succ']; push_cast; simp only [Nat.sub_self,zero_add,pow_zero,one_mul]; ring
    have cb : ∀ n < 21, |((P n).coeff k:ℝ)| ≤ 2^92 := fun n hn => by exact_mod_cast hP n hn k
    rw [e₁]
    refine (abs_add_le _ _).trans ?_
    have a₁ : |((tdig rows 0 0:ℝ)-2^104)*((P q).coeff k:ℝ)| ≤ |(tdig rows 0 0:ℝ)-2^104| * 2^92 := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (cb q (by omega)) (abs_nonneg _)
    have a₂ : |∑ n ∈ Finset.range 19, (-1)^(n+1)*(tdig rows 0 (n+1):ℝ)*((P (n+1+q)).coeff k:ℝ)| ≤ (∑ n ∈ Finset.range 19, (tdig rows 0 (n+1):ℝ))*2^92 := by
      rw [sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
      rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ tdig rows 0 (n+1))]
      exact mul_le_mul_of_nonneg_left (cb _ (by have := Finset.mem_range.mp hn; omega)) (by positivity)
    have a₃ := mul_le_mul_of_nonneg_right h₀ (by positivity : (0:ℝ) ≤ 2^92)
    rw [add_mul,show (1.05:ℝ)*2^104*2^92 = 1.05*2^196 by norm_num] at a₃
    exact (add_le_add a₁ a₂).trans a₃
  · rw [sub_zero]
    exact sg_bound (rows:=rows) (l:=1600-l) h hP (by norm_num) hq k
theorem two_bound {a b : ℤ} (ha : |(a:ℝ)| ≤ 1.05*2^196) (hb : |(b:ℝ)| ≤ 1.05*2^196) {c s : ℕ} (hc : c ≤ 14200) (hs : s ≤ 40) :
    |2^s*a| ≤ (2^252:ℤ) ∧ |2^s*(4*c*a+135*b)| ≤ (2^252:ℤ) := by
  have h₁ : (2:ℝ)^s ≤ 2^40 := pow_le_pow_right₀ (by norm_num) hs
  have h₂ : (c:ℝ) ≤ 14200 := by exact_mod_cast hc
  have h₃ : |(4*c*a+135*b:ℝ)| ≤ 56935*(1.05*2^196) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul (135:ℝ),abs_of_nonneg (by positivity : (0:ℝ) ≤ 4*c),abs_of_pos (by norm_num : (0:ℝ) < 135)]
    have := mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 4)) ha (abs_nonneg _) (by norm_num)
    linarith
  constructor
  · have : |(2^s*a:ℝ)| ≤ 2^252 := by
      rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^s)]
      exact (mul_le_mul h₁ ha (abs_nonneg _) (by positivity)).trans (by norm_num)
    exact_mod_cast this
  · have : |(2^s*(4*c*a+135*b):ℝ)| ≤ 2^252 := by
      rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^s)]
      exact (mul_le_mul h₁ h₃ (abs_nonneg _) (by positivity)).trans (by norm_num)
    exact_mod_cast this

/-! ### One cell -/
theorem list_tab {n : ℕ} {l : List ℕ} (h : l.length = n) : l = tab n fun k => l.getD k 0 := by
  subst h
  refine List.ext_getElem (by unfold tab; simp) fun k h₁ h₂ => ?_
  unfold tab; simp [List.getD,List.getElem?_eq_getElem h₁]
theorem cols_lists {Hs Hr : List ℕ} (h : ColsOk rows Hs Hr) : Hs = tab 20 (fun n => pf 256 1601 fun l => tdig rows l n) ∧
    Hr = tab 20 (fun n => pf 256 1601 fun l => tdig rows (1600-l) n) := by
  constructor
  · rw [list_tab h.1]; exact Pan.tab_congr fun k hk => by rw [(h.2.2 k hk).1,Pan.pf_sum]
  · rw [list_tab h.2.1]; exact Pan.tab_congr fun k hk => by rw [(h.2.2 k hk).2,Pan.pf_sum]

/-- what is handed over for a cell `(c,s,L)`: signed digits, their size and their value at a mesh point `κ`; `A`, `B` are the two sums -/
structure Pc (c s : ℕ) (L : List K4) (α β : ℕ → ℕ → ℤ) (hms : ℕ → Prop) : Prop where
  a : Dif L tpK tnK α
  b : Dif L npK nnK β
  size : ∀ hm, hms hm → ∀ k < 24, ∀ l < 1601, |2^(hm-s)*α k l| ≤ (2^252:ℤ) ∧ |2^(hm-s)*β k l| ≤ (2^252:ℤ)
theorem pc_nil (p : ℕ → Prop) : Pc 0 0 [] (fun _ _ => 0) (fun _ _ => 0) p :=
  ⟨Or.inl ⟨rfl,fun _ _ => rfl⟩,Or.inl ⟨rfl,fun _ _ => rfl⟩,fun _ _ _ _ _ _ => by simp⟩

theorem right_cell {Hs Hr : List ℕ} (ht : TableOk rows) (hc : ColsOk rows Hs Hr) {cd : List Cd} {As : List (List ℕ)} {n : ℕ} {d : Cd} (hd : cd[n]? = some d)
    (hA : (As.getD n []).length = 21) (hP : ∀ i < 21, Pol ((As.getD n []).getD i 0) (P i)) (hP' : ∀ i < 21, ∀ k, |(P i).coeff k| ≤ 2^92) (hc' : d.c ≤ 14200) :
    ∃ L, (∀ k, Pan.cellD true Hs cd As (n+2) k = k d.c d.sh L) ∧ Pc d.c d.sh L (Pan.rgT (tdig rows) P) (Pan.rgN (tdig rows) P d.c) (fun hm => hm ≤ d.sh+40) := by
  obtain ⟨e,-⟩ := cols_lists hc
  refine ⟨_,fun k => by rw [e,Pan.cellD_mid hd],?_⟩
  have hw : (∑ i ∈ Finset.range 10, pf 256 1601 fun l => tdig rows l (2*i))<<<124+(∑ i ∈ Finset.range 10, pf 256 1601 fun l => tdig rows l (2*i+1))<<<124 =
      pf 256 1601 (fun l => (∑ i ∈ Finset.range 10, tdig rows l (2*i))*2^124+(∑ i ∈ Finset.range 10, tdig rows l (2*i+1))*2^124) := by
    rw [Pan.bias_col (tdig rows) (fun i => 2*i),Pan.bias_col (tdig rows) (fun i => 2*i+1),Pan.pf_add]
  have h := Pan.right_ok (t:=tdig rows) (P:=P) (x:=fun k => (As.getD n []).getD k 0) (t_le ht) hP hc' hw
  rw [←list_tab hA] at h
  simp only [Pan.ev_add] at h
  refine ⟨h.1,h.2,fun hm hh k hk l hl => ?_⟩
  exact two_bound (sg_bound ht hP' (by norm_num) (by norm_num) k l) (sg_bound ht hP' (by norm_num) le_rfl k l) hc' (by omega)
theorem left_cell {Hs Hr : List ℕ} (ht : TableOk rows) (hc : ColsOk rows Hs Hr) {cd : List Cd} {As : List (List ℕ)} {n : ℕ} {d : Cd} (hd : cd[n]? = some d)
    (hA : (As.getD n []).length = 21) (hP : ∀ i < 21, Pol ((As.getD n []).getD i 0) (P i)) (hP' : ∀ i < 21, ∀ k, |(P i).coeff k| ≤ 2^92) (hc' : d.c ≤ 14200) :
    ∃ L, (∀ k, Pan.cellD false Hr cd As (n+2) k = k d.c d.sh L) ∧ Pc d.c d.sh L (Pan.lfT (tdig rows) P) (Pan.lfN (tdig rows) P d.c) (fun hm => hm ≤ d.sh+40) := by
  obtain ⟨-,e⟩ := cols_lists hc
  refine ⟨_,fun k => by rw [e,Pan.cellD_mid hd],?_⟩
  have h := Pan.left_ok (t:=fun l => tdig rows (1600-l)) (P:=P) (x:=fun k => (As.getD n []).getD k 0) (fun l n => t_le ht _ _) hP hc'
    (Pan.bias_col (fun l => tdig rows (1600-l)) (fun i => 2*i)) (Pan.bias_col (fun l => tdig rows (1600-l)) (fun i => 2*i+1))
  rw [←list_tab hA] at h
  simp only [Pan.ev_sub] at h
  refine ⟨h.1,h.2,fun hm hh k hk l hl => ?_⟩
  exact two_bound (mid_bound ht hP' (by norm_num) k hl) (mid_bound ht hP' le_rfl k hl) hc' (by omega)

/-! ### The slots of a block -/
theorem block_wide {d N : ℕ} {f : ℕ → ℕ → ℤ} (hN : N = pf 6144 (2^d) (fun j => pf 256 24 fun k => (2^255+f k j).toNat))
    (hf : ∀ k < 24, ∀ j < 2^d, |f k j| ≤ 2^254) : N < 2^(6144*2^d) ∧ ∀ j < 2^d, Wide (slot N j) (∑ k ∈ Finset.range 24, C (f k j)*X^k) := by
  have hd : ∀ j < 2^d, ∀ k < 24, 0 ≤ 2^255+f k j ∧ (2^255+f k j).toNat < 2^256 := fun j hj k hk => by
    have h := abs_le.mp (hf k hk j hj)
    have h₀ : 0 ≤ 2^255+f k j := by linarith
    refine ⟨h₀,?_⟩
    rw [Int.toNat_lt h₀]; push_cast; linarith
  have hs : ∀ j < 2^d, pf 256 24 (fun k => (2^255+f k j).toNat) < 2^6144 := fun j hj => Pan.pf_lt (w:=256) 24 fun k hk => (hd j hj k hk).2
  refine ⟨by rw [hN]; exact Pan.pf_lt _ hs,fun j hj => ?_⟩
  have co : ∀ k, (∑ k ∈ Finset.range 24, C (f k j)*X^k : ℤ[X]).coeff k = if k < 24 then f k j else 0 := fun k => by
    simp [finsetSum_coeff,coeff_C_mul,coeff_X_pow]
  have e : slot N j = pf 256 24 (fun k => (2^255+f k j).toNat) := by
    rw [slot,hN,Pan.pf_digit hs,if_pos hj]
  refine ⟨fun k hk => by rw [co,if_neg (by omega)],fun k => ?_,?_⟩
  · rw [co]; split_ifs with hk
    · exact hf k hk j hj
    · simp
  · rw [e,Pan.pf_cast]
    refine sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.mp hk
    rw [co,if_pos hk,Int.toNat_of_nonneg (hd j hj k hk).1]; ring
theorem aeval_dig (f : ℕ → ℤ) (v : ℝ) : aeval v (∑ k ∈ Finset.range 24, C (f k)*X^k : ℤ[X]) = ∑ k ∈ Finset.range 24, (f k:ℝ)*v^k := by
  rw [map_sum]; exact sum_congr rfl fun k _ => by simp
end B
end PanPlan
end
