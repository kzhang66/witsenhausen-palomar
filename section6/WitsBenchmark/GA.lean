/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.DI
public import WitsBenchmark.RD

public import Mathlib.Data.List.GetD

@[expose] public section

/-! Lane D, glue A: the packed sums of one cell are the sums over the window. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 4000
namespace PanD
open Finset
open Pan (N0 dg p1 p2 Y1)
open PanD.R (Win fj pj Jd Rw uf Nr)

theorem win_sum (H : ℤ → ℝ) (N : ℕ) : ∑ j ∈ Icc (-(N:ℤ)) N, H j = H 0+(∑ l ∈ range N, H (l+1)+∑ l ∈ range N, H (-((l:ℤ)+1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : Icc (-((N+1:ℕ):ℤ)) ((N+1:ℕ):ℤ) = insert (-((N:ℤ)+1)) (insert ((N:ℤ)+1) (Icc (-(N:ℤ)) N)) := by
      ext x; simp only [mem_Icc,mem_insert]; push_cast; omega
    rw [e,sum_insert (by simp only [mem_insert,mem_Icc]; omega),sum_insert (by simp only [mem_Icc]; omega),ih,sum_range_succ,sum_range_succ]
    ring
theorem list_sum_range (H : ℕ → ℝ) (n : ℕ) : ((List.range n).map H).sum = ∑ l ∈ range n, H l := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp
theorem list_sum_rangeN (H : ℕ → ℕ) (n : ℕ) : ((List.range n).map H).sum = ∑ l ∈ range n, H l := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

variable (t : List ℕ) (pt : ℕ → ℕ × ℕ) (c : ℕ)
/-- digit of the row `l+1` -/
noncomputable def qd (l n : ℕ) : ℕ := dg (t.getD l 0) (256*n)
/-- signed digits of the row `|j|` -/
noncomputable def Th (j : ℤ) (n : ℕ) : ℝ := if j = 0 then (if n = 0 then 1 else 0) else (if j < 0 then (-1)^n else 1)*((qd t (j.natAbs-1) n:ℝ)/2^104)
noncomputable def Rl : Prs := (List.range 1361).map fun l => (cut20 (t.getD l 0),pt (c+(l+1)))
noncomputable def Ll : Prs := (List.range 1361).map fun l => (cut20 (t.getD l 0),pt (c-(l+1)))
/-- number of the mesh point `j` steps from the centre -/
def no (j : ℤ) : ℕ := ((c:ℤ)+j).toNat
variable {t pt c}
theorem Th_zero (n : ℕ) : Th t 0 n = if n = 0 then 1 else 0 := if_pos rfl
theorem Th_pos (l n : ℕ) : Th t ((l:ℤ)+1) n = (qd t l n:ℝ)/2^104 := by
  unfold Th; rw [if_neg (by omega),if_neg (by omega),one_mul,show ((l:ℤ)+1).natAbs-1 = l by omega]
theorem Th_neg (l n : ℕ) : Th t (-((l:ℤ)+1)) n = (-1)^n*((qd t l n:ℝ)/2^104) := by
  unfold Th; rw [if_neg (by omega),if_pos (by omega),show (-((l:ℤ)+1)).natAbs-1 = l by omega]
theorem no_zero : no c 0 = c := by unfold no; omega
theorem no_pos (l : ℕ) : no c ((l:ℤ)+1) = c+(l+1) := by unfold no; omega
theorem no_neg {l : ℕ} (hl : l < 1361) (hc : 1361 ≤ c) : no c (-((l:ℤ)+1)) = c-(l+1) := by unfold no; omega

theorem get_row {l : ℕ} (hl : 1361 ≤ t.length) (h : l < 1361) : t.getD l 0 ∈ t := by
  rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
theorem mo_R {f : ℕ × ℕ → ℕ} (ht : ∀ r ∈ t, RowF r) (hl : 1361 ≤ t.length) {n : ℕ} (hn : n < 20) (v : ℝ) (P : ℕ → ℕ × ℕ) :
    mo f ((List.range 1361).map fun l => (cut20 (t.getD l 0),P l)) n v = ∑ l ∈ range 1361, (qd t l n:ℝ)/2^104*val (f (P l)) v := by
  unfold mo
  rw [List.map_map,list_sum_range]
  refine sum_congr rfl fun l hl' => ?_
  simp only [Function.comp_apply]
  rw [(cut20_ok (ht _ (get_row hl (mem_range.mp hl')))).2 n hn]; rfl
theorem wt_R (ht : ∀ r ∈ t, RowF r) (hl : 1361 ≤ t.length) {n : ℕ} (hn : n < 20) (P : ℕ → ℕ × ℕ) :
    wt ((List.range 1361).map fun l => (cut20 (t.getD l 0),P l)) n = ∑ l ∈ range 1361, qd t l n := by
  unfold wt
  rw [List.map_map,list_sum_rangeN]
  refine sum_congr rfl fun l hl' => ?_
  simp only [Function.comp_apply]
  rw [(cut20_ok (ht _ (get_row hl (mem_range.mp hl')))).2 n hn]; rfl
theorem take_map (hl : 1361 ≤ t.length) : t.take 1361 = (List.range 1361).map fun l => t.getD l 0 := by
  refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
  rw [List.getElem_take,List.getElem_map,List.getElem_range,List.getD_eq_getElem]
theorem zw_sum (hl : 1361 ≤ t.length) (n : ℕ) : zw t n = (if n = 0 then 2^104 else 0)+2*∑ l ∈ range 1361, qd t l n := by
  unfold zw; rw [take_map hl,List.map_map,list_sum_rangeN]; rfl
theorem prs_ok {f : ℕ × ℕ → ℕ} (ht : ∀ r ∈ t, RowF r) (hl : 1361 ≤ t.length) {P : ℕ → ℕ × ℕ} (hP : ∀ l < 1361, PN (f (P l))) :
    PrsOk f ((List.range 1361).map fun l => (cut20 (t.getD l 0),P l)) := by
  refine ⟨fun x hx => ?_,fun x hx => ?_,by simp⟩
  · obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hx
    exact (cut20_ok (ht _ (get_row hl (List.mem_range.mp hl')))).1
  · obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hx
    exact hP l (List.mem_range.mp hl')
/-- packed points near the centre -/
def PtOk (pt : ℕ → ℕ × ℕ) (c : ℕ) : Prop := ∀ k, c-1361 ≤ k → k ≤ c+1361 → PN (p1 (pt k)) ∧ PN (p2 (pt k))
theorem sums_ok {ke : ℕ} (ht : ∀ r ∈ t, RowF r) (hl : 1361 ≤ t.length) (hp : PtOk pt c) (hk : ∀ i < 10, Nat.land (ke >>> (6144*i)) Y1 = N0*zw t (2*i)) :
    SumsOk (Rl t pt c) (Ll t pt c) (p1 (pt c)) (p2 (pt c)) ke (zt t) where
  R1 := prs_ok ht hl fun l h => (hp _ (by omega) (by omega)).1
  L1 := prs_ok ht hl fun l h => (hp _ (by omega) (by omega)).1
  R2 := prs_ok ht hl fun l h => (hp _ (by omega) (by omega)).2
  L2 := prs_ok ht hl fun l h => (hp _ (by omega) (by omega)).2
  u0 := (hp _ (by omega) (by omega)).1
  u1 := (hp _ (by omega) (by omega)).2
  even := fun i hi => by
    have h₁ := wt_R ht hl (show 2*i < 20 by omega) fun l => pt (c+(l+1))
    have h₂ := wt_R ht hl (show 2*i < 20 by omega) fun l => pt (c-(l+1))
    have h₃ : (if 2*i = 0 then 2^104 else 0) = (if i = 0 then 2^104 else 0) := by
      by_cases h : i = 0
      · rw [if_pos h,if_pos (by omega)]
      · rw [if_neg h,if_neg (by omega)]
    have h₄ : zw t (2*i) = (if i = 0 then 2^104 else 0)+wt (Rl t pt c) (2*i)+wt (Ll t pt c) (2*i) := by
      unfold Rl Ll; rw [zw_sum hl,h₁,h₂,h₃,two_mul,add_assoc]
    exact (hk i hi).trans (congrArg (fun x => N0*x) h₄)
  odd := fun i hi => (wt_R ht hl (by omega) fun l => pt (c+(l+1))).trans (wt_R ht hl (by omega) fun l => pt (c-(l+1))).symm
  z := fun n hn => by
    unfold zt; split_ifs
    · exact zw_le ht hn
    · positivity

/-- **a moment is a sum over the window** -/
theorem tot_win {f : ℕ × ℕ → ℕ} (ht : ∀ r ∈ t, RowF r) (hl : 1361 ≤ t.length) (hc : 1361 ≤ c) {n : ℕ} (hn : n < 20) (v : ℝ) :
    tot f (f (pt c)) (Rl t pt c) (Ll t pt c) n v = ∑ j ∈ Win, Th t j n*val (f (pt (no c j))) v := by
  unfold tot Rl Ll
  rw [mo_R ht hl hn,mo_R ht hl hn,show (Win:Finset ℤ) = Icc (-((1361:ℕ):ℤ)) ((1361:ℕ):ℤ) from rfl,win_sum,Th_zero,no_zero,mul_sum]
  congr 1
  · split_ifs <;> simp
  congr 1
  · exact sum_congr rfl fun l _ => by rw [Th_pos,no_pos]
  · exact sum_congr rfl fun l h => by rw [Th_neg,no_neg (mem_range.mp h) hc]; ring
theorem zt_win (hl : 1361 ≤ t.length) (n : ℕ) : (zt t n:ℝ)/2^104 = ∑ j ∈ Win, Th t j n := by
  rw [show (Win:Finset ℤ) = Icc (-((1361:ℕ):ℤ)) ((1361:ℕ):ℤ) from rfl,win_sum,Th_zero,sum_congr rfl fun l _ => Th_pos l n,sum_congr rfl fun l _ => Th_neg l n,←mul_sum,←sum_div]
  unfold zt
  by_cases h : n%2 = 0
  · rw [if_pos h,zw_sum hl,(Nat.even_iff.mpr h).neg_one_pow]
    push_cast; split_ifs <;> field_simp <;> ring
  · rw [if_neg h,(Nat.odd_iff.mpr (by omega)).neg_one_pow,if_neg (by omega)]
    push_cast; ring

/-- centre, receiver minus centre, its packed square -/
noncomputable def yc (c : ℕ) : ℝ := ((c:ℝ)-8100)/135
noncomputable def be (B : ℕ → ℝ) (c : ℕ) (j : ℤ) : ℝ := B (no c j)-yc c
noncomputable def be2 (pt : ℕ → ℕ × ℕ) (B : ℕ → ℝ) (c : ℕ) (v : ℝ) (j : ℤ) : ℝ :=
  2^16/540^2*val (p2 (pt (no c j))) v-2*(yc c+60)*(B (no c j)+60)+(yc c+60)^2
variable {B : ℕ → ℝ} {v : ℝ}
theorem BX_win (ht : ∀ r ∈ t, RowF r) (hl : 1361 ≤ t.length) (hc : 1361 ≤ c) (hB : ∀ j ∈ Win, val (p1 (pt (no c j))) v = 540*(B (no c j)+60)) {n : ℕ} (hn : n < 20) :
    BX (Rl t pt c) (Ll t pt c) (p1 (pt c)) (4*c) (zt t) n v = ∑ j ∈ Win, Th t j n*be B c j := by
  unfold BX
  rw [tot_win ht hl hc hn,zt_win hl,sum_div,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [hB j hj]; unfold be yc; push_cast; ring
theorem DX_win (ht : ∀ r ∈ t, RowF r) (hl : 1361 ≤ t.length) (hc : 1361 ≤ c) (hB : ∀ j ∈ Win, val (p1 (pt (no c j))) v = 540*(B (no c j)+60)) {n : ℕ} (hn : n < 21) :
    DX (Rl t pt c) (Ll t pt c) (p1 (pt c)) (p2 (pt c)) (4*c) (zt t) n v = ∑ j ∈ Win, (if n = 20 then 0 else Th t j n*be2 pt B c v j) := by
  unfold DX
  by_cases h : n = 20
  · simp [h]
  simp only [if_neg h]
  rw [tot_win ht hl hc (by omega),tot_win ht hl hc (by omega),zt_win hl,sum_div,mul_sum,mul_sum,mul_sum,sum_div,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [hB j hj]; unfold be2 yc; push_cast; ring
theorem shR_win {F : ℤ → ℕ → ℝ} {A : ℕ → ℝ} (h : ∀ i < 21, A i = ∑ j ∈ Win, F j i) {n : ℕ} (hn : n < 21) (k : ℕ) : shR A n k = ∑ j ∈ Win, shR (F j) n k := by
  unfold shR; split_ifs
  · simp
  · exact h _ (by omega)
theorem FC_win {b d z : ℤ → ℕ → ℝ} {A D Z : ℕ → ℝ} (h₁ : ∀ i < 20, A i = ∑ j ∈ Win, b j i) (h₂ : ∀ i < 21, D i = ∑ j ∈ Win, d j i)
    (h₃ : ∀ i, Z i = ∑ j ∈ Win, z j i) {n : ℕ} (hn : n < 20) : FC A D Z n = ∑ j ∈ Win, FC (b j) (d j) (z j) n := by
  have a₁ : shR A n 2 = ∑ j ∈ Win, shR (b j) n 2 := by
    unfold shR; split_ifs
    · simp
    · exact h₁ _ (by omega)
  unfold FC
  rw [a₁,shR_win h₂ (by omega : n < 21) 1,shR_win (fun i _ => h₃ i) (by omega : n < 21) 1,shR_win (fun i _ => h₃ i) (by omega : n < 21) 3,h₁ n hn,h₂ (n+1) (by omega)]
  simp only [mul_sum]
  rw [←sum_add_distrib,←sum_add_distrib,←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib]
theorem PC_win {b d z : ℤ → ℕ → ℝ} {A D Z : ℕ → ℝ} (h₁ : ∀ i < 20, A i = ∑ j ∈ Win, b j i) (h₂ : ∀ i < 21, D i = ∑ j ∈ Win, d j i)
    (h₃ : ∀ i, Z i = ∑ j ∈ Win, z j i) {n : ℕ} (hn : n < 20) : PC A D Z n = ∑ j ∈ Win, PC (b j) (d j) (z j) n := by
  have a₁ : shR A n 1 = ∑ j ∈ Win, shR (b j) n 1 := by
    unfold shR; split_ifs
    · simp
    · exact h₁ _ (by omega)
  unfold PC
  rw [a₁,shR_win (fun i _ => h₃ i) (by omega : n < 21) 2,h₂ n (by omega)]
  simp only [mul_sum]
  rw [←sum_add_distrib,←sum_sub_distrib]
/-- **the row polynomials are sums over the window** -/
theorem rows_win (ht : ∀ r ∈ t, RowF r) (hl : 1361 ≤ t.length) (hc : 1361 ≤ c) (hB : ∀ j ∈ Win, val (p1 (pt (no c j))) v = 540*(B (no c j)+60)) (f₀ ξ : ℝ) :
    ∑ i ∈ range 20, FX (Rl t pt c) (Ll t pt c) (p1 (pt c)) (p2 (pt c)) (4*c) (zt t) i v*f₀*ξ^i = f₀*∑ j ∈ Win, fj (Th t j) (be B c j) (be2 pt B c v j) ξ ∧
    ∑ i ∈ range 20, PX (Rl t pt c) (Ll t pt c) (p1 (pt c)) (p2 (pt c)) (4*c) (zt t) i v*f₀*ξ^i = f₀*∑ j ∈ Win, pj (Th t j) (be B c j) (be2 pt B c v j) ξ := by
  unfold fj pj
  constructor
  · rw [sum_comm,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    unfold FX
    rw [FC_win (fun i hi => BX_win ht hl hc hB hi) (fun i hi => DX_win ht hl hc hB hi) (fun i => zt_win hl i) (mem_range.mp hi),←sum_mul]; ring
  · rw [sum_comm,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    unfold PX
    rw [PC_win (fun i hi => BX_win ht hl hc hB hi) (fun i hi => DX_win ht hl hc hB hi) (fun i => zt_win hl i) (mem_range.mp hi),←sum_mul]; ring

/-! ### The table -/
/-- same text as `PanPlan.TableOk` -/
def TabOk (rows : List ℕ) : Prop :=
  rows.length = 1601 ∧ ∀ l ≤ 1600, ∃ d : ℕ → ℕ, rows.getD l 0 = ∑ n ∈ Finset.range 24, d n*2^(256*n) ∧ (∀ n, d n ≤ 2^105) ∧
    ∑ n ∈ Finset.range 24, |(d n:ℝ)/2^104-Real.exp (-((l:ℝ)^2/36450))*((l:ℝ)/540)^n/n.factorial| ≤
      1e-23*Real.exp (-((l:ℝ)^2/36450)+(l:ℝ)/540)+3e-28
theorem tab_rowF {a : ℕ} (h : TabOk (a::t)) : 1361 ≤ t.length ∧ ∀ r ∈ t, RowF r := by
  have hl : t.length = 1600 := by have := h.1; rw [List.length_cons] at this; omega
  refine ⟨by omega,fun r hr => ?_⟩
  obtain ⟨l,hl',rfl⟩ := List.getElem_of_mem hr
  obtain ⟨d,h₁,h₂,-⟩ := h.2 (l+1) (by omega)
  refine ⟨d,?_,h₂⟩
  rw [←h₁,List.getD_cons_succ,List.getD_eq_getElem _ _ hl']
theorem tab_qd {a : ℕ} (h : TabOk (a::t)) {l : ℕ} (hl : l < 1361) {n : ℕ} (hn : n < 20) :
    |(qd t l n:ℝ)/2^104-Real.exp (-(((l+1:ℕ):ℝ)^2/36450))*(((l+1:ℕ):ℝ)/540)^n/n.factorial| ≤ 1e-23*Real.exp (-(((l+1:ℕ):ℝ)^2/36450)+((l+1:ℕ):ℝ)/540)+3e-28 := by
  obtain ⟨d,h₁,h₂,h₃⟩ := h.2 (l+1) (by omega)
  rw [List.getD_cons_succ] at h₁
  have e : qd t l n = d n := by unfold qd; exact rowF_dg h₁ h₂ (by omega)
  rw [e]
  exact (single_le_sum (f:=fun n => |(d n:ℝ)/2^104-Real.exp (-(((l+1:ℕ):ℝ)^2/36450))*(((l+1:ℕ):ℝ)/540)^n/n.factorial|) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))).trans h₃
theorem Th_near {a : ℕ} (h : TabOk (a::t)) {j : ℤ} (hj : j ∈ Win) {n : ℕ} (hn : n < 20) :
    |Th t j n-Real.exp (-(8*((j:ℝ)/135/4)^2))*(((j:ℝ)/135/4)^n/n.factorial)| ≤ 1e-23*Real.exp (-(8*(|(j:ℝ)/135|/4)^2)+ |(j:ℝ)/135|/4)+3e-28 := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · obtain ⟨l,rfl⟩ : ∃ l : ℕ, j = -((l:ℤ)+1) := ⟨(-j-1).toNat,by omega⟩
    have := tab_qd h (l:=l) (by omega) hn
    rw [Th_neg]
    have e : (((-((l:ℤ)+1):ℤ):ℝ)/135/4) = -(((l+1:ℕ):ℝ)/540) := by push_cast; ring
    have e' : |((-((l:ℤ)+1):ℤ):ℝ)/135|/4 = ((l+1:ℕ):ℝ)/540 := by
      have : ((-((l:ℤ)+1):ℤ):ℝ)/135 = -(((l+1:ℕ):ℝ)/135) := by push_cast; ring
      rw [this,abs_neg,abs_of_nonneg (by positivity)]; ring
    rw [e',e,neg_sq,neg_pow (((l+1:ℕ):ℝ)/540)]
    have k : (-1:ℝ)^n*((qd t l n:ℝ)/2^104)-Real.exp (-(8*(((l+1:ℕ):ℝ)/540)^2))*((-1)^n*(((l+1:ℕ):ℝ)/540)^n/n.factorial) =
      (-1)^n*((qd t l n:ℝ)/2^104-Real.exp (-(((l+1:ℕ):ℝ)^2/36450))*(((l+1:ℕ):ℝ)/540)^n/n.factorial) := by
      rw [show 8*(((l+1:ℕ):ℝ)/540)^2 = ((l+1:ℕ):ℝ)^2/36450 by ring]; ring
    rw [k,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,show 8*(((l+1:ℕ):ℝ)/540)^2 = ((l+1:ℕ):ℝ)^2/36450 by ring]
    exact this
  · rw [Th_zero]
    have : (if n = 0 then (1:ℝ) else 0)-Real.exp (-(8*(((0:ℤ):ℝ)/135/4)^2))*((((0:ℤ):ℝ)/135/4)^n/n.factorial) = 0 := by
      cases n <;> simp
    rw [this,abs_zero]; positivity
  · obtain ⟨l,rfl⟩ : ∃ l : ℕ, j = (l:ℤ)+1 := ⟨(j-1).toNat,by omega⟩
    have := tab_qd h (l:=l) (by omega) hn
    rw [Th_pos]
    have e : ((((l:ℤ)+1:ℤ):ℝ)/135/4) = ((l+1:ℕ):ℝ)/540 := by push_cast; ring
    have e' : |(((l:ℤ)+1:ℤ):ℝ)/135|/4 = ((l+1:ℕ):ℝ)/540 := by
      rw [abs_of_nonneg (by positivity)]; push_cast; ring
    rw [e',e,show 8*(((l+1:ℕ):ℝ)/540)^2 = ((l+1:ℕ):ℝ)^2/36450 by ring,←mul_div_assoc]
    exact this
theorem Jd_of {a : ℕ} (h : TabOk (a::t)) {j : ℤ} (hj : j ∈ Win) {β β2 : ℝ} (hb : |β| ≤ 110) (hb' : |(j:ℝ)/135| ≤ 7.5 → |β| ≤ 21.1) (hs : |β2-β^2| ≤ 1.36e-15) :
    Jd ((j:ℝ)/135) (Th t j) β β2 := by
  have h0 := abs_nonneg ((j:ℝ)/135)
  refine ⟨R.win_t hj,fun n hn => (Th_near h hj hn).trans ?_,fun hf n hn => (Th_near h hj hn).trans ?_,hb,hb',hs⟩
  · have e₁ : Real.exp (-(8*(|(j:ℝ)/135|/4)^2)+ |(j:ℝ)/135|/4) ≤ 1.04 := by
      refine (Real.exp_le_exp.mpr (show _ ≤ (1/32:ℝ) by nlinarith [sq_nonneg (|(j:ℝ)/135|-1/4)])).trans ?_
      have := Real.exp_bound' (x:=1/32) (by norm_num) (by norm_num) (n:=2) (by norm_num)
      norm_num [sum_range_succ,Nat.factorial] at this ⊢; linarith
    refine (add_le_add_left (mul_le_mul_of_nonneg_left e₁ (by norm_num)) _).trans (by norm_num)
  · have e₁ : Real.exp (-(8*(|(j:ℝ)/135|/4)^2)+ |(j:ℝ)/135|/4) ≤ 1e-6 := by
      refine (Real.exp_le_exp.mpr (show _ ≤ (-((26:ℕ):ℝ):ℝ) by push_cast; nlinarith)).trans ((R.exp_high 26).trans (by norm_num))
    refine (add_le_add_left (mul_le_mul_of_nonneg_left e₁ (by norm_num)) _).trans (by norm_num)
end PanD
