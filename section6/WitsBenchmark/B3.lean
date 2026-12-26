/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.B2
public import WitsBenchmark.PL1

@[expose] public section

/-! Lane B, part 3: the values of the digits of a block at a mesh point. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace Pan
open Finset Polynomial

/-! ### `cellD` -/
theorem dropL_eq {α : Type} (n : ℕ) : ∀ l : List α, dropL n l = l.drop n := by
  induction n with
  | zero => intro l; rfl
  | succ n ih => intro l; cases l with
    | nil => rfl
    | cons a l => exact ih l
theorem nthD_eq {α : Type} (z : α) (n : ℕ) : ∀ l : List α, nthD z l n = l.getD n z := by
  induction n with
  | zero => intro l; cases l <;> rfl
  | succ n ih => intro l; cases l with
    | nil => rfl
    | cons a l => exact ih l
theorem cellD_low {rt : Bool} {H : List ℕ} {cd : List Cd} {As : List (List ℕ)} {n : ℕ} (hn : n < 2) (k : ℕ → ℕ → List K4 → St) :
    cellD rt H cd As n k = k 0 0 [] := by
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · rfl
  · rfl
theorem cellD_two (rt : Bool) (H : List ℕ) (cd : List Cd) (As : List (List ℕ)) (n : ℕ) (k : ℕ → ℕ → List K4 → St) :
    cellD rt H cd As (n+2) k = List.rec (motive := fun _ => St) (k 0 0 []) (fun d _ _ => Cd.rec (motive := fun _ => St) (fun c sh _ =>
      k c sh (altN H 0 0 fun e o => (fun we wo => gd rt (each (left (Nat.mul 4 c) we wo H (nthD [] As n)))
        (each (right (Nat.mul 4 c) (Nat.add we wo) H (nthD [] As n)))) (Nat.shiftLeft e 124) (Nat.shiftLeft o 124))) d) (dropL n cd) := rfl
theorem cellD_high {rt : Bool} {H : List ℕ} {cd : List Cd} {As : List (List ℕ)} {n : ℕ} (hn : cd.length ≤ n) (k : ℕ → ℕ → List K4 → St) :
    cellD rt H cd As (n+2) k = k 0 0 [] := by
  rw [cellD_two,dropL_eq,List.drop_eq_nil_of_le hn]
theorem cellD_mid {rt : Bool} {h : ℕ → ℕ} {cd : List Cd} {As : List (List ℕ)} {n : ℕ} {d : Cd} (hd : cd[n]? = some d) (k : ℕ → ℕ → List K4 → St) :
    cellD rt (tab 20 h) cd As (n+2) k = k d.c d.sh (gd rt
      (tab 24 fun k => left (4*d.c) ((∑ i ∈ Finset.range 10, h (2*i))<<<124) ((∑ i ∈ Finset.range 10, h (2*i+1))<<<124) (tab 20 h) (As.getD n []) (256*k))
      (tab 24 fun k => right (4*d.c) ((∑ i ∈ Finset.range 10, h (2*i))<<<124+(∑ i ∈ Finset.range 10, h (2*i+1))<<<124) (tab 20 h) (As.getD n []) (256*k))) := by
  obtain ⟨hn,e⟩ := List.getElem?_eq_some_iff.mp hd
  rw [cellD_two,dropL_eq,List.drop_eq_getElem_cons hn,e]
  cases d
  (try dsimp only)
  rw [show (20:ℕ) = 2*10 from rfl,altN_ok]
  simp only [zero_add,nthD_eq,each_tab]
  rfl

/-! ### Table columns -/
attribute [local irreducible] pf
theorem bias_col (t : ℕ → ℕ → ℕ) (g : ℕ → ℕ) : (∑ i ∈ Finset.range 10, pf 256 1601 (fun l => t l (g i)))<<<124 =
    pf 256 1601 (fun l => (∑ i ∈ Finset.range 10, t l (g i))*2^124) := by
  rw [Nat.shiftLeft_eq,pf_sums,pf_smul]

/-- even and odd terms -/
theorem sum_two {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) : ∑ k ∈ Finset.range (2*n), f k = ∑ i ∈ Finset.range n, f (2*i)+∑ i ∈ Finset.range n, f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring,sum_range_succ,sum_range_succ,ih,sum_range_succ _ n,sum_range_succ (fun i => f (2*i+1)) n]
    abel
/-- digit `k` of `∑ (±1)^n t_n P_{n+q}` -/
def sgS (t : ℕ → ℕ → ℕ) (P : ℕ → ℤ[X]) (s : ℤ) (q k l : ℕ) : ℤ := ∑ n ∈ Finset.range 20, s^n*(t l n:ℤ)*(P (n+q)).coeff k
theorem ev_add (t : ℕ → ℕ → ℕ) (P : ℕ → ℤ[X]) (q k l : ℕ) : evS t P q k l+odS t P q k l = sgS t P 1 q k l := by
  rw [sgS,show 20 = 2*10 from rfl,sum_two,evS,odS]
  simp
theorem ev_sub (t : ℕ → ℕ → ℕ) (P : ℕ → ℤ[X]) (q k l : ℕ) : evS t P q k l-odS t P q k l = sgS t P (-1) q k l := by
  rw [sgS,show 20 = 2*10 from rfl,sum_two,evS,odS,sub_eq_add_neg,←sum_neg_distrib]
  simp [pow_succ,pow_mul]

/-- distance and side of a mesh point -/
def dis (c k : ℕ) : ℕ := k-c+(c-k)
def sg (c k : ℕ) : ℤ := if c ≤ k then 1 else -1
/-- the sums of a cell at the mesh point `k`: order `n` with the moment `n+q` -/
def Tc (t : ℕ → ℕ → ℕ) (P : ℕ → ℤ[X]) (c k q : ℕ) (v : ℝ) : ℝ :=
  if dis c k ≤ 1600 then ∑ n ∈ Finset.range 20, (sg c k:ℝ)^n*t (dis c k) n*aeval v (P (n+q)) else 0

theorem digits_val {t : ℕ → ℕ → ℕ} {P : ℕ → ℤ[X]} (hP : ∀ n < 21, ∀ k, 24 ≤ k → (P n).coeff k = 0) (s : ℤ) {q : ℕ} (hq : q ≤ 1) (l : ℕ) (v : ℝ) :
    ∑ k ∈ Finset.range 24, (sgS t P s q k l:ℝ)*v^k = ∑ n ∈ Finset.range 20, (s:ℝ)^n*t l n*aeval v (P (n+q)) := by
  have e : ∀ n ∈ Finset.range 20, (s:ℝ)^n*t l n*aeval v (P (n+q)) = ∑ k ∈ Finset.range 24, (s:ℝ)^n*t l n*(((P (n+q)).coeff k:ℝ)*v^k) := fun n hn => by
    rw [aeval_eq (n:=24) (by norm_num) (hP _ (by have := Finset.mem_range.mp hn; omega)),mul_sum]
  rw [sum_congr rfl e,sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sgS]; push_cast; rw [sum_mul]
  exact sum_congr rfl fun n _ => by ring

variable {t : ℕ → ℕ → ℕ} {P : ℕ → ℤ[X]}
/-- the digits of a cell: right side in slot `l`, left side in slot `1600-l` -/
def rgT (t : ℕ → ℕ → ℕ) (P : ℕ → ℤ[X]) (k l : ℕ) : ℤ := sgS t P 1 0 k l
def rgN (t : ℕ → ℕ → ℕ) (P : ℕ → ℤ[X]) (c k l : ℕ) : ℤ := 4*c*sgS t P 1 0 k l+135*sgS t P 1 1 k l
def lfT (t : ℕ → ℕ → ℕ) (P : ℕ → ℤ[X]) (k l : ℕ) : ℤ := sgS (fun l => t (1600-l)) P (-1) 0 k l-mid P 0 k l
def lfN (t : ℕ → ℕ → ℕ) (P : ℕ → ℤ[X]) (c k l : ℕ) : ℤ :=
  4*c*(sgS (fun l => t (1600-l)) P (-1) 0 k l-mid P 0 k l)+135*(sgS (fun l => t (1600-l)) P (-1) 1 k l-mid P 1 k l)

theorem ext_val {f : ℕ → ℕ → ℤ} (l : ℕ) (v : ℝ) : ∑ k ∈ Finset.range 24, (ext (f k) l:ℝ)*v^k = if l < 1601 then ∑ k ∈ Finset.range 24, (f k l:ℝ)*v^k else 0 := by
  unfold ext; split_ifs <;> simp

theorem right_val (hP : ∀ n < 21, ∀ k, 24 ≤ k → (P n).coeff k = 0) {c k0 : ℕ} (hc : c ≤ k0) (j : ℕ) (v : ℝ) :
    ∑ k ∈ Finset.range 24, (ext (rgT t P k) (k0-c+j):ℝ)*v^k = Tc t P c (k0+j) 0 v ∧
    ∑ k ∈ Finset.range 24, (ext (rgN t P c k) (k0-c+j):ℝ)*v^k = 4*c*Tc t P c (k0+j) 0 v+135*Tc t P c (k0+j) 1 v := by
  have hd : dis c (k0+j) = k0-c+j := by unfold dis; omega
  have hs : sg c (k0+j) = 1 := if_pos (by omega)
  have h₀ := digits_val (t:=t) hP 1 (q:=0) (by norm_num) (k0-c+j) v
  have h₁ := digits_val (t:=t) hP 1 (q:=1) (by norm_num) (k0-c+j) v
  rw [ext_val,ext_val,Tc,Tc,hd,hs]
  by_cases hl : k0-c+j < 1601
  · rw [if_pos hl,if_pos hl,if_pos (by omega),if_pos (by omega),←h₀,←h₁]
    refine ⟨rfl,?_⟩
    rw [mul_sum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [rgN]; push_cast; ring
  · rw [if_neg hl,if_neg hl,if_neg (by omega),if_neg (by omega)]; simp

theorem left_val (hP : ∀ n < 21, ∀ k, 24 ≤ k → (P n).coeff k = 0) {c k0 j : ℕ} (hc : k0+j < c) (v : ℝ) :
    ∑ k ∈ Finset.range 24, (ext (lfT t P k) (idL c k0 j):ℝ)*v^k = Tc t P c (k0+j) 0 v ∧
    ∑ k ∈ Finset.range 24, (ext (lfN t P c k) (idL c k0 j):ℝ)*v^k = 4*c*Tc t P c (k0+j) 0 v+135*Tc t P c (k0+j) 1 v := by
  have hd : dis c (k0+j) = c-(k0+j) := by unfold dis; omega
  have hs : sg c (k0+j) = -1 := if_neg (by omega)
  rw [ext_val,ext_val,Tc,Tc,hd,hs]
  by_cases hl : c-(k0+j) ≤ 1600
  · have hi : idL c k0 j < 1600 ∧ 1600-idL c k0 j = c-(k0+j) := by unfold idL; split_ifs <;> omega
    have h₀ := digits_val (t:=t) hP (-1) (q:=0) (by norm_num) (c-(k0+j)) v
    have h₁ := digits_val (t:=t) hP (-1) (q:=1) (by norm_num) (c-(k0+j)) v
    have hm : ∀ q k, mid P q k (idL c k0 j) = 0 := fun q k => if_neg hi.1.ne
    have hg : ∀ q k, sgS (fun l => t (1600-l)) P (-1) q k (idL c k0 j) = sgS t P (-1) q k (c-(k0+j)) := fun q k => by simp only [sgS,hi.2]
    rw [if_pos (show idL c k0 j < 1601 by omega),if_pos (show idL c k0 j < 1601 by omega),if_pos hl,if_pos hl,←h₀,←h₁]
    constructor
    · exact sum_congr rfl fun k _ => by rw [lfT,hm,hg,sub_zero]
    · rw [mul_sum,mul_sum,←sum_add_distrib]
      exact sum_congr rfl fun k _ => by rw [lfN,hm,hm,hg,hg,sub_zero,sub_zero]; push_cast; ring
  · have hi : ¬idL c k0 j < 1601 := by unfold idL; split_ifs <;> omega
    rw [if_neg hi,if_neg hi,if_neg hl,if_neg hl]; simp
end Pan
end
