/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.B1

@[expose] public section

/-! Lane B, part 2: the digits of one cell, `right`, `left`, `cellD`. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace Pan
open Finset Polynomial

theorem prodD_two (s h₀ h₁ x₀ x₁ x₂ : ℕ) (H A : List ℕ) (a b c d : ℕ) (k : ℕ → ℕ → ℕ → ℕ → K4) :
    prodD s (h₀::h₁::H) (x₀::x₁::x₂::A) a b c d k =
      prodD s H (x₂::A) (a+h₀*dg x₀ s) (b+h₁*dg x₁ s) (c+h₀*dg x₁ s) (d+h₁*dg x₂ s) k := rfl
theorem prodD_ok (s : ℕ) (k : ℕ → ℕ → ℕ → ℕ → K4) (m : ℕ) : ∀ (h x : ℕ → ℕ) (a b c d : ℕ), prodD s (tab (2*m) h) (tab (2*m+1) x) a b c d k =
    k (a+∑ i ∈ Finset.range m, h (2*i)*dg (x (2*i)) s) (b+∑ i ∈ Finset.range m, h (2*i+1)*dg (x (2*i+1)) s)
      (c+∑ i ∈ Finset.range m, h (2*i)*dg (x (2*i+1)) s) (d+∑ i ∈ Finset.range m, h (2*i+1)*dg (x (2*i+2)) s) := by
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro h x a b c d
    rw [show 2*(m+1) = 2*m+1+1 by ring,tab_succ,tab_succ,tab_succ,tab_succ (2*m+1),tab_succ (2*m),prodD_two]
    have e := tab_succ (2*m) (fun k => x (k+1+1))
    rw [←e,ih]
    simp only [sum_range_succ' _ m]
    congr 1 <;> (simp only [mul_add,mul_zero,mul_one,zero_add,add_assoc]; ring_nf)
theorem altN_ok (k : ℕ → ℕ → List K4) (m : ℕ) : ∀ (h : ℕ → ℕ) (a b : ℕ), altN (tab (2*m) h) a b k =
    k (a+∑ i ∈ Finset.range m, h (2*i)) (b+∑ i ∈ Finset.range m, h (2*i+1)) := by
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro h a b
    rw [show 2*(m+1) = 2*m+1+1 by ring,tab_succ,tab_succ]
    refine (ih (fun k => h (k+1+1)) (a+h 0) (b+h (0+1))).trans ?_
    simp only [sum_range_succ' _ m]
    congr 1 <;> (simp only [mul_add,mul_zero,mul_one,zero_add,add_assoc]; ring_nf)
theorem each_tab (f : ℕ → K4) : each f = tab 24 fun k => f (256*k) := rfl

theorem pf_smul {w : ℕ} (n : ℕ) (f : ℕ → ℕ) (c : ℕ) : pf w n f*c = pf w n (fun l => f l*c) := by
  rw [mul_comm,←pf_mul]; exact pf_congr fun _ _ => mul_comm _ _
theorem pf_sums {w : ℕ} (n m : ℕ) (f : ℕ → ℕ → ℕ) : ∑ i ∈ Finset.range m, pf w n (f i) = pf w n (fun l => ∑ i ∈ Finset.range m, f i l) := by
  induction m with
  | zero => simp only [Finset.range_zero,sum_empty]; exact (pf_zero fun _ _ => rfl).symm
  | succ m ih => simp only [sum_range_succ]; rw [ih,pf_add]

/-- one digit of a packed polynomial -/
theorem dg_eq {U : ℕ} {p : ℤ[X]} (h : Pol U p) {k : ℕ} (hk : k < 24) : ((dg U (256*k):ℕ):ℤ) = p.coeff k+2^124 ∧ dg U (256*k) < 2^125 := by
  have e : U = pf 256 24 (fun k => (p.coeff k+((2^124:ℕ):ℤ)).toNat) := by
    have h₁ := pk_eq (n:=24) (by norm_num) h.deg (b:=fun _ => 2^124) (fun k _ => by push_cast; linarith [h.lo k])
    rw [←N0_eq,←h.eq] at h₁
    exact_mod_cast h₁.symm
  have hb : ∀ k, (p.coeff k+((2^124:ℕ):ℤ)).toNat < 2^125 := fun k => by
    have h₁ := h.lo k; have h₂ := h.hi k
    rw [Int.toNat_lt (by push_cast; linarith)]; push_cast; linarith
  have e₂ : dg U (256*k) = (p.coeff k+((2^124:ℕ):ℤ)).toNat := by
    show (U>>>(256*k))&&&(2^256-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,e,pf_digit (fun k _ => (hb k).trans (by norm_num)),if_pos hk]
  refine ⟨?_,e₂ ▸ hb k⟩
  rw [e₂,Int.toNat_of_nonneg (by push_cast; linarith [h.lo k])]; push_cast; rfl

/-! ### Columns of the table times digits of the moments -/
section
variable {t : ℕ → ℕ → ℕ} {x : ℕ → ℕ} {P : ℕ → ℤ[X]}
/-- even and odd part of `∑ t_n P_{n+q}` at the digit `k` -/
def evS (t : ℕ → ℕ → ℕ) (P : ℕ → ℤ[X]) (q k l : ℕ) : ℤ := ∑ i ∈ Finset.range 10, (t l (2*i):ℤ)*(P (2*i+q)).coeff k
def odS (t : ℕ → ℕ → ℕ) (P : ℕ → ℤ[X]) (q k l : ℕ) : ℤ := ∑ i ∈ Finset.range 10, (t l (2*i+1):ℤ)*(P (2*i+1+q)).coeff k

theorem col_sum (g : ℕ → ℕ) (c : ℕ → ℕ) : (∑ i ∈ Finset.range 10, pf 256 1601 (fun l => t l (g i))*c i) =
    pf 256 1601 (fun l => ∑ i ∈ Finset.range 10, t l (g i)*c i) := by simp only [pf_smul,pf_sums]
theorem ten_le {f : ℕ → ℕ} {B : ℕ} (h : ∀ i < 10, f i ≤ B) : ∑ i ∈ Finset.range 10, f i ≤ 10*B :=
  (sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)).trans (by simp)
theorem ten_cast (hx : ∀ n < 21, Pol (x n) (P n)) {k : ℕ} (hk : k < 24) (l : ℕ) (g h : ℕ → ℕ) (hh : ∀ i < 10, h i < 21) :
    ((∑ i ∈ Finset.range 10, t l (g i)*dg (x (h i)) (256*k):ℕ):ℤ) = ∑ i ∈ Finset.range 10, (t l (g i):ℤ)*(P (h i)).coeff k+
      ((∑ i ∈ Finset.range 10, t l (g i):ℕ):ℤ)*2^124 := by
  push_cast
  rw [sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [(dg_eq (hx _ (hh i (Finset.mem_range.mp hi))) hk).1]; ring

theorem right_eq (c4 w : ℕ) (h x : ℕ → ℕ) (s : ℕ) : right c4 w (tab 20 h) (tab 21 x) s =
    ⟨(∑ i ∈ Finset.range 10, h (2*i)*dg (x (2*i)) s)+∑ i ∈ Finset.range 10, h (2*i+1)*dg (x (2*i+1)) s,w,
      ((∑ i ∈ Finset.range 10, h (2*i)*dg (x (2*i)) s)+∑ i ∈ Finset.range 10, h (2*i+1)*dg (x (2*i+1)) s)*c4+
        ((∑ i ∈ Finset.range 10, h (2*i)*dg (x (2*i+1)) s)+∑ i ∈ Finset.range 10, h (2*i+1)*dg (x (2*i+2)) s)*135,w*(c4+135)⟩ := by
  have := prodD_ok s (fun te tt xe xo => ⟨Nat.add te tt,w,Nat.add (Nat.mul (Nat.add te tt) c4) (Nat.mul (Nat.add xe xo) 135),Nat.mul w (Nat.add c4 135)⟩) 10 h x 0 0 0 0
  simp only [zero_add] at this
  exact this

attribute [local irreducible] pf
theorem dig_le (ht : ∀ l n, t l n ≤ 2^105) (hx : ∀ n < 21, Pol (x n) (P n)) {k : ℕ} (hk : k < 24) (l : ℕ) (g h : ℕ → ℕ) (hh : ∀ i < 10, h i < 21) :
    ∑ i ∈ Finset.range 10, t l (g i)*dg (x (h i)) (256*k) ≤ 10*(2^105*2^125) :=
  ten_le fun i hi => Nat.mul_le_mul (ht l _) (dg_eq (hx _ (hh i hi)) hk).2.le
theorem h0 : ∀ i < 10, (fun i => 2*i) i < 21 := by intro i hi; beta_reduce; omega
theorem h1 : ∀ i < 10, (fun i => 2*i+1) i < 21 := by intro i hi; beta_reduce; omega
theorem h2 : ∀ i < 10, (fun i => 2*i+2) i < 21 := by intro i hi; beta_reduce; omega
/-- right side -/
theorem right_ok (ht : ∀ l n, t l n ≤ 2^105) (hx : ∀ n < 21, Pol (x n) (P n)) {c : ℕ} (hc : c ≤ 14200) {w : ℕ}
    (hw : w = pf 256 1601 (fun l => (∑ i ∈ Finset.range 10, t l (2*i))*2^124+(∑ i ∈ Finset.range 10, t l (2*i+1))*2^124)) :
    Dif (tab 24 fun k => right (4*c) w (tab 20 fun n => pf 256 1601 (fun l => t l n)) (tab 21 x) (256*k)) tpK tnK (fun k l => evS t P 0 k l+odS t P 0 k l) ∧
    Dif (tab 24 fun k => right (4*c) w (tab 20 fun n => pf 256 1601 (fun l => t l n)) (tab 21 x) (256*k)) npK nnK
      (fun k l => 4*c*(evS t P 0 k l+odS t P 0 k l)+135*(evS t P 1 k l+odS t P 1 k l)) := by
  have ht₁ : ∀ l (g : ℕ → ℕ), ∑ i ∈ Finset.range 10, t l (g i) ≤ 10*2^105 := fun l g => ten_le fun i _ => ht l (g i)
  constructor
  · refine Or.inr ⟨_,rfl,fun k hk => ⟨fun l => (∑ i ∈ Finset.range 10, t l (2*i)*dg (x (2*i)) (256*k))+∑ i ∈ Finset.range 10, t l (2*i+1)*dg (x (2*i+1)) (256*k),
      fun l => (∑ i ∈ Finset.range 10, t l (2*i))*2^124+(∑ i ∈ Finset.range 10, t l (2*i+1))*2^124,
      fun l _ => ⟨?_,?_,?_⟩,?_,?_⟩⟩
    rotate_right 2
    · rw [right_eq,tpK]; (try dsimp only); rw [pf_add]; simp only [col_sum]
    · rw [right_eq,tnK]; (try dsimp only); exact hw
    · exact lt_of_le_of_lt (add_le_add (dig_le ht hx hk l _ _ h0) (dig_le ht hx hk l _ _ h1)) (by norm_num)
    · exact lt_of_le_of_lt (add_le_add (Nat.mul_le_mul_right _ (ht₁ l _)) (Nat.mul_le_mul_right _ (ht₁ l _))) (by norm_num)
    · have e₁ := ten_cast (t:=t) hx hk l (fun i => 2*i) _ h0
      have e₂ := ten_cast (t:=t) hx hk l (fun i => 2*i+1) _ h1
      beta_reduce at e₁ e₂ ⊢
      simp only [evS,odS,add_zero]; push_cast at e₁ e₂ ⊢
      linear_combination e₁+e₂
  · refine Or.inr ⟨_,rfl,fun k hk => ⟨fun l => ((∑ i ∈ Finset.range 10, t l (2*i)*dg (x (2*i)) (256*k))+∑ i ∈ Finset.range 10, t l (2*i+1)*dg (x (2*i+1)) (256*k))*(4*c)+
        ((∑ i ∈ Finset.range 10, t l (2*i)*dg (x (2*i+1)) (256*k))+∑ i ∈ Finset.range 10, t l (2*i+1)*dg (x (2*i+2)) (256*k))*135,
      fun l => ((∑ i ∈ Finset.range 10, t l (2*i))*2^124+(∑ i ∈ Finset.range 10, t l (2*i+1))*2^124)*(4*c+135),
      fun l _ => ⟨?_,?_,?_⟩,?_,?_⟩⟩
    rotate_right 2
    · rw [right_eq,npK]; (try dsimp only); rw [pf_add,←pf_smul,←pf_smul,pf_add,pf_add]; simp only [col_sum]
    · rw [right_eq,nnK]; (try dsimp only); rw [←pf_smul,←hw]
    · exact lt_of_le_of_lt (add_le_add (Nat.mul_le_mul (add_le_add (dig_le ht hx hk l _ _ h0) (dig_le ht hx hk l _ _ h1)) (Nat.mul_le_mul_left 4 hc))
        (Nat.mul_le_mul_right 135 (add_le_add (dig_le ht hx hk l _ _ h1) (dig_le ht hx hk l _ _ h2)))) (by norm_num)
    · exact lt_of_le_of_lt (Nat.mul_le_mul (add_le_add (Nat.mul_le_mul_right _ (ht₁ l _)) (Nat.mul_le_mul_right _ (ht₁ l _)))
        (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hc) 135)) (by norm_num)
    · have e₁ := ten_cast (t:=t) hx hk l (fun i => 2*i) _ h0
      have e₂ := ten_cast (t:=t) hx hk l (fun i => 2*i+1) _ h1
      have e₃ := ten_cast (t:=t) hx hk l (fun i => 2*i) _ h1
      have e₄ := ten_cast (t:=t) hx hk l (fun i => 2*i+1) _ h2
      beta_reduce at e₁ e₂ e₃ e₄ ⊢
      have n₂ : ∀ i, 2*i+1+1 = 2*i+2 := fun _ => rfl
      simp only [evS,odS,add_zero,n₂]; push_cast at e₁ e₂ e₃ e₄ ⊢
      linear_combination 4*(c:ℤ)*(e₁+e₂)+135*(e₃+e₄)

theorem left_eq (c4 we wo : ℕ) (h x : ℕ → ℕ) (s : ℕ) : left c4 we wo (tab 20 h) (tab 21 x) s =
    ⟨(∑ i ∈ Finset.range 10, h (2*i)*dg (x (2*i)) s)+(wo+Nat.shiftLeft 1 409828),
      (∑ i ∈ Finset.range 10, h (2*i+1)*dg (x (2*i+1)) s)+(we+Nat.shiftLeft (dg (x 0) s) 409704),
      ((∑ i ∈ Finset.range 10, h (2*i)*dg (x (2*i)) s)+(wo+Nat.shiftLeft 1 409828))*c4+
        ((∑ i ∈ Finset.range 10, h (2*i)*dg (x (2*i+1)) s)+(wo+Nat.shiftLeft 1 409828))*135,
      ((∑ i ∈ Finset.range 10, h (2*i+1)*dg (x (2*i+1)) s)+(we+Nat.shiftLeft (dg (x 0) s) 409704))*c4+
        ((∑ i ∈ Finset.range 10, h (2*i+1)*dg (x (2*i+2)) s)+(we+Nat.shiftLeft (dg (x 1) s) 409704))*135⟩ := by
  have := prodD_ok s (fun te tt xe xo => (fun lp lm => (⟨lp,lm,Nat.add (Nat.mul lp c4) (Nat.mul (Nat.add xe (Nat.add wo (Nat.shiftLeft 1 409828))) 135),
        Nat.add (Nat.mul lm c4) (Nat.mul (Nat.add xo (Nat.add we (Nat.shiftLeft (dg (x 1) s) 409704))) 135)⟩ : K4))
      (Nat.add te (Nat.add wo (Nat.shiftLeft 1 409828))) (Nat.add tt (Nat.add we (Nat.shiftLeft (dg (x 0) s) 409704)))) 10 h x 0 0 0 0
  simp only [zero_add] at this
  exact this
theorem top_eq {w : ℕ} (M b : ℕ) : pf w (M+1) (fun l => if l = M then b else 0) = b*2^(w*M) := by
  rw [pf_sum,sum_range_succ,if_pos rfl,sum_eq_zero,zero_add]
  intro k hk
  rw [if_neg (Finset.mem_range.mp hk).ne,zero_mul]
theorem top_sh (a r : ℕ) : Nat.shiftLeft a (256*1600+r) = pf 256 1601 (fun l => if l = 1600 then a*2^r else 0) := by
  rw [show Nat.shiftLeft a (256*1600+r) = a<<<(256*1600+r) from rfl,Nat.shiftLeft_eq,top_eq (w:=256) 1600,pow_add,mul_comm (2^(256*1600)),mul_assoc]
theorem top_one : Nat.shiftLeft 1 409828 = pf 256 1601 (fun l => if l = 1600 then 1*2^228 else 0) := top_sh 1 228
theorem top_dg (a : ℕ) : Nat.shiftLeft a 409704 = pf 256 1601 (fun l => if l = 1600 then a*2^104 else 0) := top_sh a 104

/-- the slot 1600 of a left side is taken away -/
def mid (P : ℕ → ℤ[X]) (q k l : ℕ) : ℤ := if l = 1600 then 2^104*(P q).coeff k else 0
/-- left side -/
theorem left_ok (ht : ∀ l n, t l n ≤ 2^105) (hx : ∀ n < 21, Pol (x n) (P n)) {c : ℕ} (hc : c ≤ 14200) {we wo : ℕ}
    (he : we = pf 256 1601 (fun l => (∑ i ∈ Finset.range 10, t l (2*i))*2^124)) (ho : wo = pf 256 1601 (fun l => (∑ i ∈ Finset.range 10, t l (2*i+1))*2^124)) :
    Dif (tab 24 fun k => left (4*c) we wo (tab 20 fun n => pf 256 1601 (fun l => t l n)) (tab 21 x) (256*k)) tpK tnK
      (fun k l => evS t P 0 k l-odS t P 0 k l-mid P 0 k l) ∧
    Dif (tab 24 fun k => left (4*c) we wo (tab 20 fun n => pf 256 1601 (fun l => t l n)) (tab 21 x) (256*k)) npK nnK
      (fun k l => 4*c*(evS t P 0 k l-odS t P 0 k l-mid P 0 k l)+135*(evS t P 1 k l-odS t P 1 k l-mid P 1 k l)) := by
  have ht₁ : ∀ l (g : ℕ → ℕ), ∑ i ∈ Finset.range 10, t l (g i) ≤ 10*2^105 := fun l g => ten_le fun i _ => ht l (g i)
  have hi₁ : ∀ l : ℕ, (if l = 1600 then 1*2^228 else 0) ≤ 2^229 := fun l => by split_ifs <;> norm_num
  have hi₂ : ∀ k < 24, ∀ n < 21, ∀ l : ℕ, (if l = 1600 then dg (x n) (256*k)*2^104 else 0) ≤ 2^229 := fun k hk n hn l => by
    split_ifs
    · exact (Nat.mul_le_mul_right _ (dg_eq (hx n hn) hk).2.le).trans (by norm_num)
    · positivity
  constructor
  · refine Or.inr ⟨_,rfl,fun k hk => ⟨fun l => (∑ i ∈ Finset.range 10, t l (2*i)*dg (x (2*i)) (256*k))+((∑ i ∈ Finset.range 10, t l (2*i+1))*2^124+if l = 1600 then 1*2^228 else 0),
      fun l => (∑ i ∈ Finset.range 10, t l (2*i+1)*dg (x (2*i+1)) (256*k))+((∑ i ∈ Finset.range 10, t l (2*i))*2^124+if l = 1600 then dg (x 0) (256*k)*2^104 else 0),
      fun l _ => ⟨?_,?_,?_⟩,?_,?_⟩⟩
    rotate_right 2
    · rw [left_eq,tpK]; (try dsimp only); rw [pf_add,pf_add,←ho,←top_one]; simp only [col_sum]
    · rw [left_eq,tnK]; (try dsimp only); rw [pf_add,pf_add,←he,←top_dg]; simp only [col_sum]
    · exact lt_of_le_of_lt (add_le_add (dig_le ht hx hk l _ _ h0) (add_le_add (Nat.mul_le_mul_right _ (ht₁ l _)) (hi₁ l))) (by norm_num)
    · exact lt_of_le_of_lt (add_le_add (dig_le ht hx hk l _ _ h1) (add_le_add (Nat.mul_le_mul_right _ (ht₁ l _)) (hi₂ k hk 0 (by norm_num) l))) (by norm_num)
    · have e₁ := ten_cast (t:=t) hx hk l (fun i => 2*i) _ h0
      have e₂ := ten_cast (t:=t) hx hk l (fun i => 2*i+1) _ h1
      have e₃ := (dg_eq (hx 0 (by norm_num)) hk).1
      beta_reduce at e₁ e₂ ⊢
      simp only [evS,odS,mid,add_zero]
      split_ifs
      · push_cast at e₁ e₂ ⊢; linear_combination e₁-e₂-2^104*e₃
      · push_cast at e₁ e₂ ⊢; linear_combination e₁-e₂
  · refine Or.inr ⟨_,rfl,fun k hk => ⟨fun l => ((∑ i ∈ Finset.range 10, t l (2*i)*dg (x (2*i)) (256*k))+((∑ i ∈ Finset.range 10, t l (2*i+1))*2^124+if l = 1600 then 1*2^228 else 0))*(4*c)+
        ((∑ i ∈ Finset.range 10, t l (2*i)*dg (x (2*i+1)) (256*k))+((∑ i ∈ Finset.range 10, t l (2*i+1))*2^124+if l = 1600 then 1*2^228 else 0))*135,
      fun l => ((∑ i ∈ Finset.range 10, t l (2*i+1)*dg (x (2*i+1)) (256*k))+((∑ i ∈ Finset.range 10, t l (2*i))*2^124+if l = 1600 then dg (x 0) (256*k)*2^104 else 0))*(4*c)+
        ((∑ i ∈ Finset.range 10, t l (2*i+1)*dg (x (2*i+2)) (256*k))+((∑ i ∈ Finset.range 10, t l (2*i))*2^124+if l = 1600 then dg (x 1) (256*k)*2^104 else 0))*135,
      fun l _ => ⟨?_,?_,?_⟩,?_,?_⟩⟩
    rotate_right 2
    · rw [left_eq,npK]; (try dsimp only); rw [pf_add,←pf_smul,←pf_smul,pf_add,pf_add,pf_add,pf_add,←ho,←top_one]; simp only [col_sum]
    · rw [left_eq,nnK]; (try dsimp only); rw [pf_add,←pf_smul,←pf_smul,pf_add,pf_add,pf_add,pf_add,←he,←top_dg,←top_dg]; simp only [col_sum]
    · exact lt_of_le_of_lt (add_le_add (Nat.mul_le_mul (add_le_add (dig_le ht hx hk l _ _ h0) (add_le_add (Nat.mul_le_mul_right _ (ht₁ l _)) (hi₁ l))) (Nat.mul_le_mul_left 4 hc))
        (Nat.mul_le_mul_right 135 (add_le_add (dig_le ht hx hk l _ _ h1) (add_le_add (Nat.mul_le_mul_right _ (ht₁ l _)) (hi₁ l))))) (by norm_num)
    · exact lt_of_le_of_lt (add_le_add (Nat.mul_le_mul (add_le_add (dig_le ht hx hk l _ _ h1) (add_le_add (Nat.mul_le_mul_right _ (ht₁ l _)) (hi₂ k hk 0 (by norm_num) l))) (Nat.mul_le_mul_left 4 hc))
        (Nat.mul_le_mul_right 135 (add_le_add (dig_le ht hx hk l _ _ h2) (add_le_add (Nat.mul_le_mul_right _ (ht₁ l _)) (hi₂ k hk 1 (by norm_num) l))))) (by norm_num)
    · have e₁ := ten_cast (t:=t) hx hk l (fun i => 2*i) _ h0
      have e₂ := ten_cast (t:=t) hx hk l (fun i => 2*i+1) _ h1
      have e₃ := ten_cast (t:=t) hx hk l (fun i => 2*i) _ h1
      have e₄ := ten_cast (t:=t) hx hk l (fun i => 2*i+1) _ h2
      have e₅ := (dg_eq (hx 0 (by norm_num)) hk).1
      have e₆ := (dg_eq (hx 1 (by norm_num)) hk).1
      beta_reduce at e₁ e₂ e₃ e₄ ⊢
      have n₂ : ∀ i, 2*i+1+1 = 2*i+2 := fun _ => rfl
      simp only [evS,odS,mid,add_zero,n₂]
      split_ifs
      · push_cast at e₁ e₂ e₃ e₄ ⊢; linear_combination 4*(c:ℤ)*(e₁-e₂-2^104*e₅)+135*(e₃-e₄-2^104*e₆)
      · push_cast at e₁ e₂ e₃ e₄ ⊢; linear_combination 4*(c:ℤ)*(e₁-e₂)+135*(e₃-e₄)
end
end Pan
