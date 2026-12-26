/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.B0

@[expose] public section

/-! Lane B, part 1: the columns of a block as signed digits, and the block as a walk. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace Pan
open Finset

theorem addK_tab (cut : ℕ → ℕ) (p q : K4 → ℕ) (n : ℕ) : ∀ (x : ℕ → K4) (u : ℕ → ℕ),
    addK cut p q (tab n x) (tab n u) = tab n (fun k => u k+cut (p (x k))-cut (q (x k))) := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro x u; rw [tab_succ,tab_succ,tab_succ,←ih]; rfl
theorem addK_nil (cut : ℕ → ℕ) (p q : K4 → ℕ) (U : List ℕ) : addK cut p q [] U = U := rfl

/-- `P` is empty, or 24 digits of a cell: the numbers `p, q` have 1601 slots, and the difference of the slots `l` is `α k l` -/
def Dif (P : List K4) (p q : K4 → ℕ) (α : ℕ → ℕ → ℤ) : Prop :=
  (P = [] ∧ ∀ k l, α k l = 0) ∨ ∃ x : ℕ → K4, P = tab 24 x ∧ ∀ k < 24, ∃ a b : ℕ → ℕ,
    (∀ l < 1601, a l < 2^256 ∧ b l < 2^256 ∧ (a l:ℤ)-b l = α k l) ∧ p (x k) = pf 256 1601 a ∧ q (x k) = pf 256 1601 b
/-- a cut: the slots `idx j`, `j < N`, times `2^s` -/
def CutOk (cut : ℕ → ℕ) (N s : ℕ) (idx : ℕ → ℕ) : Prop :=
  ∀ a : ℕ → ℕ, (∀ l < 1601, a l < 2^256) → cut (pf 256 1601 a) = 2^s*pf 256 N (fun j => if idx j < 1601 then a (idx j) else 0)
/-- value outside the slots is 0 -/
def ext (f : ℕ → ℤ) (l : ℕ) : ℤ := if l < 1601 then f l else 0

theorem pf_cast {w : ℕ} (n : ℕ) (f : ℕ → ℕ) : ((pf w n f:ℕ):ℤ) = ∑ k ∈ Finset.range n, (f k:ℤ)*2^(w*k) := by rw [pf_sum]; push_cast; rfl

theorem addK_ok {N s : ℕ} {cut : ℕ → ℕ} {idx : ℕ → ℕ} (hc : CutOk cut N s idx) {P : List K4} {p q : K4 → ℕ} {α : ℕ → ℕ → ℤ} (hP : Dif P p q α)
    {e : ℕ → ℕ → ℤ} {B₁ B₂ : ℤ} (he : ∀ k < 24, ∀ j < N, |e k j| ≤ B₁) (hα : ∀ k < 24, ∀ l < 1601, |2^s*α k l| ≤ B₂) (hB : B₁+B₂ ≤ 2^254) (h₀ : 0 ≤ B₂) :
    addK cut p q P (tab 24 fun k => pf 256 N fun j => (2^255+e k j).toNat) =
        tab 24 (fun k => pf 256 N fun j => (2^255+(e k j+2^s*ext (α k) (idx j))).toNat) ∧
      ∀ k < 24, ∀ j < N, |e k j+2^s*ext (α k) (idx j)| ≤ B₁+B₂ := by
  have hb : ∀ k < 24, ∀ j < N, |e k j+2^s*ext (α k) (idx j)| ≤ B₁+B₂ := by
    intro k hk j hj
    refine (abs_add_le _ _).trans (add_le_add (he k hk j hj) ?_)
    rw [ext]; split_ifs with h
    · exact hα k hk _ h
    · simpa using h₀
  refine ⟨?_,hb⟩
  rcases hP with ⟨rfl,h⟩ | ⟨x,rfl,h⟩
  · rw [addK_nil]
    refine tab_congr fun k _ => pf_congr fun j _ => ?_
    rw [ext]; simp [h]
  rw [addK_tab]
  refine tab_congr fun k hk => ?_
  obtain ⟨a,b,h₁,h₂,h₃⟩ := h k hk
  rw [h₂,h₃,hc a fun l hl => (h₁ l hl).1,hc b fun l hl => (h₁ l hl).2.1]
  have key : pf 256 N (fun j => (2^255+e k j).toNat)+2^s*pf 256 N (fun j => if idx j < 1601 then a (idx j) else 0) =
      pf 256 N (fun j => (2^255+(e k j+2^s*ext (α k) (idx j))).toNat)+2^s*pf 256 N (fun j => if idx j < 1601 then b (idx j) else 0) := by
    refine Nat.cast_injective (R:=ℤ) ?_
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    simp only [pf_cast,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    have b₁ := abs_le.mp (he k hk j hj)
    have b₂ := abs_le.mp (hb k hk j hj)
    rw [Int.toNat_of_nonneg (by linarith),Int.toNat_of_nonneg (by linarith),ext]
    split_ifs with hi
    · rw [←(h₁ _ hi).2.2]; push_cast; ring
    · push_cast; ring
  rw [key,Nat.add_sub_cancel]

/-! ### The two cuts -/
theorem ext_digit {a : ℕ → ℕ} (h : ∀ l < 1601, a l < 2^256) (l : ℕ) : pf 256 1601 a/2^(256*l)%2^256 = if l < 1601 then a l else 0 := pf_digit h l
theorem cut_right {N : ℕ} (k0 hm c sh : ℕ) : CutOk (cR (2^(256*N)-1) k0 hm c sh) N (hm-sh) (fun j => k0-c+j) := by
  intro a h
  have e : cR (2^(256*N)-1) k0 hm c sh (pf 256 1601 a) = ((pf 256 1601 a>>>(256*(k0-c)))&&&(2^(256*N)-1))<<<(hm-sh) := rfl
  rw [e,Nat.shiftLeft_eq,Nat.and_two_pow_sub_one_eq_mod,mod_digits,mul_comm]
  congr 1
  refine pf_congr fun j _ => ?_
  rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,←pow_add,←mul_add,ext_digit h]
/-- the slot of the left cut -/
def idL (c k0 j : ℕ) : ℕ := if c-k0 ≤ 1600 then 1600-(c-k0)+j else if j < c-k0-1600 then 1601 else j-(c-k0-1600)
theorem cut_left {N : ℕ} (k0 hm c sh : ℕ) : CutOk (cL (2^(256*N)-1) k0 hm c sh) N (hm-sh) (idL c k0) := by
  intro a h
  have e : cL (2^(256*N)-1) k0 hm c sh (pf 256 1601 a) = if Nat.ble (c-k0) 1600 then ((pf 256 1601 a>>>(256*(1600-(c-k0))))&&&(2^(256*N)-1))<<<(hm-sh)
      else ((pf 256 1601 a<<<(256*(c-k0-1600)))&&&(2^(256*N)-1))<<<(hm-sh) := gd_eq _ _ _
  rw [e]
  split_ifs with hc
  · have hc := Nat.le_of_ble_eq_true hc
    rw [Nat.shiftLeft_eq,Nat.and_two_pow_sub_one_eq_mod,mod_digits,mul_comm]
    congr 1
    refine pf_congr fun j _ => ?_
    rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,←pow_add,←mul_add,ext_digit h,idL,if_pos hc]
  · have hc : ¬c-k0 ≤ 1600 := fun h => hc (Nat.ble_eq_true_of_le h)
    rw [Nat.shiftLeft_eq _ (hm-sh),Nat.and_two_pow_sub_one_eq_mod,mod_digits,mul_comm]
    congr 1
    refine pf_congr fun j _ => ?_
    rw [idL,if_neg hc,Nat.shiftLeft_eq]
    set t := c-k0-1600
    by_cases hj : j < t
    · rw [if_pos hj,if_neg (by norm_num)]
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_lt hj
      rw [hr,show 256*(j+r+1) = 256*j+(256*r+256) by ring,pow_add,mul_left_comm,Nat.mul_div_cancel_left _ (by positivity),pow_add,←mul_assoc,Nat.mul_mod_left]
    · rw [if_neg hj]
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hj)
      rw [Nat.add_sub_cancel_left,mul_add,pow_add,mul_comm (2^(256*t)),Nat.mul_div_mul_right _ _ (by positivity),ext_digit h]

theorem same_tab (N : ℕ) : same 24 N = tab 24 fun _ => N := rfl
theorem blockD_eq (d k0 n hm t0 pc ps qc qs rc rs sc ss : ℕ) (P Q R S : List K4) (st : St) :
    blockD d ⟨k0,n,hm,t0⟩ pc ps P qc qs Q rc rs R sc ss S st =
      (fun z U => (fun col => walk hm t0 d n (Nat.shiftLeft 6144 d) (trans d (col tpK tnK)) (trans d (col npK nnK)) 0 0 st)
      (fun f g => addK (cR z k0 hm pc ps) f g P (addK (cR z k0 hm qc qs) f g Q (addK (cL z k0 hm rc rs) f g R (addK (cL z k0 hm sc ss) f g S U)))))
    (Nat.pred (Nat.shiftLeft 1 (Nat.shiftLeft 256 d))) (same 24 (rept d 256 (Nat.shiftLeft 1 255))) := rfl

/-- the signed digit `k` of slot `j` of a block -/
def dgs (k0 hm pc ps qc qs rc rs sc ss : ℕ) (α β γ δ : ℕ → ℕ → ℤ) (k j : ℕ) : ℤ :=
  2^(hm-ps)*ext (α k) (k0-pc+j)+2^(hm-qs)*ext (β k) (k0-qc+j)+2^(hm-rs)*ext (γ k) (idL rc k0 j)+2^(hm-ss)*ext (δ k) (idL sc k0 j)

theorem cols_ok {d k0 hm pc ps qc qs rc rs sc ss : ℕ} {P Q R S : List K4} {f g : K4 → ℕ} {α β γ δ : ℕ → ℕ → ℤ}
    (hP : Dif P f g α) (hQ : Dif Q f g β) (hR : Dif R f g γ) (hS : Dif S f g δ)
    (bP : ∀ k < 24, ∀ l < 1601, |2^(hm-ps)*α k l| ≤ (2^252:ℤ)) (bQ : ∀ k < 24, ∀ l < 1601, |2^(hm-qs)*β k l| ≤ (2^252:ℤ))
    (bR : ∀ k < 24, ∀ l < 1601, |2^(hm-rs)*γ k l| ≤ (2^252:ℤ)) (bS : ∀ k < 24, ∀ l < 1601, |2^(hm-ss)*δ k l| ≤ (2^252:ℤ)) :
    trans d ((fun z U => addK (cR z k0 hm pc ps) f g P (addK (cR z k0 hm qc qs) f g Q (addK (cL z k0 hm rc rs) f g R (addK (cL z k0 hm sc ss) f g S U))))
      (Nat.pred (Nat.shiftLeft 1 (Nat.shiftLeft 256 d))) (same 24 (rept d 256 (Nat.shiftLeft 1 255)))) =
      pf 6144 (2^d) (fun j => pf 256 24 fun k => (2^255+dgs k0 hm pc ps qc qs rc rs sc ss α β γ δ k j).toNat) ∧
    ∀ k < 24, ∀ j < 2^d, |dgs k0 hm pc ps qc qs rc rs sc ss α β γ δ k j| ≤ 2^254 := by
  have ez : Nat.pred (Nat.shiftLeft 1 (Nat.shiftLeft 256 d)) = 2^(256*2^d)-1 := by
    show 1<<<(256<<<d)-1 = _
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul]
  have eU : same 24 (rept d 256 (Nat.shiftLeft 1 255)) = tab 24 (fun k => pf 256 (2^d) fun j => (2^255+(fun _ _ => (0:ℤ)) k j).toNat) := by
    rw [same_tab,rept_eq]
    refine tab_congr fun _ _ => pf_congr fun _ _ => ?_
    show 1<<<255 = _
    rw [Nat.shiftLeft_eq]; norm_num; try rfl
  rw [ez,eU]
  (try dsimp only)
  obtain ⟨e₁,h₁⟩ := addK_ok (cut_left k0 hm sc ss) hS (N:=2^d) (e:=fun _ _ => 0) (B₁:=0) (B₂:=2^252) (fun _ _ _ _ => by simp) bS (by norm_num) (by norm_num)
  obtain ⟨e₂,h₂⟩ := addK_ok (cut_left k0 hm rc rs) hR h₁ bR (by norm_num) (by norm_num)
  obtain ⟨e₃,h₃⟩ := addK_ok (cut_right k0 hm qc qs) hQ h₂ bQ (by norm_num) (by norm_num)
  obtain ⟨e₄,h₄⟩ := addK_ok (cut_right k0 hm pc ps) hP h₃ bP (by norm_num) (by norm_num)
  have ed : ∀ k j, 0+2^(hm-ss)*ext (δ k) (idL sc k0 j)+2^(hm-rs)*ext (γ k) (idL rc k0 j)+2^(hm-qs)*ext (β k) (k0-qc+j)+2^(hm-ps)*ext (α k) (k0-pc+j) =
      dgs k0 hm pc ps qc qs rc rs sc ss α β γ δ k j := fun k j => by rw [dgs]; ring
  simp only [ed] at e₄ h₄
  have hb : ∀ k < 24, ∀ j < 2^d, |dgs k0 hm pc ps qc qs rc rs sc ss α β γ δ k j| ≤ 2^254 := fun k hk j hj => (h₄ k hk j hj).trans (by norm_num)
  refine ⟨?_,hb⟩
  rw [e₁,e₂,e₃,e₄]
  refine trans_ok fun k hk j hj => ?_
  have h := abs_le.mp (hb k hk j hj)
  rw [Int.toNat_lt (by linarith)]
  push_cast; linarith
end Pan
