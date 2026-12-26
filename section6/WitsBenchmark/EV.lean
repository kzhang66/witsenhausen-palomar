/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.ES

public import Mathlib.Data.List.GetD

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
/-! Endpoint matrix, part 11: digits of the packed numbers, and their linear readings. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
theorem hr_sum (X : ℕ) : ∀ L : List ℕ, hr L X = ∑ i ∈ range L.length, L.getD i 0*X^i
  | [] => rfl
  | a::L => by
    have h : hr (a::L) X = a+X*hr L X := rfl
    rw [h,hr_sum X L,List.length_cons,sum_range_succ',mul_sum]
    simp only [List.getD_cons_succ,List.getD_cons_zero,pow_zero,mul_one,pow_succ]
    rw [add_comm]; congr 1
    exact sum_congr rfl fun i _ => by ring
theorem geo_sum (t : ℕ) : geo t = ∑ k ∈ range 8, t^k := by
  simp only [geo,Nat.add_eq,Nat.mul_eq,sum_range_succ,range_zero,sum_empty]; ring
theorem Y_eq : Y = X^8 := by decide +kernel
theorem block_sum (p n : ℕ) (L : List ℕ) (Z : ℕ) : hr L (Z^8)*(p*∑ k ∈ range 8, (n*Z)^k) =
    ∑ j ∈ range (8*L.length), L.getD (j/8) 0*p*n^(j%8)*Z^j := by
  rw [hr_sum]
  generalize L.length = N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,add_mul,ih,show 8*(N+1) = 8*N+8 by ring,sum_range_add]
    congr 1
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.mp hk
    rw [show (8*N+k)/8 = N by omega,show (8*N+k)%8 = k by omega]
    rw [pow_add,pow_mul,mul_pow]; ring
/-- digit `j` of a node -/
def ad (F V W : FV) (L K : List ℕ) (p q n n' : ℕ) (j : ℕ) : ℕ :=
  if j < 192 then (cen F ++ cen V).getD (j/8) 0*p*n^(j%8) else
  if j < 384 then (cen F ++ cen W).getD ((j-192)/8) 0*q*n'^((j-192)%8) else
  if j < 408 then L.getD (j-384) 0 else K.getD (j-408) 0
theorem cen_app (F V : FV) : Nat.add (packL Y (cen F)) (Nat.mul (Nat.pow Y 12) (packL Y (cen V))) = hr (cen F ++ cen V) (X^8) := by
  rw [← Y_eq]
  simp only [packL,hr,cen,Nat.add_eq,Nat.mul_eq,Nat.pow_eq,List.cons_append,List.nil_append]
  generalize Y = y
  ring
theorem enc2_sum (F V W : FV) (L K : List ℕ) (p q n n' z : ℕ) (hL : L.length = 24) (hK : K.length = 24) :
    enc2 F V W L K p q n n' z = ∑ j ∈ range 432, ad F V W L K p q n n' j*X^j+z*X^432 := by
  unfold enc2
  rw [cen_app,cen_app,geo_sum,geo_sum]
  simp only [Nat.add_eq,Nat.mul_eq,Nat.pow_eq,packL]
  rw [block_sum,block_sum,hr_sum,hr_sum,hL,hK,Y_eq]
  generalize X = x
  have hl (A B : FV) : (cen A ++ cen B).length = 24 := rfl
  rw [hl,hl]
  rw [show (432:ℕ) = 192+(192+(24+24)) by rfl,sum_range_add,sum_range_add,sum_range_add]
  have e₁ : ∑ j ∈ range 192, ad F V W L K p q n n' j*x^j = ∑ j ∈ range (8*24), (cen F ++ cen V).getD (j/8) 0*p*n^(j%8)*x^j :=
    sum_congr rfl fun j hj => by have := mem_range.mp hj; rw [ad,if_pos this]
  have e₂ : ∑ j ∈ range 192, ad F V W L K p q n n' (192+j)*x^(192+j) = (x^8)^24*∑ j ∈ range (8*24), (cen F ++ cen W).getD (j/8) 0*q*n'^(j%8)*x^j := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [ad,if_neg (by omega),if_pos (by omega),show 192+j-192 = j by omega,pow_add]; ring
  have e₃ : ∑ j ∈ range 24, ad F V W L K p q n n' (192+(192+j))*x^(192+(192+j)) = (x^8)^48*∑ j ∈ range 24, L.getD j 0*x^j := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [ad,if_neg (by omega),if_neg (by omega),if_pos (by omega),show 192+(192+j)-384 = j by omega]; ring
  have e₄ : ∑ j ∈ range 24, ad F V W L K p q n n' (192+(192+(24+j)))*x^(192+(192+(24+j))) = (x^8)^48*(x^24*∑ j ∈ range 24, K.getD j 0*x^j) := by
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [ad,if_neg (by omega),if_neg (by omega),if_neg (by omega),show 192+(192+(24+j))-408 = j by omega]; ring
  rw [e₁,e₂,e₃,e₄]; ring
theorem getD_lt {L : List ℕ} {b : ℕ} (hb : 0 < b) (h : ∀ a ∈ L, a < b) (i : ℕ) : L.getD i 0 < b := by
  rcases lt_or_ge i L.length with hi|hi
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]; exact hb
theorem ad_lt {F V W : FV} {L K : List ℕ} {p q n n' : ℕ} (hF : ∀ a ∈ cen F, a < 2^52) (hV : ∀ a ∈ cen V, a < 2^52) (hW : ∀ a ∈ cen W, a < 2^52)
    (hL : ∀ a ∈ L, a < 2^225) (hK : ∀ a ∈ K, a < 2^225) (hp : p < 2^101) (hq : q < 2^101) (hn : n ≤ 1100) (hn' : n' ≤ 1100) (j : ℕ) :
    ad F V W L K p q n n' j < 2^225 := by
  have key {A : List ℕ} (hA : ∀ a ∈ A, a < 2^52) {r s : ℕ} (hr : r < 2^101) (hs : s ≤ 1100) (i k : ℕ) (hk : k < 8) : A.getD i 0*r*s^k < 2^225 := by
    have h₁ := getD_lt (by norm_num) hA i
    have h₂ : s^k ≤ 1100^7 := by
      rcases Nat.eq_zero_or_pos s with h|h
      · subst h; rcases Nat.eq_zero_or_pos k with h|h
        · subst h; norm_num
        · rw [zero_pow h.ne']; norm_num
      · exact (Nat.pow_le_pow_left hs k).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h₃ : s^k < 2^72 := h₂.trans_lt (by norm_num)
    exact (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h₁ hr) h₃).trans_le (by norm_num)
  have happ {A B : FV} (hA : ∀ a ∈ cen A, a < 2^52) (hB : ∀ a ∈ cen B, a < 2^52) : ∀ a ∈ cen A ++ cen B, a < 2^52 := by
    intro a ha; rcases List.mem_append.mp ha with h|h
    exacts [hA a h,hB a h]
  unfold ad
  split
  · exact key (happ hF hV) hp hn _ _ (Nat.mod_lt _ (by norm_num))
  split
  · exact key (happ hF hW) hq hn' _ _ (Nat.mod_lt _ (by norm_num))
  split
  · exact getD_lt (by norm_num) hL _
  · exact getD_lt (by norm_num) hK _
/-- reading of one digit -/
def dig (N j : ℕ) : ℕ := Nat.land (Nat.shiftRight N (Nat.mul 240 j)) 1766847064778384329583297500742918515827483896875618958121606201292619775
theorem dig_eq (N j : ℕ) : dig N j = N/X^j%X := by
  unfold dig
  have h₁ : Nat.land (Nat.shiftRight N (Nat.mul 240 j)) 1766847064778384329583297500742918515827483896875618958121606201292619775 = (N >>> (240*j)) &&& (2^240-1) := by
    norm_num; (try rfl)
  rw [h₁,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]; rfl
theorem dig_sum {x : ℕ} (hx : 0 < x) (a : ℕ → ℕ) (z : ℕ) : ∀ n, (∀ j < n, a j < x) → ∀ j < n, (∑ i ∈ range n, a i*x^i+z*x^n)/x^j%x = a j := by
  intro n h j hj
  have h₁ : ∀ k ≤ n, ∑ i ∈ range k, a i*x^i < x^k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [sum_range_succ,pow_succ]
      have := ih (by omega)
      have h₂ : a k+1 ≤ x := h k (by omega)
      nlinarith [Nat.mul_le_mul_left (x^k) h₂]
  obtain ⟨m,rfl⟩ : ∃ m, n = j+(1+m) := ⟨n-j-1,by omega⟩
  rw [sum_range_add,sum_range_add]
  have e : ∑ i ∈ range j, a i*x^i+(∑ i ∈ range 1, a (j+i)*x^(j+i)+∑ i ∈ range m, a (j+(1+i))*x^(j+(1+i)))+z*x^(j+(1+m)) =
      ∑ i ∈ range j, a i*x^i+x^j*(a j+x*(∑ i ∈ range m, a (j+(1+i))*x^i+z*x^m)) := by
    rw [sum_range_one,add_zero,mul_add,mul_add,mul_add,mul_sum,mul_sum]
    have : ∑ i ∈ range m, a (j+(1+i))*x^(j+(1+i)) = ∑ i ∈ range m, x^j*(x*(a (j+(1+i))*x^i)) := sum_congr rfl fun i _ => by ring
    rw [this]; ring
  rw [e,Nat.add_mul_div_left _ _ (pow_pos hx j),Nat.div_eq_of_lt (h₁ j (by omega)),zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h j hj)]
theorem top_sum {x : ℕ} (a : ℕ → ℕ) (z n : ℕ) (h : ∑ i ∈ range n, a i*x^i+z*x^n < x^n) : z = 0 := by
  by_contra hz
  have : 1*x^n ≤ z*x^n := Nat.mul_le_mul_right _ (by omega)
  omega
end Wits.Gaussian.V14.Red.EP
