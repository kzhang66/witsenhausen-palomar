/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhasePackColumn

@[expose] public section

namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

abbrev Directions := Bool × Fin 3105
def place (p : Directions) : ℕ := if p.1 then 3105+p.2.val else 3104-p.2.val
def label7 (m : ℤ) (p : Directions) : ℤ := m+place p-3104
def window7 : Finset ℤ := Finset.Icc (-8100:ℤ) 8100
def reverse7 (k : ℤ) := (8100-k).toNat
def focus7 (m : ℤ) := (11204-m).toNat
def packet7 (a : Directions → ℕ) := polynomial7 Finset.univ a place
def reversed7 (b : ℤ → ℕ) := polynomial7 window7 b reverse7

def dot7 (a : Directions → ℕ) (b : ℤ → ℕ) (m : ℤ) :=
  ∑ p : Directions, if label7 m p ∈ window7 then a p * b (label7 m p) else 0

theorem place_eq (m : ℤ) (hm : m ≤ 11204) (p : Directions) (k : ℤ) (hk : k ∈ window7) :
    place p + reverse7 k = focus7 m ↔ label7 m p = k := by
  have he : k ≤ 8100 := (Finset.mem_Icc.mp hk).2
  rw [reverse7,focus7,label7]
  omega

theorem join_word7 (n : ℕ) (a : Bool → ℕ → ℕ) :
    (∑ p : Bool × Fin n, a p.1 p.2.val *
      R7^(if p.1 then n+p.2.val else n-1-p.2.val)) =
      word7 false n (a false) 0 + word7 true n (a true) 0 * R7^n := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  simp only [word7,pos7,if_true,if_false,Bool.false_eq_true,Nat.zero_add,Finset.sum_mul]
  congr 1
  · exact Fin.sum_univ_eq_sum_range (fun i => a false i*R7^(n-1-i)) n
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc,← pow_add,add_comm n]

theorem packet_sum (a : Bool → ℕ → ℕ) :
    packet7 (fun p => a p.1 p.2.val) =
      word7 false 3105 (a false) 0 + word7 true 3105 (a true) 0 * R7^3105 :=
  join_word7 3105 a

theorem dot_generic {α : Type} (s : Finset α) (t : Finset ℤ)
    (a : α → ℕ) (b : ℤ → ℕ) (f : α → ℕ) (g : ℤ → ℕ) (v : α → ℤ) (m : ℕ)
    (hm : ∀ p k, k ∈ t → (f p + g k = m ↔ v p = k))
    (ht : (∑ p ∈ s, a p) * (∑ k ∈ t, b k) < R7) :
    read7 (polynomial7 s a f * polynomial7 t b g) m =
      ∑ p ∈ s, if v p ∈ t then a p * b (v p) else 0 := by
  have hu : (∑ q ∈ s ×ˢ t, a q.1 * b q.2) < R7 := by
    rw [Finset.sum_product]
    rw [Finset.sum_mul] at ht
    simpa only [Finset.mul_sum] using ht
  rw [poly_mul7,polynomial_read _ _ _ _ hu,line7,Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => ?_
  calc
    _ = ∑ k ∈ t, if v p = k then a p * b k else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [hm p k hk]
    _ = _ := Finset.sum_ite_eq _ _ _

theorem dot_extracted (a : Directions → ℕ) (b : ℤ → ℕ) {m : ℤ} (hm : m ≤ 11204)
    (ht : (∑ p, a p) * (∑ k ∈ window7, b k) < R7) :
    read7 (packet7 a * reversed7 b) (focus7 m) = dot7 a b m :=
  dot_generic Finset.univ window7 a b place reverse7 (label7 m) (focus7 m) (place_eq m hm) ht

end Wits.Gaussian.V14.Phase
