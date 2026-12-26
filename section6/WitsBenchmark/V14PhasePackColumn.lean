/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhasePackSeries

@[expose] public section

namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def read7 (a j : ℕ) : ℕ := (a >>> (slot*j)) % R7

theorem R7_pos : 0 < R7 := pow_pos (by decide) _

variable {α : Type} (s : Finset α) (w e : α → ℕ) (k : ℕ)

def polynomial7 := ∑ i ∈ s, w i * R7 ^ e i

def lower7 := ∑ i ∈ s, if e i < k then w i * R7 ^ e i else 0
def line7 := ∑ i ∈ s, if e i = k then w i else 0
def upper7 := ∑ i ∈ s, if k < e i then w i * R7 ^ (e i - (k+1)) else 0

theorem polynomial_split :
    polynomial7 s w e =
      lower7 s w e k + R7^k * (line7 s w e k + R7 * upper7 s w e k) := by
  simp only [polynomial7,lower7,line7,upper7,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (e i) k with h|h|h
  · simp [h,h.ne,not_lt.mpr h.le]
  · simp [h,mul_comm]
  · simp only [if_neg (not_lt.mpr h.le),if_neg h.ne',if_pos h,zero_add]
    conv => lhs;rw [show e i = k+1+(e i-(k+1)) by omega,pow_add,pow_succ]
    ring

theorem low_bound (ht : ∑ i ∈ s, w i < R7) : lower7 s w e k < R7^k := by
  cases k with
  | zero => simp [lower7]
  | succ k =>
    calc
      lower7 s w e (k+1) ≤ (∑ i ∈ s, w i) * R7^k := by
        rw [lower7,Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        split
        · rename_i hi
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right R7_pos (Nat.le_of_lt_succ hi))
        · exact Nat.zero_le _
      _ < R7 * R7^k := Nat.mul_lt_mul_of_pos_right ht (pow_pos R7_pos _)
      _ = R7^(k+1) := (pow_succ' _ _).symm

theorem line_bound (ht : ∑ i ∈ s, w i < R7) : line7 s w e k < R7 := by
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) ht
  split
  · exact le_rfl
  · exact Nat.zero_le _

theorem polynomial_read (ht : ∑ i ∈ s, w i < R7) :
    read7 (polynomial7 s w e) k = line7 s w e k := by
  have hp : 0 < R7^k := pow_pos R7_pos _
  rw [read7,Nat.shiftRight_eq_div_pow,pow_mul,show 2^slot=R7 from rfl,
    polynomial_split s w e k,Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt (low_bound s w e k ht),zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (line_bound s w e k ht)]

variable {β : Type} (t : Finset β) (v f : β → ℕ)

theorem poly_mul7 :
    polynomial7 s w e * polynomial7 t v f =
      polynomial7 (s ×ˢ t) (fun p => w p.1 * v p.2) (fun p => e p.1 + f p.2) := by
  rw [polynomial7,polynomial7,polynomial7,Finset.sum_product,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

end Wits.Gaussian.V14.Phase
