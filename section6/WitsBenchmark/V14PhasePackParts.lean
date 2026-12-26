/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhasePackDot

@[expose] public section

namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200

def full7 : ℕ := 2^430
def quota : ℕ := 2^460
def quota1 : ℕ := 2^900
def hlimit : ℕ := 128*full7

def mix7 (x y z : ℕ) := x + quota * (y + quota1 * z)
def parts7 (v : ℕ) : ℕ × ℕ × ℕ := (v % quota, (v >>> 460) % quota1, v >>> 1360)

theorem parts7_eq {x y z : ℕ} (hx : x < quota) (hy : y < quota1) :
    parts7 (mix7 x y z) = (x,y,z) := by
  have h₀ : 0 < quota := by decide +kernel
  have h₁ : 0 < quota1 := by decide +kernel
  rw [parts7,mix7,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    show (2:ℕ)^460=quota from rfl,show (2:ℕ)^1360=quota*quota1 by decide +kernel,
    ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ h₀,Nat.div_eq_of_lt hx,zero_add,
    Nat.add_mul_div_left _ _ h₁,Nat.div_eq_of_lt hy,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hy]

variable {α : Type}

theorem summed_cap {s : Finset α} {f : α → ℕ} {K : ℕ} (h : ∀ i ∈ s, f i ≤ K) :
    ∑ i ∈ s, f i ≤ s.card*K := by
  simpa only [Finset.sum_const,smul_eq_mul] using
    (Finset.sum_le_sum h : ∑ i ∈ s, f i ≤ ∑ _ ∈ s, K)

def encode7 (z h : ℕ) := mix7 z (z*h) (z*h^2)

theorem encode7_bound {z h : ℕ} (hz : z ≤ 16200) (hh : h ≤ hlimit) :
    encode7 z h ≤ encode7 16200 hlimit := by
  unfold encode7 mix7
  exact Nat.add_le_add hz (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul hz hh)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul hz (Nat.pow_le_pow_left hh _)))))

theorem window7_size : window7.card = 16201 := by
  rw [window7,Int.card_Icc]
  decide +kernel

theorem directions_size : (Finset.univ : Finset Directions).card = 6210 := by
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]

theorem extraction_bound {a : Directions → ℕ} {b : ℤ → ℕ}
    (ha : ∀ p, a p ≤ full7) (hb : ∀ k ∈ window7, b k ≤ encode7 16200 hlimit) :
    (∑ p, a p) * (∑ k ∈ window7, b k) < R7 := by
  have hs : (∑ p, a p) ≤ 6210 * full7 := by
    rw [← directions_size]
    exact summed_cap fun p _ => ha p
  have hu := summed_cap hb
  rw [window7_size] at hu
  exact lt_of_le_of_lt (Nat.mul_le_mul hs hu) (by decide +kernel)

def momentSum (s : Finset α) (a z h : α → ℕ) (j : ℕ) :=
  ∑ i ∈ s, a i * z i * h i ^ j

theorem mixed_sum (s : Finset α) (a z h : α → ℕ) :
    (∑ i ∈ s, a i * encode7 (z i) (h i)) =
      mix7 (momentSum s a z h 0) (momentSum s a z h 1) (momentSum s a z h 2) := by
  simp only [mix7,encode7,momentSum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem mixed_parts {s : Finset α} (hc : s.card ≤ 6210)
    {a z h : α → ℕ} (ha : ∀ i, a i ≤ full7) (hz : ∀ i, z i ≤ 16200)
    (hh : ∀ i, h i ≤ hlimit) :
    parts7 (∑ i ∈ s, a i * encode7 (z i) (h i)) =
      (momentSum s a z h 0,momentSum s a z h 1,momentSum s a z h 2) := by
  have he (j : ℕ) : momentSum s a z h j ≤ 6210*(full7*16200*hlimit^j) :=
    (summed_cap (s:=s) fun i _ => Nat.mul_le_mul (Nat.mul_le_mul (ha i) (hz i))
      (Nat.pow_le_pow_left (hh i) j)).trans (Nat.mul_le_mul_right _ hc)
  rw [mixed_sum]
  exact parts7_eq (lt_of_le_of_lt (he 0) (by decide +kernel))
    (lt_of_le_of_lt (he 1) (by decide +kernel))

end Wits.Gaussian.V14.Phase
