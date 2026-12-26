/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Integers that hold a list of signed digits in base 2^K. The sum of absolute values and the
truncation of all digits are obtained from a few operations on the whole integer. -/
namespace W19
open Finset
set_option autoImplicit false

/-- Natural digits in base `2^K`. -/
def encN (K L : ℕ) (u : ℕ → ℕ) : ℕ := ∑ s ∈ range L, u s * (2^K)^s
/-- Signed digits in base `2^K`. -/
def enc (K L : ℕ) (f : ℕ → ℤ) : ℤ := ∑ s ∈ range L, f s * (2^K:ℤ)^s

theorem encN_succ (K L : ℕ) (u : ℕ → ℕ) :
    encN K (L+1) u = u 0 + 2^K * encN K L (fun s => u (s+1)) := by
  unfold encN
  rw [sum_range_succ',mul_sum,pow_zero,mul_one,add_comm]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [pow_succ]
  ring

theorem encN_congr {K L : ℕ} {u v : ℕ → ℕ} (h : ∀ s < L, u s = v s) : encN K L u = encN K L v :=
  sum_congr rfl fun s hs => by rw [h s (mem_range.mp hs)]

theorem and_step {K a b : ℕ} (A C : ℕ) (ha : a < 2^K) (hb : b < 2^K) :
    (a + 2^K*A) &&& (b + 2^K*C) = (a &&& b) + 2^K*(A &&& C) := by
  have hp : 0 < 2^K := by positivity
  have hm : ((a + 2^K*A) &&& (b + 2^K*C)) % 2^K = a &&& b := by
    rw [Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  have hd : ((a + 2^K*A) &&& (b + 2^K*C)) / 2^K = A &&& C := by
    rw [←Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ hp,Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,zero_add,zero_add]
  have h := Nat.mod_add_div ((a + 2^K*A) &&& (b + 2^K*C)) (2^K)
  rw [hm,hd] at h
  exact h.symm

theorem encN_and {K : ℕ} (L : ℕ) (u v : ℕ → ℕ) (hu : ∀ s < L, u s < 2^K) (hv : ∀ s < L, v s < 2^K) :
    encN K L u &&& encN K L v = encN K L (fun s => u s &&& v s) := by
  induction L generalizing u v with
  | zero => simp [encN]
  | succ L ih =>
    rw [encN_succ,encN_succ,encN_succ,and_step _ _ (hu 0 (Nat.succ_pos _)) (hv 0 (Nat.succ_pos _)),
      ih _ _ (fun s hs => hu (s+1) (Nat.succ_lt_succ hs)) (fun s hs => hv (s+1) (Nat.succ_lt_succ hs))]

def ones (K L : ℕ) : ℕ := encN K L (fun _ => 1)

theorem ones_mul (K L c : ℕ) : ones K L * c = encN K L (fun _ => c) := by
  unfold ones encN
  rw [sum_mul]
  exact sum_congr rfl fun s _ => by ring

/-- Shift all digits right by `q` at once. -/
theorem shift_mask {K q : ℕ} (hq : q ≤ K) (L : ℕ) (u : ℕ → ℕ) (hu : ∀ s < L, u s < 2^K) :
    (encN K L u >>> q) &&& (ones K L * (2^(K-q)-1)) = encN K L (fun s => u s / 2^q) := by
  rw [ones_mul]
  induction L generalizing u with
  | zero => simp [encN]
  | succ L ih =>
    have hp : 0 < 2^q := by positivity
    have hs : (2:ℕ)^K = 2^q * 2^(K-q) := by rw [←pow_add,Nat.add_sub_cancel' hq]
    have hr : 0 < 2^(K-q) := by positivity
    have h0 := hu 0 (Nat.succ_pos _)
    rw [encN_succ,encN_succ,encN_succ,Nat.shiftRight_eq_div_pow]
    set A := encN K L (fun s => u (s+1)) with hA
    have hd : u 0 / 2^q < 2^(K-q) := by
      rw [Nat.div_lt_iff_lt_mul hp,mul_comm,←hs]
      exact h0
    have he : (u 0 + 2^K*A) / 2^q = (u 0/2^q + 2^(K-q)*(A % 2^q)) + 2^K*(A/2^q) := by
      rw [hs,mul_assoc,Nat.add_mul_div_left _ _ hp,←Nat.mod_add_div (A) (2^q)]
      rw [Nat.mod_add_div]
      nth_rewrite 1 [←Nat.mod_add_div A (2^q)]
      ring
    have hl : u 0/2^q + 2^(K-q)*(A % 2^q) < 2^K := by
      have h₁ : A % 2^q + 1 ≤ 2^q := Nat.mod_lt _ hp
      have h₂ := Nat.mul_le_mul_left (2^(K-q)) h₁
      rw [hs]
      nlinarith only [h₂,hd]
    have hc : 2^(K-q)-1 < 2^K := lt_of_lt_of_le (Nat.sub_lt hr one_pos)
      (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
    rw [he,and_step _ _ hl hc,Nat.and_two_pow_sub_one_eq_mod,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hd]
    congr 2
    have hh := ih (fun s => u (s+1)) (fun s hs => hu (s+1) (Nat.succ_lt_succ hs))
    rwa [Nat.shiftRight_eq_div_pow] at hh

theorem digit_sum {K : ℕ} (L : ℕ) (p : ℕ → ℕ) :
    encN K L p % (2^K-1) = (∑ s ∈ range L, p s) % (2^K-1) := by
  have hp : 1 ≤ 2^K := Nat.one_le_two_pow
  induction L generalizing p with
  | zero => simp [encN]
  | succ L ih =>
    rw [encN_succ,sum_range_succ',add_comm (∑ s ∈ range L, p (s+1))]
    have he : p 0 + 2^K * encN K L (fun s => p (s+1)) =
        (p 0 + encN K L (fun s => p (s+1))) + (2^K-1) * encN K L (fun s => p (s+1)) := by
      nth_rewrite 1 [←Nat.sub_add_cancel hp]
      ring
    rw [he,Nat.add_mul_mod_self_left,Nat.add_mod,ih,←Nat.add_mod]

/-- The constants of a packed format with digits below `2^k` in absolute value. -/
structure Fmt where
  k : ℕ
  one : ℕ
  off : ℕ
  low : ℕ
  top : ℕ

/-- The stored constants agree with the format. -/
structure Fmt.Fits (f : Fmt) (L : ℕ) : Prop where
  one : f.one = ones (f.k+1) L
  off : f.off = f.one * 2^f.k
  low : f.low = 2^f.k-1
  top : f.top = 2^(f.k+1)-1

def Fmt.raise (f : Fmt) (N : ℤ) : ℕ := (N + f.off).toNat
def Fmt.pos (f : Fmt) (U : ℕ) : ℕ := U &&& (((U >>> f.k) &&& f.one) * f.low)
/-- Sum of the absolute values of all digits. -/
def Fmt.size (f : Fmt) (N : ℤ) : ℕ :=
  let p := f.pos (f.raise N)
  p % f.top + ((p:ℤ)-N).toNat % f.top
/-- Round every digit down after division by `2^q`. -/
def Fmt.cut (f : Fmt) (q : ℕ) (N : ℤ) : ℤ :=
  (((f.raise N >>> q) &&& (f.one * (2^(f.k+1-q)-1)) : ℕ):ℤ) - (f.one * 2^(f.k-q) : ℕ)

variable {f : Fmt} {L : ℕ} {δ : ℕ → ℤ} {N : ℤ}

theorem enc_cast (K L : ℕ) (u : ℕ → ℕ) : ((encN K L u:ℕ):ℤ) = enc K L (fun s => (u s:ℤ)) := by
  unfold encN enc
  push_cast
  rfl

theorem enc_sub (K L : ℕ) (g h : ℕ → ℤ) : enc K L g - enc K L h = enc K L (fun s => g s-h s) := by
  unfold enc
  rw [←sum_sub_distrib]
  exact sum_congr rfl fun s _ => by ring

theorem enc_add (K L : ℕ) (g h : ℕ → ℤ) : enc K L g + enc K L h = enc K L (fun s => g s+h s) := by
  unfold enc
  rw [←sum_add_distrib]
  exact sum_congr rfl fun s _ => by ring

theorem enc_congr {K L : ℕ} {g h : ℕ → ℤ} (e : ∀ s < L, g s = h s) : enc K L g = enc K L h :=
  sum_congr rfl fun s hs => by rw [e s (mem_range.mp hs)]

theorem Fmt.Fits.offset (h : f.Fits L) : (f.off:ℤ) = enc (f.k+1) L (fun _ => 2^f.k) := by
  rw [h.off,h.one,ones_mul,enc_cast]
  exact enc_congr fun _ _ => by push_cast; rfl

theorem Fmt.Fits.raised (h : f.Fits L) (hN : N = enc (f.k+1) L δ) (hd : ∀ s < L, |δ s| < 2^f.k) :
    f.raise N = encN (f.k+1) L (fun s => (δ s + 2^f.k).toNat) := by
  have hh : N + f.off = ((encN (f.k+1) L (fun s => (δ s + 2^f.k).toNat) : ℕ):ℤ) := by
    rw [hN,h.offset,enc_add,enc_cast]
    refine enc_congr fun s hs => ?_
    have := (abs_lt.mp (hd s hs)).1
    rw [Int.toNat_of_nonneg (by linarith)]
  rw [Fmt.raise,hh,Int.toNat_natCast]

theorem raised_lt {k : ℕ} {d : ℤ} (hd : |d| < 2^k) : (d + 2^k).toNat < 2^(k+1) := by
  have h := abs_lt.mp hd
  have hz : ((d + 2^k).toNat:ℤ) < ((2^(k+1):ℕ):ℤ) := by
    rw [Int.toNat_of_nonneg (by linarith)]
    push_cast
    rw [pow_succ]
    linarith
  exact_mod_cast hz

theorem positive_digit {k : ℕ} {d : ℤ} (hd : |d| < 2^k) :
    (((d + 2^k).toNat &&& ((d + 2^k).toNat / 2^k * (2^k-1)) : ℕ):ℤ) = max d 0 := by
  have h := abs_lt.mp hd
  have hp : 0 < 2^k := by positivity
  rcases le_or_gt 0 d with h0 | h0
  · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hm : m < 2^k := by exact_mod_cast h.2
    have he : ((m:ℤ) + 2^k).toNat = m + 2^k*1 := by
      have : ((m:ℤ) + 2^k) = ((m + 2^k*1:ℕ):ℤ) := by push_cast; ring
      rw [this,Int.toNat_natCast]
    rw [he,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hm,zero_add,one_mul,
      Nat.and_two_pow_sub_one_eq_mod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm,max_eq_left h0]
  have hl : (d + 2^k).toNat < 2^k := by
    have hz : ((d + 2^k).toNat:ℤ) < ((2^k:ℕ):ℤ) := by
      rw [Int.toNat_of_nonneg (by linarith)]
      push_cast
      linarith
    exact_mod_cast hz
  rw [Nat.div_eq_of_lt hl,zero_mul,Nat.and_zero,max_eq_right h0.le]
  rfl

theorem Fmt.Fits.positive (h : f.Fits L) (hN : N = enc (f.k+1) L δ) (hd : ∀ s < L, |δ s| < 2^f.k) :
    f.pos (f.raise N) = encN (f.k+1) L (fun s => (max (δ s) 0).toNat) := by
  have hu : ∀ s < L, (δ s + 2^f.k).toNat < 2^(f.k+1) := fun s hs => raised_lt (hd s hs)
  have hk : 2^(f.k+1-f.k)-1 = 1 := by rw [Nat.add_sub_cancel_left]; rfl
  have hm := shift_mask (Nat.le_succ f.k) L (fun s => (δ s + 2^f.k).toNat) hu
  rw [hk,mul_one] at hm
  have hv : ∀ s < L, (δ s + 2^f.k).toNat / 2^f.k * (2^f.k-1) < 2^(f.k+1) := by
    intro s hs
    have h₁ : (δ s + 2^f.k).toNat / 2^f.k < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity),←pow_succ']
      exact hu s hs
    have h₂ : 2^f.k-1 < 2^f.k := Nat.sub_lt (by positivity) one_pos
    calc
      _ ≤ 1*(2^f.k-1) := Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp h₁)
      _ < 2^(f.k+1) := by rw [one_mul,pow_succ]; omega
  have hw : encN (f.k+1) L (fun s => (δ s + 2^f.k).toNat / 2^f.k) * (2^f.k-1) =
      encN (f.k+1) L (fun s => (δ s + 2^f.k).toNat / 2^f.k * (2^f.k-1)) := by
    unfold encN
    rw [sum_mul]
    exact sum_congr rfl fun s _ => by ring
  rw [Fmt.pos,h.raised hN hd,h.one,h.low,hm,hw,encN_and L _ _ hu hv]
  refine encN_congr fun s hs => ?_
  have hh := positive_digit (hd s hs)
  exact Int.natCast_inj.mp (by rw [hh,Int.toNat_of_nonneg (le_max_right _ _)])

theorem Fmt.Fits.size_eq (h : f.Fits L) (hN : N = enc (f.k+1) L δ) {w : ℕ}
    (hw : ∑ s ∈ range L, |δ s| ≤ (w:ℤ)) (hs : w < 2^f.k) :
    (f.size N:ℤ) = ∑ s ∈ range L, |δ s| := by
  have hd : ∀ s < L, |δ s| < 2^f.k := by
    intro s hs'
    have h₁ : |δ s| ≤ ∑ s ∈ range L, |δ s| :=
      single_le_sum (f:=fun s => |δ s|) (fun _ _ => abs_nonneg _) (mem_range.mpr hs')
    have h₂ : (w:ℤ) < 2^f.k := by exact_mod_cast hs
    linarith
  have hq := h.positive hN hd
  have hn : ((f.pos (f.raise N):ℕ):ℤ) - N =
      ((encN (f.k+1) L (fun s => (max (-δ s) 0).toNat):ℕ):ℤ) := by
    rw [hq,hN,enc_cast,enc_cast,enc_sub]
    refine enc_congr fun s _ => ?_
    rw [Int.toNat_of_nonneg (le_max_right _ _),Int.toNat_of_nonneg (le_max_right _ _)]
    rcases le_total 0 (δ s) with h0 | h0
    · rw [max_eq_left h0,max_eq_right (by linarith),sub_self]
    rw [max_eq_right h0,max_eq_left (by linarith),zero_sub]
  have ht : f.top = 2^(f.k+1)-1 := h.top
  have hb : 2^f.k ≤ 2^(f.k+1)-1 := by
    have : 1 ≤ 2^f.k := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  have hz : ∀ g : ℕ → ℤ, (∀ s, g s ≤ |δ s|) → (∀ s, 0 ≤ g s) →
      ∑ s ∈ range L, (g s).toNat < 2^(f.k+1)-1 := by
    intro g hg h0
    refine lt_of_lt_of_le ?_ hb
    refine lt_of_le_of_lt ?_ hs
    have : ((∑ s ∈ range L, (g s).toNat : ℕ):ℤ) ≤ (w:ℤ) := by
      push_cast
      refine le_trans (sum_le_sum fun s _ => ?_) hw
      rw [Int.toNat_of_nonneg (h0 s)]
      exact hg s
    exact_mod_cast this
  have h₁ := hz (fun s => max (δ s) 0) (fun s => max_le (le_abs_self _) (abs_nonneg _))
    (fun s => le_max_right _ _)
  have h₂ := hz (fun s => max (-δ s) 0) (fun s => max_le (neg_le_abs _) (abs_nonneg _))
    (fun s => le_max_right _ _)
  rw [Fmt.size]
  rw [hn,Int.toNat_natCast,hq,ht,digit_sum,digit_sum,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂]
  push_cast
  rw [←sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rcases le_total 0 (δ s) with h0 | h0
  · rw [abs_of_nonneg h0,max_eq_left h0,max_eq_right (by linarith : -δ s ≤ 0),
      Int.toNat_of_nonneg h0]
    simp
  rw [abs_of_nonpos h0,max_eq_right h0,max_eq_left (by linarith : 0 ≤ -δ s),
    Int.toNat_of_nonneg (by linarith : 0 ≤ -δ s)]
  simp

theorem Fmt.Fits.cut_eq (h : f.Fits L) (hN : N = enc (f.k+1) L δ) (hd : ∀ s < L, |δ s| < 2^f.k)
    {q : ℕ} (hq : q ≤ f.k) : f.cut q N = enc (f.k+1) L (fun s => δ s / 2^q) := by
  have hu : ∀ s < L, (δ s + 2^f.k).toNat < 2^(f.k+1) := fun s hs => raised_lt (hd s hs)
  have hm := shift_mask (hq.trans (Nat.le_succ f.k)) L (fun s => (δ s + 2^f.k).toNat) hu
  rw [Fmt.cut,h.raised hN hd,h.one,hm,ones_mul,enc_cast,enc_cast,enc_sub]
  refine enc_congr fun s hs => ?_
  have h₀ := (abs_lt.mp (hd s hs)).1
  have he : (2:ℤ)^f.k = 2^(f.k-q) * 2^q := by rw [←pow_add,Nat.sub_add_cancel hq]
  push_cast
  rw [Int.toNat_of_nonneg (by linarith : 0 ≤ δ s + 2^f.k)]
  rw [he,Int.add_mul_ediv_right _ _ (by positivity),add_sub_cancel_right]

end W19
