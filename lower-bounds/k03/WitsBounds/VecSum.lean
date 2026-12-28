module
public import Init
@[expose] public section

/- Kaiqing Zhang, AI-assisted. Four 48-bit lanes per action. -/
namespace Packed4.Sum

def ln (w a : Nat) := (w >>> (48*a)) % 2^48
def get4 (w a : Nat) := Nat.land (Nat.shiftRight w (Nat.mul 192 a)) (2^192-1)
def one4 : Nat := 1+2^48+2^96+2^144
def total (R a s y : Nat) := Nat.add (Nat.add (get4 R a) (Nat.mul s one4)) y

def rep : Nat → Nat
  | 0 => 0
  | n+1 => 1 + 2^48 * rep n

def blocked (W cut : Nat) :=
  Nat.lor W (Nat.mod (Nat.mul (2^47-1) (rep 224)) (Nat.pow 2 (Nat.mul 192 cut)))

theorem ln_div (w a : Nat) : ln w a = w / 2^(48*a) % 2^48 := by
  rw [ln, Nat.shiftRight_eq_div_pow]

theorem ln_zero (w : Nat) : ln w 0 = w % 2^48 := by simp [ln]
theorem ln_succ (w a : Nat) : ln w (a+1) = ln (w / 2^48) a := by
  rw [ln_div, ln_div, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 3
  omega

theorem ln_mod (w k a : Nat) (h : 48*a+48 ≤ k) : ln (w % 2^k) a = ln w a := by
  rw [ln_div, ln_div, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self w,
    ← Nat.pow_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]

theorem get4_eq (R a j : Nat) (hj : j < 4) : ln (get4 R a) j = ln R (4*a+j) := by
  change ln ((R >>> (192*a)) &&& (2^192-1)) j = _
  rw [Nat.and_two_pow_sub_one_eq_mod, ln_mod _ _ _ (by omega), ln_div,
    Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add, ln_div,
    show 192*a + 48*j = 48*(4*a+j) by omega]

theorem ln_add (x y n : Nat) (h : ∀ a, a < n → ln x a + ln y a < 2^48)
    (j : Nat) (hj : j < n) : ln (x+y) j = ln x j + ln y j := by
  induction j generalizing x y n with
  | zero =>
    have h0 := h 0 hj
    simp only [ln_zero] at h0 ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | succ j ih =>
    have h0 := h 0 (by omega)
    simp only [ln_zero] at h0
    have hc : (x+y)/2^48 = x/2^48 + y/2^48 := by omega
    rw [ln_succ, ln_succ, ln_succ, hc]
    refine ih _ _ (n-1) (fun a ha => ?_) (by omega)
    rw [← ln_succ, ← ln_succ]
    exact h _ (by omega)

theorem ln_rep (v n : Nat) (hv : v < 2^48) (j : Nat) (hj : j < n) :
    ln (v * rep n) j = v := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [rep, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm v]
    cases j with
    | zero => rw [ln_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
    | succ j =>
      rw [ln_succ, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hv, Nat.zero_add]
      exact ih j (by omega)

theorem total_eq (R a s y : Nat) (hr : ∀ j, j < 4 → ln R (4*a+j) < 2^40)
    (hs : s < 2^40) (hy : ∀ j, j < 4 → ln y j < 2^40) (j : Nat) (hj : j < 4) :
    ln (total R a s y) j = ln R (4*a+j) + s + ln y j := by
  have h1 (i : Nat) (hi : i < 4) : ln (s * one4) i = s := by
    rw [show one4 = rep 4 by decide]
    exact ln_rep s 4 (by omega) i hi
  have h2 (i : Nat) (hi : i < 4) : ln (get4 R a + s * one4) i = ln R (4*a+i) + s := by
    rw [ln_add _ _ 4 _ i hi, get4_eq _ _ _ hi, h1 _ hi]
    intro k hk
    rw [get4_eq _ _ _ hk, h1 _ hk]
    have := hr k hk
    omega
  change ln (get4 R a + s * one4 + y) j = _
  rw [ln_add _ _ 4 _ j hj, h2 _ hj]
  intro k hk
  rw [h2 _ hk]
  have := hr k hk
  have := hy k hk
  omega

set_option maxRecDepth 8192 in
theorem blocked_eq (W cut : Nat) (hc : cut ≤ 56) (a j : Nat) (hj : j < 4)
    (hw : ln W (4*a+j) < 2^47) :
    ln (blocked W cut) (4*a+j) = if a < cut then 2^47-1 else ln W (4*a+j) := by
  let mask := (2^47-1) * rep 224 % 2^(192*cut)
  have eq : ln (blocked W cut) (4*a+j) = ln W (4*a+j) ||| ln mask (4*a+j) := by
    change ln (W ||| mask) _ = _
    rw [ln, Nat.shiftRight_or_distrib, Nat.or_mod_two_pow]
    rfl
  rw [eq]
  split
  next h =>
    unfold mask
    rw [ln_mod _ _ _ (by omega), ln_rep _ _ (by decide) _ (by omega)]
    exact Nat.le_antisymm (Nat.le_sub_one_of_lt (Nat.or_lt_two_pow hw (by decide))) Nat.right_le_or
  next h =>
    have hm : mask < 2^(192*cut) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hl : mask < 2^(48*(4*a+j)) :=
      Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
    rw [ln_div mask, Nat.div_eq_of_lt hl, Nat.zero_mod, Nat.or_zero]

end Packed4.Sum
