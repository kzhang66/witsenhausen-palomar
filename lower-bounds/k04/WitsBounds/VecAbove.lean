module
public import Init
@[expose] public section

/- Kaiqing Zhang, AI-assisted. Each action occupies four consecutive 48-bit
   lanes. A clear guard bit in each lane of the difference ensures that
   adding back the four-phase thresholds cannot carry into the next lane. -/
namespace Packed4.Compare

def ln (w a : Nat) := (w >>> (48*a)) % 2^48

/-- One unit at the start of each 192-bit block. -/
def rep (n : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 192 n)) 1) 0xffffffffffffffffffffffffffffffffffffffffffffffff

def top : Nat := 0x800000000000800000000000800000000000800000000000
def low : Nat := 0x00ffffffffff00ffffffffff00ffffffffff00ffffffffff
def guard (n : Nat) := Nat.mul top (rep n)

/-- The masks may be precomputed and shared across all nodes of a table. -/
def aboveG (W v r gd : Nat) : Bool :=
  Nat.beq (Nat.land v low) v &&
  Nat.ble (Nat.mul v r) W &&
  Nat.beq (Nat.land (Nat.sub W (Nat.mul v r)) gd) 0

def above (n W v : Nat) := aboveG W v (rep n) (guard n)

theorem aboveG_eq {n r gd : Nat} (hr : r = rep n) (hg : gd = guard n) (W v : Nat) :
    aboveG W v r gd = above n W v := by rw [hr,hg]; rfl

theorem ln_div (w a : Nat) : ln w a = w / 2^(48*a) % 2^48 := by
  rw [ln,Nat.shiftRight_eq_div_pow]

theorem ln_and (w u i : Nat) : ln (w &&& u) i = ln w i &&& ln u i := by
  rw [ln_div,Nat.and_div_two_pow,Nat.and_mod_two_pow,ln_div,ln_div]

theorem ln_zero (w : Nat) : ln w 0 = w % 2^48 := by simp [ln]

theorem ln_succ (w i : Nat) : ln w (i+1) = ln (w / 2^48) i := by
  rw [ln_div,ln_div,Nat.div_div_eq_div_mul,← Nat.pow_add,show 48*(i+1) = 48 + 48*i by omega]

theorem rep_mul (n : Nat) : rep n * (2^192-1) = 2^(192*n)-1 := by
  change (2^(192*n)-1) / (2^192-1) * (2^192-1) = _
  apply Nat.div_mul_cancel
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ 192 n,Nat.pow_add]
    have hp : 0 < 2^(192*n) := Nat.pow_pos (by decide)
    obtain ⟨k,hk⟩ := ih
    exact ⟨1+2^192*k,by omega⟩

theorem rep_succ (n : Nat) : rep (n+1) = 1 + 2^192 * rep n := by
  have h := rep_mul (n+1)
  rw [Nat.mul_succ 192 n,Nat.pow_add] at h
  have := rep_mul n
  have hp : 0 < 2^(192*n) := Nat.pow_pos (by decide)
  omega

theorem ln_rep {v n : Nat} (hv : v < 2^192) (a j : Nat) (ha : a < n) (hj : j < 4) :
    ln (v * rep n) (4*a+j) = ln v j := by
  induction a generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [rep_succ,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm v,Nat.mul_zero,Nat.zero_add,
        ln_div,ln_div]
      have h : 2^192 = 2^(48*j) * (2^48 * 2^(144-48*j)) := by
        rw [← Nat.pow_add,← Nat.pow_add,show 48*j+(48+(144-48*j))=192 by omega]
      rw [h,Nat.mul_assoc,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.mul_assoc,Nat.add_mul_mod_self_left]
  | succ a ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h : (v * rep (n+1)) / 2^192 = v * rep n := by
        rw [rep_succ,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm v,
          Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hv,Nat.zero_add]
      rw [ln_div,show 48*(4*(a+1)+j)=192+48*(4*a+j) by omega,Nat.pow_add,
        ← Nat.div_div_eq_div_mul,h,← ln_div]
      exact ih (by omega)

theorem ln_add (x y b : Nat) (small : ∀ i, i ≤ b → ln x i + ln y i < 2^48) :
    ln (x+y) b = ln x b + ln y b := by
  induction b generalizing x y with
  | zero =>
    have h := small 0 (Nat.le_refl _)
    simp only [ln_zero] at *
    rw [Nat.add_mod,Nat.mod_eq_of_lt h]
  | succ b ih =>
    have h := small 0 (Nat.zero_le _)
    rw [ln_zero,ln_zero] at h
    have e : (x+y)/2^48 = x/2^48 + y/2^48 := by omega
    rw [ln_succ,ln_succ,ln_succ,e]
    apply ih
    intro i hi
    rw [← ln_succ,← ln_succ]
    exact small (i+1) (by omega)

theorem above_bounds {n W v : Nat} (ok : above n W v = true) :
    v < 2^192 ∧ ∀ j, j < 4 → ln v j < 2^40 := by
  simp only [above,aboveG,Bool.and_eq_true] at ok
  have h : v &&& low = v := Nat.eq_of_beq_eq_true ok.1.1
  refine ⟨by rw [← h]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide),?_⟩
  intro j hj
  have hm : ∀ j, j < 4 → ln low j = 2^40-1 := by decide +kernel
  rw [← h,ln_and,hm j hj]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem above_sound {n W v : Nat} (ok : above n W v = true)
    (a j : Nat) (ha : a < n) (hj : j < 4) : ln v j ≤ ln W (4*a+j) := by
  obtain ⟨hv,hs⟩ := above_bounds ok
  simp only [above,aboveG,Bool.and_eq_true] at ok
  have le : v * rep n ≤ W := Nat.le_of_ble_eq_true ok.1.2
  have hg : (W - v * rep n) &&& (top * rep n) = 0 :=
    Nat.eq_of_beq_eq_true ok.2
  have small : ∀ i, i ≤ 4*a+j → ln (W-v*rep n) i + ln (v*rep n) i < 2^48 := by
    intro i hi
    have he : 4*(i/4) + i%4 = i := by omega
    have hr (z : Nat) (hz : z < 2^192) : ln (z * rep n) i = ln z (i%4) := by
      have t := ln_rep (n := n) hz (i/4) (i%4) (by omega) (by omega)
      rw [he] at t
      exact t
    have guard_i : ∀ k, k < 4 → ln top k = 2^47 := by decide +kernel
    have h := congrArg (fun x => ln x i) hg
    change ln ((W-v*rep n) &&& (top*rep n)) i = ln 0 i at h
    rw [ln_and,hr top (by decide),guard_i _ (by omega),show ln 0 i = 0 by simp [ln]] at h
    have hbit := congrArg (fun x => x / 2^47) h
    change (ln (W-v*rep n) i &&& 2^47) / 2^47 = 0 at hbit
    rw [Nat.and_div_two_pow,Nat.div_self (by decide),Nat.and_one_is_mod] at hbit
    have lim : ln (W-v*rep n) i < 2^48 := Nat.mod_lt _ (by decide)
    rw [hr v hv]
    have := hs (i%4) (by omega)
    omega
  have eq := ln_add _ _ _ small
  rw [Nat.sub_add_cancel le,ln_rep hv a j ha hj] at eq
  rw [eq]
  exact Nat.le_add_left _ _

end Packed4.Compare
