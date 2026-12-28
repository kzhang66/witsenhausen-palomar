module
public import Init
@[expose] public section

/- Kaiqing Zhang, AI-assisted. Update four unsigned 47-bit values together.
   Each value occupies a 48-bit lane, with the top bit reserved for comparison. -/
namespace Packed4

def ln (w a : Nat) : Nat := (w >>> (48*a)) % 2^48
def get4 (w a : Nat) : Nat :=
  Nat.land (Nat.shiftRight w (Nat.mul 192 a)) (2^192-1)

def guard4 : Nat := 0x800000000000800000000000800000000000800000000000
def ones4 : Nat := 0x1000000000001000000000001000000000001

def delta (x y : Nat) : Nat :=
  let d := Nat.sub (Nat.add guard4 y) x
  let flags := Nat.land (Nat.shiftRight d 47) ones4
  Nat.land d (Nat.mul 0x7fffffffffff flags)

def raise (W a v : Nat) : Nat :=
  let p := Nat.mul 192 a
  let x := Nat.land (Nat.shiftRight W p) 0xffffffffffffffffffffffffffffffffffffffffffffffff
  Nat.add W (Nat.shiftLeft (delta x v) p)

theorem ln_div (w a : Nat) : ln w a = w / 2^(48*a) % 2^48 := by
  rw [ln, Nat.shiftRight_eq_div_pow]

theorem ln_zero (w : Nat) : ln w 0 = w % 2^48 := by simp [ln]

theorem ln_succ (w a : Nat) : ln w (a+1) = ln (w / 2^48) a := by
  rw [ln_div, ln_div, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 3
  omega

theorem ln_and (w v a : Nat) : ln (w &&& v) a = ln w a &&& ln v a := by
  rw [ln, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]
  rfl

/- A digitwise affine expression is exact when no digit borrows or carries.
   The same lemma handles guard addition, mask expansion, and the final update. -/
theorem mix (n x y z c : Nat) (hx : x < 2^(48*n)) (hy : y < 2^(48*n))
    (hz : z < 2^(48*n))
    (h : ∀ j < n, ln z j ≤ ln x j + c * ln y j ∧ ln x j + c * ln y j - ln z j < 2^48) :
    z ≤ x + c*y ∧ x + c*y - z < 2^(48*n) ∧
      ∀ j < n, ln (x + c*y - z) j = ln x j + c * ln y j - ln z j := by
  induction n generalizing x y z with
  | zero =>
    simp only [Nat.mul_zero, Nat.pow_zero] at *
    have : y = 0 := by omega
    simp [this]
    omega
  | succ n ih =>
    rw [show 48*(n+1) = 48+48*n by omega, Nat.pow_add] at hx hy hz ⊢
    have lo := h 0 (by omega)
    simp only [ln_zero] at lo
    obtain ⟨h1,h2,h3⟩ := ih (x/2^48) (y/2^48) (z/2^48)
      (by omega) (by omega) (by omega) (by
        intro i hi
        simp only [← ln_succ]
        exact h (i+1) (by omega))
    have splitXY : x + c*y =
        (x%2^48 + c*(y%2^48)) + 2^48 * (x/2^48 + c*(y/2^48)) := by
      rw [Nat.mul_add (2^48), Nat.mul_left_comm (2^48) c, Nat.add_add_add_comm,
        Nat.mod_add_div, ← Nat.mul_add, Nat.mod_add_div]
    have e : x + c*y - z =
        (x%2^48 + c*(y%2^48) - z%2^48) + 2^48 * (x/2^48 + c*(y/2^48) - z/2^48) := by
      omega
    refine ⟨by omega, by omega, ?_⟩
    intro j hj
    cases j with
    | zero =>
      simp only [ln_zero, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lo.2]
    | succ j =>
      simp only [ln_succ, e, Nat.add_mul_div_left _ _ (by decide : 0 < 2^48),
        Nat.div_eq_of_lt lo.2, Nat.zero_add]
      exact h3 j (by omega)

theorem flag_lane (d j : Nat) (hj : j < 4) :
    ln ((d >>> 47) &&& ones4) j = ln d j / 2^47 := by
  have o : ∀ k, k < 4 → ln ones4 k = 1 := by decide +kernel
  rw [ln_and, o _ hj, Nat.and_one_is_mod]
  unfold ln
  rw [← Nat.shiftRight_add, Nat.add_comm, Nat.shiftRight_add,
      Nat.shiftRight_eq_div_pow _ 47]
  omega

@[simp] theorem ln_nil (j : Nat) : ln 0 j = 0 := by simp [ln]

theorem mask_lane (d j : Nat) (hj : j < 4) :
    ln ((2^47-1) * ((d >>> 47) &&& ones4)) j = (2^47-1) * (ln d j / 2^47) := by
  have h := mix 4 0 ((d >>> 47) &&& ones4) 0 (2^47-1) (by decide)
    (Nat.and_lt_two_pow _ (by decide)) (by decide) (by
      intro i hi
      rw [flag_lane _ _ hi, ln_nil]
      have l : ln d i < 2^48 := Nat.mod_lt _ (by decide)
      omega)
  simpa only [Nat.zero_add, Nat.sub_zero, ln_nil, flag_lane _ _ hj] using h.2.2 j hj

theorem guard_lane : ∀ j, j < 4 → ln guard4 j = 2^47 := by decide +kernel

theorem delta_spec (x y : Nat) (hx : x < 2^192) (hy : y < 2^192)
    (wx : ∀ j < 4, ln x j < 2^47) (wy : ∀ j < 4, ln y j < 2^47) :
    x + delta x y < 2^192 ∧ ∀ j < 4, ln (x + delta x y) j = max (ln x j) (ln y j) := by
  let d := guard4 + y - x
  have hd : d < 2^192 ∧ ∀ j < 4, ln d j = 2^47 + ln y j - ln x j := by
    have p := mix 4 guard4 y x 1 (by decide) hy hx (by
      intro j hj
      rw [guard_lane j hj, Nat.one_mul]
      have := wx j hj
      have := wy j hj
      omega)
    exact ⟨by simpa only [Nat.one_mul] using p.2.1, fun j hj => by
      simpa only [Nat.one_mul, guard_lane j hj] using p.2.2 j hj⟩
  have hdelta : delta x y = d &&& ((2^47-1) * ((d >>> 47) &&& ones4)) := rfl
  have hb : delta x y < 2^192 := by
    rw [hdelta]
    exact Nat.lt_of_le_of_lt Nat.and_le_left hd.1
  have hl : ∀ j < 4, ln (delta x y) j = ln y j - ln x j := by
    intro j hj
    have h1 := wx j hj
    have h2 := wy j hj
    rw [hdelta, ln_and, mask_lane d j hj, hd.2 j hj]
    by_cases p : ln x j ≤ ln y j
    · rw [show (2^47 + ln y j - ln x j)/2^47 = 1 by omega,
        Nat.mul_one, Nat.and_two_pow_sub_one_eq_mod]
      omega
    · rw [show (2^47 + ln y j - ln x j)/2^47 = 0 by omega,
        Nat.mul_zero, Nat.and_zero]
      omega
  have h := mix 4 x (delta x y) 0 1 hx hb (by decide) (by
    intro j hj
    rw [hl j hj, Nat.one_mul, ln_nil]
    have := wx j hj
    have := wy j hj
    omega)
  simp only [Nat.one_mul, Nat.sub_zero, ln_nil] at h
  refine ⟨h.2.1, fun j hj => ?_⟩
  rw [h.2.2 j hj, hl j hj]
  omega

theorem get4_div (w a : Nat) : get4 w a = w / 2^(192*a) % 2^192 := by
  change ((w >>> (192*a)) &&& (2^192-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem ln_get4 (w a j : Nat) (hj : j < 4) : ln (get4 w a) j = ln w (4*a+j) := by
  let x := w / 2^(192*a)
  have h : 2^(48*j) * 2^48 ∣ 2^192 := by
    rw [← Nat.pow_add]
    exact Nat.pow_dvd_pow _ (by omega)
  rw [get4_div, ln_div, ln_div, show 48*(4*a+j) = 192*a + 48*j by omega,
    Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self _ (2^(48*j)) (2^48),
    ← Nat.mod_mul_right_div_self x (2^(48*j)) (2^48),
    Nat.mod_mod_of_dvd x h]

theorem get4_raise (w a u : Nat) (h : get4 w a + u < 2^192) (b : Nat) :
    get4 (w + u <<< (192*a)) b = if b = a then get4 w a + u else get4 w b := by
  rw [Nat.shiftLeft_eq]
  simp only [get4_div] at *
  rcases Nat.lt_trichotomy b a with q | q | q
  · rw [ite_eq_right (Nat.ne_of_lt q)]
    have e : 2^(192*a) = 2^(192*b) * (2^192 * 2^(192*(a-b-1))) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [e, Nat.mul_left_comm u, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.mul_left_comm u, Nat.add_mul_mod_self_left]
  · subst b
    rw [ite_eq_left rfl, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.add_mod,
      Nat.mod_eq_of_lt (show u < 2^192 by omega), Nat.mod_eq_of_lt h]
  · rw [ite_eq_right (Nat.ne_of_gt q)]
    have e : 2^(192*b) = 2^(192*a) * (2^192 * 2^(192*(b-a-1))) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul w,
      ← Nat.div_div_eq_div_mul (w / 2^(192*a)),
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
    congr 2
    omega

/- Only four guard flags and four payload lanes are visible to the two masks.
   It is therefore safe to omit the initial truncation of v, including when
   the caller supplies additional bits above its fourth lane. -/
theorem and_congr {x y m n : Nat} (e : x % 2^n = y % 2^n) (hm : m < 2^n) :
    x &&& m = y &&& m := by
  rw [← Nat.mod_eq_of_lt (Nat.and_lt_two_pow x hm),
      ← Nat.mod_eq_of_lt (Nat.and_lt_two_pow y hm), Nat.and_mod_two_pow,
      Nat.and_mod_two_pow, e]

theorem delta_clip (x v : Nat) (hx : x < 2^192) (wx : ∀ j < 4, ln x j < 2^47) :
    delta x v = delta x (get4 v 0) := by
  have le : x ≤ guard4 := by
    have h := mix 4 guard4 0 x 0 (by decide) (by decide) hx (by
      intro j hj
      rw [guard_lane j hj, Nat.zero_mul, Nat.add_zero]
      have := wx j hj
      omega)
    simpa only [Nat.zero_mul, Nat.add_zero] using h.1
  let d := guard4 + v - x
  let t := guard4 + get4 v 0 - x
  have e : d % 2^192 = t % 2^192 := by
    unfold d t
    rw [Nat.sub_add_comm le, Nat.sub_add_comm le, get4_div, Nat.mul_zero, Nat.pow_zero,
      Nat.div_one, Nat.add_mod_mod]
  have flags : (d >>> 47) &&& ones4 = (t >>> 47) &&& ones4 := by
    apply and_congr (n := 145) _ (by decide)
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self,
        ← Nat.mod_mul_right_div_self]
    exact congrArg (· / 2^47) e
  change d &&& ((2^47-1) * ((d >>> 47) &&& ones4)) =
    t &&& ((2^47-1) * ((t >>> 47) &&& ones4))
  rw [flags]
  exact and_congr e (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ Nat.and_le_right) (by decide))

theorem raise_eq (W a v : Nat) (hw : ∀ j, ln W (4*a+j) < 2^47 ∨ 4 ≤ j)
    (hv : ∀ j, ln v j < 2^47 ∨ 4 ≤ j) (b j : Nat) (hj : j < 4) :
    ln (raise W a v) (4*b+j) =
      if b = a then max (ln W (4*b+j)) (ln v j) else ln W (4*b+j) := by
  have hx : get4 W a < 2^192 := by rw [get4_div]; exact Nat.mod_lt _ (by decide)
  have wx : ∀ t < 4, ln (get4 W a) t < 2^47 := by
    intro t ht
    rw [ln_get4 W a t ht]
    exact (hw t).resolve_right (Nat.not_le.mpr ht)
  have q := delta_spec (get4 W a) (get4 v 0) hx
    (by rw [get4_div]; exact Nat.mod_lt _ (by decide)) wx
    (by
      intro t ht
      rw [ln_get4 v 0 t ht, Nat.mul_zero, Nat.zero_add]
      exact (hv t).resolve_right (Nat.not_le.mpr ht))
  change ln (W + (delta (get4 W a) v <<< (192*a))) (4*b+j) = _
  rw [delta_clip _ _ hx wx, ← ln_get4 _ b j hj, get4_raise _ _ _ q.1]
  by_cases e : b = a
  · subst b
    rw [ite_eq_left rfl, ite_eq_left rfl, q.2 j hj, ln_get4 _ _ _ hj, ln_get4 _ _ _ hj,
      Nat.mul_zero, Nat.zero_add]
  · rw [ite_eq_right e, ite_eq_right e, ln_get4 _ _ _ hj]

end Packed4
#print axioms Packed4.raise_eq
