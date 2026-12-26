/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CS0

@[expose] public section

/-! Lane C: the walk is a loop over the slots; invariant along the loop. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace Pan

/-- one point of the walk for slots of `w` bits -/
noncomputable def c_stp (hm t0 w a b l : ℕ) (s : St) : St := solve hm t0 (a/2^(w*l)%2^w) (b/2^(w*l)%2^w) s
noncomputable def run (hm t0 w a b : ℕ) (n : ℕ) (s : St) : St := (List.range n).foldl (fun s l => c_stp hm t0 w a b l s) s

theorem solve_bad (hm t0 a n : ℕ) : solve hm t0 a n .bad = .bad := rfl
theorem run_bad (hm t0 w a b n : ℕ) : run hm t0 w a b n .bad = .bad := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, List.range_succ, List.foldl_append, ← run, ih]; rfl
theorem run_succ (hm t0 w a b n : ℕ) (s : St) : run hm t0 w a b (n+1) s = c_stp hm t0 w a b n (run hm t0 w a b n s) := by
  rw [run, List.range_succ, List.foldl_append]; rfl
theorem stF_eq (s : St) (k : St → St) (hk : k .bad = .bad) : stF s k = k s := by cases s; exact hk.symm; rfl

theorem halves_eq (h a b c e : ℕ) (k : ℕ → ℕ → ℕ → ℕ → St) : halves h (Nat.pred (Nat.shiftLeft 1 h)) a b c e k = k (a/2^h) (b/2^h) (c%2^h) (e%2^h) := by
  have h1 : ∀ c, Nat.land c (Nat.pred (Nat.shiftLeft 1 h)) = c%2^h := fun c => by
    show c &&& (1 <<< h - 1) = _
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
  rw [halves]; simp only [fc_eq, h1]
  rw [show Nat.shiftRight a h = a/2^h from Nat.shiftRight_eq_div_pow _ _, show Nat.shiftRight b h = b/2^h from Nat.shiftRight_eq_div_pow _ _]

theorem walk_zero (hm t0 n w a b c e : ℕ) (s : St) : walk hm t0 0 n w a b c e s = gd (Nat.ble 1 n) s (solve hm t0 (a+c) (b+e) s) := rfl
theorem walk_succ (hm t0 d n w a b c e : ℕ) (s : St) : walk hm t0 (d+1) n w a b c e s = gd (Nat.ble 1 n) s
      (fc (Nat.shiftRight w 1) fun h => fc (Nat.pred (Nat.shiftLeft 1 h)) fun M => fc (Nat.shiftLeft 1 d) fun z =>
        stF (halves h M c e a b fun c e a b => walk hm t0 d n h a b c e s) fun s =>
          gd (Nat.ble n z) (halves h M a b c e fun a b c e => walk hm t0 d (Nat.sub n z) h a b c e s) s) := rfl

theorem slot_lo {w a l H : ℕ} (h : w*l+w ≤ H) : a%2^H/2^(w*l)%2^w = a/2^(w*l)%2^w := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show w*l+w+r = w*l+(w+r) by ring, pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
theorem slot_hi {w a l z : ℕ} : a/2^(w*z)/2^(w*l)%2^w = a/2^(w*(z+l))%2^w := by
  rw [Nat.div_div_eq_div_mul, ← pow_add, ← mul_add]

theorem run_congr {hm t0 w a b a' b' n : ℕ} {s : St} (h : ∀ l < n, a/2^(w*l)%2^w = a'/2^(w*l)%2^w ∧ b/2^(w*l)%2^w = b'/2^(w*l)%2^w) :
    run hm t0 w a b n s = run hm t0 w a' b' n s := by
  induction n with
  | zero => simp only [run, List.range_zero, List.foldl_nil]
  | succ n ih => rw [run_succ, run_succ, ih fun l hl => h l (by omega), c_stp, c_stp, (h n (by omega)).1, (h n (by omega)).2]
theorem run_add {hm t0 w a b a' b' z n : ℕ} {s : St} (h : ∀ l < n, a'/2^(w*l)%2^w = a/2^(w*(z+l))%2^w ∧ b'/2^(w*l)%2^w = b/2^(w*(z+l))%2^w) :
    run hm t0 w a b (z+n) s = run hm t0 w a' b' n (run hm t0 w a b z s) := by
  induction n with
  | zero => simp only [run, Nat.add_zero, List.range_zero, List.foldl_nil]
  | succ n ih => rw [← add_assoc, run_succ, run_succ, ih fun l hl => h l (by omega), c_stp, c_stp, (h n (by omega)).1, (h n (by omega)).2]

/-- **the walk is a loop** -/
theorem walk_eq (hm t0 w : ℕ) : ∀ (d n a b : ℕ) (s : St), a < 2^(w*2^d) → b < 2^(w*2^d) →
    walk hm t0 d n (w*2^d) a b 0 0 s = run hm t0 w a b (min n (2^d)) s := by
  intro d; induction d with
  | zero =>
    intro n a b s ha hb
    rw [walk_zero, gd_eq, pow_zero]
    rw [pow_zero, mul_one] at ha hb
    split_ifs with h
    · have h1 : 1 ≤ n := Nat.le_of_ble_eq_true h
      rw [min_eq_right h1, show (1:ℕ) = 0+1 from rfl, run_succ, c_stp]
      simp only [mul_zero, pow_zero, Nat.div_one, add_zero]
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; rfl
    · have h1 : n = 0 := by by_contra hh; exact h (Nat.ble_eq_true_of_le (Nat.one_le_iff_ne_zero.mpr hh))
      subst h1; rfl
  | succ d ih =>
    intro n a b s ha hb
    rw [walk_succ, gd_eq]
    split_ifs with h
    swap
    · have h1 : n = 0 := by by_contra hh; exact h (Nat.ble_eq_true_of_le (Nat.one_le_iff_ne_zero.mpr hh))
      subst h1; rw [Nat.zero_min]; rfl
    have h1 : Nat.shiftRight (w*2^(d+1)) 1 = w*2^d := by
      show _ >>> 1 = _; rw [Nat.shiftRight_eq_div_pow, pow_succ, pow_one, ← mul_assoc, Nat.mul_div_cancel _ (by norm_num)]
    have h2 : Nat.shiftLeft 1 d = 2^d := by show 1 <<< d = _; rw [Nat.shiftLeft_eq, one_mul]
    have h3 : 2^(w*2^(d+1)) = 2^(w*2^d)*2^(w*2^d) := by rw [← pow_add]; congr 1; ring
    have hp : 0 < 2^(w*2^d) := by positivity
    rw [fc_eq, fc_eq, fc_eq, h1, h2]
    simp only [halves_eq, Nat.zero_div, Nat.zero_mod]
    rw [stF_eq]
    swap
    · rw [gd_eq]; split_ifs
      · rfl
      · rw [ih _ _ _ _ (Nat.div_lt_of_lt_mul (h3 ▸ ha)) (Nat.div_lt_of_lt_mul (h3 ▸ hb)), run_bad]
    rw [ih _ _ _ _ (Nat.mod_lt _ hp) (Nat.mod_lt _ hp), ih _ _ _ _ (Nat.div_lt_of_lt_mul (h3 ▸ ha)) (Nat.div_lt_of_lt_mul (h3 ▸ hb))]
    have h4 : ∀ m ≤ 2^d, ∀ l < m, w*l+w ≤ w*2^d := fun m hm l hl => by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    rw [run_congr (n := min n (2^d)) (a' := a) (b' := b) fun l hl => ⟨slot_lo (h4 _ (min_le_right _ _) l hl), slot_lo (h4 _ (min_le_right _ _) l hl)⟩, gd_eq]
    split_ifs with h5
    · have h6 : n ≤ 2^d := Nat.le_of_ble_eq_true h5
      rw [min_eq_left h6, min_eq_left (h6.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    · have h6 : 2^d < n := by by_contra hh; exact h5 (Nat.ble_eq_true_of_le (by omega))
      rw [min_eq_right h6.le, show min n (2^(d+1)) = 2^d+min (Nat.sub n (2^d)) (2^d) by
        rw [pow_succ]; show _ = 2^d+min (n-2^d) (2^d); omega]
      exact (run_add fun l _ => ⟨slot_hi, slot_hi⟩).symm

/-- an invariant `I` of the exponent and a property `Q` of the results -/
theorem run_ok {hm t0 w a b : ℕ} {I : ℕ → ℕ → Prop} {Q : ℕ → ℕ × ℕ → Prop} {n : ℕ}
    (step : ∀ l < n, ∀ e qs bs out e₁ q₁ b₁ out₁, I l e → c_stp hm t0 w a b l (.ok e qs bs out) = .ok e₁ q₁ b₁ out₁ →
      I (l+1) e₁ ∧ ∃ x, out₁ = x::out ∧ Q l x) {e qs bs : ℕ} {out : List (ℕ × ℕ)} (h0 : I 0 e) :
    ∀ m ≤ n, ∀ {e₁ q₁ b₁ out₁}, run hm t0 w a b m (.ok e qs bs out) = .ok e₁ q₁ b₁ out₁ →
      I m e₁ ∧ ∃ L : List (ℕ × ℕ), out₁ = L++out ∧ L.length = m ∧ ∀ l < m, Q (m-1-l) (L.getD l (0,0)) := by
  intro m; induction m with
  | zero => intro _ e₁ q₁ b₁ out₁ h; injection h with h1 h2 h3 h4; subst h1; exact ⟨h0, [], h4.symm, rfl, fun l hl => absurd hl (by omega)⟩
  | succ m ih =>
    intro hmn e₁ q₁ b₁ out₁ h
    rw [run_succ] at h
    rcases hs : run hm t0 w a b m (.ok e qs bs out) with _ | ⟨e₂, q₂, b₂, out₂⟩
    · rw [hs] at h; cases h
    rw [hs] at h
    obtain ⟨h1, L, h2, h3, h4⟩ := ih (by omega) hs
    obtain ⟨h5, x, h6, h7⟩ := step m (by omega) _ _ _ _ _ _ _ _ h1 h
    refine ⟨h5, x::L, by rw [h6, h2]; rfl, by simp [h3], fun l hl => ?_⟩
    cases l with
    | zero => simpa using h7
    | succ l => have := h4 l (by omega); rw [show m+1-1-(l+1) = m-1-l by omega]; simpa using this
end Pan
