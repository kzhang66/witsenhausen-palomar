module
public import WitsBounds.Z4CpNode
@[expose] public section

/- Kaiqing Zhang, AI-assisted. Each record holds a 128-bit path followed
   by four 48-bit values. Nodes interleave the leaf indices by parity. -/
namespace ContactsV3.Row.Compact4.Vec

inductive YT4 where
  | leaf (w : Nat) : YT4
  | node (l r : YT4) : YT4

noncomputable def YT4.get (t : YT4) : Nat → Nat :=
  YT4.rec (motive := fun _ => Nat → Nat) (fun w k => Nat.shiftRight w (Nat.mul 320 k))
    (fun _ _ L R k => Nat.rec (motive := fun _ => Nat) (L (Nat.div k 2)) (fun _ _ => R (Nat.div k 2)) (Nat.mod k 2)) t

noncomputable def YT4.rd (t : YT4) (k : Nat) : Nat := Nat.mod (t.get k) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- every record of every page satisfies `Q` -/
def AllY (Q : Nat → Nat → Prop) (t : YT4) : Prop := ∀ k, Q (pth (t.rd k)) (vl (t.rd k))

theorem AllY.node {Q : Nat → Nat → Prop} {l r : YT4} (hl : AllY Q l) (hr : AllY Q r) :
    AllY Q (.node l r) := by
  intro k
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have e : (YT4.node l r).rd k = l.rd (k/2) := by
      change Nat.mod (Nat.rec (motive := fun _ => Nat) _ _ (k % 2)) _ = _
      rw [h]; rfl
    rw [e]; exact hl _
  · have e : (YT4.node l r).rd k = r.rd (k/2) := by
      change Nat.mod (Nat.rec (motive := fun _ => Nat) _ _ (k % 2)) _ = _
      rw [h]; rfl
    rw [e]; exact hr _

theorem AllY.leaf {Q : Nat → Nat → Prop} (w n : Nat) (h0 : Q 0 0)
    (hw : Nat.blt w (Nat.pow 2 (Nat.mul 320 n)) = true)
    (h : ∀ k, k < n → Q (pth ((YT4.leaf w).rd k)) (vl ((YT4.leaf w).rd k))) : AllY Q (.leaf w) := by
  intro k
  by_cases c : k < n
  · exact h k c
  have : (YT4.leaf w).rd k = 0 := by
    change (w >>> (320*k)) % _ = 0
    have hw' : w < 2^(320*n) := Nat.ble_eq.mp hw
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hw'
      (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [this]
  exact h0

theorem AllY.fst {Q : Nat → Nat → Prop} {l r : YT4} (h : AllY Q (.node l r)) : AllY Q l := by
  intro k
  have := h (2*k)
  have e : (YT4.node l r).rd (2*k) = l.rd k := by
    change Nat.mod (Nat.rec (motive := fun _ => Nat) (l.get ((2*k)/2)) _ ((2*k) % 2)) _ = _
    rw [show (2*k)%2 = 0 by omega, show (2*k)/2 = k by omega]; rfl
  rwa [e] at this

theorem AllY.snd {Q : Nat → Nat → Prop} {l r : YT4} (h : AllY Q (.node l r)) : AllY Q r := by
  intro k
  have := h (2*k+1)
  have e : (YT4.node l r).rd (2*k+1) = r.rd k := by
    change Nat.mod (Nat.rec (motive := fun _ => Nat) _ (fun _ _ => r.get ((2*k+1)/2)) ((2*k+1) % 2)) _ = _
    rw [show (2*k+1)%2 = 1 by omega, show (2*k+1)/2 = k by omega]; rfl
  rwa [e] at this

/-- a run of `c` records of `w`, starting at record `a`, put in front of `r` -/
abbrev join4 (w a c r : Nat) : Nat :=
  Nat.add (Nat.mod (Nat.shiftRight w (Nat.mul 320 a)) (Nat.pow 2 (Nat.mul 320 c))) (Nat.shiftLeft r (Nat.mul 320 c))

set_option exponentiation.threshold 320 in
theorem AllY.join {Q : Nat → Nat → Prop} {w r : Nat} (a c : Nat) (h : AllY Q (.leaf w))
    (h' : AllY Q (.leaf r)) : AllY Q (.leaf (join4 w a c r)) := by
  intro k
  by_cases q : k < c
  · have e : (YT4.leaf (join4 w a c r)).rd k = (YT4.leaf w).rd (a+k) := by
      change ((w >>> (320*a)) % 2^(320*c) + r <<< (320*c)) >>> (320*k) % 2^320 = w >>> (320*(a+k)) % 2^320
      have s : 2^(320*c) = 2^(320*k) * (2^320 * 2^(320*(c-k-1))) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        show 320*(a+k) = 320*a + 320*k by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      generalize w / 2^(320*a) = x
      rw [s, Nat.mul_left_comm r, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.mul_left_comm r, Nat.add_mul_mod_self_left, Nat.mod_mul_right_div_self,
        Nat.mod_mul_right_mod]
    rw [e]; exact h _
  · have e : (YT4.leaf (join4 w a c r)).rd k = (YT4.leaf r).rd (k-c) := by
      change ((w >>> (320*a)) % 2^(320*c) + r <<< (320*c)) >>> (320*k) % 2^320 = r >>> (320*(k-c)) % 2^320
      rw [show 320*k = 320*c + 320*(k-c) by omega, Nat.shiftRight_add]
      congr 2
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide))), Nat.zero_add]
    rw [e]; exact h' _

end ContactsV3.Row.Compact4.Vec
