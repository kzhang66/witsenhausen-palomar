module
public import WitsBounds.Z3CpBase
@[expose] public section
/- Kaiqing Zhang, AI-assisted. Kernel program for one page of histories.
   Claims for all actions are kept in one number with 48-bit places. -/
namespace ContactsV3.Row.Compact3
open Four.Row

/-! ### packed places -/

def ln (w a : Nat) : Nat := (w >>> (48*a)) % 2^48
def lr (w a : Nat) : Nat := (w >>> (40*a)) % 2^40

theorem ln_div (w a : Nat) : ln w a = w / 2^(48*a) % 2^48 := by
  rw [ln, Nat.shiftRight_eq_div_pow]

theorem ln_raise (w a u : Nat) (h : ln w a + u < 2^48) (b : Nat) :
    ln (w + u <<< (48*a)) b = if b = a then ln w a + u else ln w b := by
  rw [Nat.shiftLeft_eq]
  simp only [ln_div] at *
  rcases Nat.lt_trichotomy b a with q | q | q
  · rw [ite_eq_right (Nat.ne_of_lt q)]
    have e : 2^(48*a) = 2^(48*b) * (2^48 * 2^(48*(a-b-1))) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [e, Nat.mul_left_comm u, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.mul_left_comm u, Nat.add_mul_mod_self_left]
  · subst b
    rw [ite_eq_left rfl, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.add_mod,
      Nat.mod_eq_of_lt (show u < 2^48 by omega), Nat.mod_eq_of_lt h]
  · rw [ite_eq_right (Nat.ne_of_gt q)]
    have e : 2^(48*b) = 2^(48*a) * (2^48 * 2^(48*(b-a-1))) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul w,
      ← Nat.div_div_eq_div_mul (w / 2^(48*a)),
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
    congr 2
    omega

def rep : Nat → Nat
  | 0 => 0
  | n+1 => 1 + 2^48 * rep n

theorem ln_zero (w : Nat) : ln w 0 = w % 2^48 := by simp [ln]
theorem ln_succ (w a : Nat) : ln w (a+1) = ln (w / 2^48) a := by
  rw [ln_div, ln_div, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 3
  omega

theorem ln_rep (v : Nat) (n : Nat) : ∀ c, (∀ a, a < n → ln c a + v < 2^48) →
    ∀ a, a < n → ln (c + v * rep n) a = ln c a + v := by
  induction n with
  | zero => intro c _ a h; omega
  | succ n ih =>
    intro c h a ha
    have h0 := h 0 (by omega)
    rw [ln_zero] at h0
    have e : (c + v * rep (n+1)) / 2^48 = c / 2^48 + v * rep n := by
      rw [rep, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, Nat.mul_left_comm v,
        Nat.add_mul_div_left _ _ (by decide)]
      omega
    cases a with
    | zero =>
      rw [ln_zero, ln_zero, rep, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc,
        Nat.mul_left_comm v, Nat.add_mul_mod_self_left]
      omega
    | succ a =>
      rw [ln_succ, ln_succ, e]
      refine ih _ (fun b hb => ?_) a (by omega)
      rw [← ln_succ]
      exact h (b+1) (by omega)

def reps : Nat := 0x1000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001
def guard : Nat := 0x800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000800000000000
theorem reps_eq : reps = rep 54 := by decide +kernel
theorem guard_bit : ∀ a, a < 54 → guard.testBit (48*a+47) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem ln_small (c a : Nat) (ha : a < 54) (h : Nat.land c guard = 0) : ln c a < 2^47 := by
  apply Nat.lt_of_not_le
  intro q
  have b := guard_bit a ha
  have z : (c &&& guard).testBit (48*a+47) = false := by
    change (Nat.land c guard).testBit _ = false
    rw [h]; simp
  rw [Nat.testBit_and, b, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq] at z
  have e : c / 2^(48*a+47) = c / 2^(48*a) / 2^47 := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  rw [ln_div] at q
  rw [e] at z
  generalize c / 2^(48*a) = x at *
  have : x / 2^47 % 2 = 1 := by omega
  simp [this] at z

noncomputable abbrev andB (a b : Bool) : Bool := Bool.rec false b a

theorem andB_iff {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

/-- all places are at least the second argument; repunit, guard word and cap are parameters -/
noncomputable def aboveG (w v r gd cap : Nat) : Bool :=
  andB (Nat.ble (Nat.mul v r) w)
  (andB (Nat.beq (Nat.land (Nat.sub w (Nat.mul v r)) gd) 0) (Nat.blt v cap))
noncomputable abbrev above (w v : Nat) : Bool := aboveG w v reps guard 0x800000000000

theorem le_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.ble_eq.mp h

theorem above_gen (n : Nat) {w v r : Nat} (hr : r = rep n) (h1 : v * r ≤ w) (h3 : v < 2^47)
    (s : ∀ b, b < n → ln (w - v*r) b < 2^47) : ∀ a, a < n → v ≤ ln w a := by
  intro a ha
  have e : w = (w - v*r) + v * rep n := by rw [← hr]; omega
  rw [e, ln_rep v n _ (fun b hb => by have := s b hb; omega) a ha]
  omega

theorem aboveG_spec {n w v r gd cap : Nat} (hr : r = rep n) (hc : cap ≤ 2^47)
    (hg : ∀ c a, a < n → Nat.land c gd = 0 → ln c a < 2^47)
    (h : aboveG w v r gd cap = true) : ∀ a, a < n → v ≤ ln w a := by
  obtain ⟨h1,h⟩ := andB_iff.mp h
  obtain ⟨h2,h3⟩ := andB_iff.mp h
  exact above_gen n hr (Nat.le_of_ble_eq_true h1) (Nat.lt_of_lt_of_le (le_of_blt h3) hc)
    (fun b hb => hg _ b hb (Nat.eq_of_beq_eq_true h2))

theorem above_spec {w v : Nat} (h : above w v = true) : ∀ a, a < 54 → v ≤ ln w a :=
  aboveG_spec reps_eq (by decide) (fun c a ha => ln_small c a ha) h

theorem ln_or (w m k a : Nat) (hm : m < 2^(48*k)) (ha : k ≤ a) : ln (Nat.lor w m) a = ln w a := by
  change ((w ||| m) >>> (48*a)) % _ = _
  rw [Nat.shiftRight_or_distrib]
  have : m >>> (48*a) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [this, Nat.or_zero, ln]

/-! ### paged tables -/

inductive PT where
  | leaf (w : Nat) : PT
  | node (l r : PT) : PT

noncomputable def PT.get (t : PT) : Nat → Nat :=
  PT.rec (motive := fun _ => Nat → Nat) (fun w k => Nat.shiftRight w (Nat.mul 168 k))
    (fun _ _ L R k => Nat.rec (motive := fun _ => Nat) (L (Nat.div k 2)) (fun _ _ => R (Nat.div k 2)) (Nat.mod k 2)) t

noncomputable def PT.rd (t : PT) (k : Nat) : Nat := Nat.mod (t.get k) 0x1000000000000000000000000000000000000000000

abbrev pth (r : Nat) : Nat := Nat.mod r 0x100000000000000000000000000000000
abbrev vl (r : Nat) : Nat := Nat.shiftRight r 128

theorem vl_lt (t : PT) (k : Nat) : vl (t.rd k) < 2^40 := by
  have h : t.rd k < 0x1000000000000000000000000000000000000000000 := Nat.mod_lt _ (by decide)
  change t.rd k >>> 128 < _
  rw [Nat.shiftRight_eq_div_pow]
  omega

/-- every record of every page satisfies `Q` -/
def AllR (Q : Nat → Nat → Prop) (t : PT) : Prop := ∀ k, Q (pth (t.rd k)) (vl (t.rd k))

theorem AllR.fst {Q : Nat → Nat → Prop} {l r : PT} (h : AllR Q (.node l r)) : AllR Q l := by
  intro k
  have := h (2*k)
  have e : (PT.node l r).rd (2*k) = l.rd k := by
    change Nat.mod (Nat.rec (motive := fun _ => Nat) (l.get ((2*k)/2)) _ ((2*k) % 2)) _ = _
    rw [show (2*k)%2 = 0 by omega, show (2*k)/2 = k by omega]; rfl
  rwa [e] at this
theorem AllR.snd {Q : Nat → Nat → Prop} {l r : PT} (h : AllR Q (.node l r)) : AllR Q r := by
  intro k
  have := h (2*k+1)
  have e : (PT.node l r).rd (2*k+1) = r.rd k := by
    change Nat.mod (Nat.rec (motive := fun _ => Nat) _ (fun _ _ => r.get ((2*k+1)/2)) ((2*k+1) % 2)) _ = _
    rw [show (2*k+1)%2 = 1 by omega, show (2*k+1)/2 = k by omega]; rfl
  rwa [e] at this
/-- a run of `c` records of `w`, starting at record `a`, put in front of `r` -/
abbrev join (w a c r : Nat) : Nat :=
  Nat.add (Nat.mod (Nat.shiftRight w (Nat.mul 168 a)) (Nat.pow 2 (Nat.mul 168 c))) (Nat.shiftLeft r (Nat.mul 168 c))

theorem AllR.join {Q : Nat → Nat → Prop} {w r : Nat} (a c : Nat) (h : AllR Q (.leaf w))
    (h' : AllR Q (.leaf r)) : AllR Q (.leaf (join w a c r)) := by
  intro k
  by_cases q : k < c
  · have e : (PT.leaf (Compact3.join w a c r)).rd k = (PT.leaf w).rd (a+k) := by
      change ((w >>> (168*a)) % 2^(168*c) + r <<< (168*c)) >>> (168*k) % 2^168 = w >>> (168*(a+k)) % 2^168
      have s : 2^(168*c) = 2^(168*k) * (2^168 * 2^(168*(c-k-1))) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        show 168*(a+k) = 168*a + 168*k by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      generalize w / 2^(168*a) = x
      rw [s, Nat.mul_left_comm r, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.mul_left_comm r, Nat.add_mul_mod_self_left, Nat.mod_mul_right_div_self,
        Nat.mod_mul_right_mod]
    rw [e]; exact h _
  · have e : (PT.leaf (Compact3.join w a c r)).rd k = (PT.leaf r).rd (k-c) := by
      change ((w >>> (168*a)) % 2^(168*c) + r <<< (168*c)) >>> (168*k) % 2^168 = r >>> (168*(k-c)) % 2^168
      rw [show 168*k = 168*c + 168*(k-c) by omega, Nat.shiftRight_add]
      congr 2
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide))), Nat.zero_add]
    rw [e]; exact h' _

theorem AllR.node {Q : Nat → Nat → Prop} {l r : PT} (hl : AllR Q l) (hr : AllR Q r) :
    AllR Q (.node l r) := by
  intro k
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have e : (PT.node l r).rd k = l.rd (k/2) := by
      change Nat.mod (Nat.rec (motive := fun _ => Nat) _ _ (k % 2)) _ = _
      rw [h]; rfl
    rw [e]; exact hl _
  · have e : (PT.node l r).rd k = r.rd (k/2) := by
      change Nat.mod (Nat.rec (motive := fun _ => Nat) _ _ (k % 2)) _ = _
      rw [h]; rfl
    rw [e]; exact hr _

theorem AllR.leaf {Q : Nat → Nat → Prop} (w n : Nat) (h0 : Q 0 0)
    (hw : Nat.blt w (Nat.pow 2 (Nat.mul 168 n)) = true)
    (h : ∀ k, k < n → Q (pth ((PT.leaf w).rd k)) (vl ((PT.leaf w).rd k))) : AllR Q (.leaf w) := by
  intro k
  by_cases c : k < n
  · exact h k c
  have : (PT.leaf w).rd k = 0 := by
    change (w >>> (168*k)) % _ = 0
    have hw' : w < 2^(168*n) := Nat.ble_eq.mp hw
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hw'
      (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [this]
  exact h0

/-! ### the program -/

inductive Stk where
  | nil : Stk
  | push (p e W R : Nat) (s : Stk) : Stk

noncomputable def Stk.tail (s : Stk) : Stk := Stk.rec .nil (fun _ _ _ _ s _ => s) s
noncomputable def Stk.pop (n : Nat) (s : Stk) : Stk := Nat.rec s (fun _ r => r.tail) n

section
variable (YT ST : PT) (star KF ON T : Nat)

/-- one use of a table entry of the next site, with a scatter charge -/
noncomputable abbrev useOK (p dep a m ry rs : Nat) : Bool :=
  andB (Nat.beq (Nat.mul (vl ry) (pth ry)) (Nat.mul (vl ry) (pth (Nat.add (Nat.mul 256 p) (Nat.succ a)))))
  (andB (Nat.beq (pth rs) (Nat.mod (Nat.sub (Nat.add KF (Nat.mul a ON)) p) (Nat.pow 2 (Nat.mul 8 m))))
  (andB (Nat.ble m dep) (Nat.blt a star)))

abbrev raise (W a v : Nat) : Nat :=
  Nat.add W (Nat.shiftLeft (Nat.sub v (Nat.mod (Nat.shiftRight W (Nat.mul 48 a)) 0x1000000000000)) (Nat.mul 48 a))

noncomputable def uses (p dep R : Nat) (K : Nat → Nat → Bool) (c : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) K
    (fun _ ih t W =>
      (fun tk =>
        (fun a m ry rs =>
          andB (useOK star KF ON p dep a m ry rs)
            (ih (Nat.succ t) (raise W a (Nat.add (Nat.add (Nat.mod (Nat.shiftRight R (Nat.mul 40 a)) 0x10000000000) (vl rs)) (vl ry)))))
        (Nat.mod tk 64) (Nat.mod (Nat.shiftRight tk 6) 32)
        (YT.rd (Nat.mod (Nat.shiftRight tk 11) 0x400000)) (ST.rd (Nat.shiftRight tk 33)))
      (Nat.mod (Nat.shiftRight T (Nat.mul 56 t)) 0x100000000000000)) c

/-- places below `x - d` belong to actions that are not allowed after `x` -/
def mask (d x : Nat) : Nat :=
  Nat.mul 0x7fffffffffff (Nat.mod reps (Nat.pow 2 (Nat.mul 48 (Nat.sub x d))))

/-- the work at one history, once its header and record are read -/
noncomputable def body (rows : PT) (d : Nat) (ih : Nat → Nat → Stk → Bool) (e t : Nat)
    (h dep p v : Nat) (st : Stk) : Bool :=
  Stk.rec (motive := fun _ => Bool) false
    (fun pp ep Wp Rp s _ =>
      andB (Nat.beq (Nat.mod p (Nat.pow 2 ep)) pp)
      (andB (Nat.ble ep (Nat.mul 8 dep))
      (andB (Nat.ble dep 16)
      (andB (Nat.ble (Nat.pow 2 (Nat.mul 8 dep)) (Nat.succ (Nat.mul 256 p)))
      (andB (Nat.blt p (Nat.pow 2 (Nat.mul 8 dep)))
      (Nat.rec (motive := fun _ => Bool)
        (uses YT ST star KF ON T p dep Rp
          (fun t W => andB (above W v)
            (ih (Nat.succ e) t (.push p (Nat.mul 8 dep) W Rp (.push pp ep Wp Rp s))))
          (Nat.shiftRight h 11) (Nat.succ t) Wp)
        (fun _ _ =>
          andB (Nat.beq dep 1)
            (uses YT ST star KF ON T p dep (rows.get (Nat.pred p))
            (fun t W => andB (above W v)
              (ih (Nat.succ e) t (.push p (Nat.mul 8 dep) W (rows.get (Nat.pred p)) (.push pp ep Wp Rp s))))
            (Nat.shiftRight h 11) (Nat.succ t) (Nat.lor Wp (mask d (Nat.pred p)))))
        (Nat.mod (Nat.shiftRight h 10) 2)))))))
    st

noncomputable def nodes (rows : PT) (d N : Nat) (fuel : Nat) : Nat → Nat → Stk → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Stk → Bool) (fun _ _ _ => true)
    (fun _ ih e t st =>
      (fun h rc => body YT ST star KF ON T rows d ih e t h (Nat.mod (Nat.shiftRight h 5) 32)
          (pth rc) (vl rc) (Stk.pop (Nat.mod h 32) st))
        (Nat.mod (Nat.shiftRight T (Nat.mul 56 t)) 0x100000000000000)
        (Nat.mod (Nat.shiftRight N (Nat.mul 168 e)) 0x1000000000000000000000000000000000000000000)) fuel

theorem nodes_succ (rows : PT) (d N : Nat) (fuel e t : Nat) (st : Stk) :
    nodes YT ST star KF ON T rows d N (fuel+1) e t st =
      body YT ST star KF ON T rows d (nodes YT ST star KF ON T rows d N fuel) e t
        (Nat.mod (Nat.shiftRight T (Nat.mul 56 t)) 0x100000000000000)
        (Nat.mod (Nat.shiftRight (Nat.mod (Nat.shiftRight T (Nat.mul 56 t)) 0x100000000000000) 5) 32)
        (pth ((PT.leaf N).rd e)) (vl ((PT.leaf N).rd e))
        (Stk.pop (Nat.mod (Nat.mod (Nat.shiftRight T (Nat.mul 56 t)) 0x100000000000000) 32) st) := rfl
end

/-! ### soundness -/

variable {g : Grid} {l : Links} {i : Nat}

/-- a frame speaks about every history that extends its word -/
def Fr (g : Grid) (l : Links) (i p e W R : Nat) : Prop :=
  ∀ z, Hist g z → enc z % 2^e = p →
    (∀ a, a < 54 → Act g l i z a (ln W a)) ∧ (∀ a, a < g.star → lr R a ≤ payment g l i a z)

noncomputable def SO (g : Grid) (l : Links) (i : Nat) (s : Stk) : Prop :=
  Stk.rec True (fun p e W R _ r => Fr g l i p e W R ∧ r) s

theorem SO.tail {s : Stk} (h : SO g l i s) : SO g l i s.tail := by
  cases s with
  | nil => trivial
  | push p e W R s => exact h.2

theorem SO.pop {s : Stk} (n : Nat) (h : SO g l i s) : SO g l i (s.pop n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.tail

theorem SO.push {p e W R : Nat} {s : Stk} (h : Fr g l i p e W R) (h' : SO g l i s) :
    SO g l i (.push p e W R s) := And.intro h h'

/-- claims for one fixed history -/
def Cl (g : Grid) (l : Links) (i : Nat) (z : List Nat) (W : Nat) : Prop :=
  ∀ a, a < 54 → Act g l i z a (ln W a)

theorem Cl.raise {z : List Nat} {W a v : Nat} (h : Cl g l i z W) (ha : Act g l i z a v)
    (hv : v < 2^48) : Cl g l i z (raise W a v) := by
  have hl : ln W a < 2^48 := Nat.mod_lt _ (by decide)
  intro b hb
  change Act g l i z b (ln (W + (v - ln W a) <<< (48*a)) b)
  rw [ln_raise _ _ _ (by omega)]
  split
  next e =>
    subst e
    have := (h b hb).max ha
    refine this.le ?_
    change _ ≤ max _ _
    omega
  next => exact h b hb

theorem top_add (d a : Nat) (n : Nat) : ∀ j, top d a j n = top d 0 j n + a * (top 0 0 0 n / 2) := by
  have key (n : Nat) : ∀ j, top d a j n = top d 0 j n + a * enc (List.replicate n 0) := by
    induction n with
    | zero => intro j; simp [top, enc]
    | succ n ih =>
      intro j
      rw [top, top, ih, List.replicate_succ, enc, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm a 256]
      omega
  have two (n : Nat) : ∀ j, top 0 0 j n = 2 * enc (List.replicate n 0) := by
    induction n with
    | zero => intro j; rfl
    | succ n ih => intro j; rw [top, ih, List.replicate_succ, enc]; omega
  intro j
  rw [key, two, Nat.mul_div_cancel_left _ (by decide)]

/-- constants of the grid that the program uses -/
structure Const (g : Grid) (star KF ON d : Nat) : Prop where
  star : star = g.star
  s55 : g.star = 53
  KF : KF = top g.d 0 1 16
  ON : ON = top 0 0 0 16 / 2
  d : d = g.d
  dle : g.d ≤ 5
  lim : 16 ≤ g.limit

theorem uses_sound {YT ST : PT} {star KF ON d T p dep R : Nat} (C : Const g star KF ON d)
    (hY : AllR (Ob g l (i+1)) YT) (hS : AllR (SOb g i) ST) {z : List Nat} (hz : Hist g z)
    (hp : enc z = p) (hd : z.length = dep) (h16 : dep ≤ 16)
    (hR : ∀ a, a < g.star → lr R a ≤ payment g l i a z)
    (K : Nat → Nat → Bool) (Q : Prop) (hK : ∀ t W, Cl g l i z W → K t W = true → Q) (c : Nat) :
    ∀ t W, Cl g l i z W → uses YT ST star KF ON T p dep R K c t W = true → Q := by
  induction c with
  | zero => intro t W hW h; exact hK t W hW h
  | succ c ih =>
    intro t W hW h
    unfold uses at h
    dsimp only at h
    generalize Nat.mod (Nat.shiftRight T (Nat.mul 56 t)) 0x100000000000000 = tk at h
    generalize Nat.mod tk 64 = a at h
    generalize Nat.mod (Nat.shiftRight tk 6) 32 = m at h
    generalize Nat.mod (Nat.shiftRight tk 11) 0x400000 = y at h
    generalize Nat.shiftRight tk 33 = s at h
    obtain ⟨h1,h2⟩ := andB_iff.mp h
    obtain ⟨c1,h1⟩ := andB_iff.mp h1
    obtain ⟨c2,h1⟩ := andB_iff.mp h1
    obtain ⟨c3,c4⟩ := andB_iff.mp h1
    have c1 := Nat.eq_of_beq_eq_true c1
    have c2 := Nat.eq_of_beq_eq_true c2
    have c3 : m ≤ dep := Nat.ble_eq.mp c3
    have c4 : a < g.star := C.star ▸ (Nat.ble_eq.mp c4 : a < star)
    have b1 := vl_lt YT y
    have b2 := vl_lt ST s
    have b3 : lr R a < 2^40 := Nat.mod_lt _ (by decide)
    refine ih _ _ (hW.raise (v := lr R a + vl (ST.rd s) + vl (YT.rd y)) ?_ (by omega)) h2
    have lt (x) (hx : x ∈ z) : x < 255 := by have := hz.lt x hx; have := C.s55; omega
    by_cases hal : allowed g a z = true
    · have hh : z.headD 0 ≤ g.d + a := by
        simp [allowed, Nat.ne_of_lt c4] at hal
        simpa using hal
      have hlen : (z.take m).length ≤ 16 := by rw [List.length_take]; omega
      have dl := C.dle
      have s5 := C.s55
      have sc : vl (ST.rd s) ≤ scatter g i a (z.take m) := by
        refine hS s a _ c4 hlen ?_
        rw [gap_word a hz (by omega) hh (by omega) m (by omega) (by omega), c2, hp, top_add g.d a 16 1]
        rw [C.KF, C.ON, show (256:Nat)^m = 2^(8*m) by rw [Nat.pow_mul]]
        rfl
      have pt : enc ((a::z).take 16) = pth (256*p + (a+1)) := by
        rw [enc_take (a::z) (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · exact lt x hx), enc, hp]
        change _ = (256*p + (a+1)) % _
        rw [Nat.add_comm]
      have hob : Ob g l (i+1) (pth (256*p + (a+1))) (vl (YT.rd y)) := by
        by_cases zv : vl (YT.rd y) = 0
        · rw [zv]; exact Ob.zero _ _ _ _
        · have c1 : vl (YT.rd y) * pth (YT.rd y) = vl (YT.rd y) * pth (256*p + (a+1)) := c1
          rw [← Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero zv) c1]
          exact hY y
      have st := act_step (l := l) hz c4 m (Nat.le_trans hlen C.lim) sc (fun _ => pt) hob
      exact st.le (by have := hR a c4; omega)
    · exact Act.blocked (by simpa using hal)

theorem uses_reach {YT ST : PT} {star KF ON T p dep R : Nat} (K : Nat → Nat → Bool) (c : Nat) :
    ∀ t W, uses YT ST star KF ON T p dep R K c t W = true → ∃ t W, K t W = true := by
  induction c with
  | zero => intro t W h; exact ⟨t,W,h⟩
  | succ c ih =>
    intro t W h
    unfold uses at h
    dsimp only at h
    generalize Nat.mod (Nat.shiftRight T (Nat.mul 56 t)) 0x100000000000000 = tk at h
    generalize YT.rd _ = u at h
    generalize ST.rd _ = w at h
    generalize Nat.mod tk 64 = a at h
    generalize Nat.mod (Nat.shiftRight tk 6) 32 = m at h
    exact ih _ _ (andB_iff.mp h).2

theorem mask_lt (d x : Nat) : mask d x < 2^(48*(x-d)) := by
  change 0x7fffffffffff * (reps % 2^(48*(x-d))) < _
  cases h : x - d with
  | zero => simp [Nat.mod_one]
  | succ k =>
    -- the residue is a shorter repunit
    have r (n k : Nat) : (2^48-1) * (rep n % 2^(48*k)) < 2^(48*k) := by
      induction k generalizing n with
      | zero => simp [Nat.mod_one]
      | succ k ih =>
        cases n with
        | zero => simp [rep, Nat.pow_pos]
        | succ n =>
          have e : rep (n+1) % 2^(48*(k+1)) = 1 + 2^48 * (rep n % 2^(48*k)) := by
            rw [rep, show 2^(48*(k+1)) = 2^48 * 2^(48*k) by rw [← Nat.pow_add]; congr 1; omega,
              Nat.mod_mul]
            have e1 : (1 + 2^48 * rep n) % 2^48 = 1 := by omega
            have e2 : (1 + 2^48 * rep n) / 2^48 = rep n := by omega
            rw [e1,e2]
          have := ih n
          rw [e, show 2^(48*(k+1)) = 2^48 * 2^(48*k) by rw [← Nat.pow_add]; congr 1; omega]
          generalize 2^(48*k) = u at *
          generalize rep n % u = v at *
          omega
    have := r 54 (k+1)
    rw [← reps_eq] at this
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide)) this

/-- rows of the immediate payments, one word per newest letter -/
def RowsOK (g : Grid) (l : Links) (i : Nat) (rows : PT) : Prop :=
  (∀ x, x < g.star → ∀ a, a < g.star → lr (rows.get x) a ≤ payment g l i a [x]) ∧
  (∀ a, a < g.star → lr (rows.get 53) a ≤ payment g l i a [])

def upto (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && upto f n
theorem upto_spec {f : Nat → Bool} {n : Nat} (h : upto f n = true) : ∀ k, k < n → f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    rw [upto, Bool.and_eq_true] at h
    intro k hk
    by_cases c : k = n
    · subst c; exact h.1
    · exact ih h.2 k (by omega)

noncomputable def rowsCheck (g : Grid) (l : Links) (i : Nat) (rows : PT) : Bool :=
  upto (fun x => upto (fun a => Nat.ble (lr (rows.get x) a) (payment g l i a [x])) g.star) g.star &&
  upto (fun a => Nat.ble (lr (rows.get 53) a) (payment g l i a [])) g.star

theorem rows_ok {rows : PT} (h : rowsCheck g l i rows = true) : RowsOK g l i rows := by
  unfold rowsCheck at h
  rw [Bool.and_eq_true] at h
  exact ⟨fun x hx a ha => Nat.le_of_ble_eq_true (upto_spec (upto_spec h.1 x hx) a ha),
    fun a ha => Nat.le_of_ble_eq_true (upto_spec h.2 a ha)⟩

theorem nodes_sound {YT ST rows : PT} {star KF ON T d N : Nat} (C : Const g star KF ON d)
    (hi : i < g.n)
    (hY : AllR (Ob g l (i+1)) YT) (hS : AllR (SOb g i) ST) (hrow : RowsOK g l i rows)
    (fuel : Nat) : ∀ e t st, SO g l i st →
      nodes YT ST star KF ON T rows d N fuel e t st = true →
      ∀ k, e ≤ k → k < e+fuel → Ob g l i (pth ((PT.leaf N).rd k)) (vl ((PT.leaf N).rd k)) := by
  induction fuel with
  | zero => intro e t st _ _ k h1 h2; omega
  | succ fuel ih =>
    intro e t st hst h
    rw [nodes_succ] at h
    generalize hrc : (PT.leaf N).rd e = rc at h
    generalize Nat.mod (Nat.shiftRight T (Nat.mul 56 t)) 0x100000000000000 = hd at h
    generalize Nat.mod (Nat.shiftRight hd 5) 32 = dep at h
    have hpop := hst.pop (Nat.mod hd 32)
    generalize Stk.pop (Nat.mod hd 32) st = st' at h hpop
    cases st' with
    | nil => cases h
    | push pp ep Wp Rp s =>
      unfold body at h
      dsimp only at h
      obtain ⟨c1,h⟩ := andB_iff.mp h
      obtain ⟨c2,h⟩ := andB_iff.mp h
      obtain ⟨c3,h⟩ := andB_iff.mp h
      obtain ⟨c4,h⟩ := andB_iff.mp h
      obtain ⟨c5,h⟩ := andB_iff.mp h
      generalize hpe : pth rc = p at *
      generalize hve : vl rc = v at *
      have c1 : p % 2^ep = pp := Nat.eq_of_beq_eq_true c1
      have c2 : ep ≤ 8*dep := Nat.ble_eq.mp c2
      have c3 : dep ≤ 16 := Nat.ble_eq.mp c3
      have c4 : 2^(8*dep) ≤ 256 * p + 1 := Nat.ble_eq.mp c4
      have c5 : p < 2^(8*dep) := le_of_blt c5
      have pw : (2:Nat)^(8*dep) = 256^dep := by rw [Nat.pow_mul]
      -- the common argument, for a payment row R and starting claims W0
      have main : ∀ (R W0 c t' : Nat),
          (∀ z, Hist g z → enc z = p → z.length = dep →
            Cl g l i z W0 ∧ ∀ a, a < g.star → lr R a ≤ payment g l i a z) →
          uses YT ST star KF ON T p dep R (fun t W => andB (above W v)
              (nodes YT ST star KF ON T rows d N fuel (Nat.succ e) t
                (.push p (Nat.mul 8 dep) W R (.push pp ep Wp Rp s)))) c t' W0 = true →
          ∀ k, e ≤ k → k < e+(fuel+1) →
            Ob g l i (pth ((PT.leaf N).rd k)) (vl ((PT.leaf N).rd k)) := by
        intro R W0 c t' start hu
        -- there is at least one word of this shape or the statement about it is empty
        have cut (z) (hz : Hist g z) (e0 : enc z % 2^(8*dep) = p) :
            Hist g (z.take dep) ∧ enc (z.take dep) = p ∧ (z.take dep).length = dep := by
          have lt (x) (hx : x ∈ z) : x < 255 := by have := hz.lt x hx; have := C.s55; omega
          have e1 : enc (z.take dep) = p := by rw [enc_take z lt dep, ← pw, e0]
          refine ⟨hz.take dep, e1, ?_⟩
          have h1 := enc_lt (z.take dep) (fun x hx => lt x (List.mem_of_mem_take hx))
          rw [e1] at h1
          have h2 : (z.take dep).length ≤ dep := by rw [List.length_take]; omega
          apply Nat.le_antisymm h2
          apply Nat.le_of_not_lt
          intro q
          have h3 : (256:Nat)^((z.take dep).length+1) ≤ 256^dep := Nat.pow_le_pow_right (by decide) q
          rw [Nat.pow_succ, ← pw] at h3
          omega
        by_cases ex : ∃ z, Hist g z ∧ enc z = p ∧ z.length = dep
        · obtain ⟨z0,hz0,ez,lz⟩ := ex
          have lt0 (x) (hx : x ∈ z0) : x < 255 := by have := hz0.lt x hx; have := C.s55; omega
          have uniq (z) (hz : Hist g z) (e0 : enc z % 2^(8*dep) = p) : z.take dep = z0 := by
            obtain ⟨u,v,w⟩ := cut z hz e0
            exact enc_inj (fun x hx => by have := u.lt x hx; have := C.s55; omega) lt0 (v.trans ez.symm)
          obtain ⟨cl,rw0⟩ := start z0 hz0 ez lz
          refine uses_sound C hY hS hz0 ez lz c3 rw0 _ _ ?_ c t' W0 cl hu
          intro t2 W2 cl2 h2
          obtain ⟨ab,go⟩ := andB_iff.mp h2
          have frame : Fr g l i p (Nat.mul 8 dep) W2 R := by
            intro z hz e0
            have u := uniq z hz e0
            have pre : z0 <+: z := u ▸ List.take_prefix dep z
            exact ⟨fun a ha => (cl2 a ha).mono pre, fun a ha =>
              Nat.le_trans (rw0 a ha) (payment_prefix g l i a pre)⟩
          have rest := ih (Nat.succ e) t2 (.push _ _ _ _ (.push _ _ _ _ _)) (SO.push frame hpop) go
          intro k k1 k2
          by_cases ke : k = e
          · subst ke
            rw [hrc, hpe, hve]
            intro z hz e0
            have u := uniq z hz (by rw [e0, Nat.mod_eq_of_lt c5])
            have pre : z0 <+: z := u ▸ List.take_prefix dep z
            refine Site.of_act hi (fun a ha => ?_)
            have := C.s55
            exact ((cl2 a (by omega)).mono pre).le (above_spec ab a (by omega))
          · exact rest k (by omega) (by omega)
        · -- no history has this word: run the program on an empty claim set
          have none (z) (hz : Hist g z) (e0 : enc z % 2^(8*dep) = p) : False := by
            obtain ⟨u,v,w⟩ := cut z hz e0
            exact ex ⟨_,u,v,w⟩
          obtain ⟨t2,W2,hh⟩ := uses_reach _ _ _ _ hu
          have go := (andB_iff.mp hh).2
          have rest := ih (Nat.succ e) t2 (.push _ _ _ _ (.push _ _ _ _ _))
            (SO.push (fun z hz e0 => (none z hz e0).elim) hpop) go
          intro k k1 k2
          by_cases ke : k = e
          · subst ke
            rw [hrc, hpe, hve]
            intro z hz e0
            exact (none z hz (by rw [e0, Nat.mod_eq_of_lt c5])).elim
          · exact rest k (by omega) (by omega)
      have parent (z) (hz : Hist g z) (e0 : enc z = p) := hpop.1 z hz (by rw [e0]; exact c1)
      rcases Nat.mod_two_eq_zero_or_one (Nat.shiftRight hd 10) with f | f
      · change Nat.rec (motive := fun _ => Bool) _ _ (Nat.shiftRight hd 10 % 2) = true at h
        rw [f] at h
        exact main Rp Wp _ _ (fun z hz e0 _ => parent z hz e0) h
      · change Nat.rec (motive := fun _ => Bool) _ _ (Nat.shiftRight hd 10 % 2) = true at h
        rw [f] at h
        obtain ⟨d1,h⟩ := andB_iff.mp h
        have d1 : dep = 1 := Nat.eq_of_beq_eq_true d1
        refine main (rows.get (Nat.pred p)) (Nat.lor Wp (mask d (Nat.pred p))) _ _ ?_ h
        intro z hz e0 lz
        obtain ⟨w1,_⟩ := parent z hz e0
        cases hz with
        | nil => simp [d1] at lz
        | cons x r hx hx' hr =>
          have : r = [] := List.length_eq_zero_iff.mp (by simp [d1] at lz; simpa using lz)
          subst this
          have px : Nat.pred p = x := by rw [← e0]; simp [enc]
          rw [px]
          refine ⟨?_, fun a ha => hrow.1 x hx a ha⟩
          intro a ha
          by_cases q : x - d ≤ a
          · rw [ln_or _ _ _ _ (mask_lt d x) q]
            exact w1 a ha
          · apply Act.blocked
            have h5 := C.s55
            have h6 := C.d
            have h7 : a ≠ g.star := by omega
            have h8 : ¬ (x ≤ g.d + a) := by omega
            simp [allowed, h7, h8]

/-- the frame below everything: only the action that forgets the history has a claim -/
theorem start_frame {YT : PT} {vs : Nat} (hs : g.star = 53)
    (hY : AllR (Ob g l (i+1)) YT) (y R : Nat) (h0 : pth (YT.rd y) = 0)
    (hR : ∀ a, a < g.star → lr R a ≤ payment g l i a [])
    (hv : vs ≤ movement g i 53 + vl (YT.rd y)) (hb : vs < 2^48) :
    Fr g l i 0 0 (vs <<< (48*53)) R := by
  intro z _ _
  refine ⟨?_, fun a ha => Nat.le_trans (hR a ha) (payment_prefix g l i a (List.nil_prefix (l := z)))⟩
  intro a ha
  have := ln_raise 0 53 vs (by simpa [ln] using hb) a
  rw [Nat.zero_add] at this
  rw [this]
  split
  next e =>
    subst e
    have q := hY y
    rw [h0] at q
    have := (act_star q).mono (List.nil_prefix (l := z))
    rw [hs] at this
    exact this.le (by simpa [ln] using hv)
  next =>
    intro k xs _ _
    simp [ln]

/-- the whole check of one page with `n` records -/
noncomputable def pageOK (YT ST rows : PT) (star KF ON d mv y T N n : Nat) : Bool :=
  andB (Nat.beq (pth (YT.rd y)) 0)
  (andB (Nat.blt N (Nat.pow 2 (Nat.mul 168 n)))
  (andB (Nat.blt (Nat.add mv (vl (YT.rd y))) 0x1000000000000)
    (nodes YT ST star KF ON T rows d N n 0 0
      (.push 0 0 (Nat.shiftLeft (Nat.add mv (vl (YT.rd y))) 2544) (rows.get 53) .nil))))

theorem page_sound {YT ST rows : PT} {star KF ON d mv y T N n : Nat} (C : Const g star KF ON d)
    (hi : i < g.n) (hmv : mv = movement g i 53)
    (hY : AllR (Ob g l (i+1)) YT) (hS : AllR (SOb g i) ST) (hrow : RowsOK g l i rows)
    (ok : pageOK YT ST rows star KF ON d mv y T N n = true) : AllR (Ob g l i) (.leaf N) := by
  obtain ⟨h1,ok⟩ := andB_iff.mp ok
  obtain ⟨h2,ok⟩ := andB_iff.mp ok
  obtain ⟨h3,ok⟩ := andB_iff.mp ok
  refine AllR.leaf N n (Ob.zero g l i 0) h2 (fun k hk => ?_)
  refine nodes_sound C hi hY hS hrow n 0 0 (.push _ _ _ _ .nil) (SO.push ?_ trivial) ok k (Nat.zero_le _) (by omega)
  exact start_frame C.s55 hY y _ (Nat.eq_of_beq_eq_true h1) hrow.2 (by rw [← hmv]; exact Nat.le_refl _)
    (le_of_blt h3)

theorem last_table (g : Grid) (l : Links) : AllR (Ob g l g.n) (.leaf 0) := by
  intro k
  have : (PT.leaf 0).rd k = 0 := by
    change (0 >>> (168*k)) % _ = 0
    simp
  rw [this]
  exact Ob.zero _ _ _ _

end ContactsV3.Row.Compact3
