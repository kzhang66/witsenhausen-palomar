module
public import WitsBounds.C3RowFast
public import WitsBounds.FastProof
@[expose] public section
/- Kaiqing Zhang, AI-assisted. Demand-driven lower bounds for histories.
   A history is packed into one natural number, eight bits per letter, newest
   letter lowest. All numbers in the pages are untrusted; every inequality that
   is used is checked by the kernel. -/
namespace ContactsV3.Row.Compact4
open Four.Row

def enc : List Nat → Nat
  | [] => 0
  | a::z => (a+1) + 256 * enc z

/-- histories that can really occur -/
inductive Hist (g : Grid) : List Nat → Prop where
  | nil : Hist g []
  | cons (a z) (ha : a < g.star) (hz : z.headD 0 ≤ g.d + a) (t : Hist g z) : Hist g (a::z)

theorem Hist.lt {g : Grid} {z : List Nat} (h : Hist g z) : ∀ x ∈ z, x < g.star := by
  induction h with
  | nil => intro x hx; cases hx
  | cons a z ha _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact ha
    · exact ih x h

theorem Hist.take {g : Grid} {z : List Nat} (h : Hist g z) : ∀ n, Hist g (z.take n) := by
  induction h with
  | nil => intro n; rw [List.take_nil]; exact .nil
  | cons a z ha hz _ ih =>
    intro n
    cases n with
    | zero => exact .nil
    | succ n =>
      rw [List.take_succ_cons]
      refine .cons a _ ha ?_ (ih n)
      cases z with
      | nil => simp
      | cons b z => cases n <;> simp_all [List.headD]

theorem enc_take (z : List Nat) (h : ∀ x ∈ z, x < 255) :
    ∀ n, enc (z.take n) = enc z % 256^n := by
  induction z with
  | nil => intro n; simp [enc]
  | cons a z ih =>
    intro n
    cases n with
    | zero => simp [enc, Nat.mod_one]
    | succ n =>
      have ha := h a List.mem_cons_self
      rw [List.take_succ_cons, enc, enc, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) n,
        Nat.pow_succ, Nat.mul_comm (256^n) 256, Nat.mod_mul]
      have e1 : (a + 1 + 256 * enc z) % 256 = a+1 := by omega
      have e2 : (a + 1 + 256 * enc z) / 256 = enc z := by omega
      rw [e1,e2]

theorem enc_lt (z : List Nat) (h : ∀ x ∈ z, x < 255) : enc z < 256^z.length := by
  induction z with
  | nil => simp [enc]
  | cons a z ih =>
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have := h a List.mem_cons_self
    rw [enc, List.length_cons, Nat.pow_succ]
    omega

theorem enc_inj {y z : List Nat} (hy : ∀ x ∈ y, x < 255) (hz : ∀ x ∈ z, x < 255)
    (e : enc y = enc z) : y = z := by
  induction y generalizing z with
  | nil =>
    cases z with
    | nil => rfl
    | cons a z => rw [enc,enc] at e; omega
  | cons a y ih =>
    cases z with
    | nil => rw [enc,enc] at e; omega
    | cons b z =>
      rw [enc,enc] at e
      have h1 := hy a List.mem_cons_self
      have h2 := hz b List.mem_cons_self
      have e1 : a = b := by omega
      have e2 : enc y = enc z := by omega
      rw [e1, ih (fun x hx => hy x (List.mem_cons_of_mem _ hx))
        (fun x hx => hz x (List.mem_cons_of_mem _ hx)) e2]

theorem enc_snoc (z : List Nat) (x : Nat) : enc (z ++ [x]) = enc z + (x+1) * 256^z.length := by
  induction z with
  | nil => simp [enc]
  | cons a z ih =>
    rw [List.cons_append, enc, enc, ih, List.length_cons, Nat.pow_succ, Nat.mul_add,
      Nat.mul_comm (256^z.length) 256, Nat.mul_left_comm 256 (x+1)]
    omega

/-! ### cost bounds -/

def Site (g : Grid) (l : Links) (i : Nat) (z : List Nat) (v : Nat) : Prop :=
  ∀ h xs, z <+: h → Legal g i h xs → v ≤ cost g l i h xs

def Act (g : Grid) (l : Links) (i : Nat) (z : List Nat) (a v : Nat) : Prop :=
  ∀ h xs, z <+: h → Legal g i h (a::xs) → v ≤ cost g l i h (a::xs)

/-- the obligation attached to a packed history -/
def Ob (g : Grid) (l : Links) (i p v : Nat) : Prop :=
  ∀ z, Hist g z → enc z = p → Site g l i z v

theorem Ob.zero (g : Grid) (l : Links) (i p : Nat) : Ob g l i p 0 :=
  fun _ _ _ _ _ _ _ => Nat.zero_le _

theorem Act.mono {g : Grid} {l : Links} {i a v : Nat} {y z : List Nat}
    (h : Act g l i y a v) (hp : y <+: z) : Act g l i z a v :=
  fun k xs hk L => h k xs (hp.trans hk) L

theorem Act.le {g : Grid} {l : Links} {i a v w : Nat} {z : List Nat}
    (h : Act g l i z a v) (hw : w ≤ v) : Act g l i z a w :=
  fun k xs hk L => Nat.le_trans hw (h k xs hk L)

theorem Act.max {g : Grid} {l : Links} {i a v w : Nat} {z : List Nat}
    (h : Act g l i z a v) (h' : Act g l i z a w) : Act g l i z a (Nat.max v w) := by
  intro k xs hk L
  exact Nat.max_le.mpr ⟨h k xs hk L, h' k xs hk L⟩

theorem Act.blocked {g : Grid} {l : Links} {i a v : Nat} {z : List Nat}
    (h : allowed g a z = false) : Act g l i z a v := by
  intro k xs hk L
  cases L with
  | step _ _ _ _ _ _ ok _ =>
    rw [allowed_prefix g a hk ok] at h
    cases h

theorem Site.of_act {g : Grid} {l : Links} {i v : Nat} {z : List Nat} (hi : i < g.n)
    (h : ∀ a, a ≤ g.star → Act g l i z a v) : Site g l i z v := by
  intro k xs hk L
  cases L with
  | stop => exact absurd hi (Nat.lt_irrefl _)
  | step _ _ a xs _ ha ok t => exact h a ha k xs hk (.step _ _ a xs hi ha ok t)

theorem Site.last (g : Grid) (l : Links) (z : List Nat) : Site g l g.n z 0 :=
  fun _ _ _ _ => Nat.zero_le _

/-- one action, with the scatter charge of some prefix of the history -/
theorem act_step {g : Grid} {l : Links} {i a s p v : Nat} {z : List Nat}
    (hz : Hist g z) (ha : a < g.star) (m : Nat) (hm : (z.take m).length ≤ g.limit)
    (hs : s ≤ scatter g i a (z.take m))
    (hp : allowed g a z = true → enc ((a::z).take 16) = p) (hv : Ob g l (i+1) p v) :
    Act g l i z a (payment g l i a z + s + v) := by
  intro k xs hk L
  cases L with
  | step _ _ _ _ hi _ ok t =>
    have okz := allowed_prefix g a hk ok
    have hh : z.headD 0 ≤ g.d + a := by
      simp [allowed, Nat.ne_of_lt ha] at okz
      simpa using okz
    have H : Hist g ((a::z).take 16) := (Hist.cons a z ha hh hz).take 16
    have e : advance g a k = a::k := by simp [advance, Nat.ne_of_lt ha]
    have q : (a::z).take 16 <+: advance g a k := by
      rw [e]
      exact (List.take_prefix _ _).trans ((List.prefix_cons_inj a).mpr hk)
    have h1 := hv _ H (hp okz) _ xs q t
    have h2 := payment_prefix g l i a hk
    have h3 := prefix_le_best (scatter g i a) k (z.take m)
      ((List.take_prefix _ _).trans hk) g.limit hm
    rw [cost]
    omega

theorem act_star {g : Grid} {l : Links} {i v : Nat}
    (hv : Ob g l (i+1) 0 v) :
    Act g l i [] g.star (movement g i g.star + v) := by
  intro k xs _ L
  cases L with
  | step _ _ _ _ hi _ ok t =>
    have e : advance g g.star k = [] := by simp [advance]
    have h1 := hv [] .nil rfl [] xs (List.prefix_refl _) (by rw [← e]; exact t)
    rw [cost, e]
    unfold payment
    omega

/-! ### gaps -/

def gapsL (d a : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | j, x::z => (d*j+a-x) :: gapsL d a (j+1) z

theorem gapsL_length (d a j : Nat) (z : List Nat) : (gapsL d a j z).length = z.length := by
  induction z generalizing j with
  | nil => rfl
  | cons x z ih => rw [gapsL, List.length_cons, List.length_cons, ih]

/-- complement word: letter plus gap in every place -/
def top (d a : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | j, n+1 => (d*j+a+2) + 256 * top d a (j+1) n

theorem top_mod (d a : Nat) (n m : Nat) (h : m ≤ n) : ∀ j, d*(j+n)+a+2 ≤ 255 →
    top d a j n % 256^m = top d a j m := by
  induction n generalizing m with
  | zero => intro j _; have : m = 0 := by omega
            subst this; simp [top]
  | succ n ih =>
    intro j hb
    cases m with
    | zero => simp [top, Nat.mod_one]
    | succ m =>
      have hx : d*j+a+2 < 256 := by
        have := Nat.mul_le_mul_left d (show j ≤ j+(n+1) by omega)
        omega
      rw [top, top, Nat.pow_succ, Nat.mul_comm (256^m) 256, Nat.mod_mul]
      have e1 : (d*j+a+2 + 256 * top d a (j+1) n) % 256 = d*j+a+2 := by omega
      have e2 : (d*j+a+2 + 256 * top d a (j+1) n) / 256 = top d a (j+1) n := by omega
      rw [e1, e2, ih m (by omega) (j+1) (by rw [show j+1+n = j+(n+1) by omega]; exact hb)]

theorem top_split {g : Grid} (a : Nat) {z : List Nat} (h : Hist g z) : ∀ j,
    z.headD 0 ≤ g.d*j+a → enc (gapsL g.d a j z) + enc z = top g.d a j z.length := by
  induction h with
  | nil => intro j _; rfl
  | cons x z hx hz _ ih =>
    intro j hj
    have hj' : x ≤ g.d*j+a := hj
    have := ih (j+1) (by rw [Nat.mul_add]; omega)
    rw [gapsL, enc, enc, List.length_cons, top, ← this]
    omega

theorem enc_le_top {g : Grid} (a : Nat) {z : List Nat} (h : Hist g z) : ∀ j n,
    z.headD 0 ≤ g.d*j+a → z.length ≤ n → enc z ≤ top g.d a j n := by
  induction h with
  | nil => intro j n _ _; exact Nat.zero_le _
  | cons x z hx hz _ ih =>
    intro j n hj hn
    cases n with
    | zero => simp at hn
    | succ n =>
      have hj' : x ≤ g.d*j+a := hj
      have := ih (j+1) n (by rw [Nat.mul_add]; omega) (by simpa using hn)
      rw [enc, top]
      omega

/-- the gap word is read off by one subtraction -/
theorem gap_word {g : Grid} (a : Nat) {z : List Nat} (h : Hist g z) (hs : g.star ≤ 255)
    (hj : z.headD 0 ≤ g.d+a) (hb : g.d*17+a+2 ≤ 255) (m : Nat) (hm : m ≤ z.length)
    (hl : z.length ≤ 16) :
    enc (gapsL g.d a 1 (z.take m)) = (top g.d a 1 16 - enc z) % 256^m := by
  have hlen : (z.take m).length = m := by rw [List.length_take]; omega
  have hd : (z.take m).headD 0 ≤ g.d*1+a := by
    cases z with
    | nil => simp
    | cons b z => cases m <;> simp_all [List.headD]
  have e1 := top_split a (h.take m) 1 hd
  have lt (x) (hx : x ∈ z) : x < 255 := Nat.lt_of_lt_of_le (h.lt x hx) hs
  rw [hlen, enc_take z lt m, ← top_mod g.d a 16 m (by omega) 1 (by simpa using hb)] at e1
  have e2 := enc_le_top a h 1 16 (by simpa using hj) hl
  have e3 := Nat.mod_add_div (top g.d a 1 16) (256^m)
  have e4 := Nat.mod_add_div (enc z) (256^m)
  have pos : 0 < 256^m := Nat.pow_pos (by decide)
  have b1 := Nat.mod_lt (top g.d a 1 16) pos
  generalize top g.d a 1 16 / 256^m = u at *
  generalize enc z / 256^m = w at *
  have uw : w ≤ u := by
    apply Nat.le_of_not_lt
    intro q
    have := Nat.mul_le_mul_left (256^m) (show u+1 ≤ w from q)
    rw [Nat.mul_add] at this
    omega
  have e5 : top g.d a 1 16 - enc z = enc (gapsL g.d a 1 (z.take m)) + 256^m*(u-w) := by
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left (256^m) uw
    omega
  rw [e5, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-! ### the scatter table -/

def oldG (g : Grid) (i t : Nat) : Nat → List Nat → Nat × Nat
  | _, [] => (0,0)
  | j, x::r =>
    let m := mass g (i-j) (t+x*g.obs)
    let p := oldG g i t (j+1) r
    (m+p.1, x*m+p.2)

theorem old_eq (g : Grid) (i a t : Nat) (z : List Nat) : ∀ j,
    old g i a t j z = oldG g i t j (gapsL g.d a j z) := by
  induction z with
  | nil => intro j; rfl
  | cons x z ih => intro j; rw [old, gapsL, oldG, ih]

theorem oldG_snoc (g : Grid) (i t x : Nat) (r : List Nat) : ∀ j,
    oldG g i t j (r++[x]) =
      ((oldG g i t j r).1 + mass g (i-(j+r.length)) (t+x*g.obs),
       (oldG g i t j r).2 + x*mass g (i-(j+r.length)) (t+x*g.obs)) := by
  induction r with
  | nil => intro j; simp [oldG]
  | cons y r ih =>
    intro j
    rw [List.cons_append, oldG, ih, oldG, List.length_cons,
      show j+1+r.length = j+(r.length+1) by omega]
    simp only [Nat.add_assoc]

def term (g : Grid) (i t : Nat) (p : Nat × Nat) : Nat :=
  p.2 * (p.2 * mass g i t / (mass g i t + p.1)) / p.1

def SOb (g : Grid) (i q s : Nat) : Prop :=
  ∀ a z, a < g.star → z.length ≤ 16 → enc (gapsL g.d a 1 z) = q → s ≤ scatter g i a z

theorem SOb.zero (g : Grid) (i q : Nat) : SOb g i q 0 := fun _ _ _ _ _ => Nat.zero_le _

end ContactsV3.Row.Compact4
