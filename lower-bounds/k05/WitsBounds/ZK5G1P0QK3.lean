module
public import WitsBounds.FewK5G1P0Base
public import WitsBounds.Mask5
@[expose] public section
/- Kaiqing Zhang, AI-assisted. The page theorems for one grid. -/
namespace ContactsV3.Row.FewK5G1P0.Fleet
open Four.Row ContactsV3.Row.Compact5

def KF : Nat := 0x423e3a36322e2a26221e1a16120e0a06
def ON : Nat := 0x1010101010101010101010101010101
theorem const : Const grid 43 KF ON 4 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel⟩

def wordsB (P : Nat → Nat) (i : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | dep, w::r => Nat.beq w (P (i-(dep+1))) && wordsB P i (dep+1) r
theorem words_ok {P : Nat → Nat} {i : Nat} (ps : List Nat) : ∀ dep, wordsB P i dep ps = true →
    WordsOK P i dep ps := by
  induction ps with
  | nil => intro _ _; trivial
  | cons w r ih =>
    intro dep h
    rw [wordsB, Bool.and_eq_true] at h
    exact ⟨Nat.eq_of_beq_eq_true h.1, ih _ h.2⟩

def sliced (x k j : Nat) : Nat :=
  (fun u : Nat => Nat.land u (2^96-1)) (Nat.shiftRight x (96*(8*k+j)))
theorem sliced_eq (x k j : Nat) : sliced x k j = lane x (8*k+j) := by
  change (Nat.shiftRight x (96*(8*k+j))) &&& (2^96-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  all_goals rfl
def altCell (v B M k j : Nat) : Nat :=
  Nat.div (Nat.mul (sliced M k j) (Nat.div (Nat.mul (sliced M k j) (lane v (8*k+j))) (Nat.add (lane v (8*k+j)) (sliced B k j)))) (sliced B k j)
def altBlock (v k B M : Nat) : Nat :=
  altCell v B M k 7 + (altCell v B M k 6 + (altCell v B M k 5 + (altCell v B M k 4 +
  (altCell v B M k 3 + (altCell v B M k 2 + (altCell v B M k 1 + altCell v B M k 0))))))
theorem altBlock_eq (v k B M : Nat) : altBlock v k B M = block v k B M := by
  simp only [altBlock, altCell, sliced_eq, block, cell, Nat.add_zero]


theorem blocks_step {v k : Nat} {f : Blk} {r : List Blk} (h : ∀ B M, f B M = altBlock v k B M)
    (h' : BlocksOK v k r) : BlocksOK v (k+1) (f::r) :=
  ⟨fun B M => Nat.le_of_eq ((h B M).trans (altBlock_eq v k B M)), h'⟩
theorem blocks_end (v : Nat) : BlocksOK v 0 [] := rfl

theorem scatPage {i v : Nat} {ps : List Nat} {fs : List Blk} (hi : Nat.blt i 57 = true)
    (hv : Nat.beq v (P i) = true)
    (hps : wordsB P i 0 ps = true) (hfs : BlocksOK v 21 fs) (T N nr fuel : Nat)
    (ok : spageF 3 4182025000 T N nr fuel ps fs = true) : AllR (SOb grid i) (.leaf N) := by
  have hi' : i < 57 := le_of_blt hi
  have hv' := Nat.eq_of_beq_eq_true hv
  refine spage_sound (P := P) (fun j hj => allStreams j (Nat.lt_of_le_of_lt hj hi')) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (words_ok ps 0 hps) (hv' ▸ hfs) ((spageF_eq ..).symm.trans ok)

theorem nodePage {i mv : Nat} {rows YT ST : PT} (hi : Nat.blt i 57 = true)
    (hmv : Nat.beq mv (movement grid i 43) = true) (hrow : rowsCheck grid links i rows = true)
    (hY : AllR (Ob grid links (i+1)) YT) (hS : AllR (SOb grid i) ST) (y T N n : Nat)
    (ok : pageOK YT ST rows 43 KF ON 4 mv y T N n = true) : AllR (Ob grid links i) (.leaf N) :=
  page_sound const (le_of_blt hi) (Nat.eq_of_beq_eq_true hmv) hY hS (rows_ok hrow) ok

theorem leaf_zero {Q : Nat → Nat → Prop} (h : ∀ q, Q q 0) : AllR Q (.leaf 0) := by
  intro k
  have : (PT.leaf 0).rd k = 0 := by
    change (0 >>> (168*k)) % _ = 0
    simp
  rw [this]
  exact h _
theorem scatZero (i : Nat) : AllR (SOb grid i) (.leaf 0) := leaf_zero (SOb.zero grid i)
theorem nodeZero (i : Nat) : AllR (Ob grid links i) (.leaf 0) := leaf_zero (Ob.zero grid links i)
def NT57 : PT := .leaf 0
theorem layer57 : AllR (Ob grid links 57) NT57 := nodeZero 57
end ContactsV3.Row.FewK5G1P0.Fleet
