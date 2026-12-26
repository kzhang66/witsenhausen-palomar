/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17ColLit_M
public import WitsBenchmark.E17ColEval_M

@[expose] public section

/-! E.17, force columns: kernel tests of the table of remainders and crests. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option maxRecDepth 20000

def M152 : ℕ := 5708990770823839524233143877797980545530986495
def uAt (k c : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (cond (Nat.beq k 0) capU0 (cond (Nat.beq k 1) capU1 capU2)) (Nat.mul 152 c)) M152

/-- Bounded universal test, strict. -/
def every (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) true (fun i r => cond (f i) r false) n
theorem every_ok {f : ℕ → Bool} : ∀ {n : ℕ}, every n f = true → ∀ i < n, f i = true
  | 0,_,i,hi => absurd hi (Nat.not_lt_zero _)
  | n+1,h,i,hi => by
    obtain ⟨h₁,h₂⟩ := cond_true (show cond (f n) (every n f) false = true from h)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h₃|rfl
    · exact every_ok h₂ i h₃
    exact h₁
theorem ble_ok {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

def uTest (k : ℕ) : Bool := every 626 fun c =>
  Nat.ble ((Int.natAbs (hs (Int.ofNat (20*c+10)) (k+6))+rdN 10 (Int.ofNat (20*c+10)) (k+6))*(gau (20*c)+128)) (uAt k c*1000^(k+6))
/-- Cell of `|y|` for the `d`-th cell of the window around the cell `j` of `x`. -/
def win (j d : ℕ) : ℕ := cond (Nat.ble 25 (j+d)) (j+d-25) (24-(j+d))
def wTest (k : ℕ) : Bool := every 600 fun j => seqN (11520*f56 (capE (j+1)) k*(gau (20*(j+1))-128)) fun T =>
  every 51 fun d => Nat.ble (uAt k (win j d)*16777216) T
def mTest (k : ℕ) : Bool := every 600 fun j => Nat.ble (f56 (capE (cond (Nat.beq j 0) 1 j)) k) (f56 (capE (j+1)) k)
def cTest : Bool := every 600 fun j =>
  Nat.ble (16777216*1100*6277101735386680763835789423207666416102355444464034512896)
    ((25000*f56 (capE (j+1)) 3+16777216*(1100+11*(j+1))-25000*16777216)*(nexp (320000*(j+1))-17280000000)) &&
  Nat.ble (25000*16777216) (25000*f56 (capE (j+1)) 3+16777216*(1100+11*(j+1)))
def zTest : Bool := Nat.beq (capE 0) (capE 1)

theorem uTest0 : uTest 0 = true := by decide +kernel
theorem uTest1 : uTest 1 = true := by decide +kernel
theorem uTest2 : uTest 2 = true := by decide +kernel
theorem wTest0 : wTest 0 = true := by decide +kernel
theorem wTest1 : wTest 1 = true := by decide +kernel
theorem wTest2 : wTest 2 = true := by decide +kernel
theorem mTest0 : mTest 0 = true := by decide +kernel
theorem mTest1 : mTest 1 = true := by decide +kernel
theorem mTest2 : mTest 2 = true := by decide +kernel
theorem cTest' : cTest = true := by decide +kernel
theorem zTest' : zTest = true := by decide +kernel

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
