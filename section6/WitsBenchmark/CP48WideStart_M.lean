/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracBlockCore_M

@[expose] public section

/-! ### CP48WideStart -/
section
-- V14NewActionsWideCode d656cfdbbc715e9f07cfa056669f0b211b7e91768b0196c4dcd5c6fe63b2add0
section

/- Certified-cell arithmetic for the trial 44.864. Signal and noise
   coordinates are in millionths. The risk unit is 10^-24. The
   exponential en, ep lower bounds are directed downward. A zero
   denominator costs a whole unit and cannot pass the final test. -/
namespace Wits.Gaussian.V14.WideBill
open EndBand
set_option maxRecDepth 60000
set_option maxHeartbeats 800000000
set_option Elab.async false

def D : Nat := 1000000
def U : Nat := 44864000
def up (a b : Nat) := a/b + 1
def coord (k j : Nat) := 37864000 + k*j
def far (m M y : Nat) := max (M-y) (y-m)
def root (b : Nat) := en (128*b) (1000*D)
def grow (a : Nat) := en (601*a) (1000*D)
def loss (q : Nat) := en (q*q) (2*D^2)
def gain (q : Nat) := ep (q*q) (2*D^2)
def margin (m M y : Nat) :=
  let b := M-y
  U-m + up (693*(b+310000)*S) (D*root b)
def top (m M y : Nat) :=
  let a := y-m
  M+up (693*(a+310000)*S) (D*grow a)+up (4*S) (loss (far m M y))
def num (y : Nat) :=
  238700*S*S*(100000*grow (y-35899000)+133*S)
def den (m M y : Nat) :=
  100000*loss (far m M y)*gain (y-35899841)*grow (y-35899000)
def lo (m M y : Nat) :=
  let r := den m M y
  let s := num y
  up (r*margin m M y + 8965000*s) (s+r)
def cap (m M l r : Nat) :=
  max (lo m M l) (min (70*D) (top m M r-U))
def peak (l r : Nat) := gain (max (U-r) (l-U))
def safe (m M l r : Nat) :=
  root (M-l)*grow (r-m)*loss (far m M r)*den m M l*peak l r
def cell (m M k j : Nat) :=
  let l := coord k j
  let r := l+k
  if safe m M l r = 0 then D^4
  else up (398943*k*S*cap m M l r^2) (peak l r)

def block (m M k : Nat) : Nat → Nat → Nat
  | _,0 => 0
  | i,n+1 => cell m M k i + block m M k (i+1) n

end Wits.Gaussian.V14.WideBill

end

-- V14NewActionsWideSum 63606eeaf24975d68753416ff24c1bf3183bf80a67898e9cfd80b945f970db70
section
namespace Wits.Gaussian.V14.WideBill
set_option maxRecDepth 60000
set_option maxHeartbeats 800000000
set_option Elab.async false
variable {m M k j h n p q : Nat}
theorem split (m M k j h n : Nat) :
    block m M k j (h+n) = block m M k j h + block m M k (j+h) n := by
  induction h generalizing j with
  | zero => simp only [Nat.zero_add, Nat.add_zero, block]
  | succ h ih =>
    rw [Nat.succ_add,block,ih,block]
    rw [Nat.add_assoc j 1 h,Nat.add_comm 1 h]
    exact (Nat.add_assoc ..).symm

theorem merge (ha : block m M k j h = p) (hb : block m M k (j+h) n = q) :
    block m M k j (h+n) = p+q := by
  rw [split,ha,hb]

end Wits.Gaussian.V14.WideBill

end
end

/-! ### V14NewBandPart0000 -/
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_0 : rows 106280 10 0 9408000000 0 4 = true := by decide +kernel
end Wits.Gaussian.V14.EndBand
end

/-! ### V14NewBandPart0004 -/
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_4 : rows 106280 10 0 9408000000 4 4 = true := by decide +kernel
end Wits.Gaussian.V14.EndBand
end

/-! ### V14NewBandPart0008 -/
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_8 : rows 106280 10 0 9408000000 8 4 = true := by decide +kernel
end Wits.Gaussian.V14.EndBand
end

/-! ### V14NewBandPart0012 -/
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_12 : rows 106280 10 0 9408000000 12 4 = true := by decide +kernel
end Wits.Gaussian.V14.EndBand
end

/-! ### V14NewBandPart0016 -/
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_16 : rows 106280 10 0 9408000000 16 4 = true := by decide +kernel
end Wits.Gaussian.V14.EndBand
end

/-! ### V14NewBandPart0020 -/
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_20 : rows 106280 10 0 9408000000 20 4 = true := by decide +kernel
end Wits.Gaussian.V14.EndBand
end

/-! ### V14NewBandPart0024 -/
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_24 : rows 106280 10 0 9408000000 24 4 = true := by decide +kernel
end Wits.Gaussian.V14.EndBand
end

/-! ### V14NewBandPart0028 -/
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_28 : rows 106280 10 0 9408000000 28 4 = true := by decide +kernel
end Wits.Gaussian.V14.EndBand
end

/-! ### V14NewBandPart0032 -/
section
namespace Wits.Gaussian.V14.EndBand
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
set_option Elab.async false
theorem proof0_32 : rows 106280 10 0 9408000000 32 4 = true := by decide +kernel
end Wits.Gaussian.V14.EndBand
end
