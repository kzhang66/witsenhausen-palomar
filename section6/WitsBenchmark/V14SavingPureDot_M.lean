/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14SavingPureGaussData

@[expose] public section

/-! ### V14SavingPureDot -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

def width : Nat := 160
def radix : Nat := 1461501637330902918203684832716283019655932542976
def column (w i : Nat) := (w >>> (width*i)) % radix
def clipped (w i : Nat) := w >>> (width*i) = 0
def wlim : Nat := 1267650600228229401496703205376
def ulim : Nat := 68719476736
def leftFee (x : Nat) :=
  (x+1)*qHigh x + 500*fHigh (x+1) - ((x+1)*qLow (x+1)+500*fLow x)
def rightFee (x : Nat) :=
  500*fHigh x+x*qHigh (x+1) - (500*fLow (x+1)+x*qLow x)
def residue (x k : Nat) :=
  (10000000*(k+1)+100000*(10000+x*x))*qHigh (x+320)+50000000*fHigh (x+320)*(320-x)
def finalSum (u v w : Nat) := column (u*w) 320 + column (v*w) 319

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/-! ### V14SavingPureGauss0 -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 320000000
set_option maxRecDepth 11000
set_option Elab.async false
theorem gRange0 : inspectAll (fun j => decide (cdfOK (160+j))) 57 = true := by decide +kernel
end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end
