/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeSplitTotals

@[expose] public section

namespace Wits.Gaussian.V14.RayProof.Midpoint.Estimate
open Wits.SplitTotals
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

def scale : Nat := 10^30
def twice (a : Nat) : Nat := a*a/scale
def raise : Nat → Nat → Nat
  | 0,n => n
  | k+1,n => raise k (twice n)
def start (c : Nat) := scale + scale*c^2/(50000000*2^40)
def down (c : Nat) := raise 40 (start c)
def plus (c : Nat) := 5000*c^10+3*5000^5*c^6+105*5000^9*c^2
def minus (c : Nat) := 5000^3*c^8+15*5000^7*c^4+800*5000^11
def factor : Nat := 398942281*scale*10000*10^33
def test (c a w : Nat) :=
  decide (factor * plus c ≤ w*a*c^11*10^9*down c + factor * minus c)
def allFrom (c : Nat) : List Nat → Bool
  | [] => true
  | w::ws => test c 9996 w && allFrom (c+1) ws

theorem base_test : test 49400 4 63541143410104 = true := by decide +kernel
theorem all_test : allFrom 49400 weights = true := by decide +kernel
end Wits.Gaussian.V14.RayProof.Midpoint.Estimate
