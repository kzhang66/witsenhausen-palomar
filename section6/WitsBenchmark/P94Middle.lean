/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterFine

@[expose] public section

-- V14SavingFrontMiddle cc0188dc1bdd9bd92433b0a810582dc0ec4430a620bc8a746779a0474caa2f0c
section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs
open OuterTrial.Calc Saving.Hard.Price Saving.Hard.Price.Acc

/-- Observation points from 3.500 through 4.695 on the millesimal scale. -/
def midTick (i : Nat) := 3500 + 5*i

def midP (r s a y : Nat) := r*db y + s*db (y-a)
def midB (b y : Nat) := 1000000*db (b-(y+5))

/-- Use the larger coefficient at all 240 points, and round the quotient upward. -/
def midPrice (b P Z : Nat) := (b+177)*(b+177)*P*Z/(P+Z)+1

def midTerm (r s a b i : Nat) := midPrice b (midP r s a (midTick i)) (midB b (midTick i))
def midSum (r s a b : Nat) := sumN (midTerm r s a b) 240
def midCost (r s a b : Nat) : F := frac (midSum r s a b) (200000000*denom)

end Wits.Gaussian.V14.Geo.Opening.FrontObs

end
