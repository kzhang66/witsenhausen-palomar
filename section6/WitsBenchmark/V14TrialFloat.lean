/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13ActTriangle_T_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters


/- Finite binary64 computations represented by signed counts of 2^(-1074).
   Ratio inputs are in these same units. Each operation rounds at its own
   binade and halfway cases select the even mantissa. -/
def one64 : ℕ := 2^1074
def exponent64 (q : ℕ) : ℕ → ℕ → ℕ
  | 0,k => k
  | l+1,k => exponent64 q l (if 2^(k+2^l) ≤ q then k+2^l else k)
def spacing64 (n d : ℕ) : ℕ := 2 ^ (exponent64 (n/d) 11 0-52)
def tie64 (n d : ℕ) : ℕ :=
  let q := n/d
  let r := n%d
  if 2*r < d ∨ (2*r = d ∧ q%2 = 0) then q else q+1
def round64 (x : ℤ) (d : ℕ) : ℤ :=
  let b := spacing64 x.natAbs d
  let a := b*tie64 x.natAbs (d*b)
  if x < 0 then -(a : ℤ) else (a : ℤ)
def mul64 (x y : ℤ) := round64 (x*y) one64
def add64 (x y : ℤ) := round64 (x+y) 1
def eeStage (a : ℤ) : ℕ → ℤ × ℤ
  | 0 => (add64 (one64:ℤ) a,a)
  | k+1 =>
    let c := eeStage a k
    let t := mul64 c.2 (round64 a (k+2))
    (add64 c.1 t,t)
def repeat64 : ℕ → ℤ → ℤ
  | 0,x => x
  | k+1,x => repeat64 k (mul64 x x)
def literal025 := round64 (one64:ℤ) 40
def literal301 := round64 (301*(one64:ℤ)) 100
def eeInput (j : ℤ) := round64 (literal025*j) 1
def ee64 (j : ℤ) :=
  let a := round64 (eeInput j) 2048
  repeat64 11 (eeStage a 15).1

theorem literals64 :
    literal025 = 7205759403792794 * ((2^1016:ℕ):ℤ) ∧
    literal301 = 6777917439192596 * ((2^1023:ℕ):ℤ) ∧
    100*literal301 < 301*(one64:ℤ) := by decide +kernel

end Wits.Gaussian.V14
