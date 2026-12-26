/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFlux
public import Wits.BoxPrice
public import Wits.CentralCurvature

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

open TableBound

def t : ℝ := 0.765
def c : ℝ := 1.1
def w (z : ℝ) := 1 + t/2 * (z^2-1)
def denW := TableBound.Q c + t/2*c*bell c
def meanW := t*bell c/denW

theorem cpos : 0 < c := by norm_num [c]
theorem tpos : 0 < t := by norm_num [t]
theorem wpos (z : ℝ) : 0 < w z := by unfold w t; nlinarith [sq_nonneg z]

set_option maxRecDepth 8000 in
theorem knot :
    0.13566606 ≤ TableBound.Q c ∧ TableBound.Q c ≤ 0.13566607 ∧
    0.21785217 ≤ bell c ∧ bell c ≤ 0.21785218 := by
  have h0 : val 110000 = c := by norm_num [val,unit,c]
  have hh : 135666060000000 ≤ lowerQ 110000 ∧ upperQ 110000 ≤ 135666070000000 ∧
      217852170000000 ≤ phiLow 110000 ∧ phiHigh 110000 ≤ 217852180000000 := by
    decide +kernel
  obtain ⟨ha,hb,hc,hd⟩ := hh
  have h1 := (Int.cast_le (R := ℝ)).mpr ha |>.trans (Q_box _).1
  have h2 := (Q_box _).2.trans ((Int.cast_le (R := ℝ)).mpr hb)
  have h3 := (Int.cast_le (R := ℝ)).mpr hc |>.trans (bell_lo _)
  have h4 := (bell_hi _).trans ((Int.cast_le (R := ℝ)).mpr hd)
  rw [h0] at h1 h2 h3 h4
  norm_num [TableBound.P,prec] at h1 h2 h3 h4
  exact ⟨by linarith only [h1],by linarith only [h2],by linarith only [h3],by linarith only [h4]⟩

theorem denWpos : 0 < denW := by
  unfold denW
  have ht := tpos
  have hc := cpos
  have h1 := knot.1
  have h2 := knot.2.2.1
  exact add_pos (by linarith) (mul_pos (mul_pos (by positivity) hc) (by linarith))

theorem mean_bounds : 0.7331140 ≤ meanW ∧ meanW ≤ 0.7331144 := by
  rw [meanW,le_div_iff₀ denWpos,div_le_iff₀ denWpos]
  obtain ⟨a,b,d,e⟩ := knot
  unfold denW t
  rw [show c = 1.1 from rfl] at *
  constructor <;> linarith

def prim (z : ℝ) :=
  (0.00000000162)*z^1 +
  (0.53981106633)*z^3 +
  (-0.09210974021)*z^5 +
  (0.07307374399)*z^7 +
  (-0.02900979478)*z^9 +
  (0.01120339098)*z^11 +
  (-0.00291235699)*z^13 +
  (0.00038432092)*z^15
def rate (z : ℝ) :=
  (0.00000000162)*(1*z^0) +
  (0.53981106633)*(3*z^2) +
  (-0.09210974021)*(5*z^4) +
  (0.07307374399)*(7*z^6) +
  (-0.02900979478)*(9*z^8) +
  (0.01120339098)*(11*z^10) +
  (-0.00291235699)*(13*z^12) +
  (0.00038432092)*(15*z^14)
def envelope (z : ℝ) := rate z-z*prim z

theorem prim_deriv (z : ℝ) : HasDerivAt prim (rate z) z := by
  unfold prim rate
  convert ((((((((((hasDerivAt_id' z).pow 1).const_mul (0.00000000162:ℝ)).add (((hasDerivAt_id' z).pow 3).const_mul (0.53981106633:ℝ))).add (((hasDerivAt_id' z).pow 5).const_mul (-0.09210974021:ℝ))).add (((hasDerivAt_id' z).pow 7).const_mul (0.07307374399:ℝ))).add (((hasDerivAt_id' z).pow 9).const_mul (-0.02900979478:ℝ))).add (((hasDerivAt_id' z).pow 11).const_mul (0.01120339098:ℝ))).add (((hasDerivAt_id' z).pow 13).const_mul (-0.00291235699:ℝ))).add (((hasDerivAt_id' z).pow 15).const_mul (0.00038432092:ℝ))) using 1
  norm_num

theorem prim_bound (hz : 0 ≤ z) (hu : z ≤ c) : z^2 ≤ envelope z*w z := by
  have hp : 0 ≤ 1.21-z^2 := by
    unfold c at hu
    linarith only [pow_le_pow_left₀ hz hu 2]
  have he : envelope z*w z-z^2 =
    (1000350000/5559917313492231481)*(z^2)^0*(1.21-z^2)^9 +
    (8997856250/5559917313492231481)*(z^2)^1*(1.21-z^2)^8 +
    (5010344061597375/11119834626984462962)*(z^2)^2*(1.21-z^2)^7 +
    (837669473821/55599173134922314810)*(z^2)^3*(1.21-z^2)^6 +
    (100196773865679/4447933850793785184800)*(z^2)^4*(1.21-z^2)^5 +
    (49749945684976979/2223966925396892592400000)*(z^2)^5*(1.21-z^2)^4 +
    (3261320349476783533/222396692539689259240000000)*(z^2)^6*(1.21-z^2)^3 +
    (1687846402066112203626257/5559917313492231481000000000)*(z^2)^7*(1.21-z^2)^2 +
    (3010414220202425456043/2223966925396892592400000000000)*(z^2)^8*(1.21-z^2)^1 +
    (1622516343128373488859/13899793283730578702500000000000)*(z^2)^9*(1.21-z^2)^0 := by
    unfold envelope rate prim w t
    ring
  rw [← sub_nonneg,he]
  positivity

theorem prim_value : 0 ≤ prim c ∧ prim c ≤ 0.6676571 := by norm_num [prim,c]

end Wits.Gaussian.Local.Low
