/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RaySite
public import WitsBenchmark.V14RayTightCell

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
open Finset

def E := Rule.S * 10^12
def charge (k n : ℕ) := 4*dist (49500+n) (49400+25*k)^2*E
def payout (i : Bool) (k n U : ℕ) :=
  charge k n + 99987*99930*(Vx n-meanG i)^2*U
def priceLo (i : Bool) (m k n : ℕ) := payout i k n (fold (cellLo i m n) 600)
def priceHi (i : Bool) (m k n : ℕ) := payout i k n (fold (cellHi i m n) 600)
def decode (n : ℕ) := unit n / 10^20
def target (i : Bool) (m k : ℕ) := (H i m k+6825)*E

theorem decode_mono : Monotone decode :=
  fun _ _ h => div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) Rule.positive.le) (by norm_num)

theorem decode_E (n : ℕ) : decode (n*E) = (n:ℝ) / 10^8 := by
  have hs := Rule.positive
  unfold decode E unit
  push_cast
  field_simp
  ring

theorem decode_target (i : Bool) (m k : ℕ) :
    decode (target i m k) = reading (H i m) k + 0.000062 := by
  rw [target,decode_E,reading]
  push_cast
  ring

theorem decode_charge (k n : ℕ) :
    decode (charge k n) = classical.k^2*(node 49.5 n-knot k)^2 := by
  rw [charge,decode_E,←node_high]
  have he := dist_sq (49500+n) (49400+25*k)
  unfold knot classical
  push_cast at he ⊢
  linarith only [he]

theorem decode_payout (i : Bool) (k n U : ℕ) :
    decode (payout i k n U) = classical.k^2*(node 49.5 n-knot k)^2 +
      mass * ((node 49.5 n - (rates i).G)^2 * unit U) := by
  have hn : meanG i ≤ Vx n := by cases i <;> unfold meanG Vx <;> split_ifs <;> omega
  have hh : (↑(Vx n-meanG i:ℕ):ℝ)/10000 = node 49.5 n - (rates i).G :=
    (coord_gap hn).trans (by rw [vx_eq,coord_g])
  rw [←decode_charge,payout,decode,u_add,add_div]
  refine congrArg (fun y => decode (charge k n) + y) ?_
  rw [u_mul,←hh]
  unfold mass
  push_cast
  ring

theorem price_cash (i : Bool) (m k n : ℕ) :
    price i m k n = classical.k^2*(node 49.5 n-knot k)^2 +
      mass * ((node 49.5 n - (rates i).G)^2 * ∑ j ∈ range 600, cash i m n j) := by
  unfold price path jetSum f cash
  conv_rhs => rw [mul_sum]

theorem price_bounds (i : Bool) (m k n : ℕ) :
    decode (priceLo i m k n) ≤ price i m k n ∧ price i m k n ≤ decode (priceHi i m k n) := by
  rw [priceLo,priceHi,decode_payout,decode_payout,price_cash]
  have hs := sum_cash i m n
  have hm : 0 ≤ mass := by norm_num [mass]
  constructor
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs.1 (sq_nonneg _)) hm)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)) hm)
end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
