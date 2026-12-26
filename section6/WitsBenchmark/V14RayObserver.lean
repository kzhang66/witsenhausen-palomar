/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayMean
public import WitsBenchmark.V14RayCalibration_M
public import WitsBenchmark.V14RayBills

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}

def lowPart (i : Bool) (n k : ℕ) :=
  entry (444900+10*n) (380010+20*k) (rawLow i (380020+20*k))
    63541143410104 (meanCode i (380020+20*k))
def highPart (i : Bool) (m n k : ℕ) :=
  entry (495000+10*n) (470050+100*k) (rawHigh i (470050+100*k))
    (raw (10*m)) (meanG i*10000)
def lowInt (i : Bool) (n : ℕ) := fold (lowPart i n) 7500
def highInt (i : Bool) (m n : ℕ) := fold (highPart i m n) 600

theorem charge_low (i : Bool) (n k : ℕ) :
    0.002*0.99992 * ((lowPart i n k:ℝ)/10^29) ≤
      lowTerm i shareAll (node 44.49 n) (mesh 38 0.002 (k+1)) := by
  have h := entry_le (floor_positive i (coord (380020+20*k)))
    (low_bound i (by omega)) (mean_bound i (380020+20*k))
    63541143410104 (444900+10*n) (380010+20*k)
  have he : ((↑(444900+10*n:ℕ):ℝ)/10000) = node 44.49 n := by
    unfold node
    push_cast
    ring
  have hz : coord (380020+20*k) = mesh 38 0.002 (k+1) := by
    unfold coord mesh
    push_cast
    ring
  have hg : (↑(380010+20*k:ℕ):ℝ)/10000 = mesh 38 0.002 (k+1)-0.001 := by
    unfold mesh
    push_cast
    ring
  rw [he,hz,hg] at h
  conv_rhs => rw [lowTerm,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem charge_high (i : Bool) (m n k : ℕ) :
    0.01*0.99930 * ((highPart i m n k:ℝ)/10^29) ≤
      highTerm i (amount (10*m)) (node 49.5 n) (mesh 47 0.01 (k+1)) := by
  have hx : (rates i).G ≤ ((↑(meanG i*10000:ℕ):ℝ)/10^8) := by
    cases i <;> norm_num [rates,meanG]
  have hb := high_bound i (470050+100*k)
  have h := entry_le (y:=(highWindow i).density (coord (470050+100*k)))
    (mul_pos (rates_ok i).1 (phi_pos ..)) hb hx (raw (10*m)) (495000+10*n) (470050+100*k)
  have he : ((↑(495000+10*n:ℕ):ℝ)/10000) = node 49.5 n := by
    unfold node
    push_cast
    ring
  have hz : coord (470050+100*k) = mesh 47 0.01 (k+1)-0.005 := by
    unfold coord mesh
    push_cast
    ring
  rw [he,show (↑(470050+100*k:ℕ):ℝ)/10000 = mesh 47 0.01 (k+1)-0.005 from hz,hz] at h
  conv_rhs => rw [highTerm,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem cost_low (i : Bool) (n : ℕ) :
    0.002*0.99992 * ((lowInt i n:ℝ)/10^29) ≤ lowBill i n := by
  rw [lowInt,fold_eq,Nat.cast_sum,Finset.sum_div,Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => charge_low i n k

theorem cost_high (i : Bool) (m n : ℕ) :
    0.99987*(0.01*0.99930 * ((highInt i m n:ℝ)/10^29)) ≤ highBill i m n := by
  rw [highInt,fold_eq,Nat.cast_sum,Finset.sum_div,Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => charge_high i m n k) (by norm_num)

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
