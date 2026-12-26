/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoNodeWords_M
public import WitsBenchmark.V14GeoSheet

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
open Packet

def signalN (i j : ℕ) := 11143+5*i+18*j
def sight (n : ℕ) := 150+n
def noiseAt (V Y : ℕ) := max (20*Y-V) (V-20*(Y+1))

theorem signal_exact (i j : ℕ) : (signalN i j:ℝ)/2000 = sendTo i j := by
  unfold signalN sendTo offset
  push_cast
  ring

theorem y_exact (n : ℕ) : (sight n:ℝ)/100 = obs n := by
  unfold sight obs
  push_cast
  ring

theorem near_exact (V Y : ℕ) : point (50*noiseAt V Y) =
    max 0 (max (Y/100-(V:ℝ)/2000) ((V:ℝ)/2000-(Y/100+0.01))) := by
  unfold point unit noiseAt
  rcases le_or_gt V (20*Y) with h|h
  · rw [Nat.sub_eq_zero_of_le (by omega : V ≤ 20*(Y+1)),max_eq_left (Nat.zero_le _)]
    have ht : (V:ℝ) ≤ 20*Y := by exact_mod_cast h
    rw [Nat.cast_mul,Nat.cast_sub h]
    push_cast
    rw [max_eq_left (by linarith : (V:ℝ)/2000-(Y/100+0.01) ≤ Y/100-(V:ℝ)/2000),
      max_eq_right (by linarith)]
    ring
  rw [Nat.sub_eq_zero_of_le h.le,max_eq_right (Nat.zero_le _)]
  have ht : (20:ℝ)*Y ≤ V := by exact_mod_cast h.le
  rcases le_or_gt (20*(Y+1)) V with h1|h1
  · have hv : 20*((Y:ℝ)+1) ≤ V := by exact_mod_cast h1
    rw [Nat.cast_mul,Nat.cast_sub h1]
    push_cast
    rw [max_eq_right (by linarith : Y/100-(V:ℝ)/2000 ≤ (V:ℝ)/2000-(Y/100+0.01)),
      max_eq_right (by linarith)]
    ring
  have hv : (V:ℝ) ≤ 20*((Y:ℝ)+1) := by exact_mod_cast h1.le
  rw [Nat.sub_eq_zero_of_le h1.le,max_eq_left (max_le (by linarith) (by linarith))]
  norm_num

def capB (i j n : ℕ) := bell (max 0 (max (obs n-sendTo i j) (sendTo i j-(obs n+0.01))))
def capD (i j n : ℕ) := noiseAt (signalN i j) (sight n)

theorem close40 (hi : 40 ≤ i) (hi' : i ≤ 113) (hj : 60 ≤ j)
    (hj' : j ≤ 167) (hn : n < 1250) : capD i j n < 16000 := by
  unfold capD noiseAt signalN sight
  omega

theorem close_upper (hs : SheetVerified) (hd : capD i j n < 16000) :
    (sheetLo (capD i j n):ℝ) ≤ (prec:ℝ)*capB i j n ∧
    (prec:ℝ)*capB i j n ≤ (sheetUp (capD i j n):ℝ) := by
  have he := hs (capD i j n) hd
  unfold sheetOK at he
  obtain ⟨h1,h2⟩ := of_decide_eq_true he
  have hh := bell_bounds (50*noiseAt (signalN i j) (sight n))
  rw [near_exact,signal_exact,y_exact] at hh
  rw [h1,h2]
  exact hh

def permit (V Y Q A C : ℕ) : Bool :=
  decide (0 < C ∧ A+Q*C ≤ V*(Q*C)/1000 ∧ 400000*(A+Q*C) ≤ Y*V*(Q*C))

def billCap (V Y Q A : ℕ) :=
  let D := noiseAt V Y
  let L := sheetLo D
  let U := sheetUp D
  let G := if permit V Y Q A L then V else V+1242
  natUp (G*G*A*U) (4000000*(A+Q*U))

theorem permit_valid {V Y Q A C : ℕ} {U B : ℝ}
    (hu : 0 ≤ U) (hb : 0 < B) (hy : 0 < Y) (hq : 0 < Q)
    (ha : ((Q:ℝ)*prec)*U ≤ A) (hc : (C:ℝ) ≤ (prec:ℝ)*B)
    (hh : permit V Y Q A C = true) :
    max (2/((Y:ℝ)/100)) 0.5 ≤ ((V:ℝ)/2000)*B/(U+B) := by
  have ht : 0 < U+B := by linarith
  have h0 : 0 < (Q:ℝ) := by positivity
  have h1 : (Q:ℝ)*prec > 0 := mul_pos h0 precision_pos
  have h2 : (Q:ℝ)*C ≤ Q*prec*B := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hc h0.le
  have h4 : 0 ≤ (A:ℝ) := by positivity
  rw [permit,decide_eq_true_eq,Nat.le_div_iff_mul_le (by decide : 0 < 1000)] at hh
  have hC : 0 < C := hh.1
  have hl : 1000*((A:ℝ)+Q*C) ≤ V*((Q:ℝ)*C) := by
    rw [mul_comm]
    exact_mod_cast hh.2.1
  have hr : 400000*((A:ℝ)+Q*C) ≤ Y*(V:ℝ)*((Q:ℝ)*C) := by exact_mod_cast hh.2.2
  have h5 : 0 < (Q:ℝ)*C := by positivity
  have h6 : 1000 ≤ (V:ℝ) := le_of_mul_le_mul_right (by linarith) h5
  have h7 : 400000 ≤ Y*(V:ℝ) := le_of_mul_le_mul_right (by linarith) h5
  rw [le_div_iff₀ ht]
  rw [max_mul_of_nonneg _ _ ht.le,max_le_iff]
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (Y:ℝ)/100)]
    apply le_of_mul_le_mul_left _ h1
    linarith only [ha,hr,mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h7)]
  apply le_of_mul_le_mul_left _ h1
  linarith only [ha,hl,mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h6)]

end Wits.Gaussian.V14.Geo
