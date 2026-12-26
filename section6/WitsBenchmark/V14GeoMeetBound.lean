/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoMeetCode
public import WitsBenchmark.V14GeoPairSum
public import WitsBenchmark.PracHarm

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
variable {D T A B : ℕ}

theorem centerNat_sq (D n : ℕ) :
    point (500*centerNat D n)^2 = midPoint ((D:ℝ)/100) n ^2 := by
  unfold point unit centerNat midPoint
  rcases le_total 490 (D+20*n) with h|h
  · rw [Nat.sub_eq_zero_of_le h,max_eq_left (Nat.zero_le _),Nat.cast_mul,Nat.cast_sub h]
    push_cast
    ring
  rw [Nat.sub_eq_zero_of_le h,max_eq_right (Nat.zero_le _),Nat.cast_mul,Nat.cast_sub h]
  push_cast
  ring

theorem meet_slim (hs : SheetVerified) (hd : D ≤ 1000) (hn : n < 50) :
    (slim (centerNat D n):ℝ) ≤ prec*φ 0 (midPoint ((D:ℝ)/100) n) := by
  have hc : centerNat D n < 1500 := by unfold centerNat;omega
  have ht := hs (10*centerNat D n) (by omega)
  rw [sheetOK,decide_eq_true_eq] at ht
  rw [slim_pass _ hc,ht.1,show 50*(10*centerNat D n)=500*centerNat D n by ring]
  apply le_trans (bell_bounds _).1
  rw [bell,φ,normalize,normalize,W,W,zero_sub,zero_sub,neg_sq,neg_sq,centerNat_sq]

theorem meet_slim_right (hs : SheetVerified) (hd : D ≤ 1000) (hn : n < 50) :
    (slim (centerNat D (49-n)):ℝ) ≤ prec*φ ((D:ℝ)/100) (midPoint ((D:ℝ)/100) n) := by
  have h := meet_slim hs hd (by omega : 49-n < 50)
  rw [show midPoint ((D:ℝ)/100) (49-n) = (D:ℝ)/100-midPoint ((D:ℝ)/100) n by
    unfold midPoint
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring] at h
  refine h.trans ?_
  rw [φ,φ,normalize,normalize,W,W,zero_sub,neg_sq]

theorem tight_bound (ht : 0 < T) (ha : (A:ℝ) ≤ prec*a) (hb : (B:ℝ) ≤ prec*b) :
    (tightMeet T A B:ℝ) ≤ (prec:ℝ)*harm a (T/1000000000*b) := by
  by_cases hx : A=0
  · have h : 0 ≤ a := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans ha) precision_pos
    have h' : 0 ≤ b := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans hb) precision_pos
    rw [hx,tightMeet,zero_mul,zero_mul,natDown,Nat.zero_div,Nat.cast_zero]
    unfold harm
    positivity
  have ht' : 0 ≤ (T:ℝ)/1000000000 := by positivity
  have hc := Charge.harmonic_mono (Nat.cast_nonneg _) (mul_nonneg ht' (Nat.cast_nonneg B))
    ha (mul_le_mul_of_nonneg_left hb ht')
  rw [mul_left_comm ((T:ℝ)/1000000000) _ b,Charge.harmonic_scale] at hc
  apply le_trans _ hc
  apply le_trans (down_ratio _ _ (by positivity))
  unfold harm
  push_cast
  exact le_of_eq (by field_simp)

theorem meet_code (hs : SheetVerified) (hd : D ≤ 1000) (ht : 0 < T) (hn : n < 50) :
    (meetCode D T n:ℝ) ≤ prec*meet ((D:ℝ)/100) (T/1000000000) (midPoint ((D:ℝ)/100) n) :=
  tight_bound ht (meet_slim hs hd hn) (meet_slim_right hs hd hn)

theorem meet_coef {D : ℕ} (hd : D ≤ 1000) :
    ((95960000-D*D:ℕ):ℝ)/960000000 = meetCoef ((D:ℝ)/100) := by
  have h : D*D ≤ 95960000 := (Nat.mul_le_mul hd hd).trans (by decide)
  rw [Nat.cast_sub h,meetCoef]
  push_cast
  ring

theorem overlap_code (hs : SheetVerified) (hd : D ≤ 1000) (ht : 0 < T) :
    (overlapCode D T:ℝ) ≤ prec*overlap ((D:ℝ)/100) (T/1000000000) := by
  have hc := meet_coef hd
  have hn : 0 ≤ meetCoef ((D:ℝ)/100) := hc ▸ (by positivity)
  have h := Finset.sum_le_sum (s:=Finset.range 50)
    fun n h => meet_code hs hd ht (Finset.mem_range.mp h)
  rw [← Nat.cast_sum,← Finset.mul_sum] at h
  rw [overlapCode,serial_sum]
  refine le_trans (down_ratio _ _ (by decide)) ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_right_comm,hc]
  apply le_trans (mul_le_mul_of_nonneg_left h hn)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (overlap_sum (by positivity) _) precision_pos.le

end Wits.Gaussian.V14.Geo
