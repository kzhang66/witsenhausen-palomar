/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWCP58North

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Calc
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s j w z A B i l : ℕ} {m : ℝ}

open Rows60Fine (adjusted relative)
variable {t b h k : ℕ} {β L ξ c y v : ℝ} {next : Bool}

variable {d : ℕ}

def tilt (d t : ℕ) := (d*(d-20*t)+99)/100

theorem tilt_bound :
    val (ar (tilt d t)) ≤
      Real.exp (-((d:ℝ)/1000)*(-((t:ℝ)/100)+((d:ℝ)/1000)/2)) := by
  apply (ar_bound _).trans
  apply Real.exp_le_exp.mpr
  have h : d*(d-20*t) ≤ 100*tilt d t := by unfold tilt; omega
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  have hu : (d:ℝ)-20*t ≤ ((d-20*t:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show d ≤ (d-20*t)+20*t by omega)
  linarith only [h',mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) d)]

def odds (z l t : ℕ) := z * ar (tilt l t) / 1000
def share (z l t : ℕ) := odds z l t * unit / (unit+odds z l t)
theorem share_lower {P : ℝ} (h : val (odds z i t) ≤ P) :
    val (share z i t) ≤ P/(1+P) := by
  have hz := val_nonneg (odds z i t)
  have hp := hz.trans h
  refine le_trans ?_ (show val (odds z i t) / (1+val (odds z i t)) ≤ P/(1+P) from ?_)
  · have hm := lower_div (odds z i t*unit) (unit+odds z i t)
    rw [Nat.cast_add,Nat.cast_mul] at hm
    have hu := unit_pos
    unfold val share
    rw [show (1:ℝ)+odds z i t/(unit:ℝ) = (unit+odds z i t)/(unit:ℝ) by
      rw [add_div,div_self hu.ne'],div_div_div_cancel_right₀ hu.ne',
      div_le_div_iff₀ hu (by positivity)]
    exact hm
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

theorem matched (hz : 0 < z) :
    val (odds z d t) ≤ baseOdds (Numeric.trial z) ((d:ℝ)/1000) (edge t) := by
  rw [baseOdds,edge]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (tilt_bound (d:=d) (t:=t)) (Numeric.positive hz).le)
  have hx := lower_div (z*ar (tilt d t)) 1000
  rw [Nat.cast_mul] at hx
  push_cast at hx
  rw [Numeric.trial,val,val,←mul_div_assoc,div_le_div_iff_of_pos_right unit_pos,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  exact hx

def ratio (z d l t : ℕ) := adjusted ((l-468)/25) (share z d t) t
def piece (z d l t : ℕ) :=
  let r := ratio z d l t
  3989*ar ((t+1)^2)*r*r/(1000000*unit^2)
def count (l : ℕ) := (l-1800)/10
def tally (z d l : ℕ) := GateCount.block (fun u => piece z d l (80+u)) (count l)

theorem single (hi : 4025 ≤ l) (hz : 0 < z) (ht : 0 < t) :
    val (piece z d l t) ≤
      rateRect (Numeric.trial z) ((d:ℝ)/1000) (((l:ℝ)-468)/1000) t / 100 := by
  have hg : (((l-468)/25:ℕ):ℝ)/40 ≤ ((l:ℝ)-468)/1000 := by
    have h : 25*((l-468)/25)+468 ≤ l := by omega
    have h' := Nat.cast_le (α:=ℝ) |>.mpr h
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at h'
    linarith only [h']
  have hs := share_lower (matched (d:=d) (t:=t) hz)
  have h := relative (by omega : 0 < (l-468)/25) ht hg hs
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 100)]
  have he := lower_div (3989 * ar ((t+1)^2) * ratio z d l t * ratio z d l t) (1000000*unit^2)
  push_cast at he
  apply le_trans (scalar_bound unit_pos he)
  have hy : |-edge (t+1)| ≤ Outer.Gap.tick (t+1) := by
    rw [edge,neg_neg,abs_of_nonneg (by positivity)]
    exact le_rfl
  exact mul_le_mul (bell_floor hy) (pow_le_pow_left₀ (val_nonneg _) h 2)
    (sq_nonneg _) (gaussianPDFReal_nonneg ..)

private theorem sum_le (n : ℕ) (f : ℕ → ℕ) (g : ℕ → ℝ)
    (h : ∀ u < n, val (f u) ≤ g u) :
    val (GateCount.block f n) ≤ ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp [GateCount.block,val]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine le_trans ?_ (add_le_add (ih (fun u hu => h u (by omega))) (h n (Nat.lt_succ_self _)))
    change val (GateCount.block f n + f n) ≤ _
    rw [val,val,val,Nat.cast_add,add_div]

theorem price (hi : 4025 ≤ l) (hz : 0 < z) :
    val (tally z d l) ≤
      rectangles 80 (count l) (rateRect (Numeric.trial z) ((d:ℝ)/1000) (((l:ℝ)-468)/1000)) := by
  apply sum_le (count l) (fun u => piece z d l (80+u))
    (fun t => rateRect (Numeric.trial z) ((d:ℝ)/1000) (((l:ℝ)-468)/1000) (80+t)/100)
  intro t _
  exact single hi hz (by omega)

def Good (b z l h : ℕ) : Prop :=
  12260000*unit ≤ 25*(l-468)^2*tally z (h+25*b) l + (l-2600)^2*unit
instance (b z l h : ℕ) : Decidable (Good b z l h) := by unfold Good;infer_instance

theorem price_cast (hi : 4025 ≤ l) (hx : Good b z l h) :
    (0.4904:ℝ) ≤ (((l:ℝ)-468)/1000)^2 * val (tally z (h+25*b) l)
      + 0.04*(((l:ℝ)-2600)/1000)^2 := by
  unfold Good at hx
  have h' := Nat.cast_le (α:=ℝ) |>.mpr hx
  push_cast [Nat.cast_sub (show 468 ≤ l by omega),Nat.cast_sub (show 2600 ≤ l by omega)] at h'
  unfold val
  rw [←mul_div_assoc,←sub_le_iff_le_add,le_div_iff₀ unit_pos]
  linarith only [h']
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine
