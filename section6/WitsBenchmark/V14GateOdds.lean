/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GateForce
public import WitsBenchmark.V14OuterGapRisk

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
variable {p : Parameters} {s i j k z l t r : ℕ} {m L β ξ c a b : ℝ}

def blocks (l : ℕ) := min 66 ((l-78)/2)
def tilt (l t : ℕ) := (5*(l+16)*(5*(l+16)-4*t)+3)/4
def odds (z l t : ℕ) := (1648^z-1000^z)*ar (tilt l t)/1000^z
def share (z l t : ℕ) := odds z l t * unit / (unit+odds z l t)

theorem admissible (hl : 100 ≤ l) (hi : l ≤ i) (hb : 0.125 ≤ β) :
    1.275 - baseP i β ≤ edge (80+5*blocks l) := by
  have hr : (80:ℝ)+5*blocks l ≤ 2.5*i-115 := by
    have h0 : 2*(80+5*blocks l)+230 ≤ 5*i := by unfold blocks;omega
    have h1 := Nat.cast_le (α:=ℝ) |>.mpr h0
    push_cast at h1
    linarith only [h1]
  unfold baseP node edge
  push_cast
  linarith only [hr,hb]

theorem tilt_bound :
    val (ar (tilt l t)) ≤
      Real.exp (-(((l:ℝ)+16)/40)*(-((t:ℝ)/100)+(((l:ℝ)+16)/40)/2)) := by
  apply (ar_bound _).trans
  apply Real.exp_le_exp.mpr
  have h : 5*(l+16)*(5*(l+16)-4*t) ≤ 4 * tilt l t := by unfold tilt; omega
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  have hu : 5*((l:ℝ)+16)-4*t ≤ ((5*(l+16)-4*t:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show 5*(l+16) ≤ (5*(l+16)-4*t)+4*t by omega)
  linarith only [h',mul_le_mul_of_nonneg_left hu
    (show 0 ≤ 5*((l:ℝ)+16) by positivity)]

theorem odds_bound (hl : 100 ≤ l) (hi : l ≤ i) (hu : i < l+5)
    (hb : 0.125 ≤ β) (ha : β ≤ 0.25) (hz : 0 < z) (ht : t ≤ r)
    (hr : r ≤ 80+5*blocks l) :
    val (odds z l t) ≤ baseOdds (trialM z) (baseP i β+0.05) (edge r) := by
  have hd : baseP i β+0.05 ≤ ((l:ℝ)+16)/40 := by
    have : (i:ℝ) ≤ l+4 := by exact_mod_cast (show i ≤ l+4 by omega)
    unfold baseP node
    linarith only [this,ha]
  have hh : 0 ≤ baseP i β+0.05 := by unfold baseP node; linarith only [hb,Nat.cast_nonneg (α:=ℝ) i]
  have he : 0 ≤ edge t + (baseP i β+0.05) := by
    have := edge_order _ _ (ht.trans hr)
    linarith only [this,admissible hl hi hb]
  have hx : -(((l:ℝ)+16)/40)*(-((t:ℝ)/100)+(((l:ℝ)+16)/40)/2) ≤
      -(baseP i β + 0.05)*(edge r+(baseP i β+0.05)/2) := by
    have ho := edge_order _ _ ht
    unfold edge at he ho ⊢
    linarith only [mul_le_mul_of_nonneg_left ho hh,
      mul_nonneg (sub_nonneg.mpr hd) he,sq_nonneg (((l:ℝ)+16)/40-(baseP i β+0.05))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((tilt_bound (l:=l) (t:=t)).trans (Real.exp_le_exp.mpr hx)) (trialM_pos hz).le)
  have hw := lower_div ((1648^z-1000^z)*ar (tilt l t)) (1000^z)
  rw [Nat.cast_mul,Nat.cast_sub (Nat.pow_le_pow_left (by decide : 1000 ≤ 1648) z)] at hw
  push_cast at hw
  have hz' : trialM z = ((1648:ℝ)^z-1000^z)/1000^z := by
    unfold trialM
    rw [sub_div,div_self (by positivity),← div_pow]
    norm_num
  rw [hz',val,val,← mul_div_assoc,div_le_div_iff_of_pos_right unit_pos,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  exact hw

theorem share_lower {P : ℝ} (h : val (odds z l t) ≤ P) :
    val (share z l t) ≤ P/(1+P) := by
  have hz := val_nonneg (odds z l t)
  have hp := hz.trans h
  refine le_trans ?_ (show val (odds z l t) / (1+val (odds z l t)) ≤ P/(1+P) from ?_)
  · have hm := lower_div (odds z l t*unit) (unit+odds z l t)
    rw [Nat.cast_add,Nat.cast_mul] at hm
    have hu := unit_pos
    unfold val share
    rw [show (1:ℝ)+odds z l t/(unit:ℝ) = (unit+odds z l t)/(unit:ℝ) by
      rw [add_div,div_self hu.ne'],div_div_div_cancel_right₀ hu.ne',
      div_le_div_iff₀ hu (by positivity)]
    exact hm
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force
