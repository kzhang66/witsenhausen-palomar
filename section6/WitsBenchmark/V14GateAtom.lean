/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GateOdds

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable {p : Parameters} {s i j k z l t r : ℕ} {m L β ξ c a b : ℝ}

def smallFee (z l t : ℕ) : ℕ :=
  let h := share z l t
  if 4000*unit ≤ (l-52)*t*h then
    3989 * ar ((t+5)^2) * h * h / (1000000*unit^2) else 0

theorem normalized (hl : 100 ≤ l) (hi : l ≤ i) (hu : i < l+5)
    (hb : 0.125 ≤ β) (ha : β ≤ 0.25) (hz : 0 < z) (ht : t ≤ r)
    (hr : r ≤ 80+5*blocks l)
    (ht' : 4000*unit ≤ (l-52)*t*share z l t) :
    val (share z l t) ≤
      barrier (pressGap i β*(baseOdds (trialM z) (baseP i β+0.05) (edge r)/
        (1+baseOdds (trialM z) (baseP i β+0.05) (edge r)))) (-edge r) / pressGap i β := by
  let P := baseOdds (trialM z) (baseP i β+0.05) (edge r)
  have hx := share_lower (odds_bound hl hi hu hb ha hz ht hr)
  have hg : ((l:ℝ)-52)/40 ≤ pressGap i β := by
    have h := Nat.cast_le (α:=ℝ) |>.mpr hi
    unfold pressGap baseP node
    linarith only [hb,h]
  have hl' : (100:ℝ) ≤ l := by exact_mod_cast hl
  have hh : 0 < pressGap i β := by linarith only [hl',hg]
  have hu' : 1 ≤ -edge r * (pressGap i β * (P/(1+P))) := by
    have hh₁ : 1 ≤ ((t:ℝ)/100) * ((((l:ℝ)-52)/40) * val (share z l t)) := by
      have he := Nat.cast_le (α:=ℝ) |>.mpr ht'
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at he
      push_cast at he
      rw [val,←mul_div_assoc,←mul_div_assoc,le_div_iff₀ unit_pos]
      linarith only [he]
    have he : (t:ℝ)/100 ≤ -edge r := by
      rw [edge,neg_neg]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) (by norm_num)
    exact hh₁.trans (mul_le_mul he (mul_le_mul hg hx (val_nonneg _) hh.le)
      (mul_nonneg (by linarith only [hl']) (val_nonneg _)) (by unfold edge;rw [neg_neg];positivity))
  rw [le_div_iff₀' hh]
  exact (mul_le_mul_of_nonneg_left hx hh.le).trans (by
    unfold barrier
    rw [max_eq_right (sub_nonpos.mpr hu'),zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero]
    exact le_max_left _ _)

theorem single (hl : 100 ≤ l) (hi : l ≤ i) (hu : i < l+5)
    (hb : 0.125 ≤ β) (ha : β ≤ 0.25) (hz : 0 < z) (ht : t ≤ r)
    (hr : r ≤ 80+5*blocks l) (hr' : r < t+5) :
    val (smallFee z l t) ≤
      rateRect (trialM z) (baseP i β+0.05) (pressGap i β) r / 100 := by
  unfold smallFee
  dsimp only
  split
  next hx =>
    rw [le_div_iff₀' (by norm_num : (0:ℝ) < 100)]
    have he := lower_div (3989 * ar ((t+5)^2) * share z l t * share z l t) (1000000*unit^2)
    push_cast at he
    apply le_trans (scalar_bound unit_pos he)
    have hy : |-edge (r+1)| ≤ tick (t+4+1) := by
      rw [edge,neg_neg,abs_of_nonneg (by positivity),tick]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : r+1 ≤ t+4+1)) (by norm_num)
    have hw := bell_floor hy
    rw [show t+4+1=t+5 by omega] at hw
    exact mul_le_mul hw
      (pow_le_pow_left₀ (val_nonneg _) (normalized hl hi hu hb ha hz ht hr hx) 2)
      (sq_nonneg _) (gaussianPDFReal_nonneg ..)
  rw [val,Nat.cast_zero,zero_div]
  unfold rateRect
  exact div_nonneg (mul_nonneg (positive_bell _).le (sq_nonneg _)) (by norm_num)

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force
