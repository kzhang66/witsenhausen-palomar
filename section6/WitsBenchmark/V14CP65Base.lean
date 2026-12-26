/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWCP65Rows

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Flat
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 24000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {A J Q C z w V : ℕ} {a q r u x v M P N : ℝ}

theorem reserve (h : M ≤ tail p (a-1.9)/tail p (a+q)-1)
    (h' : 1 ≤ tail p (a-1.9)/tail p a-1) :
    M/2 ≤ tail p (a-1.9)/tail p (a+q)-tail p a/tail p (a+q) := by
  have h₁ := (le_div_iff₀ (tpos p (a+q))).mp (le_sub_iff_add_le.mp h)
  have h₂ := (le_div_iff₀ (tpos p a)).mp (le_sub_iff_add_le.mp h')
  rw [←sub_div,le_div_iff₀ (tpos p (a+q))]
  linarith only [h₁,h₂,tpos p (a+q)]

theorem shift_odds (hm : 0 ≤ M) (hx : x ≤ 0) :
    0.4*baseOdds M (4.11+0.086) x ≤ baseOdds (M/2) (4.11+0.125) x := by
  let t := -(4.11+0.086)*(x+(4.11+0.086)/2)
  let b := -(4.11+0.125)*(x+(4.11+0.125)/2)
  have hh : 0.8 ≤ Real.exp (b-t) := by
    apply le_trans _ (Real.add_one_le_exp _)
    unfold b t
    linarith only [hx]
  rw [Real.exp_sub] at hh
  have h₀ := (le_div_iff₀ (Real.exp_pos _)).mp hh
  change 0.4*(M*Real.exp t) ≤ M/2*Real.exp b
  linarith only [mul_le_mul_of_nonneg_left h₀ hm]

theorem raise_gap (hv : 0 ≤ v) (hv' : v ≤ 16) (hp : v ≤ P)
    (hn : 0.525*(0.4*v) ≤ N-P*3.5) :
    3.7*(v/(1+v)) ≤ N/(1+P) := by
  have hp' := hv.trans hp
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 3.5-0.2*v by linarith only [hv']),
    mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 1+v),hv,sq_nonneg v]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Flat
