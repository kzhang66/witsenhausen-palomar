/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterGuarded
public import WitsBenchmark.V14SavingOuterFinePrice
public import WitsBenchmark.V14SavingOuterFourMass

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc
open Parameters Local Local.Low TableBound Real
open Trace Packet Central Saving.Near
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

variable {p : Parameters} {l A q L v t m n : ℕ} {R S T U : F}

theorem point_charge {w : ℝ} {a : F} (ha : w ≤ a.val) (i : ℕ) :
    w * bell (pt i) ≤ readD (units a * db i) := by
  rw [read_db]
  exact mul_le_mul (ha.trans (unit_rounded _)) (bell_val i)
    (positive_bell _).le (by positivity)

theorem read_mix (hq : pt q ∈ Icc (3:ℝ) 5.75)
    (hd : pt (q/5) = 0.20*pt q)
    (hr : firstMass p (pt A) (pt q) (pt L) ≤ R.val)
    (hs : secondMass p (pt A) (pt q) ≤ S.val)
    (ht : tail p (pt A+1.5)/tail p (pt A+pt q) ≤ T.val)
    (hu : tail p (pt A+3)/tail p (pt A+pt q) ≤ U.val) (i : ℕ) :
    envelope p (pt A) (pt q) (pt L) (obs i) ≤
      readD (fineP (units R) (units S) (units T) (units U) (q/5) (tick i)) := by
  have hi : q/5 ≤ tick i := by
    have hx : pt (q/5) ≤ pt (tick i) := by
      rw [hd,tick_value];linarith only [hq.2,obs_lo i]
    rw [pt,pt,div_le_div_iff_of_pos_right (by norm_num)] at hx
    exact_mod_cast hx
  have h₀ : 1500 ≤ tick i := by unfold tick;omega
  apply (four_masses p _ _ hq (obs_lo i)).trans
  simp only [fineP,read_sum]
  have hh := add_le_add (add_le_add (add_le_add (point_charge hr (tick i))
    (point_charge hs (tick i-300))) (point_charge ht (tick i-600))) (point_charge hu (tick i-q/5))
  rw [delta_val (show 300 ≤ tick i by omega),delta_val (show 600 ≤ tick i by omega),
    delta_val hi,hd,tick_value,show pt 300=0.30 by norm_num [pt],
    show pt 600=0.60 by norm_num [pt]] at hh
  exact hh

theorem sumN_eq (f : ℕ → ℕ) (i : ℕ) :
    (sumN f i:ℝ) = ∑ j ∈ Finset.range i, (f j:ℝ) := by
  induction i with
  | zero => simp [sumN]
  | succ i ih => rw [sumN,Nat.cast_add,ih,Finset.sum_range_succ]

theorem grid_of_guarded (hc : Guarded l A q L v) :
    pt (q/5) = 0.20*pt q := by
  have h := hc.2.1
  have hq : (q:ℝ) = 5*((q/5:ℕ):ℝ) := by
    exact_mod_cast (show q = 5*(q/5) by omega)
  unfold pt
  linarith only [hq]

theorem fine_sum_val (hc : Guarded l A q L v) (hf : refined l A q L v t m n)
    (R S T U : F)
    (hr : firstMass p (pt A) (pt q) (pt L) ≤ R.val)
    (hs : secondMass p (pt A) (pt q) ≤ S.val)
    (ht : tail p (pt A+1.5)/tail p (pt A+pt q) ≤ T.val)
    (hu : tail p (pt A+3)/tail p (pt A+pt q) ≤ U.val) :
    (∑ i ∈ Finset.range (n-m), 0.01*obsCap 0.46 (pt v)
      (envelope p (pt A) (pt q) (pt L) (obs (m+i)))
      (coverB (pt v) (obs (m+i))) (obs (m+i))) ≤
      (frac (fineSum R S T U (q/5) v m n) (100000000*denom)).val := by
  have hd := grid_of_guarded hc
  obtain ⟨_,_,⟨_,_,_,hq,_⟩⟩ := hc
  obtain ⟨_,⟨hl,hv,_⟩,_⟩ := hf
  have hq' : pt q ∈ Icc (3:ℝ) 5.75 := by
    have h₁ : (3000:ℝ) ≤ q := by exact_mod_cast hl
    have h₂ : (q:ℝ) ≤ 5750 := by exact_mod_cast hq
    unfold pt
    constructor <;> linarith
  have he : 0 < denom := by exact_mod_cast dpos
  rw [val_frac _ (Nat.mul_pos (by decide) he),Nat.cast_mul,Nat.cast_ofNat,fineSum,sumN_eq,
    Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := envelope_pos p (pt A) (obs (m+i))
    (show pt q ∈ Icc (0:ℝ) 5.75 from ⟨by unfold pt;positivity,hq'.2⟩)
    (show 0 ≤ pt L by unfold pt;positivity)
  have hz := price_val (y:=tick (m+i)) hh (positive_bell _) (read_mix hq' hd hr hs ht hu (m+i))
    (covering_val (m+i) v) hv
  rw [tick_value] at hz
  exact hz

end Wits.Gaussian.V14.Geo.OuterTrial.Calc
