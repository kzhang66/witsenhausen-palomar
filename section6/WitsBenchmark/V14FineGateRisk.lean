/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14FineGateTable
public import WitsBenchmark.V14SavingFunded
public import WitsBenchmark.V14SavingOuterCapped
public import WitsBenchmark.V14SavingOuterGateCount

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price.Acc
set_option maxHeartbeats 2200000
variable {p : Parameters} {T : ℝ → ℝ} {a d u q : ℝ} {i j k : ℕ}

/-- A width 1/20 bin intersects five or six half-open hundredth cells.
The upper endpoint is excluded even when it is an exact hundredth. -/
theorem fine_bin (hi : 101 ≤ i) (hu : i < 227)
    (hd : d ∈ Ico (node i) (node i+0.05)) :
    ∃ b : ℕ, 194 ≤ b ∧ d ∈ Icc (Saving.step b) (Saving.step (b+1)) ∧
      levy i * 10000000 + 1 ≤ credit 22 b := by
  let b := ⌊100*d⌋₊
  have hl : (i:ℝ)/40 ≤ d := hd.1
  have hr : d < (i:ℝ)/40 + 0.05 := hd.2
  have hd' : 0 ≤ d := le_trans (by positivity) hl
  have hb : (b:ℝ) ≤ 100*d := Nat.floor_le (by positivity)
  have hb' : 100*d < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have h₁ : 5*i < 2*(b+1) := by
    exact_mod_cast (show 5*(i:ℝ) < 2*((b:ℝ)+1) by linarith only [hl,hb'])
  have h₂ : 2*b < 5*(i+2) := by
    exact_mod_cast (show 2*(b:ℝ) < 5*((i:ℝ)+2) by linarith only [hr,hb])
  refine ⟨b,by omega,?_,?_⟩
  · unfold Saving.step
    push_cast
    constructor <;> linarith only [hb,hb']
  have h := checked hi hu ⟨b-5*i/2,by omega⟩
  change (2*(5*i/2+(b-5*i/2)) < 5*(i+2) → _) at h
  have ee : 5*i/2+(b-5*i/2) = b := by omega
  simp only [Fin.val_mk,ee] at h
  exact h h₂

theorem levy_risk (ht : T ∈ p.canonical) (hr : R (p.fit T) a < 0.22)
    (hi : 101 ≤ i) (hd : u-a ∈ Ico (node i) (node i+0.05)) :
    (levy i:ℝ)/100 ≤ R (p.fit T) u := by
  by_cases hu : i < 227
  · obtain ⟨b,hb,hb',hc⟩ := fine_bin hi hu hd
    have hcv : (levy i : ℝ)/100 ≤ creditValue 22 b := by
      have hc' : (levy i:ℝ)*10000000 + 1 ≤ (credit 22 b:ℝ) := by exact_mod_cast hc
      unfold creditValue
      linarith only [hc']
    obtain ⟨t,hpos,hl⟩ := full_credit (by decide : 22 ≤ 24)
      (financed pay613 (by decide : 22 ≤ 22) (by decide : 22 ≤ 24) hb)
    letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
    have h₀ : 0 ≤ 2*p.σ := by have := p.hs; positivity
    have h := Saving.binary_grid (post_cont _) h₀ (Remote.canonical_policy ht).recv hpos
      (show 0 ≤ Saving.step b by unfold Saving.step; positivity) hb'.1 hb'.2
      (hr.le.trans (by norm_num : (0.22:ℝ) ≤ ((22:ℕ)+1:ℝ)/100))
    rw [add_sub_cancel] at h
    exact hcv.trans (hl.trans h)
  rw [terminal (Nat.le_of_not_gt hu),Nat.cast_zero,zero_div]
  exact R_nn _ _

theorem levy_required (ht : T ∈ p.canonical) (hr : R (p.fit T) a < 0.22)
    (hq : 1.2 < q) (hc : Candidate T (R (p.fit T)) a q u)
    (hb : TieBox i j k q (u-(a+q)) (R (p.fit T) u)) : levy i ≤ k := by
  have hd := (gap_valid hb hq (show u-a=u-(a+q)+q by ring) hc.gap).2.1
  have h := (levy_risk ht hr hb.signal.1 hd).trans_lt hb.vCell.2
  unfold floorV at h
  exact Nat.le_of_lt_succ (by exact_mod_cast
    (show (levy i:ℝ)<(k:ℝ)+1 by linarith only [h]))

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate
