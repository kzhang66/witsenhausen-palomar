/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterPressPair
public import WitsBenchmark.V14SavingOuterTieSelect

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near
variable {i j k s : ℕ} {β L c ξ M V D N : ℝ} {E E' : Set ℝ}

def baseP (i : ℕ) (β : ℝ) := node i+β
def pressGap (i : ℕ) (β : ℝ) := baseP i β-1.425

theorem weight_range (hw : WeightBand a m β) : β ∈ Icc (0.125:ℝ) 0.25 := by
  rcases hw with ⟨_,(⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩)⟩|⟨_,_,_,rfl⟩|⟨_,_,rfl⟩ <;>
    constructor <;> norm_num

theorem pressure_range (hw : WeightBand a m β) (hc : TieBox i j k q D V) :
    0 < pressGap i β ∧ pressGap i β ≤ gapFloor i j ∧ 1-node i ≤ 1.275-baseP i β := by
  have hl : 101 ≤ (i:ℝ) := by exact_mod_cast hc.signal.1
  have hu : (j:ℝ) ≤ 229 := by exact_mod_cast hc.offset.2
  obtain ⟨h₁,h₂⟩ := weight_range hw
  unfold pressGap baseP gapFloor slopeEdge Saving.Near.rate node
  split <;> refine ⟨?_,?_,?_⟩ <;> linarith only [h₁,h₂,hu,hl]

def floorProb (p : Parameters) (s j : ℕ) (m : ℝ) :=
  tail p (centerLo s-m)/tail p (centerLo s+node j)-1

theorem tie_pressure (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : a ∈ Icc (centerLo s) (centerHi s)) (hb : Bands a (a-r) (centerHi s) m L β ξ c)
    (hq : 1.2 < q) (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i j k q (u-(a+q)) (R (p.fit T) u))
    (hm : M ≤ floorProb p s j m) (hM : 0 < M)
    (he : MeasurableSet E) (he' : MeasurableSet E')
    (hz : E ⊆ Icc (1.275-baseP i β) (-0.8)) (hz' : E' ⊆ Icc (1.275-baseP i β) 0)
    (hn : 0 < N) :
    let B := baseOdds M (baseP i β+0.05)
    (∫ z in E, barrierCost (gapFloor i j) B z) ≤ R (p.fit T) u ∧
    gapFloor i j ^ 2*(∫ z in E', dualCost N B z)-N*(floorV k+0.01) ≤
      Packet.L p.source (Iic (a+q)) T (p.fit T) := by
  obtain ⟨hg,hd,hg'⟩ := gap_valid hh hq (show u-a=u-(a+q)+q by ring) hc.gap
  have hw := (pressure_range hb.weight hh).2.2
  have h := pressure_bounds ht hp hk hi ho hb.range.1 hb.weight ha.1 hh.qCell.1
    (by unfold node; positivity) hm hM hd.2.le hd.1 hc.chosen hg' hg he he'
    (fun _ h => ⟨hw.trans (hz h).1,lt_of_le_of_lt (hz h).2 (by norm_num)⟩)
    (fun _ h => ⟨hw.trans (hz' h).1,(hz' h).2⟩) hn
  rw [show node i+0.05+β=baseP i β+0.05 by unfold baseP;ring] at h
  exact ⟨h.1,le_trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hh.vCell.2.le hn.le)) h.2⟩

end Wits.Gaussian.V14.Geo.OuterTrial
