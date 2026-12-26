/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterTieAmount
public import WitsBenchmark.V14SavingKnot
public import WitsBenchmark.PracMarkedVertex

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
variable {i j k s : ℕ} {D V ρ τ : ℝ}

def firstCap (s : ℕ) : ℝ :=
  if centerHi s ≤ 11.25 then 0.16 else if centerHi s ≤ 11.75 then 0.17 else 0.22

def cutCap (s j : ℕ) : ℝ :=
  if s < 60 then
    if 4.95 ≤ node j then 0.16 else if 4.55 ≤ node j then 0.20 else 0.22
  else 0.22

def capRisk (s j : ℕ) := min (firstCap s) (cutCap s j)

theorem cap_valid (hi : IncomingData T f r a) (ha : a ∈ Icc (centerLo s) (centerHi s))
    (hs : s < 60 ↔ a < 25) (hm : Marked.ThreeBounds f a)
    (hu : q < goal a (f a)) (hh : TieBox i j k q D V) :
    f a < capRisk s j ∧ (s < 60 → node j < 5.45) := by
  have h₁ : f a < firstCap s := by
    have he : |a| = a := abs_of_nonneg (by linarith only [hi.first])
    unfold firstCap
    split_ifs with h h'
    · apply hm.1;rw [he];linarith only [ha.2,h]
    · apply hm.2.1;rw [he];linarith only [ha.2,h']
    exact hi.risk
  have h₂ : s < 60 → node j < 5.45 := fun h =>
    lt_of_le_of_lt hh.qCell.1 (risk_marks (hs.mp h) hu).1
  refine ⟨lt_min h₁ ?_,h₂⟩
  unfold cutCap
  split_ifs with h h' h''
  · exact (risk_marks (hs.mp h) hu).2.2 (h'.trans hh.qCell.1)
  · exact (risk_marks (hs.mp h) hu).2.1 (h''.trans hh.qCell.1)
  all_goals exact hi.risk

def binaryFloor (ρ τ : ℝ) (i : ℕ) :=
  ((node i)^2*Saving.shortSum (node i+0.05) τ-ρ)/τ

theorem binary_bound (ht : T ∈ p.canonical) (hr : R (p.fit T) a ≤ ρ)
    (hd : u-a ∈ Ico (node i) (node i+0.05)) (hτ : 0 < τ) :
    binaryFloor ρ τ i ≤ R (p.fit T) u := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hc : Continuous (p.fit T) := post_cont _
  have hb : 0 ≤ 2*p.σ := by have := p.hs;positivity
  have hh := Saving.binary_grid hc hb (Remote.canonical_policy ht).recv hτ
    (show 0 ≤ node i by unfold node; positivity) hd.1 hd.2.le hr
  rwa [add_sub_cancel] at hh

end Wits.Gaussian.V14.Geo.OuterTrial
