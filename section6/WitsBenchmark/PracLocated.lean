/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracOuterLimits

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Location
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

open Marked
variable {C : ℝ → ℝ} {S : Finset ℝ}

structure Located (f : ℝ → ℝ) : Prop where
  vertex : ∀ a, Center f a → ThreeBounds f a
  bounded : (∃ a, Center f a ∧ a < -5.20) ∧ (∃ z, Center f z ∧ 5.20 < z)
  near : ∀ a z, Neighbors f a z → Meets a z 4 →
    f a < 0.16 ∧ f z < 0.16 ∧ 6.193 < z-a ∧ z-a < 7.222
  wide : ∀ a z, Neighbors f a z → Meets a z 5.20 →
    f a < 0.16 ∧ f z < 0.16 ∧ 6.134 < z-a ∧ z-a < 7.460
  outside : ∀ a z, Neighbors f a z → FourRanges f a z

theorem located (hd : PriceData S f C) (hS : CompleteCenters S f)
    (hs : Apart f) : Located f := by
  refine ⟨fun _ => actual_limits hd hS,?_,fun _ _ => actual_four hd hS,
    fun _ _ => actual_wide hd hS,fun _ _ hp => four_ranges hd hS hp hs⟩
  obtain ⟨⟨a,ha,h1⟩,⟨z,hz,h2⟩⟩ := brackets hd
  exact ⟨⟨a,((hS _).mp ha).1,by linarith⟩,⟨z,((hS _).mp hz).1,by linarith⟩⟩

variable {T : ℝ → ℝ}
theorem apart_actual (ht : T ∈ p.canonical) : Apart (R (p.fit T)) := by
  intro a z ha hz h h1 h2
  have hv := (actual_centers ht).2.2 a z ha hz h.ne' |>.2.2 h1 h2
  rw [abs_of_pos (sub_pos.mpr h)] at hv
  linarith only [hv]

theorem switch_localized (ht : T ∈ p.canonical) (hd : Located (R (p.fit T)))
    (hp : Neighbors (R (p.fit T)) a z) (hm : Meets a z 4) :
    SingleSwitch (R (p.fit T)) a z := by
  obtain ⟨h1,h2,h3,h4⟩ := hd.near a z hp hm
  exact switch_of_gap_bounds ht hp.1 h1 hp.2.1 h2 h3.le h4.le

end Wits.Gaussian.Local.Location
