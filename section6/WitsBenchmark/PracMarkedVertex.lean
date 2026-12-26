/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMarkedPosition

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Marked
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

variable {C : ℝ → ℝ}

structure Vertices (C f : ℝ → ℝ) (a : ℝ) : Prop where
  central : ∀ t ∈ Ico (0:ℝ) 1, |index a t| ≤ 285 → 0.16 ≤ f a → 16696364328 ≤ C t
  middle : ∀ t ∈ Ico (0:ℝ) 1, |index a t| ≤ 295 → 0.17 ≤ f a → 16695139711 ≤ C t
  outer : ∀ t ∈ Ico (0:ℝ) 1, |index a t| ≤ 323 → 0.22 ≤ f a → 16695573463 ≤ C t

def ThreeBounds (f : ℝ → ℝ) (a : ℝ) :=
  (|a| ≤ 11.40 → f a < 0.16) ∧ (|a| ≤ 11.80 → f a < 0.17) ∧ (|a| ≤ 12.92 → f a < 0.22)

theorem vertex_exclusion (hc : Budget C) (hm : Vertices C f a) : ThreeBounds f a := by
  refine ⟨fun ha => no_marked_node (i:=285) hc ?_ ?_,
    fun ha => no_marked_node (i:=295) hc ?_ ?_,
    fun ha => no_marked_node (i:=323) hc ?_ ?_⟩
  · norm_num [site];linarith only [ha]
  · exact fun t ht hi hp => le_trans (by norm_num [goal]) (hm.central t ht hi hp)
  · norm_num [site];linarith only [ha]
  · exact fun t ht hi hp => le_trans (by norm_num [goal]) (hm.middle t ht hi hp)
  · norm_num [site];linarith only [ha]
  exact fun t ht hi hp => le_trans (by norm_num [goal]) (hm.outer t ht hi hp)

structure OuterRows (C : ℝ → ℝ) (a z : ℝ) : Prop where
  narrow : ∀ t ∈ Ico (0:ℝ) 1, 130 ≤ index a t → index a t ≤ 163 →
            steps a z t ≤ 145 → 16722773451 ≤ C t
  wide : ∀ t ∈ Ico (0:ℝ) 1, 163 ≤ index a t → index a t ≤ 200 →
            steps a z t ≤ 140 → 16715569584 ≤ C t

theorem outer_rows (hc : Budget C) (hm : OuterRows C a z) :
    (a ∈ Icc (5.20:ℝ) 6.52 → 5.80 < z-a) ∧
    (a ∈ Icc (6.52:ℝ) 8 → 5.60 < z-a) := by
  constructor
  · intro ha
    have h1 : site 130 ≤ a := by norm_num [site];linarith only [ha.1]
    have h2 : a ≤ site 163 := by norm_num [site];linarith only [ha.2]
    have h3 := no_marked_pair (z:=z) (q:=145) hc h1 h2 (fun t ht hi hj hh =>
      le_trans (by norm_num [goal]) (hm.narrow t ht hi hj hh))
    norm_num [site] at h3;linarith only [h3]
  intro ha
  have h1 : site 163 ≤ a := by norm_num [site];linarith only [ha.1]
  have h2 : a ≤ site 200 := by norm_num [site];linarith only [ha.2]
  have h3 := no_marked_pair (z:=z) (q:=140) hc h1 h2 (fun t ht hi hj hh =>
    le_trans (by norm_num [goal]) (hm.wide t ht hi hj hh))
  norm_num [site] at h3;linarith only [h3]

end Wits.Gaussian.Local.Marked
