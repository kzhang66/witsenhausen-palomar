/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainTargets

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

variable {D : Vertex → ℤ}

theorem tests_of_labels (hd : Labels D) : Tests costs.program D := by
  have hl := lower_amount hd
  have hs : (16579261002:ℤ) ≤ 16579826864 := by decide
  refine ⟨⟨hl.initial,hl.transition,fun v => hs.trans (hl.terminal v),hs.trans hl.vacant⟩,
    actual_reversal,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro v hv hj
    have hh := (le_max_left _ _).trans (hd.single v).2.2
    rw [mark,if_pos ⟨hv,hj⟩] at hh
    exact hh
  · intro v hv hj
    have hh := (le_max_left _ _).trans ((le_max_right _ _).trans (hd.single v).2.2)
    rw [mark,if_pos ⟨hv,hj⟩] at hh
    exact hh
  · intro v hv hj
    have hh := (le_max_right _ _).trans ((le_max_right _ _).trans (hd.single v).2.2)
    rw [mark,if_pos ⟨hv,hj⟩] at hh
    exact hh
  · exact gate_test hd _ (fun _ _ => le_trans (le_max_left _ _) (le_max_left _ _))
  · exact gate_test hd _ (fun _ _ => le_trans (le_max_right _ _) (le_max_left _ _))
  · intro u v he hg hx hy hs
    have hh := (le_max_left _ _).trans ((le_max_right _ _).trans (lower_edge_target hd he))
    rw [outerA,if_pos ⟨hg,hx,hy,hs⟩] at hh
    exact hh
  · intro u v he hg hx hy hs
    have hh := (le_max_right _ _).trans ((le_max_right _ _).trans (lower_edge_target hd he))
    rw [outerB,if_pos ⟨hg,hx,hy,hs⟩] at hh
    exact hh
  · intro v hv
    have hh := (hd.single v).2.1
    rwa [finalTarget,if_pos hv] at hh
  rw [empty_price];norm_num

end Wits.Gaussian.Local.Chain
