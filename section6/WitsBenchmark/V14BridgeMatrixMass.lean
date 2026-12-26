/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatrixSplit
public import WitsBenchmark.V14BridgeMatrixEnvelope_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
variable {s : Bool} {j : Bin}

def ceilingMass (s : Bool) (b : ℝ) := classical.source.real {x | b ≤ dir s x}

theorem lo_mass (s : Bool) (T : ℝ → ℝ) :
    classical.source.real (low s T) ≤ ceilingMass s 49.4 :=
  measureReal_mono (fun _ h => (outer_point h.1).1.le)

theorem hi_mass (ha : Assigned s T j) :
    classical.source.real (high s T) ≤ ceilingMass s (edge j) :=
  measureReal_mono (fun _ h => ha.hi _ h)

/-- A source set of zero mass needs no comparison at all. -/
theorem on_group {u : ℝ} {w : Window} {f : ℝ → ℝ} (ht : T ∈ classical.canonical)
    (hw : Valid s T w) (ha : 0 < α) (hA : MeasurableSet A)
    (hu : classical.source.real A / α ≤ u) (hf : IntegrableOn f A classical.source)
    (hp : ∀ x ∈ A, f x ≤ testPrice s w u x (T x)) :
    (∫ x in A, f x ∂classical.source) ≤
      ∫ x in A, tailRate T (obs s) (budget A α) x ∂classical.source := by
  by_cases hz : classical.source.real A = 0
  · have he : classical.source A = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz
    simp [Measure.restrict_eq_zero.mpr he]
  have hl := (budget_ok A ha).1
  have hu' : budget A α ≤ u := by rw [budget,if_neg hz];exact hu
  apply integral_mono_ae hf (tail_integrable ht _ hl).integrableOn
  filter_upwards [ae_restrict_mem hA] with x hx
  exact (hp x hx).trans (price_transfer ht hw hl hu' x)
end Wits.Gaussian.V14.RayProof
