/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainBlocks_T_M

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

def share (a : ℝ) (v : Vertex) : ℝ :=
  match v.kind with
  | .coarse _ => 0
  | .fine _ _ => sumWeight (occupied v) pointMass a

def massKey (v : Vertex) : ℕ :=
  match v.kind with
  | .coarse _ => 0
  | .fine l r => stateWeight (coord v) (l.val+38) (r.val+38)

def inShare (h : ℝ → ℝ) (a : ℝ) (v : Vertex) := share a v * leftPart h a
def outShare (h : ℝ → ℝ) (a : ℝ) (v : Vertex) := share a v * rightPart h a

theorem green_rows (hv : labelAt S h t a v) {l r : Fin 51} (he : v.kind = .fine l r) :
    R h a < 0.16 ∧ Counts (territory h a (predC S a) (succC S a)) (index a t)
      (l.val+38) (r.val+38) := by
  have hh := hv.2
  rwa [he,Encoded] at hh

theorem d_rows (hv : labelAt S h t a v) {j : Fin 19} (he : v.kind = .coarse j) :
    0.16 ≤ R h a ∧ ⌊100*R h a⌋=(j.val:ℤ)+16 := by
  have hh := hv.2
  rwa [he,Encoded] at hh

theorem matches_green (hv : labelAt S h t a v) {l r : Fin 51} (he : v.kind = .fine l r) :
    Assigned (occupied v) (territory h a (predC S a) (succC S a)) := by
  intro j
  rw [occupied,Finset.mem_Icc,lo,hi,he,hv.1,spaceL,spaceR,(green_rows hv he).2.2.2.2.2 j]

theorem share_bound (ht : t ∈ Ico (0:ℝ) 1) (hv : labelAt S h t a v) :
    feeMass (massKey v) ≤ share a v := by
  unfold massKey share
  cases he : v.kind with
  | coarse i => simp [feeMass]
  | fine l r =>
    rw [hv.1]
    exact state_payment (matches_green hv he) (green_rows hv he).2 ht

end Wits.Gaussian.Local.Chain
