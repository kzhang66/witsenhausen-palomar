/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreWitness
public import WitsBenchmark.V14BridgeCoreTip
public import WitsBenchmark.V14BridgeCoreLong

@[expose] public section

open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath Remote Allocation
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000
variable {θ x a d c u : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ}

theorem first_traces (ht : T ∈ classical.canonical) (g : Box θ v)
    (hw : trimmed T θ v ≤ 1.30e-10)
    (hl : Seed (flipLaw T) (-(hi θ v 0)) a) (hr : Seed T (lo θ v 12) d) :
    Start (flipLaw T) (-(hi θ v 0)) a ∧ Start T (lo θ v 12) d := by
  constructor
  · obtain ⟨y,hy,he⟩ := tip_probe (a:=-40.83) (b:=-40.38) ht hw
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨hy',hp⟩ := tip_left g hy
    obtain ⟨hm,hj⟩ := g.on_cell hy'
    rw [err,Arc.residualD,indicator_of_mem hm,hj,same_profile,abs_lt] at he
    refine hl.initialize (x:=-y) g.endpoints.1
      ⟨by linarith only [hy.2],by linarith only [hy.1]⟩ ?_
    rw [flipLaw,neg_neg]
    constructor <;> linarith only [he.1,he.2,hp.1,hp.2]
  · obtain ⟨y,hy,he⟩ := tip_probe (a:=40.38) (b:=40.83) ht hw
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨hy',hp⟩ := tip_right g hy
    obtain ⟨hm,hj⟩ := g.on_cell hy'
    rw [err,Arc.residualD,indicator_of_mem hm,hj,same_profile,abs_lt] at he
    refine hr.initialize g.endpoints.2 hy ?_
    constructor <;> linarith only [he.1,he.2,hp.1,hp.2]

/-- Assumptions on the two rays BEFORE using the joint cost comparison.
    In particular no bound on the location of the 6th cut, the height
    of its outgoing trace, or the absence of a later exit is presumed. -/
structure Ray (T : ℝ → ℝ) (c u : ℝ) : Prop where
  seed : Seed T c u
  old : ∀ r v, Exit T (classical.fit T) c u r v → Incumbent (classical.fit T)
  long : ∀ r v, Exit T (classical.fit T) c u r v →
    52.63 < v → 3.23 < v-r → v-r < 4.9 → BandBounds (classical.fit T) r v

structure Entry (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) (a d : ℝ) : Prop where
  zero : v 0 = 0
  pin : v 7 = 0
  last : v 13 = 0
  price : budget θ v (trimmed T θ v)
  smooth : Slopes T θ v
  left : Ray (flipLaw T) (-(hi θ v 0)) a
  right : Ray T (lo θ v 12) d

theorem Entry.cells (h : Entry T θ v a d) (ht : T ∈ classical.canonical) :
    Box θ v ∧ InCells T θ v ∧ EndCell (flipLaw T) (-(hi θ v 0)) a ∧
    EndCell T (lo θ v 12) d := by
  have g := box_of_budget h.price h.zero h.pin h.last
  have hw := (le_abs_self _).trans (split_budget h.price).2.1
  obtain ⟨hl,hr⟩ := first_traces ht g hw h.left.seed h.right.seed
  exact ⟨g,in_cells ht g hw h.smooth,close_both ht
    ⟨hl,h.left.old,h.left.long⟩ ⟨hr,h.right.old,h.right.long⟩⟩

theorem Entry.permits (h : Entry T θ v a d) (ht : T ∈ classical.canonical) :
    permitted θ v T (offsets T θ v a d) := by
  obtain ⟨b,hc,hl,hr⟩ := h.cells ht
  exact permit_from_cells b hc hl hr

end Wits.Gaussian.V14.Inward.Reach
