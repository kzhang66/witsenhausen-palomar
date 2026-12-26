/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainEmpty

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

open scoped Classical
variable {D : Vertex → ℤ}

def gate (W : Marked.Band) (u v : Vertex) :=
  if coord u ≤ W.span ∧ -W.span ≤ coord v then
    if green u ∧ green v then ⌊W.floor (coord v-coord u)⌋ else (W.other:ℤ)
  else 0

def outerA (u v : Vertex) :=
  if green u ∧ 130 ≤ coord u ∧ coord u ≤ 163 ∧ coord v-coord u ≤ 145
  then (16722773451:ℤ) else 0
def outerB (u v : Vertex) :=
  if green u ∧ 163 ≤ coord u ∧ coord u ≤ 200 ∧ coord v-coord u ≤ 140
  then (16715569584:ℤ) else 0
def edgeTarget (u v : Vertex) :=
  max (max (gate central u v) (gate extended u v)) (max (outerA u v) (outerB u v))

def finalTarget (v : Vertex) : ℤ := if coord v ≤ 130 then 16698930006 else 16579826864
def mark (v : Vertex) (x : ℤ) (j : ℕ) (d : ℤ) :=
  if |coord v| ≤ x ∧ bandD v j then d else 0
def vertexTarget (v : Vertex) :=
  max (mark v 285 16 16696364328) (max (mark v 295 17 16695139711) (mark v 323 22 16695573463))

def need (D : Vertex → ℤ) (u v : Vertex) :=
  max (D v - costs.program.price v) (edgeTarget u v - D (mirror v))

structure Labels (D : Vertex → ℤ) : Prop where
  single : ∀ v, D v ≤ costs.program.start v + costs.program.price v ∧
    finalTarget v ≤ D v + costs.program.finish v ∧
    vertexTarget v ≤ D v + D (mirror v) - costs.program.price v
  pair : ∀ u v, legal u v → need D u v ≤ D u + costs.program.between u v

theorem lower_amount (hd : Labels D) : costs.program.Lower D 16579826864 := by
  constructor
  · intro v;rw [add_comm];exact (hd.single v).1
  · intro u v he
    exact sub_le_iff_le_add'.mp ((le_max_left _ _).trans (hd.pair u v he))
  · intro v
    apply le_trans _ (hd.single v).2.1
    unfold finalTarget;split <;> norm_num
  rw [empty_price];norm_num

theorem lower_edge_target (hd : Labels D) (he : legal u v) :
    edgeTarget u v ≤ edgeLabel costs.program D u v :=
  sub_le_iff_le_add.mp ((le_max_right _ _).trans (hd.pair u v he))

theorem exact_band (W : Marked.Band) (i : ℤ) : (⌊W.floor i⌋:ℝ)=W.floor i := by
  unfold Marked.Band.floor
  split_ifs <;> simp

theorem gate_test (hd : Labels D) (W : Marked.Band)
    (hw : ∀ u v, gate W u v ≤ edgeTarget u v) : PairTest costs.program D W := by
  intro u v he hu hv
  have hh := (hw u v).trans (lower_edge_target hd he)
  rw [gate,if_pos ⟨hu,hv⟩] at hh
  constructor
  · intro hg
    rw [if_pos hg] at hh
    exact (exact_band W _).symm.trans_le (Int.cast_le.mpr hh)
  intro hg
  rw [if_neg hg] at hh
  exact_mod_cast hh

end Wits.Gaussian.Local.Chain
