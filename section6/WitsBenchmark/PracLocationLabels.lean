/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracLocationReflect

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

open Route
variable {P : Program} {D : Vertex → ℤ} {best c d e : ℤ} {u v : Vertex}

def visit (P : Program) (v : Vertex) (c : ℤ) :=
  ∃ d e, P.Path v d ∧ Tail P v e ∧ c=d+e-P.price v

def travel (P : Program) (u v : Vertex) (c : ℤ) :=
  P.allowed u v ∧ ∃ d e, P.Path u d ∧ Tail P v e ∧ c=d+P.between u v+e

def vertexLabel (P : Program) (D : Vertex → ℤ) (v : Vertex) :=
  D v+D (mirror v)-P.price v
def edgeLabel (P : Program) (D : Vertex → ℤ) (u v : Vertex) :=
  D u+P.between u v+D (mirror v)

theorem visit_complete (h : visit P v c) : P.Complete c := by
  obtain ⟨_,_,h1,h2,rfl⟩ := h
  exact join_vertex h1 h2

theorem travel_complete (h : travel P u v c) : P.Complete c := by
  obtain ⟨he,_,_,h1,h2,rfl⟩ := h
  exact join_gap h1 h2 he

theorem lower_vertex (hr : Reversible P) (hd : P.Lower D best) (h : visit P v c) :
    vertexLabel P D v ≤ c := by
  obtain ⟨_,_,h1,h2,rfl⟩ := h
  exact sub_le_sub (add_le_add (hd.any_prefix h1) (hd.any_prefix (to_prefix hr h2))) le_rfl

theorem lower_edge (hr : Reversible P) (hd : P.Lower D best) (h : travel P u v c) :
    edgeLabel P D u v ≤ c := by
  obtain ⟨_,_,_,h1,h2,rfl⟩ := h
  exact add_le_add (add_le_add (hd.any_prefix h1) le_rfl) (hd.any_prefix (to_prefix hr h2))

theorem suffix_attained (hr : Reversible P) (hd : P.Exact D best) (v : Vertex) :
    Tail P v (D (mirror v)) := by
  have hh := to_suffix hr (hd.attains (mirror v))
  rwa [mirror_twice] at hh

theorem minimum_vertex (hr : Reversible P) (hd : P.Exact D best) (v : Vertex) :
    IsLeast {c | visit P v c} (vertexLabel P D v) :=
  ⟨⟨_,_,hd.attains v,suffix_attained hr hd v,rfl⟩,fun _ => lower_vertex hr hd.toLower⟩

theorem minimum_edge (hr : Reversible P) (hd : P.Exact D best) (he : P.allowed u v) :
    IsLeast {c | travel P u v c} (edgeLabel P D u v) :=
  ⟨⟨he,_,_,hd.attains u,suffix_attained hr hd v,rfl⟩,fun _ => lower_edge hr hd.toLower⟩

end Wits.Gaussian.Local.Location
