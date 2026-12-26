/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracLocationWeights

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

def reverseState : State → State
  | .coarse b => .coarse b
  | .fine L R => .fine R L

def mirror (v : Vertex) : Vertex :=
  ⟨⟨1200-v.coord.val,by omega⟩,reverseState v.kind⟩

def coord (v : Vertex) : ℤ := (v.coord.val:ℤ)-600

theorem mirror_twice (v : Vertex) : mirror (mirror v)=v := by
  rcases v with ⟨⟨i,hi⟩,s⟩
  have he : 1200-(1200-i)=i := by omega
  cases s <;> simp [mirror,reverseState,he]

theorem mirror_at (v : Vertex) : coord (mirror v) = -coord v := by
  unfold coord mirror
  simp only
  omega

structure Reversible (P : Program) : Prop where
  money : ∀ v, P.price (mirror v)=P.price v
  ends : ∀ v, P.start (mirror v)=P.finish v
  feasible : ∀ u v, P.allowed u v → P.allowed (mirror v) (mirror u)
  fee : ∀ u v, P.allowed u v → P.between (mirror v) (mirror u)=P.between u v

inductive Tail (P : Program) : Vertex → ℤ → Prop
  | final (v : Vertex) : Tail P v (P.price v+P.finish v)
  | step {u v : Vertex} {c : ℤ} (he : P.allowed u v) (h : Tail P v c) :
      Tail P u (P.price u+(P.between u v+c))

variable {P : Program} {u v : Vertex} {d e : ℤ}

theorem to_prefix (hr : Reversible P) (h : Tail P v d) : P.Path (mirror v) d := by
  induction h with
  | final v =>
    have hh := Program.Path.start (P:=P) (mirror v)
    rwa [hr.money,hr.ends] at hh
  | @step u v c he _ ih =>
    have hh := Program.Path.step ih (hr.feasible _ _ he)
    rwa [hr.money,hr.fee _ _ he,add_comm c] at hh

theorem to_suffix (hr : Reversible P) (h : P.Path v d) : Tail P (mirror v) d := by
  induction h with
  | start v =>
    have hh := Tail.final (P:=P) (mirror v)
    rw [hr.money,← hr.ends,mirror_twice] at hh
    exact hh
  | @step u v c _ he ih =>
    have hh := Tail.step (hr.feasible _ _ he) ih
    rw [hr.money,hr.fee _ _ he,add_comm _ c] at hh
    exact hh

theorem join_vertex (ha : P.Path v d) (hb : Tail P v e) :
    P.Complete (d+e-P.price v) := by
  induction hb generalizing d with
  | final v =>
    exact Or.inr ⟨v,d,ha,by ring⟩
  | @step u v c he _ ih =>
    have hh := ih (Program.Path.step ha he)
    convert hh using 1
    ring

theorem join_gap (ha : P.Path u d) (hb : Tail P v e) (he : P.allowed u v) :
    P.Complete (d+P.between u v+e) := by
  have hh := join_vertex (Program.Path.step ha he) hb
  convert hh using 1
  ring

end Wits.Gaussian.Local.Location
