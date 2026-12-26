/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracActualFee

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Route
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

inductive State
  | coarse (bin : Fin 19)
  | fine (left right : Fin 51)
  deriving DecidableEq

structure Vertex where
  coord : Fin 1201
  kind : State
  deriving DecidableEq

structure Program where
  start : Vertex → ℤ
  price : Vertex → ℤ
  finish : Vertex → ℤ
  between : Vertex → Vertex → ℤ
  allowed : Vertex → Vertex → Prop
  increasing : ∀ u v, allowed u v → u.coord.val < v.coord.val
  empty : ℤ

namespace Program
variable {P : Program} {D : Vertex → ℤ} {best : ℤ}

inductive Path (P : Program) : Vertex → ℤ → Prop
  | start (v : Vertex) : Path P v (P.price v+P.start v)
  | step {u v : Vertex} {c : ℤ} (p : Path P u c) (he : P.allowed u v) :
      Path P v (P.price v+(c+P.between u v))

def Complete (P : Program) (cost : ℤ) :=
  cost = P.empty ∨ ∃ v c, P.Path v c ∧ cost = c+P.finish v

structure Lower (P : Program) (D : Vertex → ℤ) (best : ℤ) : Prop where
  initial : ∀ v, D v ≤ P.price v+P.start v
  transition : ∀ u v, P.allowed u v → D v ≤ P.price v+(D u+P.between u v)
  terminal : ∀ v, best ≤ D v+P.finish v
  vacant : best ≤ P.empty

structure Exact (P : Program) (D : Vertex → ℤ) (best : ℤ) : Prop extends P.Lower D best where
  entry : ∀ v, D v = P.price v+P.start v ∨
    ∃ u, P.allowed u v ∧ D v = P.price v+(D u+P.between u v)
  endpt : best = P.empty ∨ ∃ v, best = D v+P.finish v

theorem Lower.any_prefix (h : P.Lower D best) {v : Vertex} {c : ℤ} (hp : P.Path v c) :
    D v ≤ c := by
  induction hp with
  | start v => exact h.initial v
  | step _ he ih => exact (h.transition _ _ he).trans (add_le_add le_rfl (add_le_add ih le_rfl))

theorem Lower.any_path (h : P.Lower D best) {c : ℤ} (hh : P.Complete c) : best ≤ c := by
  rcases hh with rfl|⟨v,m,hp,rfl⟩
  · exact h.vacant
  exact (h.terminal v).trans (add_le_add (h.any_prefix hp) le_rfl)

theorem Exact.attains (h : P.Exact D best) (v : Vertex) : P.Path v (D v) := by
  suffices ∀ n : ℕ, ∀ u : Vertex, u.coord.val < n → P.Path u (D u) from
    this 1201 v v.coord.isLt
  intro n
  induction n with
  | zero => exact fun u hu => False.elim (Nat.not_lt_zero _ hu)
  | succ n ih =>
    intro u hu
    rcases h.entry u with hh|⟨w,hw,hh⟩
    · rw [hh];exact .start _
    have ht := P.increasing _ _ hw
    rw [hh];exact .step (ih w (by omega)) hw

theorem Exact.minimum (h : P.Exact D best) :
    P.Complete best ∧ ∀ c, P.Complete c → best ≤ c := by
  refine ⟨?_,fun _ => h.toLower.any_path⟩
  rcases h.endpt with hv|⟨v,hv⟩
  · exact .inl hv
  exact .inr ⟨v,D v,h.attains v,hv⟩

end Program

end Wits.Gaussian.Local.Route
