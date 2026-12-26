/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainPrefix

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
def siteGroup (S : Finset ℝ) (h : ℝ → ℝ) (a : ℝ) :=
  if hs : ∃ U, Assigned U (territory h a (predC S a) (succC S a)) then hs.choose else ∅

theorem matches_group (hv : labelAt S h t a v) {l r : Fin 51} (he : v.kind = .fine l r) :
    siteGroup S h a = occupied v := by
  have hh := matches_green hv he
  have hs : ∃ U, Assigned U (territory h a (predC S a) (succC S a)) := ⟨_,hh⟩
  rw [siteGroup,dif_pos hs]
  exact Finset.ext fun j => (hs.choose_spec j).trans (hh j).symm

def qualify (h : ℝ → ℝ) (a z : ℝ) :=
  R h a < 0.16 ∧ R h z < 0.16 ∧ 4.6 ≤ z-a ∧ z-a < 8

def edgeError (S : Finset ℝ) (h : ℝ → ℝ) (a z : ℝ) : ℝ → ℝ :=
  if hh : qualify h a z then
    Table.bill h (bySites (siteGroup S h a) (siteGroup S h z) a (z-a) hh.2.2.1 hh.2.2.2)
  else fun _ => 0

def allowance (S : Finset ℝ) (h : ℝ → ℝ) (z : ℝ) : ℝ → ℝ :=
  match predC S z with
  | none => fun _ => 0
  | some a => edgeError S h a z

theorem on_edge (hc : Consecutive S a z) : allowance S h z=edgeError S h a z := by
  rw [allowance,(both_links hc).1]

theorem vanishes (hp : predC S z=none) : allowance S h z=fun _ => 0 := by
  rw [allowance,hp]

theorem expected (hc : Continuous h) (hb : 0 ≤ b) (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (S : Finset ℝ) (z : ℝ) :
    Integrable (allowance S h z) uniform ∧ (∫ t, allowance S h z t ∂uniform) ≤ 0 := by
  have hz : Integrable (fun _ : ℝ => (0:ℝ)) uniform ∧ (∫ _ : ℝ, (0:ℝ) ∂uniform) ≤ 0 :=
    ⟨integrable_const _,by simp⟩
  unfold allowance
  cases predC S z with
  | none => exact hz
  | some a =>
    simp only [edgeError]
    split
    · exact bill_bounds hc hb hh _
    exact hz

end Wits.Gaussian.Local.Chain
