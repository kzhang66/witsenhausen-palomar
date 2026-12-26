/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatrixCenter_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b : ℝ}
open Trace Gain MatrixProof
variable {s r A : ℝ}
structure SideTests (V : ℝ → ℝ) (a s r A : ℝ) : Prop where
  previous : s ∈ Icc (31.90:ℝ) 32.04
  last : r ∈ Ioc (39.93:ℝ) 40.81
  slope₁ : stableOn V a s
  slope₂ : stableOn V s r
  gap : Outer.retainedLower s ≤ Outer.intervalMean classical V s r -
    Outer.intervalMean classical V a s
  offset : Outer.intervalMean classical V s r-s ≤ 4.15
  lo : A-0.57 ≤ V a
  hi : leftSignal V s ≤ A+0.57
  jump : 0.84 ≤ V r-r ∨ 4.2 ≤ V r-leftSignal V r
  risk : R (classical.fit V) (V r) < 0.22
  incoming : 3.25 < V r-r → ∀ x ∈ Ioc r (r+3.25), V x ≤ V r+0.074*(x-r)

theorem last_jump (ht : T ∈ classical.canonical) (h : Next T s r)
    (d : SideTests T a s r A) : 4.2 ≤ T r-leftSignal T r := by
  rcases d.jump with hl|hl
  · have hg := piece_branch ht h d.slope₂
    have he := mean_ge_start h.1 hg
    rw [piece_mean,piece_inner h.1] at he
    have hw := (hg.difference le_rfl le_rfl h.1.le).2
    rw [piece_right,piece_inner h.1] at hw
    linarith only [d.previous.2,d.last.1,d.offset,hl,he,hw]
  exact hl

theorem actual_side (ht : T ∈ classical.canonical) (k : Bool)
    (ha : 23.87 ≤ a) (hn : Next (sideLaw k T) a s) (hn' : Next (sideLaw k T) s r)
    (hA : 25.3 < A) (d : SideTests (sideLaw k T) a s r A) :
    Nonempty (Active classical (orient k T) (orient k (classical.fit T)) a s r A (sideLaw k T r)) := by
  let V := sideLaw k T
  have hv : V ∈ classical.canonical := (side_valid ht k).1
  have hf := piece_branch hv hn d.slope₁
  have hg := piece_branch hv hn' d.slope₂
  have he : Outer.retainedLower s ≤ Outer.intervalMean classical (pieceAt V r) s r -
      Outer.intervalMean classical (pieceAt V s) a s := by
    rw [piece_mean,piece_mean]
    exact d.gap
  have hh : Outer.intervalMean classical (pieceAt V r) s r - s ≤ 4.15 := by
    rw [piece_mean];exact d.offset
  have hw := strip_from_endpoints hv d.lo d.hi
  have hs : ∀ x ∈ Ioo a s, |pieceAt V s x-A| ≤ 0.57 := by
    intro z hz
    rw [piece_inner hz.2]
    exact hw z hz
  rw [←side_fit ht k]
  refine ⟨⟨pieceAt V s,pieceAt V r,hn.1,d.previous,d.last,by linarith only [d.previous.2,ha],
    hf,hg,he,hh,?_,?_,?_,center_exists hn.1 d.previous d.last hf hg hs hA he hh,
    (Remote.canonical_policy hv).opt r,?_,d.risk,?_⟩⟩
  · intro x hx
    rw [side_eq ht k (hn.2 _ hx)]
    exact hw x hx
  · exact fun _ hx => (side_eq ht k (hn.2 _ hx)).trans (piece_inner hx.2).symm
  · exact fun _ hx => (side_eq ht k (hn'.2 _ hx)).trans (piece_inner hx.2).symm
  · rw [piece_right]
    exact last_jump hv hn' d
  intro he x hx
  exact (side_le ht k x).trans (d.incoming he x hx)
end Wits.Gaussian.V14.Inward.Reach.Joint
