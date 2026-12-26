/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCatActive
public import WitsBenchmark.PracLocalizedResults_T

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
variable {u c s : ℝ} {p : Parameters}

def noCollision (i j : ℤ) : State → State → Prop
  | .coarse _, .coarse _ => True
  | .fine _ l, .coarse _ => (l.val:ℤ)+38 < j-i
  | .coarse _, .fine r _ => (r.val:ℤ)+38 < j-i
  | .fine _ l, .fine r _ => FitsShort i j (l.val+38) (r.val+38)

def legal (u v : Vertex) :=
  let d := coord v-coord u
  88 ≤ d ∧ (d < 200 → Cutoff.cutoff d.toNat ≤ 1000000*(limitBin u.kind+limitBin v.kind) ∧
    noCollision (coord u) (coord v) u.kind v.kind)

theorem goes_up {u v : Vertex} (h : legal u v) : u.coord.val < v.coord.val := by
  have hu := h.1
  unfold coord at hu
  omega

theorem exchange_fit {i j l r : ℤ} (hh : FitsShort i j l r) : FitsShort (-j) (-i) r l := by
  unfold FitsShort at *
  rw [neg_sub_neg,add_comm r l,abs_sub_comm r l,min_comm r l]
  exact hh

theorem exchange_type {i j : ℤ} {u v : State} (hh : noCollision i j u v) :
    noCollision (-j) (-i) (reverseState v) (reverseState u) := by
  cases u <;> cases v <;> simp only [noCollision,reverseState,neg_sub_neg] at hh ⊢
  · exact hh
  · exact hh
  exact exchange_fit hh

theorem exchange_bin (u : State) : limitBin (reverseState u) = limitBin u := by cases u <;> rfl

theorem legal_mirror {u v : Vertex} (h : legal u v) : legal (mirror v) (mirror u) := by
  simp only [legal,mirror_at,neg_sub_neg]
  refine ⟨h.1,fun hl => ⟨?_,exchange_type (h.2 hl).2⟩⟩
  simp only [mirror,exchange_bin]
  rw [add_comm (limitBin v.kind)]
  exact (h.2 hl).1

theorem distinct_count {P : ℝ → Prop} {i l r L N : ℤ} (h1 : Counts P i l r) (h2 : Counts P i L N) :
    l=L ∧ r=N := by
  obtain ⟨ha,hb,hc,hd,hp⟩ := h1
  obtain ⟨he,hf,hg,hh,hq⟩ := h2
  have h3 := (hp (i-l)).symm.trans (hq (i-l))
  have h4 := (hp (i-L)).symm.trans (hq (i-L))
  have h5 := (hp (i+r)).symm.trans (hq (i+r))
  have h6 := (hp (i+N)).symm.trans (hq (i+N))
  omega

end Wits.Gaussian.Local.Chain
