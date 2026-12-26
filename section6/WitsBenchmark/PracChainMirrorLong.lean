/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainMirrorShort_M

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

theorem wing_regular (u v : Vertex) :
    regular (wingL u v) + regular (wingR u v)=regular (betweenSet u v) := by
  have hu : wingL u v ∪ wingR u v=betweenSet u v := by
    ext i
    simp only [wingL,wingR,fringe,Finset.mem_union,Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left,fun h =>
      (lt_or_ge 99 |i-coord v|).imp (fun q => ⟨h,q⟩) (fun q => ⟨h,q⟩)⟩
  have hd : Disjoint (wingL u v) (wingR u v) := by
    rw [Finset.disjoint_left]
    exact fun _ h1 h2 => (not_le.mpr (Finset.mem_filter.mp h1).2) (Finset.mem_filter.mp h2).2
  unfold regular budget
  rw [← Finset.sum_union hd,hu]

theorem fringe_left (hh : 200 ≤ coord v-coord u) :
    fringe (wingL u v) u=fringe (betweenSet u v) u := by
  ext i
  simp only [fringe,wingL,Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,separate99 hh h.2⟩,h.2⟩⟩

def adjustment (U : Finset ℤ) (v : Vertex) := tailCost (fringe U v) v - regular (fringe U v)

theorem long_identity (hh : 200 ≤ coord v-coord u) :
    longFee u v = regular (betweenSet u v)+adjustment (betweenSet u v) u+
      adjustment (betweenSet u v) v := by
  rw [longFee,rebate (wingL u v),rebate (wingR u v),fringe_left hh,
    show fringe (wingR u v) v=fringe (betweenSet u v) v from fringe_twice _ _,
    ← wing_regular]
  unfold adjustment
  ring

theorem reverse_adjustment {U W : Finset ℤ} (hs : paired U W) (v : Vertex) :
    adjustment U (mirror v)=adjustment W v := by
  rw [adjustment,adjustment,tail_flip (fringe_flip hs v),regular_flip (fringe_flip hs v)]

theorem long_flip (hh : 200 ≤ coord v-coord u) : longFee (mirror v) (mirror u)=longFee u v := by
  have hm : 200 ≤ coord (mirror u)-coord (mirror v) := by rwa [mirror_at,mirror_at,neg_sub_neg]
  rw [long_identity hh,long_identity hm,regular_flip (intervals_reverse u v),
    reverse_adjustment (intervals_reverse u v),reverse_adjustment (intervals_reverse u v)]
  ring

theorem actual_reversal : Reversible costs.program := by
  apply Prices.reversible
  · intro v; simp only [costs,vertex_flip]
  · intro v; simp only [costs,tail_flip (rays_reverse v)]
  intro u v _
  simp only [costs,mirror_at,neg_sub_neg,short_flip]
  split
  · rfl
  next hh => rw [long_flip (le_of_not_gt hh)]

end Wits.Gaussian.Local.Chain
