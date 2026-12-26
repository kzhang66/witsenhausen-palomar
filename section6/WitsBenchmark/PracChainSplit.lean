/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainGuard_M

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

def wingL (u v : Vertex) := (betweenSet u v).filter fun k => 99 < |k-coord v|
def wingR (u v : Vertex) := fringe (betweenSet u v) v
def longFee (u v : Vertex) := tailCost (wingL u v) u + tailCost (wingR u v) v

theorem wing_split (u v : Vertex) :
    siteBill S h t (wingL u v)+siteBill S h t (wingR u v) = siteBill S h t (betweenSet u v) := by
  have hh : wingL u v ∪ wingR u v = betweenSet u v := by
    ext k
    simp only [wingL,wingR,fringe,Finset.mem_filter,Finset.mem_union]
    exact ⟨fun hp => hp.elim And.left And.left,fun hk =>
      (lt_or_ge 99 |k-coord v|).imp (fun h => ⟨hk,h⟩) (fun h => ⟨hk,h⟩)⟩
  have hd : Disjoint (wingL u v) (wingR u v) := by
    rw [Finset.disjoint_left]
    exact fun _ h1 h2 => (not_le.mpr (Finset.mem_filter.mp h1).2) (Finset.mem_filter.mp h2).2
  unfold siteBill budget
  rw [← Finset.sum_union hd,hh]

theorem spare_above (h : ℝ → ℝ) (a z x : ℝ) :
    restraint h a x ≤ spare h a z x ∧ restraint h z x ≤ spare h a z x := by
  unfold spare
  split
  · exact ⟨(restraint_bounds _ _ _).2,(restraint_bounds _ _ _).2⟩
  exact ⟨le_max_left _ _,le_max_right _ _⟩

theorem local_left (hw : 0 ≤ balance h z) (hp : Consecutive S a z)
    (ht : t ∈ Ico (0:ℝ) 1) (hu : labelAt S h t a u) (hv : labelAt S h t z v) :
    outlet (wingL u v) S h t a u := by
  have hn (k : ℤ) (hk : k ∈ wingL u v) : ¬takes h z a (site k) := by
    intro hx
    exact not_le.mpr (opposite_price hw (out_far ht hv (Finset.mem_filter.mp hk).2).le)
      (hx.1.trans (spare_bounds _ _ _ _).2)
  constructor
  · intro l r he k hk
    have hm := (Finset.mem_filter.mp hk).1
    rw [bid_between hp ht hu hv hm,jointBid,if_neg (miss_right hp ht hu he (Finset.mem_Ioo.mp hm).1),
      if_neg (hn k hk)]
    exact (spare_above _ _ _ _).1
  intro i he k hk
  rw [bid_between hp ht hu hv (Finset.mem_filter.mp hk).1,jointBid,if_neg (hn k hk)]
  split
  · exact .inl (coarse_quote hu he k)
  exact .inr (spare_bounds _ _ _ _).1

theorem local_right (hw : 0 ≤ balance h a) (hp : Consecutive S a z)
    (ht : t ∈ Ico (0:ℝ) 1) (hu : labelAt S h t a u) (hv : labelAt S h t z v)
    (hd : 200 ≤ coord v-coord u) : outlet (wingR u v) S h t z v := by
  have hn (k : ℤ) (hk : k ∈ wingR u v) : ¬takes h a z (site k) := by
    intro hx
    have hl : 99 < |k-coord u| := by
      by_contra! hu
      exact not_le.mpr (separate99 hd hu) (Finset.mem_filter.mp hk).2
    exact not_le.mpr (opposite_price hw (out_far ht hu hl).le) (hx.1.trans (spare_bounds _ _ _ _).2)
  constructor
  · intro l r he k hk
    have hm := (Finset.mem_filter.mp hk).1
    rw [bid_between hp ht hu hv hm,jointBid,if_neg (hn k hk),
      if_neg (miss_left hp ht hv he (Finset.mem_Ioo.mp hm).2)]
    exact (spare_above _ _ _ _).2
  intro i he k hk
  rw [bid_between hp ht hu hv (Finset.mem_filter.mp hk).1,jointBid,if_neg (hn k hk)]
  split
  · exact .inl (coarse_quote hv he k)
  exact .inr (spare_bounds _ _ _ _).1

end Wits.Gaussian.Local.Chain
