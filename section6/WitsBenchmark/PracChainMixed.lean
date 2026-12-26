/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainMiddleD_M
public import WitsBenchmark.PracBothMixed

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

variable {l r : Fin 51} {j : Fin 19}

def gdFee (u v : Vertex) (j : Fin 19) :=
  mixedPrice (betweenSet u v) (coord u) (coord v) (16+j.val) (coord v-coord u).toNat (massKey u)

def dgFee (u v : Vertex) (j : Fin 19) :=
  mixedPrice (betweenSet u v) (coord v) (coord u) (16+j.val) (coord v-coord u).toNat (massKey v)

theorem g_d (hc : Continuous h) (hb : 0 ≤ b) (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (hp : Consecutive S a z) (ht : t ∈ Ico (0:ℝ) 1) (hu : labelAt S h t a u)
    (hv : labelAt S h t z v) (he : legal u v) (hs : coord v-coord u < 200)
    (h1 : u.kind = .fine l r) (h2 : v.kind = .coarse j) :
    feeMass (gdFee u v j) ≤ siteBill S h t (betweenSet u v)+outShare h a u := by
  have hm := he.1
  have hd := (d_rows hv h2).2
  have hx := index_dist a ht
  rw [← hu.1] at hx
  unfold gdFee siteBill outShare
  refine outgoing_mixed (z:=z) (by omega) (by omega) (correct_gap hu hv he) hc hb hh
    (by omega) (by rw [add_sub_cancel];omega) (green_rows hu h1).1 hx
    (fun _ hk => (along_block hu.1 hv.1 ht hk).1.le) ?_ (share_bound ht hu)
  intro k hk
  rw [bid_between hp ht hu hv hk,jointBid,if_neg (miss_right hp ht hu h1 (Finset.mem_Ioo.mp hk).1)]
  split
  · exact .inl (coarse_quote hv h2 _)
  exact .inr rfl

theorem d_g (hc : Continuous h) (hb : 0 ≤ b) (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (hp : Consecutive S a z) (ht : t ∈ Ico (0:ℝ) 1) (hu : labelAt S h t a u)
    (hv : labelAt S h t z v) (he : legal u v) (hs : coord v-coord u < 200)
    (h1 : u.kind = .coarse j) (h2 : v.kind = .fine l r) :
    feeMass (dgFee u v j) ≤ siteBill S h t (betweenSet u v)+inShare h z v := by
  have hm := he.1
  have hd := (d_rows hu h1).2
  have hx := index_dist z ht
  rw [← hv.1] at hx
  unfold dgFee siteBill inShare
  refine incoming_mixed (z:=a) (by omega) (by omega) (correct_gap hu hv he) hc hb hh
    (by omega) (by rw [sub_sub_cancel];omega) (green_rows hv h2).1 hx
    (fun _ hk => (along_block hu.1 hv.1 ht hk).2.le) ?_ (share_bound ht hv)
  intro k hk
  rw [bid_between hp ht hu hv hk,jointBid,if_neg (miss_left hp ht hv h2 (Finset.mem_Ioo.mp hk).2)]
  split
  · exact .inl (coarse_quote hu h1 _)
  exact .inr (spare_comm _ _ _ _)

end Wits.Gaussian.Local.Chain
