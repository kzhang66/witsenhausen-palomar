/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainAverage
public import WitsBenchmark.PracChainMixed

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

variable {l r L U : Fin 51}

def pairFee (u v : Vertex) :=
  Route.charge (tableList (coord v-coord u).toNat) (massKey u) (massKey v)

theorem key_actual (hu : labelAt S h t a u) (he : u.kind = .fine L l) :
    integerWeight (siteGroup S h a) pointMass a t = massKey u := by
  rw [matches_group hu he,weight_by_state (matches_green hu he) (green_rows hu he).2,massKey,he,hu.1]

theorem side_masses (hu : labelAt S h t a u) (hv : labelAt S h t z v)
    (he : u.kind = .fine L l) (hf : v.kind = .fine r U) (hq : qualify h a z) :
    (bySites (siteGroup S h a) (siteGroup S h z) a (z-a) hq.2.2.1 hq.2.2.2).physical h =
      outShare h a u+inShare h z v := by
  simp only [Table.Facing.physical,bySites,add_sub_cancel,outShare,inShare,share,he,hf,
    matches_group hu he,matches_group hv hf]

theorem reserve_pair (hp : Consecutive S a z) (ht : t ∈ Ico (0:ℝ) 1)
    (hu : labelAt S h t a u) (hv : labelAt S h t z v)
    (he : u.kind = .fine L l) (hf : v.kind = .fine r U) (hq : qualify h a z) :
    (if coord v-coord u < 200 then feeMass (pairFee u v) else 0) ≤
      outShare h a u+inShare h z v+allowance S h z t := by
  let E := bySites (siteGroup S h a) (siteGroup S h z) a (z-a) hq.2.2.1 hq.2.2.2
  have hj : (E.index t:ℤ)=coord v-coord u := by
    rw [index_nat,hv.1,hu.1];simp only [E,bySites,add_sub_cancel]
  have he' : E.fee t = if coord v-coord u < 200 then feeMass (pairFee u v) else 0 := by
    rw [Table.Facing.fee,show E.index t=(coord v-coord u).toNat by omega,
      show E.P t=massKey u from key_actual hu he,show E.Q t=massKey v from by
        simp only [E,bySites,add_sub_cancel];exact key_actual hv hf]
    split
    next hlt =>
      rw [if_pos (by omega : coord v-coord u < 200)]
      rfl
    rw [if_neg (by omega : ¬coord v-coord u < 200)]
  rw [← he',on_edge hp,edgeError,dif_pos hq,← side_masses hu hv he hf hq,Table.bill]
  change E.fee t ≤ E.physical h+(E.ceiling t-E.physical h)
  rw [add_sub_cancel]
  exact E.below ht

theorem both_green (hp : Consecutive S a z) (ht : t ∈ Ico (0:ℝ) 1)
    (hu : labelAt S h t a u) (hv : labelAt S h t z v)
    (he : u.kind = .fine L l) (hf : v.kind = .fine r U)
    (hd : z-a ≤ 8) {k : ℤ} (hk : k ∈ betweenSet u v) :
    quotes S h k t = 0.45 := by
  rw [bid_between hp ht hu hv hk,jointBid,
    if_neg (miss_right hp ht hu he (Finset.mem_Ioo.mp hk).1),
    if_neg (miss_left hp ht hv hf (Finset.mem_Ioo.mp hk).2),
    spare,abs_of_pos (sub_pos.mpr hp.2.2.1),
    if_pos ⟨(green_rows hu he).1,(green_rows hv hf).1,hd⟩]

end Wits.Gaussian.Local.Chain
