/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainShare
public import WitsBenchmark.PracChainCoarse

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

def siteBill (S : Finset ℝ) (h : ℝ → ℝ) (t : ℝ) (U : Finset ℤ) :=
  budget U cash (fun j => quotes S h j t)

theorem occupied_offer (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hh : ∀ y, |h y| ≤ 2*|y|+b) (hS : CompleteCenters S (R h))
    (ha : a ∈ S) (ht : t ∈ Ico (0:ℝ) 1) (hv : labelAt S h t a v)
    {i : ℤ} (hi : i ∈ occupied v) :
    quotes S h i = selected h a (site i) := by
  cases he : v.kind with
  | coarse j =>
    have h1 : i=index a t := by
      rw [occupied,Finset.mem_Icc,lo,Chain.hi,he,hv.1,spaceL,spaceR] at hi
      omega
    exact h1.symm ▸ central_site hc hm hb hh hS ha ht
  | fine l r =>
    have hp := (matches_green hv he i).mp hi
    have hz := far_not (accounted hc hb hh a).1 (green_rows hv he).1 hp
    exact matched hc hm hb hh hS ha (by linarith) hp

theorem vertex_bill (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hh : ∀ y, |h y| ≤ 2*|y|+b) (hS : CompleteCenters S (R h))
    (ha : a ∈ S) (ht : t ∈ Ico (0:ℝ) 1) (hv : labelAt S h t a v) :
    feeMass (vertexPay v)+inShare h a v+outShare h a v ≤ siteBill S h t (occupied v) := by
  cases he : v.kind with
  | coarse j =>
    obtain ⟨hD,hk⟩ := d_rows hv he
    simpa only [vertexPay,inShare,outShare,share,occupied,lo,hi,he,hv.1,spaceL,spaceR,
      sub_zero,add_zero,zero_mul,Finset.Icc_self,siteBill,budget,Finset.sum_singleton] using
      coarse_cost hc hm hb hh hS ha ht hD hk
  | fine l r =>
    have hv' : vertexPay v=vertexTotal (occupied v) (index a t) := by
      rw [vertexPay,he,rowPrice,occupied,lo,hi,hv.1,he,spaceL,spaceR]
    have h1 := green_rows hv he
    rw [hv',inShare,outShare,share,he]
    refine le_trans (split_vertex (matches_green hv he) h1.2 h1.1 hc hb hh) (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i hi => by
      change cash i * selected h a (site i) t = cash i*quotes S h i t
      rw [occupied_offer hc hm hb hh hS ha ht hv hi]

end Wits.Gaussian.Local.Chain
