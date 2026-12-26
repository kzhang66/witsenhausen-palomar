/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracDDTotal
public import WitsBenchmark.PracLongMoney
public import WitsBenchmark.PracJoinedEdge

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites
variable {P : ℝ → Prop} {S : Finset ℤ} {i j L U : ℤ}

def vertexTerm (i j : ℤ) := Route.pay (pointMass j) (Route.unitG (j-i).natAbs)
def vertexTotal (S : Finset ℤ) (i : ℤ) := ∑ j ∈ S, vertexTerm i j

theorem vertex_site (hd : (j-index a t).natAbs ≤ 200) (w : ℝ) :
    feeMass (vertexTerm (index a t) j) + cash j*(1+0.003*(site j-a)^2)*w ≤
      cash j*roundedG w a (site j) t := by
  have h1 := Route.vertex_pay (pointMass j) hd
  have he : 0.04*(((j-index a t).natAbs):ℝ) = |site j-move a t| := by
    rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,← index_move,site,site,← mul_sub,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.04)]
  rw [he,sq_abs,show |site j-move a t|^4 = (site j-move a t)^4 by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,pow_mul]] at h1
  unfold feeMass vertexTerm cash roundedG
  unfold feeMass
  linarith only [h1]

theorem radius_of_counts (hs : Assigned S P) (hc : Counts P i L U) (hj : j ∈ S) :
    (j-i).natAbs ≤ 88 := by
  have := (hc.2.2.2.2 _).mp ((hs _).mp hj)
  obtain ⟨_,hl,_,hu,_⟩ := hc
  omega

theorem vertex_weighted (hs : Assigned S P) (hc : Counts P (index a t) L U) (w : ℝ) :
    feeMass (vertexTotal S (index a t)) + sumWeight S pointMass a*w ≤
    budget S cash (fun j => roundedG w a (site j) t) := by
  rw [vertexTotal,cash_sum,sumWeight,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j hj =>
    vertex_site ((radius_of_counts hs hc hj).trans (by decide)) w

theorem split_vertex (hs : Assigned S P) (hc : Counts P (index a t) L U)
    (hG : R h a < 0.16) (hcont : Continuous h) (hD : 0 ≤ D)
    (hg : ∀ y, |h y| ≤ 2*|y|+D) :
    feeMass (vertexTotal S (index a t)) + sumWeight S pointMass a*leftPart h a +
      sumWeight S pointMass a*rightPart h a ≤
      budget S cash (fun j => selected h a (site j) t) := by
  have h1 := vertex_weighted hs hc (balance h a)
  rw [(accounted hcont hD hg a).2.2,mul_add,← add_assoc] at h1
  simpa only [selected,if_pos hG,(accounted hcont hD hg a).2.2] using h1

end Wits.Gaussian.Local.Table
