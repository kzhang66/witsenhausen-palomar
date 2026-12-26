/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseFinalRule
public import WitsBenchmark.V13EndPathYWeighted

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

abbrev Columns := Fin 13 → Fin 11 → ℝ → ℝ

def pairMatrix (θ : ℝ) (v w : Fin 14 → ℝ) (A B : Columns) (k l : Fin 11) :=
  ∑ i, mixedIntegral θ v w i (fun u => A i k u*B i l u)

theorem weighted_cell (a b : ℝ) (A B : Fin 11 → ℝ → ℝ) (hA : ∀ k, Continuous (A k))
    (hB : ∀ k, Continuous (B k)) (z : Fin 11 → ℝ) :
    (∫ x in a..b, (∑ k, A k x*z k)*(∑ l, B l x*z l)*sourcePdf x) =
    ∑ k, ∑ l, (∫ x in a..b, A k x*B l x*sourcePdf x)*(z k*z l) := by
  let P := fun (k l : Fin 11) (x : ℝ) => A k x*B l x*sourcePdf x*(z k*z l)
  have hc (k l) : Continuous (P k l) := by
    have ha := hA k
    have hb := hB l
    unfold P sourcePdf sourceShape
    fun_prop
  have hi (k) : Continuous (fun x => ∑ l, P k l x) :=
    continuous_finsetSum _ fun l _ => hc k l
  have he (x : ℝ) : (∑ k, A k x*z k)*(∑ l, B l x*z l)*sourcePdf x = ∑ k, ∑ l, P k l x := by
    rw [Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by unfold P;ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun k _ => (hi k).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun l _ => (hc k l).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [←intervalIntegral.integral_mul_const]

theorem finite_pair (θ : ℝ) (v w : Fin 14 → ℝ) (A B : Columns)
    (hA : ∀ i k, Continuous (A i k)) (hB : ∀ i k, Continuous (B i k))
    (z : Fin 11 → ℝ) :
    (∑ i, ∫ x in displaced θ v i.castSucc..displaced θ v i.succ,
      (∑ k, A i k (raised θ w i x)*z k)*(∑ l, B i l (raised θ w i x)*z l)*sourcePdf x) =
    quad11 (pairMatrix θ v w A B) z := by
  have hc (i) := real_continuous θ w i
  have he (i) := weighted_cell (displaced θ v (Fin.castSucc i)) (displaced θ v i.succ)
    (fun k x => A i k (raised θ w i x)) (fun k x => B i k (raised θ w i x))
    (fun k => (hA i k).comp (hc i)) (fun k => (hB i k).comp (hc i)) z
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pairMatrix,Finset.sum_mul]
  rfl

theorem quad_add (A B : Fin 11 → Fin 11 → ℝ) (z : Fin 11 → ℝ) :
    quad11 (fun i j => A i j + B i j) z = quad11 A z + quad11 B z := by
  simp only [quad11,add_mul,Finset.sum_add_distrib]

end Ellipse

end Wits.Gaussian.V14.Phase
