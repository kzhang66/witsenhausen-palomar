/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterE22Lift
public import WitsBenchmark.V14OuterE22Rows

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Central Parameters Rows Rows.Thirteen Local13
variable {p : Parameters} {θ x : ℝ} {c : Cut → ℝ}

def correction (θ : ℝ) (c : Cut → ℝ) (x : ℝ) :=
  ∑ i : Cell, (Ioc (c i.castSucc) (c i.succ)).indicator (fun _ => shift c (refcut θ) i) x

def continued (θ : ℝ) (c : Cut → ℝ) (x : ℝ) :=
  anchorSignal θ c x - correction θ c x

theorem correction_eq (hc : Cuts c) {i : Cell} (hx : x ∈ Ioc (c i.castSucc) (c i.succ))
    (θ : ℝ) : correction θ c x = shift c (refcut θ) i := by
  have hm : Monotone c := Fin.monotone_iff_le_succ.mpr fun j => by linarith [cell_length hc j]
  unfold correction
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),indicator_of_mem hx]
  intro j _ hji
  apply indicator_of_notMem
  intro h
  rcases lt_or_gt_of_ne hji with hlt|hlt
  · have he : c j.succ ≤ c i.castSucc := hm (show j.val+1 ≤ i.val from hlt)
    exact not_le_of_gt hx.1 (h.2.trans he)
  have he : c i.succ ≤ c j.castSucc := hm (show i.val+1 ≤ j.val from hlt)
  exact not_le_of_gt h.1 (hx.2.trans he)

theorem continued_eq (hc : Cuts c) {i : Cell} (hx : x ∈ Ioc (c i.castSucc) (c i.succ))
    (θ : ℝ) : continued θ c x = localPoly cells (argument θ) (refcut θ) i x := by
  rw [continued,anchorSignal,piecewise_eq hc hx,correction_eq hc hx,add_sub_cancel_right]

theorem correction_lp (μ : Measure ℝ) [IsFiniteMeasure μ] (θ : ℝ) (c : Cut → ℝ) :
    MemLp (correction θ c) 2 μ := by
  unfold correction
  apply memLp_finsetSum
  intro i _
  exact MemLp.indicator (measurableSet_Ioc).nullMeasurableSet (memLp_const _)

theorem lift_cost (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.003) (hc : Moved c (refcut θ)) :
    (∫ x in Icc (-49.4) 49.4, (correction θ c x)^2 ∂p.source) ≤ (2.8*V p θ c)^2 := by
  have hd : Cuts c := (family (small_argument hθ)).cuts c hc
  have he : p.source.restrict (Icc (-49.4) 49.4) = ∑ i, laws p c i :=
    split_closed p (n:=13) c (fun i => by linarith only [cell_length hd i]) hc.1 hc.2.1
  rw [he,integral_finsetSum_measure (fun i _ => (correction_lp (laws p c i) θ c).integrable_sq)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (Lift13.exact_lift hp hθ hd)
  intro i _
  rw [weights,←smul_eq_mul,←setIntegral_const,Measure.restrict_univ]
  apply integral_congr_ae
  filter_upwards [cell_ae p (c i.castSucc) (c i.succ)] with y hy
  rw [correction_eq hd (i:=i) (Ioo_subset_Ioc_self hy)]
end Debit

end Wits.Gaussian.V14.Outer
