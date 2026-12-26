/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterMassLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows

theorem split_source (p : Parameters) {n : ℕ} (c : Fin (n+1) → ℝ)
    (hs : ∀ i : Fin n, c i.castSucc ≤ c i.succ) :
    p.source.restrict (Ioc (c 0) (c (Fin.last n))) =
      ∑ i : Fin n, cellLaw p (c i.castSucc) (c i.succ) := by
  induction n with
  | zero =>
    rw [show Fin.last 0 = 0 from rfl]
    simp
  | succ n ih =>
    let d := fun i : Fin (n+1) => c i.castSucc
    have h₀ (i : Fin n) : d i.castSucc ≤ d i.succ := hs i.castSucc
    have hm : Monotone d := Fin.monotone_iff_le_succ.mpr h₀
    have hl : c 0 ≤ d (Fin.last n) := hm (Fin.zero_le _)
    have hr : d (Fin.last n) ≤ c (Fin.last (n+1)) := hs (Fin.last n)
    rw [←Ioc_union_Ioc_eq_Ioc hl hr,Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc,Fin.sum_univ_castSucc]
    exact congrArg (fun m => m + cellLaw p (d (Fin.last n)) (c (Fin.last (n+1)))) (ih d h₀)

theorem split_closed (p : Parameters) {n : ℕ} (c : Fin (n+1) → ℝ)
    (hs : ∀ i : Fin n, c i.castSucc ≤ c i.succ) {L : ℝ}
    (h₀ : c 0 = -L) (h₁ : c (Fin.last n) = L) :
    p.source.restrict (Icc (-L) L) = ∑ i : Fin n, cellLaw p (c i.castSucc) (c i.succ) := by
  rw [←split_source p c hs,h₀,h₁]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

end Rows

end Wits.Gaussian.V14.Outer
