/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowBulk_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {F G : ℝ → ℝ → ℝ}

theorem split_motion (hc : Continuous (Function.uncurry F)) (a l u r v t : ℝ) :
    (∫ x in cut l u t..cut r v t, F t x) =
      ((∫ x in cut l u a..cut r v a, F t x) + motion F a r v t) - motion F a l u t := by
  have hi (c d : ℝ) := (continuous_slice hc t).intervalIntegrable (μ:=volume) c d
  rw [motion,motion,intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    eq_sub_iff_add_eq,add_comm,intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

theorem cut_rule (hc : Continuous (Function.uncurry F))
    (hd : Continuous (Function.uncurry G))
    (dh : ∀ t x, HasDerivAt (fun r => F r x) (G t x) t)
    (a l u r v : ℝ) :
    HasDerivAt (fun t => ∫ x in cut l u t..cut r v t, F t x)
      ((∫ x in cut l u a..cut r v a, G a x) +
        v * F a (cut r v a) - u * F a (cut l u a)) a := by
  have hb := fixed_interval hc hd dh a (cut l u a) (cut r v a)
  exact ((hb.add (side_deriv hc a r v)).sub
    (side_deriv hc a l u)).congr_of_eventuallyEq (.of_forall (split_motion hc a l u r v))

end Wits.Gaussian.V13.Flow
