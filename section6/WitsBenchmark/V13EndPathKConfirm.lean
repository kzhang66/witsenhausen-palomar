/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKKernels_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


set_option maxHeartbeats 250000000
set_option maxRecDepth 50000
set_option Elab.async false

theorem switch_file : ∀ i : Fin 14, central (arcColumns (initial i)) = cutZ i ∧
    movement (arcColumns (initial i))*1000 ≤ 11*arcScale := by decide +kernel

theorem center_file : ∀ i : Fin 13, central (coeffRow i 0)+50*(arcScale:ℤ) = (centerN i:ℤ) ∧
    movement (coeffRow i 0)*1000 ≤ 11*arcScale := by decide +kernel

theorem row_file : ∀ i : Fin 13, others i*100 ≤ 14*arcScale ∧
    oscillation i*100 ≤ 15*arcScale ∧ liftBound i*10 ≤ 11*liftScale := by decide +kernel

theorem width_file : ∀ i : Fin 13, 6581*(arcScale:ℤ) ≤
    (cutZ i.succ-cutZ i.castSucc)*1000 ∧
    (cutZ i.succ-cutZ i.castSucc)*1000 ≤ 9039*(arcScale:ℤ) := by decide +kernel

end Wits.Gaussian.V13.FixedPath
