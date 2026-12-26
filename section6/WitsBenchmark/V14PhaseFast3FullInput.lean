/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseFast3Input0_M
public import WitsBenchmark.V14PhaseFast3Input12

@[expose] public section

namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 60000
set_option maxHeartbeats 600000000
set_option exponentiation.threshold 3200
set_option Elab.async false

theorem completeInputs3 :
    rightInputs7 3 leftVector3 rawRows3 := by
  have assembled := (checkedList7_append (checkedList7_append (checkedList7_append checked3_000 (checkedList7_append checked3_001 checked3_002)) (checkedList7_append (checkedList7_append checked3_003 checked3_004) (checkedList7_append checked3_005 checked3_006))) (checkedList7_append (checkedList7_append checked3_007 (checkedList7_append checked3_008 checked3_009)) (checkedList7_append (checkedList7_append checked3_010 checked3_011) (checkedList7_append checked3_012 checked3_013))))
  have h : checkedList7 rawRows3 (board7 3 leftVector3) := assembled
  exact ⟨h.1,h.2,by decide +kernel⟩

theorem coolingValid3 : cooling3 = attenuation.toNat := by decide +kernel

end Wits.Gaussian.V14.Phase
