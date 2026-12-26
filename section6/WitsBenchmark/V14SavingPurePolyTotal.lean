/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyCommon_M
public import WitsBenchmark.V14SavingPurePolyW27

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false
theorem every_weight_0 : ∀ i < 0, rightWeights i := by omega
theorem every_weight_1 : ∀ i < 1, rightWeights i := extendRange every_weight_0 weight_0
theorem every_weight_2 : ∀ i < 2, rightWeights i := extendRange every_weight_1 weight_1
theorem every_weight_3 : ∀ i < 3, rightWeights i := extendRange every_weight_2 weight_2
theorem every_weight_4 : ∀ i < 4, rightWeights i := extendRange every_weight_3 weight_3
theorem every_weight_5 : ∀ i < 5, rightWeights i := extendRange every_weight_4 weight_4
theorem every_weight_6 : ∀ i < 6, rightWeights i := extendRange every_weight_5 weight_5
theorem every_weight_7 : ∀ i < 7, rightWeights i := extendRange every_weight_6 weight_6
theorem every_weight_8 : ∀ i < 8, rightWeights i := extendRange every_weight_7 weight_7
theorem every_weight_9 : ∀ i < 9, rightWeights i := extendRange every_weight_8 weight_8
theorem every_weight_10 : ∀ i < 10, rightWeights i := extendRange every_weight_9 weight_9
theorem every_weight_11 : ∀ i < 11, rightWeights i := extendRange every_weight_10 weight_10
theorem every_weight_12 : ∀ i < 12, rightWeights i := extendRange every_weight_11 weight_11
theorem every_weight_13 : ∀ i < 13, rightWeights i := extendRange every_weight_12 weight_12
theorem every_weight_14 : ∀ i < 14, rightWeights i := extendRange every_weight_13 weight_13
theorem every_weight_15 : ∀ i < 15, rightWeights i := extendRange every_weight_14 weight_14
theorem every_weight_16 : ∀ i < 16, rightWeights i := extendRange every_weight_15 weight_15
theorem every_weight_17 : ∀ i < 17, rightWeights i := extendRange every_weight_16 weight_16
theorem every_weight_18 : ∀ i < 18, rightWeights i := extendRange every_weight_17 weight_17
theorem every_weight_19 : ∀ i < 19, rightWeights i := extendRange every_weight_18 weight_18
theorem every_weight_20 : ∀ i < 20, rightWeights i := extendRange every_weight_19 weight_19
theorem every_weight_21 : ∀ i < 21, rightWeights i := extendRange every_weight_20 weight_20
theorem every_weight_22 : ∀ i < 22, rightWeights i := extendRange every_weight_21 weight_21
theorem every_weight_23 : ∀ i < 23, rightWeights i := extendRange every_weight_22 weight_22
theorem every_weight_24 : ∀ i < 24, rightWeights i := extendRange every_weight_23 weight_23
theorem every_weight_25 : ∀ i < 25, rightWeights i := extendRange every_weight_24 weight_24
theorem every_weight_26 : ∀ i < 26, rightWeights i := extendRange every_weight_25 weight_25
theorem every_weight_27 : ∀ i < 27, rightWeights i := extendRange every_weight_26 weight_26
theorem every_weight : ∀ i < 28, rightWeights i := extendRange every_weight_27 weight_27
theorem every_test_0 : ∀ i < 0, ∀ j : Fin 66, chargeTest i j := by omega
theorem every_test_1 : ∀ i < 1, ∀ j : Fin 66, chargeTest i j := extendRange every_test_0 cost_0
theorem every_test_2 : ∀ i < 2, ∀ j : Fin 66, chargeTest i j := extendRange every_test_1 cost_1
theorem every_test_3 : ∀ i < 3, ∀ j : Fin 66, chargeTest i j := extendRange every_test_2 cost_2
theorem every_test_4 : ∀ i < 4, ∀ j : Fin 66, chargeTest i j := extendRange every_test_3 cost_3
theorem every_test_5 : ∀ i < 5, ∀ j : Fin 66, chargeTest i j := extendRange every_test_4 cost_4
theorem every_test_6 : ∀ i < 6, ∀ j : Fin 66, chargeTest i j := extendRange every_test_5 cost_5
theorem every_test_7 : ∀ i < 7, ∀ j : Fin 66, chargeTest i j := extendRange every_test_6 cost_6
theorem every_test_8 : ∀ i < 8, ∀ j : Fin 66, chargeTest i j := extendRange every_test_7 cost_7
theorem every_test_9 : ∀ i < 9, ∀ j : Fin 66, chargeTest i j := extendRange every_test_8 cost_8
theorem every_test_10 : ∀ i < 10, ∀ j : Fin 66, chargeTest i j := extendRange every_test_9 cost_9
theorem every_test_11 : ∀ i < 11, ∀ j : Fin 66, chargeTest i j := extendRange every_test_10 cost_10
theorem every_test_12 : ∀ i < 12, ∀ j : Fin 66, chargeTest i j := extendRange every_test_11 cost_11
theorem every_test_13 : ∀ i < 13, ∀ j : Fin 66, chargeTest i j := extendRange every_test_12 cost_12
theorem every_test_14 : ∀ i < 14, ∀ j : Fin 66, chargeTest i j := extendRange every_test_13 cost_13
theorem every_test_15 : ∀ i < 15, ∀ j : Fin 66, chargeTest i j := extendRange every_test_14 cost_14
theorem every_test_16 : ∀ i < 16, ∀ j : Fin 66, chargeTest i j := extendRange every_test_15 cost_15
theorem every_test_17 : ∀ i < 17, ∀ j : Fin 66, chargeTest i j := extendRange every_test_16 cost_16
theorem every_test_18 : ∀ i < 18, ∀ j : Fin 66, chargeTest i j := extendRange every_test_17 cost_17
theorem every_test_19 : ∀ i < 19, ∀ j : Fin 66, chargeTest i j := extendRange every_test_18 cost_18
theorem every_test_20 : ∀ i < 20, ∀ j : Fin 66, chargeTest i j := extendRange every_test_19 cost_19
theorem every_test_21 : ∀ i < 21, ∀ j : Fin 66, chargeTest i j := extendRange every_test_20 cost_20
theorem every_test_22 : ∀ i < 22, ∀ j : Fin 66, chargeTest i j := extendRange every_test_21 cost_21
theorem every_test_23 : ∀ i < 23, ∀ j : Fin 66, chargeTest i j := extendRange every_test_22 cost_22
theorem every_test_24 : ∀ i < 24, ∀ j : Fin 66, chargeTest i j := extendRange every_test_23 cost_23
theorem every_test_25 : ∀ i < 25, ∀ j : Fin 66, chargeTest i j := extendRange every_test_24 cost_24
theorem every_test_26 : ∀ i < 26, ∀ j : Fin 66, chargeTest i j := extendRange every_test_25 cost_25
theorem every_test_27 : ∀ i < 27, ∀ j : Fin 66, chargeTest i j := extendRange every_test_26 cost_26
theorem every_test : ∀ i < 28, ∀ j : Fin 66, chargeTest i j := extendRange every_test_27 cost_27

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
