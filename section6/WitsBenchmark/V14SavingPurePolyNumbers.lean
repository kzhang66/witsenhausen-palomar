/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePolyCommon_M
public import WitsBenchmark.V14SavingPurePolyU63

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false
theorem every_cost_0 : ∀ i < 0, costs i := by omega
theorem every_cost_1 : ∀ i < 1, costs i := extendRange every_cost_0 price_0
theorem every_cost_2 : ∀ i < 2, costs i := extendRange every_cost_1 price_1
theorem every_cost_3 : ∀ i < 3, costs i := extendRange every_cost_2 price_2
theorem every_cost_4 : ∀ i < 4, costs i := extendRange every_cost_3 price_3
theorem every_cost_5 : ∀ i < 5, costs i := extendRange every_cost_4 price_4
theorem every_cost_6 : ∀ i < 6, costs i := extendRange every_cost_5 price_5
theorem every_cost_7 : ∀ i < 7, costs i := extendRange every_cost_6 price_6
theorem every_cost_8 : ∀ i < 8, costs i := extendRange every_cost_7 price_7
theorem every_cost_9 : ∀ i < 9, costs i := extendRange every_cost_8 price_8
theorem every_cost_10 : ∀ i < 10, costs i := extendRange every_cost_9 price_9
theorem every_cost_11 : ∀ i < 11, costs i := extendRange every_cost_10 price_10
theorem every_cost_12 : ∀ i < 12, costs i := extendRange every_cost_11 price_11
theorem every_cost_13 : ∀ i < 13, costs i := extendRange every_cost_12 price_12
theorem every_cost_14 : ∀ i < 14, costs i := extendRange every_cost_13 price_13
theorem every_cost_15 : ∀ i < 15, costs i := extendRange every_cost_14 price_14
theorem every_cost_16 : ∀ i < 16, costs i := extendRange every_cost_15 price_15
theorem every_cost_17 : ∀ i < 17, costs i := extendRange every_cost_16 price_16
theorem every_cost_18 : ∀ i < 18, costs i := extendRange every_cost_17 price_17
theorem every_cost_19 : ∀ i < 19, costs i := extendRange every_cost_18 price_18
theorem every_cost_20 : ∀ i < 20, costs i := extendRange every_cost_19 price_19
theorem every_cost_21 : ∀ i < 21, costs i := extendRange every_cost_20 price_20
theorem every_cost_22 : ∀ i < 22, costs i := extendRange every_cost_21 price_21
theorem every_cost_23 : ∀ i < 23, costs i := extendRange every_cost_22 price_22
theorem every_cost_24 : ∀ i < 24, costs i := extendRange every_cost_23 price_23
theorem every_cost_25 : ∀ i < 25, costs i := extendRange every_cost_24 price_24
theorem every_cost_26 : ∀ i < 26, costs i := extendRange every_cost_25 price_25
theorem every_cost_27 : ∀ i < 27, costs i := extendRange every_cost_26 price_26
theorem every_cost_28 : ∀ i < 28, costs i := extendRange every_cost_27 price_27
theorem every_cost_29 : ∀ i < 29, costs i := extendRange every_cost_28 price_28
theorem every_cost_30 : ∀ i < 30, costs i := extendRange every_cost_29 price_29
theorem every_cost_31 : ∀ i < 31, costs i := extendRange every_cost_30 price_30
theorem every_cost_32 : ∀ i < 32, costs i := extendRange every_cost_31 price_31
theorem every_cost_33 : ∀ i < 33, costs i := extendRange every_cost_32 price_32
theorem every_cost_34 : ∀ i < 34, costs i := extendRange every_cost_33 price_33
theorem every_cost_35 : ∀ i < 35, costs i := extendRange every_cost_34 price_34
theorem every_cost_36 : ∀ i < 36, costs i := extendRange every_cost_35 price_35
theorem every_cost_37 : ∀ i < 37, costs i := extendRange every_cost_36 price_36
theorem every_cost_38 : ∀ i < 38, costs i := extendRange every_cost_37 price_37
theorem every_cost_39 : ∀ i < 39, costs i := extendRange every_cost_38 price_38
theorem every_cost_40 : ∀ i < 40, costs i := extendRange every_cost_39 price_39
theorem every_cost_41 : ∀ i < 41, costs i := extendRange every_cost_40 price_40
theorem every_cost_42 : ∀ i < 42, costs i := extendRange every_cost_41 price_41
theorem every_cost_43 : ∀ i < 43, costs i := extendRange every_cost_42 price_42
theorem every_cost_44 : ∀ i < 44, costs i := extendRange every_cost_43 price_43
theorem every_cost_45 : ∀ i < 45, costs i := extendRange every_cost_44 price_44
theorem every_cost_46 : ∀ i < 46, costs i := extendRange every_cost_45 price_45
theorem every_cost_47 : ∀ i < 47, costs i := extendRange every_cost_46 price_46
theorem every_cost_48 : ∀ i < 48, costs i := extendRange every_cost_47 price_47
theorem every_cost_49 : ∀ i < 49, costs i := extendRange every_cost_48 price_48
theorem every_cost_50 : ∀ i < 50, costs i := extendRange every_cost_49 price_49
theorem every_cost_51 : ∀ i < 51, costs i := extendRange every_cost_50 price_50
theorem every_cost_52 : ∀ i < 52, costs i := extendRange every_cost_51 price_51
theorem every_cost_53 : ∀ i < 53, costs i := extendRange every_cost_52 price_52
theorem every_cost_54 : ∀ i < 54, costs i := extendRange every_cost_53 price_53
theorem every_cost_55 : ∀ i < 55, costs i := extendRange every_cost_54 price_54
theorem every_cost_56 : ∀ i < 56, costs i := extendRange every_cost_55 price_55
theorem every_cost_57 : ∀ i < 57, costs i := extendRange every_cost_56 price_56
theorem every_cost_58 : ∀ i < 58, costs i := extendRange every_cost_57 price_57
theorem every_cost_59 : ∀ i < 59, costs i := extendRange every_cost_58 price_58
theorem every_cost_60 : ∀ i < 60, costs i := extendRange every_cost_59 price_59
theorem every_cost_61 : ∀ i < 61, costs i := extendRange every_cost_60 price_60
theorem every_cost_62 : ∀ i < 62, costs i := extendRange every_cost_61 price_61
theorem every_cost_63 : ∀ i < 63, costs i := extendRange every_cost_62 price_62
theorem every_cost_64 : ∀ i < 64, costs i := extendRange every_cost_63 price_63
theorem every_cost_65 : ∀ i < 65, costs i := extendRange every_cost_64 price_64
theorem every_cost : ∀ i < 66, costs i := extendRange every_cost_65 price_65

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
