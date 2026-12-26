/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureSale65
public import WitsBenchmark.V14SavingPurePolyCommon_M

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false
theorem all_sales_0 : ∀ i < 0, sold i := by omega
theorem all_sales_1 : ∀ i < 1, sold i := extendRange all_sales_0 sold_0
theorem all_sales_2 : ∀ i < 2, sold i := extendRange all_sales_1 sold_1
theorem all_sales_3 : ∀ i < 3, sold i := extendRange all_sales_2 sold_2
theorem all_sales_4 : ∀ i < 4, sold i := extendRange all_sales_3 sold_3
theorem all_sales_5 : ∀ i < 5, sold i := extendRange all_sales_4 sold_4
theorem all_sales_6 : ∀ i < 6, sold i := extendRange all_sales_5 sold_5
theorem all_sales_7 : ∀ i < 7, sold i := extendRange all_sales_6 sold_6
theorem all_sales_8 : ∀ i < 8, sold i := extendRange all_sales_7 sold_7
theorem all_sales_9 : ∀ i < 9, sold i := extendRange all_sales_8 sold_8
theorem all_sales_10 : ∀ i < 10, sold i := extendRange all_sales_9 sold_9
theorem all_sales_11 : ∀ i < 11, sold i := extendRange all_sales_10 sold_10
theorem all_sales_12 : ∀ i < 12, sold i := extendRange all_sales_11 sold_11
theorem all_sales_13 : ∀ i < 13, sold i := extendRange all_sales_12 sold_12
theorem all_sales_14 : ∀ i < 14, sold i := extendRange all_sales_13 sold_13
theorem all_sales_15 : ∀ i < 15, sold i := extendRange all_sales_14 sold_14
theorem all_sales_16 : ∀ i < 16, sold i := extendRange all_sales_15 sold_15
theorem all_sales_17 : ∀ i < 17, sold i := extendRange all_sales_16 sold_16
theorem all_sales_18 : ∀ i < 18, sold i := extendRange all_sales_17 sold_17
theorem all_sales_19 : ∀ i < 19, sold i := extendRange all_sales_18 sold_18
theorem all_sales_20 : ∀ i < 20, sold i := extendRange all_sales_19 sold_19
theorem all_sales_21 : ∀ i < 21, sold i := extendRange all_sales_20 sold_20
theorem all_sales_22 : ∀ i < 22, sold i := extendRange all_sales_21 sold_21
theorem all_sales_23 : ∀ i < 23, sold i := extendRange all_sales_22 sold_22
theorem all_sales_24 : ∀ i < 24, sold i := extendRange all_sales_23 sold_23
theorem all_sales_25 : ∀ i < 25, sold i := extendRange all_sales_24 sold_24
theorem all_sales_26 : ∀ i < 26, sold i := extendRange all_sales_25 sold_25
theorem all_sales_27 : ∀ i < 27, sold i := extendRange all_sales_26 sold_26
theorem all_sales_28 : ∀ i < 28, sold i := extendRange all_sales_27 sold_27
theorem all_sales_29 : ∀ i < 29, sold i := extendRange all_sales_28 sold_28
theorem all_sales_30 : ∀ i < 30, sold i := extendRange all_sales_29 sold_29
theorem all_sales_31 : ∀ i < 31, sold i := extendRange all_sales_30 sold_30
theorem all_sales_32 : ∀ i < 32, sold i := extendRange all_sales_31 sold_31
theorem all_sales_33 : ∀ i < 33, sold i := extendRange all_sales_32 sold_32
theorem all_sales_34 : ∀ i < 34, sold i := extendRange all_sales_33 sold_33
theorem all_sales_35 : ∀ i < 35, sold i := extendRange all_sales_34 sold_34
theorem all_sales_36 : ∀ i < 36, sold i := extendRange all_sales_35 sold_35
theorem all_sales_37 : ∀ i < 37, sold i := extendRange all_sales_36 sold_36
theorem all_sales_38 : ∀ i < 38, sold i := extendRange all_sales_37 sold_37
theorem all_sales_39 : ∀ i < 39, sold i := extendRange all_sales_38 sold_38
theorem all_sales_40 : ∀ i < 40, sold i := extendRange all_sales_39 sold_39
theorem all_sales_41 : ∀ i < 41, sold i := extendRange all_sales_40 sold_40
theorem all_sales_42 : ∀ i < 42, sold i := extendRange all_sales_41 sold_41
theorem all_sales_43 : ∀ i < 43, sold i := extendRange all_sales_42 sold_42
theorem all_sales_44 : ∀ i < 44, sold i := extendRange all_sales_43 sold_43
theorem all_sales_45 : ∀ i < 45, sold i := extendRange all_sales_44 sold_44
theorem all_sales_46 : ∀ i < 46, sold i := extendRange all_sales_45 sold_45
theorem all_sales_47 : ∀ i < 47, sold i := extendRange all_sales_46 sold_46
theorem all_sales_48 : ∀ i < 48, sold i := extendRange all_sales_47 sold_47
theorem all_sales_49 : ∀ i < 49, sold i := extendRange all_sales_48 sold_48
theorem all_sales_50 : ∀ i < 50, sold i := extendRange all_sales_49 sold_49
theorem all_sales_51 : ∀ i < 51, sold i := extendRange all_sales_50 sold_50
theorem all_sales_52 : ∀ i < 52, sold i := extendRange all_sales_51 sold_51
theorem all_sales_53 : ∀ i < 53, sold i := extendRange all_sales_52 sold_52
theorem all_sales_54 : ∀ i < 54, sold i := extendRange all_sales_53 sold_53
theorem all_sales_55 : ∀ i < 55, sold i := extendRange all_sales_54 sold_54
theorem all_sales_56 : ∀ i < 56, sold i := extendRange all_sales_55 sold_55
theorem all_sales_57 : ∀ i < 57, sold i := extendRange all_sales_56 sold_56
theorem all_sales_58 : ∀ i < 58, sold i := extendRange all_sales_57 sold_57
theorem all_sales_59 : ∀ i < 59, sold i := extendRange all_sales_58 sold_58
theorem all_sales_60 : ∀ i < 60, sold i := extendRange all_sales_59 sold_59
theorem all_sales_61 : ∀ i < 61, sold i := extendRange all_sales_60 sold_60
theorem all_sales_62 : ∀ i < 62, sold i := extendRange all_sales_61 sold_61
theorem all_sales_63 : ∀ i < 63, sold i := extendRange all_sales_62 sold_62
theorem all_sales_64 : ∀ i < 64, sold i := extendRange all_sales_63 sold_63
theorem all_sales_65 : ∀ i < 65, sold i := extendRange all_sales_64 sold_64
theorem all_sales : ∀ i < 66, sold i := extendRange all_sales_65 sold_65

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
