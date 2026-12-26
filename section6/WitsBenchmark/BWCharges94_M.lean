/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.P94Point
public import WitsBenchmark.BWDebitB
public import WitsBenchmark.P94Sheet86_M

@[expose] public section

/-! ### BWCharges94 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled94_25 : Wide.settled 25 94 (Weighted.first 25 94) (Weighted.second 25 94) (dCode 94) (RangePrice.mark 25 94) 421596 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_26 : Wide.settled 26 94 (Weighted.first 26 94) (Weighted.second 26 94) (dCode 94) (RangePrice.mark 26 94) 423632 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_27 : Wide.settled 27 94 (Weighted.first 27 94) (Weighted.second 27 94) (dCode 94) (RangePrice.mark 27 94) 425542 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_28 : Wide.settled 28 94 (Weighted.first 28 94) (Weighted.second 28 94) (dCode 94) (RangePrice.mark 28 94) 427611 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_29 : Wide.settled 29 94 (Weighted.first 29 94) (Weighted.second 29 94) (dCode 94) (RangePrice.mark 29 94) 429552 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_30 : Wide.settled 30 94 (Weighted.first 30 94) (Weighted.second 30 94) (dCode 94) (RangePrice.mark 30 94) 431653 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_31 : Wide.settled 31 94 (Weighted.first 31 94) (Weighted.second 31 94) (dCode 94) (RangePrice.mark 31 94) 433623 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_32 : Wide.settled 32 94 (Weighted.first 32 94) (Weighted.second 32 94) (dCode 94) (RangePrice.mark 32 94) 435756 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_33 : Wide.settled 33 94 (Weighted.first 33 94) (Weighted.second 33 94) (dCode 94) (RangePrice.mark 33 94) 437754 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_34 : Wide.settled 34 94 (Weighted.first 34 94) (Weighted.second 34 94) (dCode 94) (RangePrice.mark 34 94) 439915 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_35 : Wide.settled 35 94 (Weighted.first 35 94) (Weighted.second 35 94) (dCode 94) (RangePrice.mark 35 94) 441940 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_36 : Wide.settled 36 94 (Weighted.first 36 94) (Weighted.second 36 94) (dCode 94) (RangePrice.mark 36 94) 444110 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_37 : Wide.settled 37 94 (Weighted.first 37 94) (Weighted.second 37 94) (dCode 94) (RangePrice.mark 37 94) 446159 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_38 : Wide.settled 38 94 (Weighted.first 38 94) (Weighted.second 38 94) (dCode 94) (RangePrice.mark 38 94) 448375 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_39 : Wide.settled 39 94 (Weighted.first 39 94) (Weighted.second 39 94) (dCode 94) (RangePrice.mark 39 94) 450449 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_40 : Wide.settled 40 94 (Weighted.first 40 94) (Weighted.second 40 94) (dCode 94) (RangePrice.mark 40 94) 452690 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_41 : Wide.settled 41 94 (Weighted.first 41 94) (Weighted.second 41 94) (dCode 94) (RangePrice.mark 41 94) 454787 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_42 : Wide.settled 42 94 (Weighted.first 42 94) (Weighted.second 42 94) (dCode 94) (RangePrice.mark 42 94) 457052 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_43 : Wide.settled 43 94 (Weighted.first 43 94) (Weighted.second 43 94) (dCode 94) (RangePrice.mark 43 94) 459170 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_44 : Wide.settled 44 94 (Weighted.first 44 94) (Weighted.second 44 94) (dCode 94) (RangePrice.mark 44 94) 461459 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_45 : Wide.settled 45 94 (Weighted.first 45 94) (Weighted.second 45 94) (dCode 94) (RangePrice.mark 45 94) 463598 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_46 : Wide.settled 46 94 (Weighted.first 46 94) (Weighted.second 46 94) (dCode 94) (RangePrice.mark 46 94) 465909 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_47 : Wide.settled 47 94 (Weighted.first 47 94) (Weighted.second 47 94) (dCode 94) (RangePrice.mark 47 94) 468068 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_48 : Wide.settled 48 94 (Weighted.first 48 94) (Weighted.second 48 94) (dCode 94) (RangePrice.mark 48 94) 470400 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_49 : Wide.settled 49 94 (Weighted.first 49 94) (Weighted.second 49 94) (dCode 94) (RangePrice.mark 49 94) 472578 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_50 : Wide.settled 50 94 (Weighted.first 50 94) (Weighted.second 50 94) (dCode 94) (RangePrice.mark 50 94) 474931 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_51 : Wide.settled 51 94 (Weighted.first 51 94) (Weighted.second 51 94) (dCode 94) (RangePrice.mark 51 94) 477126 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_52 : Wide.settled 52 94 (Weighted.first 52 94) (Weighted.second 52 94) (dCode 94) (RangePrice.mark 52 94) 479477 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_53 : Wide.settled 53 94 (Weighted.first 53 94) (Weighted.second 53 94) (dCode 94) (RangePrice.mark 53 94) 481690 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_54 : Wide.settled 54 94 (Weighted.first 54 94) (Weighted.second 54 94) (dCode 94) (RangePrice.mark 54 94) 484081 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_55 : Wide.settled 55 94 (Weighted.first 55 94) (Weighted.second 55 94) (dCode 94) (RangePrice.mark 55 94) 486310 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_56 : Wide.settled 56 94 (Weighted.first 56 94) (Weighted.second 56 94) (dCode 94) (RangePrice.mark 56 94) 488719 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_57 : Wide.settled 57 94 (Weighted.first 57 94) (Weighted.second 57 94) (dCode 94) (RangePrice.mark 57 94) 490964 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_58 : Wide.settled 58 94 (Weighted.first 58 94) (Weighted.second 58 94) (dCode 94) (RangePrice.mark 58 94) 493391 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_59 : Wide.settled 59 94 (Weighted.first 59 94) (Weighted.second 59 94) (dCode 94) (RangePrice.mark 59 94) 495650 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_60 : Wide.settled 60 94 (Weighted.first 60 94) (Weighted.second 60 94) (dCode 94) (RangePrice.mark 60 94) 498094 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_61 : Wide.settled 61 94 (Weighted.first 61 94) (Weighted.second 61 94) (dCode 94) (RangePrice.mark 61 94) 500368 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_62 : Wide.settled 62 94 (Weighted.first 62 94) (Weighted.second 62 94) (dCode 94) (RangePrice.mark 62 94) 502829 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_63 : Wide.settled 63 94 (Weighted.first 63 94) (Weighted.second 63 94) (dCode 94) (RangePrice.mark 63 94) 505117 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_64 : Wide.settled 64 94 (Weighted.first 64 94) (Weighted.second 64 94) (dCode 94) (RangePrice.mark 64 94) 507593 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_65 : Wide.settled 65 94 (Weighted.first 65 94) (Weighted.second 65 94) (dCode 94) (RangePrice.mark 65 94) 509894 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_66 : Wide.settled 66 94 (Weighted.first 66 94) (Weighted.second 66 94) (dCode 94) (RangePrice.mark 66 94) 512361 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_67 : Wide.settled 67 94 (Weighted.first 67 94) (Weighted.second 67 94) (dCode 94) (RangePrice.mark 67 94) 514675 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_68 : Wide.settled 68 94 (Weighted.first 68 94) (Weighted.second 68 94) (dCode 94) (RangePrice.mark 68 94) 517181 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_69 : Wide.settled 69 94 (Weighted.first 69 94) (Weighted.second 69 94) (dCode 94) (RangePrice.mark 69 94) 519508 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_70 : Wide.settled 70 94 (Weighted.first 70 94) (Weighted.second 70 94) (dCode 94) (RangePrice.mark 70 94) 522028 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_71 : Wide.settled 71 94 (Weighted.first 71 94) (Weighted.second 71 94) (dCode 94) (RangePrice.mark 71 94) 524366 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_72 : Wide.settled 72 94 (Weighted.first 72 94) (Weighted.second 72 94) (dCode 94) (RangePrice.mark 72 94) 526901 := BW.Debit.settled_of (by decide +kernel)
theorem settled94_73 : Wide.settled 73 94 (Weighted.first 73 94) (Weighted.second 73 94) (dCode 94) (RangePrice.mark 73 94) 529251 := BW.Debit.settled_of (by decide +kernel)
open Wits.Gaussian.V14.P1B94.Isolated.B94
theorem point94_25 : Point 25 94 (bill 25 94) := Or.inl ⟨by decide +kernel,settled94_25⟩
theorem point94_26 : Point 26 94 (bill 26 94) := Or.inl ⟨by decide +kernel,settled94_26⟩
theorem point94_27 : Point 27 94 (bill 27 94) := Or.inl ⟨by decide +kernel,settled94_27⟩
theorem point94_28 : Point 28 94 (bill 28 94) := Or.inl ⟨by decide +kernel,settled94_28⟩
theorem point94_29 : Point 29 94 (bill 29 94) := Or.inl ⟨by decide +kernel,settled94_29⟩
theorem point94_30 : Point 30 94 (bill 30 94) := Or.inl ⟨by decide +kernel,settled94_30⟩
theorem point94_31 : Point 31 94 (bill 31 94) := Or.inl ⟨by decide +kernel,settled94_31⟩
theorem point94_32 : Point 32 94 (bill 32 94) := Or.inl ⟨by decide +kernel,settled94_32⟩
theorem point94_33 : Point 33 94 (bill 33 94) := Or.inl ⟨by decide +kernel,settled94_33⟩
theorem point94_34 : Point 34 94 (bill 34 94) := Or.inl ⟨by decide +kernel,settled94_34⟩
theorem point94_35 : Point 35 94 (bill 35 94) := Or.inl ⟨by decide +kernel,settled94_35⟩
theorem point94_36 : Point 36 94 (bill 36 94) := Or.inl ⟨by decide +kernel,settled94_36⟩
theorem point94_37 : Point 37 94 (bill 37 94) := Or.inl ⟨by decide +kernel,settled94_37⟩
theorem point94_38 : Point 38 94 (bill 38 94) := Or.inl ⟨by decide +kernel,settled94_38⟩
theorem point94_39 : Point 39 94 (bill 39 94) := Or.inl ⟨by decide +kernel,settled94_39⟩
theorem point94_40 : Point 40 94 (bill 40 94) := Or.inl ⟨by decide +kernel,settled94_40⟩
theorem point94_41 : Point 41 94 (bill 41 94) := Or.inl ⟨by decide +kernel,settled94_41⟩
theorem point94_42 : Point 42 94 (bill 42 94) := Or.inl ⟨by decide +kernel,settled94_42⟩
theorem point94_43 : Point 43 94 (bill 43 94) := Or.inl ⟨by decide +kernel,settled94_43⟩
theorem point94_44 : Point 44 94 (bill 44 94) := Or.inl ⟨by decide +kernel,settled94_44⟩
theorem point94_45 : Point 45 94 (bill 45 94) := Or.inl ⟨by decide +kernel,settled94_45⟩
theorem point94_46 : Point 46 94 (bill 46 94) := Or.inl ⟨by decide +kernel,settled94_46⟩
theorem point94_47 : Point 47 94 (bill 47 94) := Or.inl ⟨by decide +kernel,settled94_47⟩
theorem point94_48 : Point 48 94 (bill 48 94) := Or.inl ⟨by decide +kernel,settled94_48⟩
theorem point94_49 : Point 49 94 (bill 49 94) := Or.inl ⟨by decide +kernel,settled94_49⟩
theorem point94_50 : Point 50 94 (bill 50 94) := Or.inl ⟨by decide +kernel,settled94_50⟩
theorem point94_51 : Point 51 94 (bill 51 94) := Or.inl ⟨by decide +kernel,settled94_51⟩
theorem point94_52 : Point 52 94 (bill 52 94) := Or.inl ⟨by decide +kernel,settled94_52⟩
theorem point94_53 : Point 53 94 (bill 53 94) := Or.inl ⟨by decide +kernel,settled94_53⟩
theorem point94_54 : Point 54 94 (bill 54 94) := Or.inl ⟨by decide +kernel,settled94_54⟩
theorem point94_55 : Point 55 94 (bill 55 94) := Or.inl ⟨by decide +kernel,settled94_55⟩
theorem point94_56 : Point 56 94 (bill 56 94) := Or.inl ⟨by decide +kernel,settled94_56⟩
theorem point94_57 : Point 57 94 (bill 57 94) := Or.inl ⟨by decide +kernel,settled94_57⟩
theorem point94_58 : Point 58 94 (bill 58 94) := Or.inl ⟨by decide +kernel,settled94_58⟩
theorem point94_59 : Point 59 94 (bill 59 94) := Or.inl ⟨by decide +kernel,settled94_59⟩
theorem point94_60 : Point 60 94 (bill 60 94) := Or.inl ⟨by decide +kernel,settled94_60⟩
theorem point94_61 : Point 61 94 (bill 61 94) := Or.inl ⟨by decide +kernel,settled94_61⟩
theorem point94_62 : Point 62 94 (bill 62 94) := Or.inl ⟨by decide +kernel,settled94_62⟩
theorem point94_63 : Point 63 94 (bill 63 94) := Or.inl ⟨by decide +kernel,settled94_63⟩
theorem point94_64 : Point 64 94 (bill 64 94) := Or.inl ⟨by decide +kernel,settled94_64⟩
theorem point94_65 : Point 65 94 (bill 65 94) := Or.inl ⟨by decide +kernel,settled94_65⟩
theorem point94_66 : Point 66 94 (bill 66 94) := Or.inl ⟨by decide +kernel,settled94_66⟩
theorem point94_67 : Point 67 94 (bill 67 94) := Or.inl ⟨by decide +kernel,settled94_67⟩
theorem point94_68 : Point 68 94 (bill 68 94) := Or.inl ⟨by decide +kernel,settled94_68⟩
theorem point94_69 : Point 69 94 (bill 69 94) := Or.inl ⟨by decide +kernel,settled94_69⟩
theorem point94_70 : Point 70 94 (bill 70 94) := Or.inl ⟨by decide +kernel,settled94_70⟩
theorem point94_71 : Point 71 94 (bill 71 94) := Or.inl ⟨by decide +kernel,settled94_71⟩
theorem point94_72 : Point 72 94 (bill 72 94) := Or.inl ⟨by decide +kernel,settled94_72⟩
theorem point94_73 : Point 73 94 (bill 73 94) := Or.inl ⟨by decide +kernel,settled94_73⟩
theorem charges94 : ∀ i, i < 74 → A.floorIndex 94 ≤ i → Point i 94 (bill i 94) :=
  extend (p:=fun i => Point i 94 (bill i 94)) (n:=25) point94_25 (extend point94_26 (extend point94_27 (extend point94_28 (extend point94_29 (extend point94_30 (extend point94_31 (extend point94_32 (extend point94_33 (extend point94_34 (extend point94_35 (extend point94_36 (extend point94_37 (extend point94_38 (extend point94_39 (extend point94_40 (extend point94_41 (extend point94_42 (extend point94_43 (extend point94_44 (extend point94_45 (extend point94_46 (extend point94_47 (extend point94_48 (extend point94_49 (extend point94_50 (extend point94_51 (extend point94_52 (extend point94_53 (extend point94_54 (extend point94_55 (extend point94_56 (extend point94_57 (extend point94_58 (extend point94_59 (extend point94_60 (extend point94_61 (extend point94_62 (extend point94_63 (extend point94_64 (extend point94_65 (extend point94_66 (extend point94_67 (extend point94_68 (extend point94_69 (extend point94_70 (extend point94_71 (extend point94_72 (extend point94_73 bottom))))))))))))))))))))))))))))))))))))))))))))))))
end Wits.Gaussian.V14.P1B94.Debit
end

/-! ### BWCharges95 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled95_25 : Wide.settled 25 95 (Weighted.first 25 95) (Weighted.second 25 95) (dCode 95) (RangePrice.mark 25 95) 418251 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_26 : Wide.settled 26 95 (Weighted.first 26 95) (Weighted.second 26 95) (dCode 95) (RangePrice.mark 26 95) 420268 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_27 : Wide.settled 27 95 (Weighted.first 27 95) (Weighted.second 27 95) (dCode 95) (RangePrice.mark 27 95) 422158 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_28 : Wide.settled 28 95 (Weighted.first 28 95) (Weighted.second 28 95) (dCode 95) (RangePrice.mark 28 95) 424208 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_29 : Wide.settled 29 95 (Weighted.first 29 95) (Weighted.second 29 95) (dCode 95) (RangePrice.mark 29 95) 426130 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_30 : Wide.settled 30 95 (Weighted.first 30 95) (Weighted.second 30 95) (dCode 95) (RangePrice.mark 30 95) 428213 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_31 : Wide.settled 31 95 (Weighted.first 31 95) (Weighted.second 31 95) (dCode 95) (RangePrice.mark 31 95) 430165 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_32 : Wide.settled 32 95 (Weighted.first 32 95) (Weighted.second 32 95) (dCode 95) (RangePrice.mark 32 95) 432278 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_33 : Wide.settled 33 95 (Weighted.first 33 95) (Weighted.second 33 95) (dCode 95) (RangePrice.mark 33 95) 434257 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_34 : Wide.settled 34 95 (Weighted.first 34 95) (Weighted.second 34 95) (dCode 95) (RangePrice.mark 34 95) 436400 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_35 : Wide.settled 35 95 (Weighted.first 35 95) (Weighted.second 35 95) (dCode 95) (RangePrice.mark 35 95) 438406 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_36 : Wide.settled 36 95 (Weighted.first 36 95) (Weighted.second 36 95) (dCode 95) (RangePrice.mark 36 95) 440577 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_37 : Wide.settled 37 95 (Weighted.first 37 95) (Weighted.second 37 95) (dCode 95) (RangePrice.mark 37 95) 442609 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_38 : Wide.settled 38 95 (Weighted.first 38 95) (Weighted.second 38 95) (dCode 95) (RangePrice.mark 38 95) 444806 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_39 : Wide.settled 39 95 (Weighted.first 39 95) (Weighted.second 39 95) (dCode 95) (RangePrice.mark 39 95) 446862 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_40 : Wide.settled 40 95 (Weighted.first 40 95) (Weighted.second 40 95) (dCode 95) (RangePrice.mark 40 95) 449065 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_41 : Wide.settled 41 95 (Weighted.first 41 95) (Weighted.second 41 95) (dCode 95) (RangePrice.mark 41 95) 451144 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_42 : Wide.settled 42 95 (Weighted.first 42 95) (Weighted.second 42 95) (dCode 95) (RangePrice.mark 42 95) 453391 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_43 : Wide.settled 43 95 (Weighted.first 43 95) (Weighted.second 43 95) (dCode 95) (RangePrice.mark 43 95) 455492 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_44 : Wide.settled 44 95 (Weighted.first 44 95) (Weighted.second 44 95) (dCode 95) (RangePrice.mark 44 95) 457762 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_45 : Wide.settled 45 95 (Weighted.first 45 95) (Weighted.second 45 95) (dCode 95) (RangePrice.mark 45 95) 459884 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_46 : Wide.settled 46 95 (Weighted.first 46 95) (Weighted.second 46 95) (dCode 95) (RangePrice.mark 46 95) 462177 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_47 : Wide.settled 47 95 (Weighted.first 47 95) (Weighted.second 47 95) (dCode 95) (RangePrice.mark 47 95) 464319 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_48 : Wide.settled 48 95 (Weighted.first 48 95) (Weighted.second 48 95) (dCode 95) (RangePrice.mark 48 95) 466633 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_49 : Wide.settled 49 95 (Weighted.first 49 95) (Weighted.second 49 95) (dCode 95) (RangePrice.mark 49 95) 468794 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_50 : Wide.settled 50 95 (Weighted.first 50 95) (Weighted.second 50 95) (dCode 95) (RangePrice.mark 50 95) 471129 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_51 : Wide.settled 51 95 (Weighted.first 51 95) (Weighted.second 51 95) (dCode 95) (RangePrice.mark 51 95) 473308 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_52 : Wide.settled 52 95 (Weighted.first 52 95) (Weighted.second 52 95) (dCode 95) (RangePrice.mark 52 95) 475662 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_53 : Wide.settled 53 95 (Weighted.first 53 95) (Weighted.second 53 95) (dCode 95) (RangePrice.mark 53 95) 477859 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_54 : Wide.settled 54 95 (Weighted.first 54 95) (Weighted.second 54 95) (dCode 95) (RangePrice.mark 54 95) 480232 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_55 : Wide.settled 55 95 (Weighted.first 55 95) (Weighted.second 55 95) (dCode 95) (RangePrice.mark 55 95) 482445 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_56 : Wide.settled 56 95 (Weighted.first 56 95) (Weighted.second 56 95) (dCode 95) (RangePrice.mark 56 95) 484815 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_57 : Wide.settled 57 95 (Weighted.first 57 95) (Weighted.second 57 95) (dCode 95) (RangePrice.mark 57 95) 487044 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_58 : Wide.settled 58 95 (Weighted.first 58 95) (Weighted.second 58 95) (dCode 95) (RangePrice.mark 58 95) 489453 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_59 : Wide.settled 59 95 (Weighted.first 59 95) (Weighted.second 59 95) (dCode 95) (RangePrice.mark 59 95) 491697 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_60 : Wide.settled 60 95 (Weighted.first 60 95) (Weighted.second 60 95) (dCode 95) (RangePrice.mark 60 95) 494124 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_61 : Wide.settled 61 95 (Weighted.first 61 95) (Weighted.second 61 95) (dCode 95) (RangePrice.mark 61 95) 496382 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_62 : Wide.settled 62 95 (Weighted.first 62 95) (Weighted.second 62 95) (dCode 95) (RangePrice.mark 62 95) 498825 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_63 : Wide.settled 63 95 (Weighted.first 63 95) (Weighted.second 63 95) (dCode 95) (RangePrice.mark 63 95) 501098 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_64 : Wide.settled 64 95 (Weighted.first 64 95) (Weighted.second 64 95) (dCode 95) (RangePrice.mark 64 95) 503557 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_65 : Wide.settled 65 95 (Weighted.first 65 95) (Weighted.second 65 95) (dCode 95) (RangePrice.mark 65 95) 505843 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_66 : Wide.settled 66 95 (Weighted.first 66 95) (Weighted.second 66 95) (dCode 95) (RangePrice.mark 66 95) 508318 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_67 : Wide.settled 67 95 (Weighted.first 67 95) (Weighted.second 67 95) (dCode 95) (RangePrice.mark 67 95) 510616 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_68 : Wide.settled 68 95 (Weighted.first 68 95) (Weighted.second 68 95) (dCode 95) (RangePrice.mark 68 95) 513106 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_69 : Wide.settled 69 95 (Weighted.first 69 95) (Weighted.second 69 95) (dCode 95) (RangePrice.mark 69 95) 515417 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_70 : Wide.settled 70 95 (Weighted.first 70 95) (Weighted.second 70 95) (dCode 95) (RangePrice.mark 70 95) 517897 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_71 : Wide.settled 71 95 (Weighted.first 71 95) (Weighted.second 71 95) (dCode 95) (RangePrice.mark 71 95) 520220 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_72 : Wide.settled 72 95 (Weighted.first 72 95) (Weighted.second 72 95) (dCode 95) (RangePrice.mark 72 95) 522739 := BW.Debit.settled_of (by decide +kernel)
theorem settled95_73 : Wide.settled 73 95 (Weighted.first 73 95) (Weighted.second 73 95) (dCode 95) (RangePrice.mark 73 95) 525074 := BW.Debit.settled_of (by decide +kernel)
open Wits.Gaussian.V14.P1B94.Isolated.B94
theorem point95_25 : Point 25 95 (bill 25 95) := Or.inl ⟨by decide +kernel,settled95_25⟩
theorem point95_26 : Point 26 95 (bill 26 95) := Or.inl ⟨by decide +kernel,settled95_26⟩
theorem point95_27 : Point 27 95 (bill 27 95) := Or.inl ⟨by decide +kernel,settled95_27⟩
theorem point95_28 : Point 28 95 (bill 28 95) := Or.inl ⟨by decide +kernel,settled95_28⟩
theorem point95_29 : Point 29 95 (bill 29 95) := Or.inl ⟨by decide +kernel,settled95_29⟩
theorem point95_30 : Point 30 95 (bill 30 95) := Or.inl ⟨by decide +kernel,settled95_30⟩
theorem point95_31 : Point 31 95 (bill 31 95) := Or.inl ⟨by decide +kernel,settled95_31⟩
theorem point95_32 : Point 32 95 (bill 32 95) := Or.inl ⟨by decide +kernel,settled95_32⟩
theorem point95_33 : Point 33 95 (bill 33 95) := Or.inl ⟨by decide +kernel,settled95_33⟩
theorem point95_34 : Point 34 95 (bill 34 95) := Or.inl ⟨by decide +kernel,settled95_34⟩
theorem point95_35 : Point 35 95 (bill 35 95) := Or.inl ⟨by decide +kernel,settled95_35⟩
theorem point95_36 : Point 36 95 (bill 36 95) := Or.inl ⟨by decide +kernel,settled95_36⟩
theorem point95_37 : Point 37 95 (bill 37 95) := Or.inl ⟨by decide +kernel,settled95_37⟩
theorem point95_38 : Point 38 95 (bill 38 95) := Or.inl ⟨by decide +kernel,settled95_38⟩
theorem point95_39 : Point 39 95 (bill 39 95) := Or.inl ⟨by decide +kernel,settled95_39⟩
theorem point95_40 : Point 40 95 (bill 40 95) := Or.inl ⟨by decide +kernel,settled95_40⟩
theorem point95_41 : Point 41 95 (bill 41 95) := Or.inl ⟨by decide +kernel,settled95_41⟩
theorem point95_42 : Point 42 95 (bill 42 95) := Or.inl ⟨by decide +kernel,settled95_42⟩
theorem point95_43 : Point 43 95 (bill 43 95) := Or.inl ⟨by decide +kernel,settled95_43⟩
theorem point95_44 : Point 44 95 (bill 44 95) := Or.inl ⟨by decide +kernel,settled95_44⟩
theorem point95_45 : Point 45 95 (bill 45 95) := Or.inl ⟨by decide +kernel,settled95_45⟩
theorem point95_46 : Point 46 95 (bill 46 95) := Or.inl ⟨by decide +kernel,settled95_46⟩
theorem point95_47 : Point 47 95 (bill 47 95) := Or.inl ⟨by decide +kernel,settled95_47⟩
theorem point95_48 : Point 48 95 (bill 48 95) := Or.inl ⟨by decide +kernel,settled95_48⟩
theorem point95_49 : Point 49 95 (bill 49 95) := Or.inl ⟨by decide +kernel,settled95_49⟩
theorem point95_50 : Point 50 95 (bill 50 95) := Or.inl ⟨by decide +kernel,settled95_50⟩
theorem point95_51 : Point 51 95 (bill 51 95) := Or.inl ⟨by decide +kernel,settled95_51⟩
theorem point95_52 : Point 52 95 (bill 52 95) := Or.inl ⟨by decide +kernel,settled95_52⟩
theorem point95_53 : Point 53 95 (bill 53 95) := Or.inl ⟨by decide +kernel,settled95_53⟩
theorem point95_54 : Point 54 95 (bill 54 95) := Or.inl ⟨by decide +kernel,settled95_54⟩
theorem point95_55 : Point 55 95 (bill 55 95) := Or.inl ⟨by decide +kernel,settled95_55⟩
theorem point95_56 : Point 56 95 (bill 56 95) := Or.inl ⟨by decide +kernel,settled95_56⟩
theorem point95_57 : Point 57 95 (bill 57 95) := Or.inl ⟨by decide +kernel,settled95_57⟩
theorem point95_58 : Point 58 95 (bill 58 95) := Or.inl ⟨by decide +kernel,settled95_58⟩
theorem point95_59 : Point 59 95 (bill 59 95) := Or.inl ⟨by decide +kernel,settled95_59⟩
theorem point95_60 : Point 60 95 (bill 60 95) := Or.inl ⟨by decide +kernel,settled95_60⟩
theorem point95_61 : Point 61 95 (bill 61 95) := Or.inl ⟨by decide +kernel,settled95_61⟩
theorem point95_62 : Point 62 95 (bill 62 95) := Or.inl ⟨by decide +kernel,settled95_62⟩
theorem point95_63 : Point 63 95 (bill 63 95) := Or.inl ⟨by decide +kernel,settled95_63⟩
theorem point95_64 : Point 64 95 (bill 64 95) := Or.inl ⟨by decide +kernel,settled95_64⟩
theorem point95_65 : Point 65 95 (bill 65 95) := Or.inl ⟨by decide +kernel,settled95_65⟩
theorem point95_66 : Point 66 95 (bill 66 95) := Or.inl ⟨by decide +kernel,settled95_66⟩
theorem point95_67 : Point 67 95 (bill 67 95) := Or.inl ⟨by decide +kernel,settled95_67⟩
theorem point95_68 : Point 68 95 (bill 68 95) := Or.inl ⟨by decide +kernel,settled95_68⟩
theorem point95_69 : Point 69 95 (bill 69 95) := Or.inl ⟨by decide +kernel,settled95_69⟩
theorem point95_70 : Point 70 95 (bill 70 95) := Or.inl ⟨by decide +kernel,settled95_70⟩
theorem point95_71 : Point 71 95 (bill 71 95) := Or.inl ⟨by decide +kernel,settled95_71⟩
theorem point95_72 : Point 72 95 (bill 72 95) := Or.inl ⟨by decide +kernel,settled95_72⟩
theorem point95_73 : Point 73 95 (bill 73 95) := Or.inl ⟨by decide +kernel,settled95_73⟩
theorem charges95 : ∀ i, i < 74 → A.floorIndex 95 ≤ i → Point i 95 (bill i 95) :=
  extend (p:=fun i => Point i 95 (bill i 95)) (n:=25) point95_25 (extend point95_26 (extend point95_27 (extend point95_28 (extend point95_29 (extend point95_30 (extend point95_31 (extend point95_32 (extend point95_33 (extend point95_34 (extend point95_35 (extend point95_36 (extend point95_37 (extend point95_38 (extend point95_39 (extend point95_40 (extend point95_41 (extend point95_42 (extend point95_43 (extend point95_44 (extend point95_45 (extend point95_46 (extend point95_47 (extend point95_48 (extend point95_49 (extend point95_50 (extend point95_51 (extend point95_52 (extend point95_53 (extend point95_54 (extend point95_55 (extend point95_56 (extend point95_57 (extend point95_58 (extend point95_59 (extend point95_60 (extend point95_61 (extend point95_62 (extend point95_63 (extend point95_64 (extend point95_65 (extend point95_66 (extend point95_67 (extend point95_68 (extend point95_69 (extend point95_70 (extend point95_71 (extend point95_72 (extend point95_73 bottom))))))))))))))))))))))))))))))))))))))))))))))))
end Wits.Gaussian.V14.P1B94.Debit
end
