/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.P94Point
public import WitsBenchmark.BWDebitB
public import WitsBenchmark.P94Sheet86_M

@[expose] public section

/-! ### BWCharges96 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled96_12 : Wide.settled 12 96 (Weighted.first 12 96) (Weighted.second 12 96) (dCode 96) (RangePrice.mark 12 96) 391704 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_13 : Wide.settled 13 96 (Weighted.first 13 96) (Weighted.second 13 96) (dCode 96) (RangePrice.mark 13 96) 393303 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_14 : Wide.settled 14 96 (Weighted.first 14 96) (Weighted.second 14 96) (dCode 96) (RangePrice.mark 14 96) 395057 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_15 : Wide.settled 15 96 (Weighted.first 15 96) (Weighted.second 15 96) (dCode 96) (RangePrice.mark 15 96) 396702 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_16 : Wide.settled 16 96 (Weighted.first 16 96) (Weighted.second 16 96) (dCode 96) (RangePrice.mark 16 96) 398501 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_17 : Wide.settled 17 96 (Weighted.first 17 96) (Weighted.second 17 96) (dCode 96) (RangePrice.mark 17 96) 400190 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_18 : Wide.settled 18 96 (Weighted.first 18 96) (Weighted.second 18 96) (dCode 96) (RangePrice.mark 18 96) 402032 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_19 : Wide.settled 19 96 (Weighted.first 19 96) (Weighted.second 19 96) (dCode 96) (RangePrice.mark 19 96) 403761 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_20 : Wide.settled 20 96 (Weighted.first 20 96) (Weighted.second 20 96) (dCode 96) (RangePrice.mark 20 96) 405646 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_21 : Wide.settled 21 96 (Weighted.first 21 96) (Weighted.second 21 96) (dCode 96) (RangePrice.mark 21 96) 407413 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_22 : Wide.settled 22 96 (Weighted.first 22 96) (Weighted.second 22 96) (dCode 96) (RangePrice.mark 22 96) 409337 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_23 : Wide.settled 23 96 (Weighted.first 23 96) (Weighted.second 23 96) (dCode 96) (RangePrice.mark 23 96) 411141 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_24 : Wide.settled 24 96 (Weighted.first 24 96) (Weighted.second 24 96) (dCode 96) (RangePrice.mark 24 96) 413103 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_25 : Wide.settled 25 96 (Weighted.first 25 96) (Weighted.second 25 96) (dCode 96) (RangePrice.mark 25 96) 414942 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_26 : Wide.settled 26 96 (Weighted.first 26 96) (Weighted.second 26 96) (dCode 96) (RangePrice.mark 26 96) 416939 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_27 : Wide.settled 27 96 (Weighted.first 27 96) (Weighted.second 27 96) (dCode 96) (RangePrice.mark 27 96) 418811 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_28 : Wide.settled 28 96 (Weighted.first 28 96) (Weighted.second 28 96) (dCode 96) (RangePrice.mark 28 96) 420824 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_29 : Wide.settled 29 96 (Weighted.first 29 96) (Weighted.second 29 96) (dCode 96) (RangePrice.mark 29 96) 422728 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_30 : Wide.settled 30 96 (Weighted.first 30 96) (Weighted.second 30 96) (dCode 96) (RangePrice.mark 30 96) 424791 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_31 : Wide.settled 31 96 (Weighted.first 31 96) (Weighted.second 31 96) (dCode 96) (RangePrice.mark 31 96) 426724 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_32 : Wide.settled 32 96 (Weighted.first 32 96) (Weighted.second 32 96) (dCode 96) (RangePrice.mark 32 96) 428818 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_33 : Wide.settled 33 96 (Weighted.first 33 96) (Weighted.second 33 96) (dCode 96) (RangePrice.mark 33 96) 430780 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_34 : Wide.settled 34 96 (Weighted.first 34 96) (Weighted.second 34 96) (dCode 96) (RangePrice.mark 34 96) 432903 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_35 : Wide.settled 35 96 (Weighted.first 35 96) (Weighted.second 35 96) (dCode 96) (RangePrice.mark 35 96) 434892 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_36 : Wide.settled 36 96 (Weighted.first 36 96) (Weighted.second 36 96) (dCode 96) (RangePrice.mark 36 96) 437043 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_37 : Wide.settled 37 96 (Weighted.first 37 96) (Weighted.second 37 96) (dCode 96) (RangePrice.mark 37 96) 439057 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_38 : Wide.settled 38 96 (Weighted.first 38 96) (Weighted.second 38 96) (dCode 96) (RangePrice.mark 38 96) 441236 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_39 : Wide.settled 39 96 (Weighted.first 39 96) (Weighted.second 39 96) (dCode 96) (RangePrice.mark 39 96) 443274 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_40 : Wide.settled 40 96 (Weighted.first 40 96) (Weighted.second 40 96) (dCode 96) (RangePrice.mark 40 96) 445478 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_41 : Wide.settled 41 96 (Weighted.first 41 96) (Weighted.second 41 96) (dCode 96) (RangePrice.mark 41 96) 447540 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_42 : Wide.settled 42 96 (Weighted.first 42 96) (Weighted.second 42 96) (dCode 96) (RangePrice.mark 42 96) 449768 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_43 : Wide.settled 43 96 (Weighted.first 43 96) (Weighted.second 43 96) (dCode 96) (RangePrice.mark 43 96) 451852 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_44 : Wide.settled 44 96 (Weighted.first 44 96) (Weighted.second 44 96) (dCode 96) (RangePrice.mark 44 96) 454084 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_45 : Wide.settled 45 96 (Weighted.first 45 96) (Weighted.second 45 96) (dCode 96) (RangePrice.mark 45 96) 456189 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_46 : Wide.settled 46 96 (Weighted.first 46 96) (Weighted.second 46 96) (dCode 96) (RangePrice.mark 46 96) 458464 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_47 : Wide.settled 47 96 (Weighted.first 47 96) (Weighted.second 47 96) (dCode 96) (RangePrice.mark 47 96) 460588 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_48 : Wide.settled 48 96 (Weighted.first 48 96) (Weighted.second 48 96) (dCode 96) (RangePrice.mark 48 96) 462884 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_49 : Wide.settled 49 96 (Weighted.first 49 96) (Weighted.second 49 96) (dCode 96) (RangePrice.mark 49 96) 465028 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_50 : Wide.settled 50 96 (Weighted.first 50 96) (Weighted.second 50 96) (dCode 96) (RangePrice.mark 50 96) 467345 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_51 : Wide.settled 51 96 (Weighted.first 51 96) (Weighted.second 51 96) (dCode 96) (RangePrice.mark 51 96) 469508 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_52 : Wide.settled 52 96 (Weighted.first 52 96) (Weighted.second 52 96) (dCode 96) (RangePrice.mark 52 96) 471845 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_53 : Wide.settled 53 96 (Weighted.first 53 96) (Weighted.second 53 96) (dCode 96) (RangePrice.mark 53 96) 474024 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_54 : Wide.settled 54 96 (Weighted.first 54 96) (Weighted.second 54 96) (dCode 96) (RangePrice.mark 54 96) 476381 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_55 : Wide.settled 55 96 (Weighted.first 55 96) (Weighted.second 55 96) (dCode 96) (RangePrice.mark 55 96) 478577 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_56 : Wide.settled 56 96 (Weighted.first 56 96) (Weighted.second 56 96) (dCode 96) (RangePrice.mark 56 96) 480952 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_57 : Wide.settled 57 96 (Weighted.first 57 96) (Weighted.second 57 96) (dCode 96) (RangePrice.mark 57 96) 483164 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_58 : Wide.settled 58 96 (Weighted.first 58 96) (Weighted.second 58 96) (dCode 96) (RangePrice.mark 58 96) 485557 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_59 : Wide.settled 59 96 (Weighted.first 59 96) (Weighted.second 59 96) (dCode 96) (RangePrice.mark 59 96) 487785 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_60 : Wide.settled 60 96 (Weighted.first 60 96) (Weighted.second 60 96) (dCode 96) (RangePrice.mark 60 96) 490172 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_61 : Wide.settled 61 96 (Weighted.first 61 96) (Weighted.second 61 96) (dCode 96) (RangePrice.mark 61 96) 492414 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_62 : Wide.settled 62 96 (Weighted.first 62 96) (Weighted.second 62 96) (dCode 96) (RangePrice.mark 62 96) 494841 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_63 : Wide.settled 63 96 (Weighted.first 63 96) (Weighted.second 63 96) (dCode 96) (RangePrice.mark 63 96) 497097 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_64 : Wide.settled 64 96 (Weighted.first 64 96) (Weighted.second 64 96) (dCode 96) (RangePrice.mark 64 96) 499540 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_65 : Wide.settled 65 96 (Weighted.first 65 96) (Weighted.second 65 96) (dCode 96) (RangePrice.mark 65 96) 501810 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_66 : Wide.settled 66 96 (Weighted.first 66 96) (Weighted.second 66 96) (dCode 96) (RangePrice.mark 66 96) 504269 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_67 : Wide.settled 67 96 (Weighted.first 67 96) (Weighted.second 67 96) (dCode 96) (RangePrice.mark 67 96) 506552 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_68 : Wide.settled 68 96 (Weighted.first 68 96) (Weighted.second 68 96) (dCode 96) (RangePrice.mark 68 96) 509026 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_69 : Wide.settled 69 96 (Weighted.first 69 96) (Weighted.second 69 96) (dCode 96) (RangePrice.mark 69 96) 511322 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_70 : Wide.settled 70 96 (Weighted.first 70 96) (Weighted.second 70 96) (dCode 96) (RangePrice.mark 70 96) 513810 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_71 : Wide.settled 71 96 (Weighted.first 71 96) (Weighted.second 71 96) (dCode 96) (RangePrice.mark 71 96) 516118 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_72 : Wide.settled 72 96 (Weighted.first 72 96) (Weighted.second 72 96) (dCode 96) (RangePrice.mark 72 96) 518596 := BW.Debit.settled_of (by decide +kernel)
theorem settled96_73 : Wide.settled 73 96 (Weighted.first 73 96) (Weighted.second 73 96) (dCode 96) (RangePrice.mark 73 96) 520891 := BW.Debit.settled_of (by decide +kernel)
open Wits.Gaussian.V14.P1B94.Isolated.B96
theorem point96_12 : Point 12 96 (bill 12 96) := Or.inl ⟨by decide +kernel,settled96_12⟩
theorem point96_13 : Point 13 96 (bill 13 96) := Or.inl ⟨by decide +kernel,settled96_13⟩
theorem point96_14 : Point 14 96 (bill 14 96) := Or.inl ⟨by decide +kernel,settled96_14⟩
theorem point96_15 : Point 15 96 (bill 15 96) := Or.inl ⟨by decide +kernel,settled96_15⟩
theorem point96_16 : Point 16 96 (bill 16 96) := Or.inl ⟨by decide +kernel,settled96_16⟩
theorem point96_17 : Point 17 96 (bill 17 96) := Or.inl ⟨by decide +kernel,settled96_17⟩
theorem point96_18 : Point 18 96 (bill 18 96) := Or.inl ⟨by decide +kernel,settled96_18⟩
theorem point96_19 : Point 19 96 (bill 19 96) := Or.inl ⟨by decide +kernel,settled96_19⟩
theorem point96_20 : Point 20 96 (bill 20 96) := Or.inl ⟨by decide +kernel,settled96_20⟩
theorem point96_21 : Point 21 96 (bill 21 96) := Or.inl ⟨by decide +kernel,settled96_21⟩
theorem point96_22 : Point 22 96 (bill 22 96) := Or.inl ⟨by decide +kernel,settled96_22⟩
theorem point96_23 : Point 23 96 (bill 23 96) := Or.inl ⟨by decide +kernel,settled96_23⟩
theorem point96_24 : Point 24 96 (bill 24 96) := Or.inl ⟨by decide +kernel,settled96_24⟩
theorem point96_25 : Point 25 96 (bill 25 96) := Or.inl ⟨by decide +kernel,settled96_25⟩
theorem point96_26 : Point 26 96 (bill 26 96) := Or.inl ⟨by decide +kernel,settled96_26⟩
theorem point96_27 : Point 27 96 (bill 27 96) := Or.inl ⟨by decide +kernel,settled96_27⟩
theorem point96_28 : Point 28 96 (bill 28 96) := Or.inl ⟨by decide +kernel,settled96_28⟩
theorem point96_29 : Point 29 96 (bill 29 96) := Or.inl ⟨by decide +kernel,settled96_29⟩
theorem point96_30 : Point 30 96 (bill 30 96) := Or.inl ⟨by decide +kernel,settled96_30⟩
theorem point96_31 : Point 31 96 (bill 31 96) := Or.inl ⟨by decide +kernel,settled96_31⟩
theorem point96_32 : Point 32 96 (bill 32 96) := Or.inl ⟨by decide +kernel,settled96_32⟩
theorem point96_33 : Point 33 96 (bill 33 96) := Or.inl ⟨by decide +kernel,settled96_33⟩
theorem point96_34 : Point 34 96 (bill 34 96) := Or.inl ⟨by decide +kernel,settled96_34⟩
theorem point96_35 : Point 35 96 (bill 35 96) := Or.inl ⟨by decide +kernel,settled96_35⟩
theorem point96_36 : Point 36 96 (bill 36 96) := Or.inl ⟨by decide +kernel,settled96_36⟩
theorem point96_37 : Point 37 96 (bill 37 96) := Or.inl ⟨by decide +kernel,settled96_37⟩
theorem point96_38 : Point 38 96 (bill 38 96) := Or.inl ⟨by decide +kernel,settled96_38⟩
theorem point96_39 : Point 39 96 (bill 39 96) := Or.inl ⟨by decide +kernel,settled96_39⟩
theorem point96_40 : Point 40 96 (bill 40 96) := Or.inl ⟨by decide +kernel,settled96_40⟩
theorem point96_41 : Point 41 96 (bill 41 96) := Or.inl ⟨by decide +kernel,settled96_41⟩
theorem point96_42 : Point 42 96 (bill 42 96) := Or.inl ⟨by decide +kernel,settled96_42⟩
theorem point96_43 : Point 43 96 (bill 43 96) := Or.inl ⟨by decide +kernel,settled96_43⟩
theorem point96_44 : Point 44 96 (bill 44 96) := Or.inl ⟨by decide +kernel,settled96_44⟩
theorem point96_45 : Point 45 96 (bill 45 96) := Or.inl ⟨by decide +kernel,settled96_45⟩
theorem point96_46 : Point 46 96 (bill 46 96) := Or.inl ⟨by decide +kernel,settled96_46⟩
theorem point96_47 : Point 47 96 (bill 47 96) := Or.inl ⟨by decide +kernel,settled96_47⟩
theorem point96_48 : Point 48 96 (bill 48 96) := Or.inl ⟨by decide +kernel,settled96_48⟩
theorem point96_49 : Point 49 96 (bill 49 96) := Or.inl ⟨by decide +kernel,settled96_49⟩
theorem point96_50 : Point 50 96 (bill 50 96) := Or.inl ⟨by decide +kernel,settled96_50⟩
theorem point96_51 : Point 51 96 (bill 51 96) := Or.inl ⟨by decide +kernel,settled96_51⟩
theorem point96_52 : Point 52 96 (bill 52 96) := Or.inl ⟨by decide +kernel,settled96_52⟩
theorem point96_53 : Point 53 96 (bill 53 96) := Or.inl ⟨by decide +kernel,settled96_53⟩
theorem point96_54 : Point 54 96 (bill 54 96) := Or.inl ⟨by decide +kernel,settled96_54⟩
theorem point96_55 : Point 55 96 (bill 55 96) := Or.inl ⟨by decide +kernel,settled96_55⟩
theorem point96_56 : Point 56 96 (bill 56 96) := Or.inl ⟨by decide +kernel,settled96_56⟩
theorem point96_57 : Point 57 96 (bill 57 96) := Or.inl ⟨by decide +kernel,settled96_57⟩
theorem point96_58 : Point 58 96 (bill 58 96) := Or.inl ⟨by decide +kernel,settled96_58⟩
theorem point96_59 : Point 59 96 (bill 59 96) := Or.inl ⟨by decide +kernel,settled96_59⟩
theorem point96_60 : Point 60 96 (bill 60 96) := Or.inl ⟨by decide +kernel,settled96_60⟩
theorem point96_61 : Point 61 96 (bill 61 96) := Or.inl ⟨by decide +kernel,settled96_61⟩
theorem point96_62 : Point 62 96 (bill 62 96) := Or.inl ⟨by decide +kernel,settled96_62⟩
theorem point96_63 : Point 63 96 (bill 63 96) := Or.inl ⟨by decide +kernel,settled96_63⟩
theorem point96_64 : Point 64 96 (bill 64 96) := Or.inl ⟨by decide +kernel,settled96_64⟩
theorem point96_65 : Point 65 96 (bill 65 96) := Or.inl ⟨by decide +kernel,settled96_65⟩
theorem point96_66 : Point 66 96 (bill 66 96) := Or.inl ⟨by decide +kernel,settled96_66⟩
theorem point96_67 : Point 67 96 (bill 67 96) := Or.inl ⟨by decide +kernel,settled96_67⟩
theorem point96_68 : Point 68 96 (bill 68 96) := Or.inl ⟨by decide +kernel,settled96_68⟩
theorem point96_69 : Point 69 96 (bill 69 96) := Or.inl ⟨by decide +kernel,settled96_69⟩
theorem point96_70 : Point 70 96 (bill 70 96) := Or.inl ⟨by decide +kernel,settled96_70⟩
theorem point96_71 : Point 71 96 (bill 71 96) := Or.inl ⟨by decide +kernel,settled96_71⟩
theorem point96_72 : Point 72 96 (bill 72 96) := Or.inl ⟨by decide +kernel,settled96_72⟩
theorem point96_73 : Point 73 96 (bill 73 96) := Or.inl ⟨by decide +kernel,settled96_73⟩
theorem charges96 : ∀ i, i < 74 → A.floorIndex 96 ≤ i → Point i 96 (bill i 96) :=
  extend (p:=fun i => Point i 96 (bill i 96)) (n:=12) point96_12 (extend point96_13 (extend point96_14 (extend point96_15 (extend point96_16 (extend point96_17 (extend point96_18 (extend point96_19 (extend point96_20 (extend point96_21 (extend point96_22 (extend point96_23 (extend point96_24 (extend point96_25 (extend point96_26 (extend point96_27 (extend point96_28 (extend point96_29 (extend point96_30 (extend point96_31 (extend point96_32 (extend point96_33 (extend point96_34 (extend point96_35 (extend point96_36 (extend point96_37 (extend point96_38 (extend point96_39 (extend point96_40 (extend point96_41 (extend point96_42 (extend point96_43 (extend point96_44 (extend point96_45 (extend point96_46 (extend point96_47 (extend point96_48 (extend point96_49 (extend point96_50 (extend point96_51 (extend point96_52 (extend point96_53 (extend point96_54 (extend point96_55 (extend point96_56 (extend point96_57 (extend point96_58 (extend point96_59 (extend point96_60 (extend point96_61 (extend point96_62 (extend point96_63 (extend point96_64 (extend point96_65 (extend point96_66 (extend point96_67 (extend point96_68 (extend point96_69 (extend point96_70 (extend point96_71 (extend point96_72 (extend point96_73 bottom)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Wits.Gaussian.V14.P1B94.Debit
end

/-! ### BWCharges97 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled97_12 : Wide.settled 12 97 (Weighted.first 12 97) (Weighted.second 12 97) (dCode 97) (RangePrice.mark 12 97) 388648 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_13 : Wide.settled 13 97 (Weighted.first 13 97) (Weighted.second 13 97) (dCode 97) (RangePrice.mark 13 97) 390229 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_14 : Wide.settled 14 97 (Weighted.first 14 97) (Weighted.second 14 97) (dCode 97) (RangePrice.mark 14 97) 391962 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_15 : Wide.settled 15 97 (Weighted.first 15 97) (Weighted.second 15 97) (dCode 97) (RangePrice.mark 15 97) 393588 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_16 : Wide.settled 16 97 (Weighted.first 16 97) (Weighted.second 16 97) (dCode 97) (RangePrice.mark 16 97) 395367 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_17 : Wide.settled 17 97 (Weighted.first 17 97) (Weighted.second 17 97) (dCode 97) (RangePrice.mark 17 97) 397036 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_18 : Wide.settled 18 97 (Weighted.first 18 97) (Weighted.second 18 97) (dCode 97) (RangePrice.mark 18 97) 398859 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_19 : Wide.settled 19 97 (Weighted.first 19 97) (Weighted.second 19 97) (dCode 97) (RangePrice.mark 19 97) 400569 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_20 : Wide.settled 20 97 (Weighted.first 20 97) (Weighted.second 20 97) (dCode 97) (RangePrice.mark 20 97) 402433 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_21 : Wide.settled 21 97 (Weighted.first 21 97) (Weighted.second 21 97) (dCode 97) (RangePrice.mark 21 97) 404182 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_22 : Wide.settled 22 97 (Weighted.first 22 97) (Weighted.second 22 97) (dCode 97) (RangePrice.mark 22 97) 406086 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_23 : Wide.settled 23 97 (Weighted.first 23 97) (Weighted.second 23 97) (dCode 97) (RangePrice.mark 23 97) 407872 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_24 : Wide.settled 24 97 (Weighted.first 24 97) (Weighted.second 24 97) (dCode 97) (RangePrice.mark 24 97) 409813 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_25 : Wide.settled 25 97 (Weighted.first 25 97) (Weighted.second 25 97) (dCode 97) (RangePrice.mark 25 97) 411634 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_26 : Wide.settled 26 97 (Weighted.first 26 97) (Weighted.second 26 97) (dCode 97) (RangePrice.mark 26 97) 413611 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_27 : Wide.settled 27 97 (Weighted.first 27 97) (Weighted.second 27 97) (dCode 97) (RangePrice.mark 27 97) 415465 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_28 : Wide.settled 28 97 (Weighted.first 28 97) (Weighted.second 28 97) (dCode 97) (RangePrice.mark 28 97) 417476 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_29 : Wide.settled 29 97 (Weighted.first 29 97) (Weighted.second 29 97) (dCode 97) (RangePrice.mark 29 97) 419362 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_30 : Wide.settled 30 97 (Weighted.first 30 97) (Weighted.second 30 97) (dCode 97) (RangePrice.mark 30 97) 421405 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_31 : Wide.settled 31 97 (Weighted.first 31 97) (Weighted.second 31 97) (dCode 97) (RangePrice.mark 31 97) 423321 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_32 : Wide.settled 32 97 (Weighted.first 32 97) (Weighted.second 32 97) (dCode 97) (RangePrice.mark 32 97) 425377 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_33 : Wide.settled 33 97 (Weighted.first 33 97) (Weighted.second 33 97) (dCode 97) (RangePrice.mark 33 97) 427321 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_34 : Wide.settled 34 97 (Weighted.first 34 97) (Weighted.second 34 97) (dCode 97) (RangePrice.mark 34 97) 429425 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_35 : Wide.settled 35 97 (Weighted.first 35 97) (Weighted.second 35 97) (dCode 97) (RangePrice.mark 35 97) 431396 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_36 : Wide.settled 36 97 (Weighted.first 36 97) (Weighted.second 36 97) (dCode 97) (RangePrice.mark 36 97) 433528 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_37 : Wide.settled 37 97 (Weighted.first 37 97) (Weighted.second 37 97) (dCode 97) (RangePrice.mark 37 97) 435525 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_38 : Wide.settled 38 97 (Weighted.first 38 97) (Weighted.second 38 97) (dCode 97) (RangePrice.mark 38 97) 437684 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_39 : Wide.settled 39 97 (Weighted.first 39 97) (Weighted.second 39 97) (dCode 97) (RangePrice.mark 39 97) 439705 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_40 : Wide.settled 40 97 (Weighted.first 40 97) (Weighted.second 40 97) (dCode 97) (RangePrice.mark 40 97) 441891 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_41 : Wide.settled 41 97 (Weighted.first 41 97) (Weighted.second 41 97) (dCode 97) (RangePrice.mark 41 97) 443935 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_42 : Wide.settled 42 97 (Weighted.first 42 97) (Weighted.second 42 97) (dCode 97) (RangePrice.mark 42 97) 446145 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_43 : Wide.settled 43 97 (Weighted.first 43 97) (Weighted.second 43 97) (dCode 97) (RangePrice.mark 43 97) 448212 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_44 : Wide.settled 44 97 (Weighted.first 44 97) (Weighted.second 44 97) (dCode 97) (RangePrice.mark 44 97) 450446 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_45 : Wide.settled 45 97 (Weighted.first 45 97) (Weighted.second 45 97) (dCode 97) (RangePrice.mark 45 97) 452533 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_46 : Wide.settled 46 97 (Weighted.first 46 97) (Weighted.second 46 97) (dCode 97) (RangePrice.mark 46 97) 454790 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_47 : Wide.settled 47 97 (Weighted.first 47 97) (Weighted.second 47 97) (dCode 97) (RangePrice.mark 47 97) 456898 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_48 : Wide.settled 48 97 (Weighted.first 48 97) (Weighted.second 48 97) (dCode 97) (RangePrice.mark 48 97) 459155 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_49 : Wide.settled 49 97 (Weighted.first 49 97) (Weighted.second 49 97) (dCode 97) (RangePrice.mark 49 97) 461282 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_50 : Wide.settled 50 97 (Weighted.first 50 97) (Weighted.second 50 97) (dCode 97) (RangePrice.mark 50 97) 463582 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_51 : Wide.settled 51 97 (Weighted.first 51 97) (Weighted.second 51 97) (dCode 97) (RangePrice.mark 51 97) 465727 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_52 : Wide.settled 52 97 (Weighted.first 52 97) (Weighted.second 52 97) (dCode 97) (RangePrice.mark 52 97) 468046 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_53 : Wide.settled 53 97 (Weighted.first 53 97) (Weighted.second 53 97) (dCode 97) (RangePrice.mark 53 97) 470210 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_54 : Wide.settled 54 97 (Weighted.first 54 97) (Weighted.second 54 97) (dCode 97) (RangePrice.mark 54 97) 472548 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_55 : Wide.settled 55 97 (Weighted.first 55 97) (Weighted.second 55 97) (dCode 97) (RangePrice.mark 55 97) 474728 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_56 : Wide.settled 56 97 (Weighted.first 56 97) (Weighted.second 56 97) (dCode 97) (RangePrice.mark 56 97) 477086 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_57 : Wide.settled 57 97 (Weighted.first 57 97) (Weighted.second 57 97) (dCode 97) (RangePrice.mark 57 97) 479282 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_58 : Wide.settled 58 97 (Weighted.first 58 97) (Weighted.second 58 97) (dCode 97) (RangePrice.mark 58 97) 481658 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_59 : Wide.settled 59 97 (Weighted.first 59 97) (Weighted.second 59 97) (dCode 97) (RangePrice.mark 59 97) 483869 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_60 : Wide.settled 60 97 (Weighted.first 60 97) (Weighted.second 60 97) (dCode 97) (RangePrice.mark 60 97) 486262 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_61 : Wide.settled 61 97 (Weighted.first 61 97) (Weighted.second 61 97) (dCode 97) (RangePrice.mark 61 97) 488489 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_62 : Wide.settled 62 97 (Weighted.first 62 97) (Weighted.second 62 97) (dCode 97) (RangePrice.mark 62 97) 490899 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_63 : Wide.settled 63 97 (Weighted.first 63 97) (Weighted.second 63 97) (dCode 97) (RangePrice.mark 63 97) 493140 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_64 : Wide.settled 64 97 (Weighted.first 64 97) (Weighted.second 64 97) (dCode 97) (RangePrice.mark 64 97) 495543 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_65 : Wide.settled 65 97 (Weighted.first 65 97) (Weighted.second 65 97) (dCode 97) (RangePrice.mark 65 97) 497797 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_66 : Wide.settled 66 97 (Weighted.first 66 97) (Weighted.second 66 97) (dCode 97) (RangePrice.mark 66 97) 500239 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_67 : Wide.settled 67 97 (Weighted.first 67 97) (Weighted.second 67 97) (dCode 97) (RangePrice.mark 67 97) 502507 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_68 : Wide.settled 68 97 (Weighted.first 68 97) (Weighted.second 68 97) (dCode 97) (RangePrice.mark 68 97) 504965 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_69 : Wide.settled 69 97 (Weighted.first 69 97) (Weighted.second 69 97) (dCode 97) (RangePrice.mark 69 97) 507245 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_70 : Wide.settled 70 97 (Weighted.first 70 97) (Weighted.second 70 97) (dCode 97) (RangePrice.mark 70 97) 509718 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_71 : Wide.settled 71 97 (Weighted.first 71 97) (Weighted.second 71 97) (dCode 97) (RangePrice.mark 71 97) 511986 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_72 : Wide.settled 72 97 (Weighted.first 72 97) (Weighted.second 72 97) (dCode 97) (RangePrice.mark 72 97) 514449 := BW.Debit.settled_of (by decide +kernel)
theorem settled97_73 : Wide.settled 73 97 (Weighted.first 73 97) (Weighted.second 73 97) (dCode 97) (RangePrice.mark 73 97) 516729 := BW.Debit.settled_of (by decide +kernel)
open Wits.Gaussian.V14.P1B94.Isolated.B96
theorem point97_12 : Point 12 97 (bill 12 97) := Or.inl ⟨by decide +kernel,settled97_12⟩
theorem point97_13 : Point 13 97 (bill 13 97) := Or.inl ⟨by decide +kernel,settled97_13⟩
theorem point97_14 : Point 14 97 (bill 14 97) := Or.inl ⟨by decide +kernel,settled97_14⟩
theorem point97_15 : Point 15 97 (bill 15 97) := Or.inl ⟨by decide +kernel,settled97_15⟩
theorem point97_16 : Point 16 97 (bill 16 97) := Or.inl ⟨by decide +kernel,settled97_16⟩
theorem point97_17 : Point 17 97 (bill 17 97) := Or.inl ⟨by decide +kernel,settled97_17⟩
theorem point97_18 : Point 18 97 (bill 18 97) := Or.inl ⟨by decide +kernel,settled97_18⟩
theorem point97_19 : Point 19 97 (bill 19 97) := Or.inl ⟨by decide +kernel,settled97_19⟩
theorem point97_20 : Point 20 97 (bill 20 97) := Or.inl ⟨by decide +kernel,settled97_20⟩
theorem point97_21 : Point 21 97 (bill 21 97) := Or.inl ⟨by decide +kernel,settled97_21⟩
theorem point97_22 : Point 22 97 (bill 22 97) := Or.inl ⟨by decide +kernel,settled97_22⟩
theorem point97_23 : Point 23 97 (bill 23 97) := Or.inl ⟨by decide +kernel,settled97_23⟩
theorem point97_24 : Point 24 97 (bill 24 97) := Or.inl ⟨by decide +kernel,settled97_24⟩
theorem point97_25 : Point 25 97 (bill 25 97) := Or.inl ⟨by decide +kernel,settled97_25⟩
theorem point97_26 : Point 26 97 (bill 26 97) := Or.inl ⟨by decide +kernel,settled97_26⟩
theorem point97_27 : Point 27 97 (bill 27 97) := Or.inl ⟨by decide +kernel,settled97_27⟩
theorem point97_28 : Point 28 97 (bill 28 97) := Or.inl ⟨by decide +kernel,settled97_28⟩
theorem point97_29 : Point 29 97 (bill 29 97) := Or.inl ⟨by decide +kernel,settled97_29⟩
theorem point97_30 : Point 30 97 (bill 30 97) := Or.inl ⟨by decide +kernel,settled97_30⟩
theorem point97_31 : Point 31 97 (bill 31 97) := Or.inl ⟨by decide +kernel,settled97_31⟩
theorem point97_32 : Point 32 97 (bill 32 97) := Or.inl ⟨by decide +kernel,settled97_32⟩
theorem point97_33 : Point 33 97 (bill 33 97) := Or.inl ⟨by decide +kernel,settled97_33⟩
theorem point97_34 : Point 34 97 (bill 34 97) := Or.inl ⟨by decide +kernel,settled97_34⟩
theorem point97_35 : Point 35 97 (bill 35 97) := Or.inl ⟨by decide +kernel,settled97_35⟩
theorem point97_36 : Point 36 97 (bill 36 97) := Or.inl ⟨by decide +kernel,settled97_36⟩
theorem point97_37 : Point 37 97 (bill 37 97) := Or.inl ⟨by decide +kernel,settled97_37⟩
theorem point97_38 : Point 38 97 (bill 38 97) := Or.inl ⟨by decide +kernel,settled97_38⟩
theorem point97_39 : Point 39 97 (bill 39 97) := Or.inl ⟨by decide +kernel,settled97_39⟩
theorem point97_40 : Point 40 97 (bill 40 97) := Or.inl ⟨by decide +kernel,settled97_40⟩
theorem point97_41 : Point 41 97 (bill 41 97) := Or.inl ⟨by decide +kernel,settled97_41⟩
theorem point97_42 : Point 42 97 (bill 42 97) := Or.inl ⟨by decide +kernel,settled97_42⟩
theorem point97_43 : Point 43 97 (bill 43 97) := Or.inl ⟨by decide +kernel,settled97_43⟩
theorem point97_44 : Point 44 97 (bill 44 97) := Or.inl ⟨by decide +kernel,settled97_44⟩
theorem point97_45 : Point 45 97 (bill 45 97) := Or.inl ⟨by decide +kernel,settled97_45⟩
theorem point97_46 : Point 46 97 (bill 46 97) := Or.inl ⟨by decide +kernel,settled97_46⟩
theorem point97_47 : Point 47 97 (bill 47 97) := Or.inl ⟨by decide +kernel,settled97_47⟩
theorem point97_48 : Point 48 97 (bill 48 97) := Or.inl ⟨by decide +kernel,settled97_48⟩
theorem point97_49 : Point 49 97 (bill 49 97) := Or.inl ⟨by decide +kernel,settled97_49⟩
theorem point97_50 : Point 50 97 (bill 50 97) := Or.inl ⟨by decide +kernel,settled97_50⟩
theorem point97_51 : Point 51 97 (bill 51 97) := Or.inl ⟨by decide +kernel,settled97_51⟩
theorem point97_52 : Point 52 97 (bill 52 97) := Or.inl ⟨by decide +kernel,settled97_52⟩
theorem point97_53 : Point 53 97 (bill 53 97) := Or.inl ⟨by decide +kernel,settled97_53⟩
theorem point97_54 : Point 54 97 (bill 54 97) := Or.inl ⟨by decide +kernel,settled97_54⟩
theorem point97_55 : Point 55 97 (bill 55 97) := Or.inl ⟨by decide +kernel,settled97_55⟩
theorem point97_56 : Point 56 97 (bill 56 97) := Or.inl ⟨by decide +kernel,settled97_56⟩
theorem point97_57 : Point 57 97 (bill 57 97) := Or.inl ⟨by decide +kernel,settled97_57⟩
theorem point97_58 : Point 58 97 (bill 58 97) := Or.inl ⟨by decide +kernel,settled97_58⟩
theorem point97_59 : Point 59 97 (bill 59 97) := Or.inl ⟨by decide +kernel,settled97_59⟩
theorem point97_60 : Point 60 97 (bill 60 97) := Or.inl ⟨by decide +kernel,settled97_60⟩
theorem point97_61 : Point 61 97 (bill 61 97) := Or.inl ⟨by decide +kernel,settled97_61⟩
theorem point97_62 : Point 62 97 (bill 62 97) := Or.inl ⟨by decide +kernel,settled97_62⟩
theorem point97_63 : Point 63 97 (bill 63 97) := Or.inl ⟨by decide +kernel,settled97_63⟩
theorem point97_64 : Point 64 97 (bill 64 97) := Or.inl ⟨by decide +kernel,settled97_64⟩
theorem point97_65 : Point 65 97 (bill 65 97) := Or.inl ⟨by decide +kernel,settled97_65⟩
theorem point97_66 : Point 66 97 (bill 66 97) := Or.inl ⟨by decide +kernel,settled97_66⟩
theorem point97_67 : Point 67 97 (bill 67 97) := Or.inl ⟨by decide +kernel,settled97_67⟩
theorem point97_68 : Point 68 97 (bill 68 97) := Or.inl ⟨by decide +kernel,settled97_68⟩
theorem point97_69 : Point 69 97 (bill 69 97) := Or.inl ⟨by decide +kernel,settled97_69⟩
theorem point97_70 : Point 70 97 (bill 70 97) := Or.inl ⟨by decide +kernel,settled97_70⟩
theorem point97_71 : Point 71 97 (bill 71 97) := Or.inl ⟨by decide +kernel,settled97_71⟩
theorem point97_72 : Point 72 97 (bill 72 97) := Or.inl ⟨by decide +kernel,settled97_72⟩
theorem point97_73 : Point 73 97 (bill 73 97) := Or.inl ⟨by decide +kernel,settled97_73⟩
theorem charges97 : ∀ i, i < 74 → A.floorIndex 97 ≤ i → Point i 97 (bill i 97) :=
  extend (p:=fun i => Point i 97 (bill i 97)) (n:=12) point97_12 (extend point97_13 (extend point97_14 (extend point97_15 (extend point97_16 (extend point97_17 (extend point97_18 (extend point97_19 (extend point97_20 (extend point97_21 (extend point97_22 (extend point97_23 (extend point97_24 (extend point97_25 (extend point97_26 (extend point97_27 (extend point97_28 (extend point97_29 (extend point97_30 (extend point97_31 (extend point97_32 (extend point97_33 (extend point97_34 (extend point97_35 (extend point97_36 (extend point97_37 (extend point97_38 (extend point97_39 (extend point97_40 (extend point97_41 (extend point97_42 (extend point97_43 (extend point97_44 (extend point97_45 (extend point97_46 (extend point97_47 (extend point97_48 (extend point97_49 (extend point97_50 (extend point97_51 (extend point97_52 (extend point97_53 (extend point97_54 (extend point97_55 (extend point97_56 (extend point97_57 (extend point97_58 (extend point97_59 (extend point97_60 (extend point97_61 (extend point97_62 (extend point97_63 (extend point97_64 (extend point97_65 (extend point97_66 (extend point97_67 (extend point97_68 (extend point97_69 (extend point97_70 (extend point97_71 (extend point97_72 (extend point97_73 bottom)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Wits.Gaussian.V14.P1B94.Debit
end
