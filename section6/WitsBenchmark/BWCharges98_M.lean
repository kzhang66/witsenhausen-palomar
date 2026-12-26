/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.P94Point
public import WitsBenchmark.BWDebitB
public import WitsBenchmark.P94Sheet86_M

@[expose] public section

/-! ### BWCharges98 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled98_12 : Wide.settled 12 98 (Weighted.first 12 98) (Weighted.second 12 98) (dCode 98) (RangePrice.mark 12 98) 385627 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_13 : Wide.settled 13 98 (Weighted.first 13 98) (Weighted.second 13 98) (dCode 98) (RangePrice.mark 13 98) 387189 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_14 : Wide.settled 14 98 (Weighted.first 14 98) (Weighted.second 14 98) (dCode 98) (RangePrice.mark 14 98) 388902 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_15 : Wide.settled 15 98 (Weighted.first 15 98) (Weighted.second 15 98) (dCode 98) (RangePrice.mark 15 98) 390509 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_16 : Wide.settled 16 98 (Weighted.first 16 98) (Weighted.second 16 98) (dCode 98) (RangePrice.mark 16 98) 392268 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_17 : Wide.settled 17 98 (Weighted.first 17 98) (Weighted.second 17 98) (dCode 98) (RangePrice.mark 17 98) 393918 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_18 : Wide.settled 18 98 (Weighted.first 18 98) (Weighted.second 18 98) (dCode 98) (RangePrice.mark 18 98) 395705 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_19 : Wide.settled 19 98 (Weighted.first 19 98) (Weighted.second 19 98) (dCode 98) (RangePrice.mark 19 98) 397396 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_20 : Wide.settled 20 98 (Weighted.first 20 98) (Weighted.second 20 98) (dCode 98) (RangePrice.mark 20 98) 399240 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_21 : Wide.settled 21 98 (Weighted.first 21 98) (Weighted.second 21 98) (dCode 98) (RangePrice.mark 21 98) 400970 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_22 : Wide.settled 22 98 (Weighted.first 22 98) (Weighted.second 22 98) (dCode 98) (RangePrice.mark 22 98) 402854 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_23 : Wide.settled 23 98 (Weighted.first 23 98) (Weighted.second 23 98) (dCode 98) (RangePrice.mark 23 98) 404621 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_24 : Wide.settled 24 98 (Weighted.first 24 98) (Weighted.second 24 98) (dCode 98) (RangePrice.mark 24 98) 406543 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_25 : Wide.settled 25 98 (Weighted.first 25 98) (Weighted.second 25 98) (dCode 98) (RangePrice.mark 25 98) 408345 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_26 : Wide.settled 26 98 (Weighted.first 26 98) (Weighted.second 26 98) (dCode 98) (RangePrice.mark 26 98) 410302 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_27 : Wide.settled 27 98 (Weighted.first 27 98) (Weighted.second 27 98) (dCode 98) (RangePrice.mark 27 98) 412138 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_28 : Wide.settled 28 98 (Weighted.first 28 98) (Weighted.second 28 98) (dCode 98) (RangePrice.mark 28 98) 414130 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_29 : Wide.settled 29 98 (Weighted.first 29 98) (Weighted.second 29 98) (dCode 98) (RangePrice.mark 29 98) 415997 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_30 : Wide.settled 30 98 (Weighted.first 30 98) (Weighted.second 30 98) (dCode 98) (RangePrice.mark 30 98) 418021 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_31 : Wide.settled 31 98 (Weighted.first 31 98) (Weighted.second 31 98) (dCode 98) (RangePrice.mark 31 98) 419918 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_32 : Wide.settled 32 98 (Weighted.first 32 98) (Weighted.second 32 98) (dCode 98) (RangePrice.mark 32 98) 421974 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_33 : Wide.settled 33 98 (Weighted.first 33 98) (Weighted.second 33 98) (dCode 98) (RangePrice.mark 33 98) 423900 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_34 : Wide.settled 34 98 (Weighted.first 34 98) (Weighted.second 34 98) (dCode 98) (RangePrice.mark 34 98) 425985 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_35 : Wide.settled 35 98 (Weighted.first 35 98) (Weighted.second 35 98) (dCode 98) (RangePrice.mark 35 98) 427938 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_36 : Wide.settled 36 98 (Weighted.first 36 98) (Weighted.second 36 98) (dCode 98) (RangePrice.mark 36 98) 430033 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_37 : Wide.settled 37 98 (Weighted.first 37 98) (Weighted.second 37 98) (dCode 98) (RangePrice.mark 37 98) 432012 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_38 : Wide.settled 38 98 (Weighted.first 38 98) (Weighted.second 38 98) (dCode 98) (RangePrice.mark 38 98) 434153 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_39 : Wide.settled 39 98 (Weighted.first 39 98) (Weighted.second 39 98) (dCode 98) (RangePrice.mark 39 98) 436156 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_40 : Wide.settled 40 98 (Weighted.first 40 98) (Weighted.second 40 98) (dCode 98) (RangePrice.mark 40 98) 438323 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_41 : Wide.settled 41 98 (Weighted.first 41 98) (Weighted.second 41 98) (dCode 98) (RangePrice.mark 41 98) 440350 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_42 : Wide.settled 42 98 (Weighted.first 42 98) (Weighted.second 42 98) (dCode 98) (RangePrice.mark 42 98) 442541 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_43 : Wide.settled 43 98 (Weighted.first 43 98) (Weighted.second 43 98) (dCode 98) (RangePrice.mark 43 98) 444590 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_44 : Wide.settled 44 98 (Weighted.first 44 98) (Weighted.second 44 98) (dCode 98) (RangePrice.mark 44 98) 446806 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_45 : Wide.settled 45 98 (Weighted.first 45 98) (Weighted.second 45 98) (dCode 98) (RangePrice.mark 45 98) 448876 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_46 : Wide.settled 46 98 (Weighted.first 46 98) (Weighted.second 46 98) (dCode 98) (RangePrice.mark 46 98) 451115 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_47 : Wide.settled 47 98 (Weighted.first 47 98) (Weighted.second 47 98) (dCode 98) (RangePrice.mark 47 98) 453206 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_48 : Wide.settled 48 98 (Weighted.first 48 98) (Weighted.second 48 98) (dCode 98) (RangePrice.mark 48 98) 455466 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_49 : Wide.settled 49 98 (Weighted.first 49 98) (Weighted.second 49 98) (dCode 98) (RangePrice.mark 49 98) 457576 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_50 : Wide.settled 50 98 (Weighted.first 50 98) (Weighted.second 50 98) (dCode 98) (RangePrice.mark 50 98) 459858 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_51 : Wide.settled 51 98 (Weighted.first 51 98) (Weighted.second 51 98) (dCode 98) (RangePrice.mark 51 98) 461987 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_52 : Wide.settled 52 98 (Weighted.first 52 98) (Weighted.second 52 98) (dCode 98) (RangePrice.mark 52 98) 464289 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_53 : Wide.settled 53 98 (Weighted.first 53 98) (Weighted.second 53 98) (dCode 98) (RangePrice.mark 53 98) 466436 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_54 : Wide.settled 54 98 (Weighted.first 54 98) (Weighted.second 54 98) (dCode 98) (RangePrice.mark 54 98) 468736 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_55 : Wide.settled 55 98 (Weighted.first 55 98) (Weighted.second 55 98) (dCode 98) (RangePrice.mark 55 98) 470899 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_56 : Wide.settled 56 98 (Weighted.first 56 98) (Weighted.second 56 98) (dCode 98) (RangePrice.mark 56 98) 473239 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_57 : Wide.settled 57 98 (Weighted.first 57 98) (Weighted.second 57 98) (dCode 98) (RangePrice.mark 57 98) 475419 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_58 : Wide.settled 58 98 (Weighted.first 58 98) (Weighted.second 58 98) (dCode 98) (RangePrice.mark 58 98) 477778 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_59 : Wide.settled 59 98 (Weighted.first 59 98) (Weighted.second 59 98) (dCode 98) (RangePrice.mark 59 98) 479974 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_60 : Wide.settled 60 98 (Weighted.first 60 98) (Weighted.second 60 98) (dCode 98) (RangePrice.mark 60 98) 482350 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_61 : Wide.settled 61 98 (Weighted.first 61 98) (Weighted.second 61 98) (dCode 98) (RangePrice.mark 61 98) 484560 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_62 : Wide.settled 62 98 (Weighted.first 62 98) (Weighted.second 62 98) (dCode 98) (RangePrice.mark 62 98) 486953 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_63 : Wide.settled 63 98 (Weighted.first 63 98) (Weighted.second 63 98) (dCode 98) (RangePrice.mark 63 98) 489179 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_64 : Wide.settled 64 98 (Weighted.first 64 98) (Weighted.second 64 98) (dCode 98) (RangePrice.mark 64 98) 491588 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_65 : Wide.settled 65 98 (Weighted.first 65 98) (Weighted.second 65 98) (dCode 98) (RangePrice.mark 65 98) 493828 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_66 : Wide.settled 66 98 (Weighted.first 66 98) (Weighted.second 66 98) (dCode 98) (RangePrice.mark 66 98) 496253 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_67 : Wide.settled 67 98 (Weighted.first 67 98) (Weighted.second 67 98) (dCode 98) (RangePrice.mark 67 98) 498506 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_68 : Wide.settled 68 98 (Weighted.first 68 98) (Weighted.second 68 98) (dCode 98) (RangePrice.mark 68 98) 500923 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_69 : Wide.settled 69 98 (Weighted.first 69 98) (Weighted.second 69 98) (dCode 98) (RangePrice.mark 69 98) 503189 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_70 : Wide.settled 70 98 (Weighted.first 70 98) (Weighted.second 70 98) (dCode 98) (RangePrice.mark 70 98) 505621 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_71 : Wide.settled 71 98 (Weighted.first 71 98) (Weighted.second 71 98) (dCode 98) (RangePrice.mark 71 98) 507875 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_72 : Wide.settled 72 98 (Weighted.first 72 98) (Weighted.second 72 98) (dCode 98) (RangePrice.mark 72 98) 510322 := BW.Debit.settled_of (by decide +kernel)
theorem settled98_73 : Wide.settled 73 98 (Weighted.first 73 98) (Weighted.second 73 98) (dCode 98) (RangePrice.mark 73 98) 512588 := BW.Debit.settled_of (by decide +kernel)
open Wits.Gaussian.V14.P1B94.Isolated.B98
theorem point98_12 : Point 12 98 (bill 12 98) := Or.inl ⟨by decide +kernel,settled98_12⟩
theorem point98_13 : Point 13 98 (bill 13 98) := Or.inl ⟨by decide +kernel,settled98_13⟩
theorem point98_14 : Point 14 98 (bill 14 98) := Or.inl ⟨by decide +kernel,settled98_14⟩
theorem point98_15 : Point 15 98 (bill 15 98) := Or.inl ⟨by decide +kernel,settled98_15⟩
theorem point98_16 : Point 16 98 (bill 16 98) := Or.inl ⟨by decide +kernel,settled98_16⟩
theorem point98_17 : Point 17 98 (bill 17 98) := Or.inl ⟨by decide +kernel,settled98_17⟩
theorem point98_18 : Point 18 98 (bill 18 98) := Or.inl ⟨by decide +kernel,settled98_18⟩
theorem point98_19 : Point 19 98 (bill 19 98) := Or.inl ⟨by decide +kernel,settled98_19⟩
theorem point98_20 : Point 20 98 (bill 20 98) := Or.inl ⟨by decide +kernel,settled98_20⟩
theorem point98_21 : Point 21 98 (bill 21 98) := Or.inl ⟨by decide +kernel,settled98_21⟩
theorem point98_22 : Point 22 98 (bill 22 98) := Or.inl ⟨by decide +kernel,settled98_22⟩
theorem point98_23 : Point 23 98 (bill 23 98) := Or.inl ⟨by decide +kernel,settled98_23⟩
theorem point98_24 : Point 24 98 (bill 24 98) := Or.inl ⟨by decide +kernel,settled98_24⟩
theorem point98_25 : Point 25 98 (bill 25 98) := Or.inl ⟨by decide +kernel,settled98_25⟩
theorem point98_26 : Point 26 98 (bill 26 98) := Or.inl ⟨by decide +kernel,settled98_26⟩
theorem point98_27 : Point 27 98 (bill 27 98) := Or.inl ⟨by decide +kernel,settled98_27⟩
theorem point98_28 : Point 28 98 (bill 28 98) := Or.inl ⟨by decide +kernel,settled98_28⟩
theorem point98_29 : Point 29 98 (bill 29 98) := Or.inl ⟨by decide +kernel,settled98_29⟩
theorem point98_30 : Point 30 98 (bill 30 98) := Or.inl ⟨by decide +kernel,settled98_30⟩
theorem point98_31 : Point 31 98 (bill 31 98) := Or.inl ⟨by decide +kernel,settled98_31⟩
theorem point98_32 : Point 32 98 (bill 32 98) := Or.inl ⟨by decide +kernel,settled98_32⟩
theorem point98_33 : Point 33 98 (bill 33 98) := Or.inl ⟨by decide +kernel,settled98_33⟩
theorem point98_34 : Point 34 98 (bill 34 98) := Or.inl ⟨by decide +kernel,settled98_34⟩
theorem point98_35 : Point 35 98 (bill 35 98) := Or.inl ⟨by decide +kernel,settled98_35⟩
theorem point98_36 : Point 36 98 (bill 36 98) := Or.inl ⟨by decide +kernel,settled98_36⟩
theorem point98_37 : Point 37 98 (bill 37 98) := Or.inl ⟨by decide +kernel,settled98_37⟩
theorem point98_38 : Point 38 98 (bill 38 98) := Or.inl ⟨by decide +kernel,settled98_38⟩
theorem point98_39 : Point 39 98 (bill 39 98) := Or.inl ⟨by decide +kernel,settled98_39⟩
theorem point98_40 : Point 40 98 (bill 40 98) := Or.inl ⟨by decide +kernel,settled98_40⟩
theorem point98_41 : Point 41 98 (bill 41 98) := Or.inl ⟨by decide +kernel,settled98_41⟩
theorem point98_42 : Point 42 98 (bill 42 98) := Or.inl ⟨by decide +kernel,settled98_42⟩
theorem point98_43 : Point 43 98 (bill 43 98) := Or.inl ⟨by decide +kernel,settled98_43⟩
theorem point98_44 : Point 44 98 (bill 44 98) := Or.inl ⟨by decide +kernel,settled98_44⟩
theorem point98_45 : Point 45 98 (bill 45 98) := Or.inl ⟨by decide +kernel,settled98_45⟩
theorem point98_46 : Point 46 98 (bill 46 98) := Or.inl ⟨by decide +kernel,settled98_46⟩
theorem point98_47 : Point 47 98 (bill 47 98) := Or.inl ⟨by decide +kernel,settled98_47⟩
theorem point98_48 : Point 48 98 (bill 48 98) := Or.inl ⟨by decide +kernel,settled98_48⟩
theorem point98_49 : Point 49 98 (bill 49 98) := Or.inl ⟨by decide +kernel,settled98_49⟩
theorem point98_50 : Point 50 98 (bill 50 98) := Or.inl ⟨by decide +kernel,settled98_50⟩
theorem point98_51 : Point 51 98 (bill 51 98) := Or.inl ⟨by decide +kernel,settled98_51⟩
theorem point98_52 : Point 52 98 (bill 52 98) := Or.inl ⟨by decide +kernel,settled98_52⟩
theorem point98_53 : Point 53 98 (bill 53 98) := Or.inl ⟨by decide +kernel,settled98_53⟩
theorem point98_54 : Point 54 98 (bill 54 98) := Or.inl ⟨by decide +kernel,settled98_54⟩
theorem point98_55 : Point 55 98 (bill 55 98) := Or.inl ⟨by decide +kernel,settled98_55⟩
theorem point98_56 : Point 56 98 (bill 56 98) := Or.inl ⟨by decide +kernel,settled98_56⟩
theorem point98_57 : Point 57 98 (bill 57 98) := Or.inl ⟨by decide +kernel,settled98_57⟩
theorem point98_58 : Point 58 98 (bill 58 98) := Or.inl ⟨by decide +kernel,settled98_58⟩
theorem point98_59 : Point 59 98 (bill 59 98) := Or.inl ⟨by decide +kernel,settled98_59⟩
theorem point98_60 : Point 60 98 (bill 60 98) := Or.inl ⟨by decide +kernel,settled98_60⟩
theorem point98_61 : Point 61 98 (bill 61 98) := Or.inl ⟨by decide +kernel,settled98_61⟩
theorem point98_62 : Point 62 98 (bill 62 98) := Or.inl ⟨by decide +kernel,settled98_62⟩
theorem point98_63 : Point 63 98 (bill 63 98) := Or.inl ⟨by decide +kernel,settled98_63⟩
theorem point98_64 : Point 64 98 (bill 64 98) := Or.inl ⟨by decide +kernel,settled98_64⟩
theorem point98_65 : Point 65 98 (bill 65 98) := Or.inl ⟨by decide +kernel,settled98_65⟩
theorem point98_66 : Point 66 98 (bill 66 98) := Or.inl ⟨by decide +kernel,settled98_66⟩
theorem point98_67 : Point 67 98 (bill 67 98) := Or.inl ⟨by decide +kernel,settled98_67⟩
theorem point98_68 : Point 68 98 (bill 68 98) := Or.inl ⟨by decide +kernel,settled98_68⟩
theorem point98_69 : Point 69 98 (bill 69 98) := Or.inl ⟨by decide +kernel,settled98_69⟩
theorem point98_70 : Point 70 98 (bill 70 98) := Or.inl ⟨by decide +kernel,settled98_70⟩
theorem point98_71 : Point 71 98 (bill 71 98) := Or.inl ⟨by decide +kernel,settled98_71⟩
theorem point98_72 : Point 72 98 (bill 72 98) := Or.inl ⟨by decide +kernel,settled98_72⟩
theorem point98_73 : Point 73 98 (bill 73 98) := Or.inl ⟨by decide +kernel,settled98_73⟩
theorem charges98 : ∀ i, i < 74 → A.floorIndex 98 ≤ i → Point i 98 (bill i 98) :=
  extend (p:=fun i => Point i 98 (bill i 98)) (n:=12) point98_12 (extend point98_13 (extend point98_14 (extend point98_15 (extend point98_16 (extend point98_17 (extend point98_18 (extend point98_19 (extend point98_20 (extend point98_21 (extend point98_22 (extend point98_23 (extend point98_24 (extend point98_25 (extend point98_26 (extend point98_27 (extend point98_28 (extend point98_29 (extend point98_30 (extend point98_31 (extend point98_32 (extend point98_33 (extend point98_34 (extend point98_35 (extend point98_36 (extend point98_37 (extend point98_38 (extend point98_39 (extend point98_40 (extend point98_41 (extend point98_42 (extend point98_43 (extend point98_44 (extend point98_45 (extend point98_46 (extend point98_47 (extend point98_48 (extend point98_49 (extend point98_50 (extend point98_51 (extend point98_52 (extend point98_53 (extend point98_54 (extend point98_55 (extend point98_56 (extend point98_57 (extend point98_58 (extend point98_59 (extend point98_60 (extend point98_61 (extend point98_62 (extend point98_63 (extend point98_64 (extend point98_65 (extend point98_66 (extend point98_67 (extend point98_68 (extend point98_69 (extend point98_70 (extend point98_71 (extend point98_72 (extend point98_73 bottom)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Wits.Gaussian.V14.P1B94.Debit
end

/-! ### BWCharges99 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled99_25 : Wide.settled 25 99 (Weighted.first 25 99) (Weighted.second 25 99) (dCode 99) (RangePrice.mark 25 99) 405075 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_26 : Wide.settled 26 99 (Weighted.first 26 99) (Weighted.second 26 99) (dCode 99) (RangePrice.mark 26 99) 407013 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_27 : Wide.settled 27 99 (Weighted.first 27 99) (Weighted.second 27 99) (dCode 99) (RangePrice.mark 27 99) 408830 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_28 : Wide.settled 28 99 (Weighted.first 28 99) (Weighted.second 28 99) (dCode 99) (RangePrice.mark 28 99) 410802 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_29 : Wide.settled 29 99 (Weighted.first 29 99) (Weighted.second 29 99) (dCode 99) (RangePrice.mark 29 99) 412651 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_30 : Wide.settled 30 99 (Weighted.first 30 99) (Weighted.second 30 99) (dCode 99) (RangePrice.mark 30 99) 414656 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_31 : Wide.settled 31 99 (Weighted.first 31 99) (Weighted.second 31 99) (dCode 99) (RangePrice.mark 31 99) 416535 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_32 : Wide.settled 32 99 (Weighted.first 32 99) (Weighted.second 32 99) (dCode 99) (RangePrice.mark 32 99) 418571 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_33 : Wide.settled 33 99 (Weighted.first 33 99) (Weighted.second 33 99) (dCode 99) (RangePrice.mark 33 99) 420479 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_34 : Wide.settled 34 99 (Weighted.first 34 99) (Weighted.second 34 99) (dCode 99) (RangePrice.mark 34 99) 422546 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_35 : Wide.settled 35 99 (Weighted.first 35 99) (Weighted.second 35 99) (dCode 99) (RangePrice.mark 35 99) 424481 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_36 : Wide.settled 36 99 (Weighted.first 36 99) (Weighted.second 36 99) (dCode 99) (RangePrice.mark 36 99) 426575 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_37 : Wide.settled 37 99 (Weighted.first 37 99) (Weighted.second 37 99) (dCode 99) (RangePrice.mark 37 99) 428537 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_38 : Wide.settled 38 99 (Weighted.first 38 99) (Weighted.second 38 99) (dCode 99) (RangePrice.mark 38 99) 430659 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_39 : Wide.settled 39 99 (Weighted.first 39 99) (Weighted.second 39 99) (dCode 99) (RangePrice.mark 39 99) 432645 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_40 : Wide.settled 40 99 (Weighted.first 40 99) (Weighted.second 40 99) (dCode 99) (RangePrice.mark 40 99) 434793 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_41 : Wide.settled 41 99 (Weighted.first 41 99) (Weighted.second 41 99) (dCode 99) (RangePrice.mark 41 99) 436802 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_42 : Wide.settled 42 99 (Weighted.first 42 99) (Weighted.second 42 99) (dCode 99) (RangePrice.mark 42 99) 438956 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_43 : Wide.settled 43 99 (Weighted.first 43 99) (Weighted.second 43 99) (dCode 99) (RangePrice.mark 43 99) 440988 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_44 : Wide.settled 44 99 (Weighted.first 44 99) (Weighted.second 44 99) (dCode 99) (RangePrice.mark 44 99) 443185 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_45 : Wide.settled 45 99 (Weighted.first 45 99) (Weighted.second 45 99) (dCode 99) (RangePrice.mark 45 99) 445239 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_46 : Wide.settled 46 99 (Weighted.first 46 99) (Weighted.second 46 99) (dCode 99) (RangePrice.mark 46 99) 447459 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_47 : Wide.settled 47 99 (Weighted.first 47 99) (Weighted.second 47 99) (dCode 99) (RangePrice.mark 47 99) 449533 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_48 : Wide.settled 48 99 (Weighted.first 48 99) (Weighted.second 48 99) (dCode 99) (RangePrice.mark 48 99) 451775 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_49 : Wide.settled 49 99 (Weighted.first 49 99) (Weighted.second 49 99) (dCode 99) (RangePrice.mark 49 99) 453869 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_50 : Wide.settled 50 99 (Weighted.first 50 99) (Weighted.second 50 99) (dCode 99) (RangePrice.mark 50 99) 456133 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_51 : Wide.settled 51 99 (Weighted.first 51 99) (Weighted.second 51 99) (dCode 99) (RangePrice.mark 51 99) 458245 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_52 : Wide.settled 52 99 (Weighted.first 52 99) (Weighted.second 52 99) (dCode 99) (RangePrice.mark 52 99) 460529 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_53 : Wide.settled 53 99 (Weighted.first 53 99) (Weighted.second 53 99) (dCode 99) (RangePrice.mark 53 99) 462660 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_54 : Wide.settled 54 99 (Weighted.first 54 99) (Weighted.second 54 99) (dCode 99) (RangePrice.mark 54 99) 464964 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_55 : Wide.settled 55 99 (Weighted.first 55 99) (Weighted.second 55 99) (dCode 99) (RangePrice.mark 55 99) 467111 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_56 : Wide.settled 56 99 (Weighted.first 56 99) (Weighted.second 56 99) (dCode 99) (RangePrice.mark 56 99) 469434 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_57 : Wide.settled 57 99 (Weighted.first 57 99) (Weighted.second 57 99) (dCode 99) (RangePrice.mark 57 99) 471598 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_58 : Wide.settled 58 99 (Weighted.first 58 99) (Weighted.second 58 99) (dCode 99) (RangePrice.mark 58 99) 473918 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_59 : Wide.settled 59 99 (Weighted.first 59 99) (Weighted.second 59 99) (dCode 99) (RangePrice.mark 59 99) 476097 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_60 : Wide.settled 60 99 (Weighted.first 60 99) (Weighted.second 60 99) (dCode 99) (RangePrice.mark 60 99) 478456 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_61 : Wide.settled 61 99 (Weighted.first 61 99) (Weighted.second 61 99) (dCode 99) (RangePrice.mark 61 99) 480651 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_62 : Wide.settled 62 99 (Weighted.first 62 99) (Weighted.second 62 99) (dCode 99) (RangePrice.mark 62 99) 483027 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_63 : Wide.settled 63 99 (Weighted.first 63 99) (Weighted.second 63 99) (dCode 99) (RangePrice.mark 63 99) 485237 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_64 : Wide.settled 64 99 (Weighted.first 64 99) (Weighted.second 64 99) (dCode 99) (RangePrice.mark 64 99) 487630 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_65 : Wide.settled 65 99 (Weighted.first 65 99) (Weighted.second 65 99) (dCode 99) (RangePrice.mark 65 99) 489854 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_66 : Wide.settled 66 99 (Weighted.first 66 99) (Weighted.second 66 99) (dCode 99) (RangePrice.mark 66 99) 492263 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_67 : Wide.settled 67 99 (Weighted.first 67 99) (Weighted.second 67 99) (dCode 99) (RangePrice.mark 67 99) 494500 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_68 : Wide.settled 68 99 (Weighted.first 68 99) (Weighted.second 68 99) (dCode 99) (RangePrice.mark 68 99) 496901 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_69 : Wide.settled 69 99 (Weighted.first 69 99) (Weighted.second 69 99) (dCode 99) (RangePrice.mark 69 99) 499128 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_70 : Wide.settled 70 99 (Weighted.first 70 99) (Weighted.second 70 99) (dCode 99) (RangePrice.mark 70 99) 501545 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_71 : Wide.settled 71 99 (Weighted.first 71 99) (Weighted.second 71 99) (dCode 99) (RangePrice.mark 71 99) 503784 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_72 : Wide.settled 72 99 (Weighted.first 72 99) (Weighted.second 72 99) (dCode 99) (RangePrice.mark 72 99) 506215 := BW.Debit.settled_of (by decide +kernel)
theorem settled99_73 : Wide.settled 73 99 (Weighted.first 73 99) (Weighted.second 73 99) (dCode 99) (RangePrice.mark 73 99) 508490 := BW.Debit.settled_of (by decide +kernel)
open Wits.Gaussian.V14.P1B94.Isolated.B98
theorem point99_25 : Point 25 99 (bill 25 99) := Or.inl ⟨by decide +kernel,settled99_25⟩
theorem point99_26 : Point 26 99 (bill 26 99) := Or.inl ⟨by decide +kernel,settled99_26⟩
theorem point99_27 : Point 27 99 (bill 27 99) := Or.inl ⟨by decide +kernel,settled99_27⟩
theorem point99_28 : Point 28 99 (bill 28 99) := Or.inl ⟨by decide +kernel,settled99_28⟩
theorem point99_29 : Point 29 99 (bill 29 99) := Or.inl ⟨by decide +kernel,settled99_29⟩
theorem point99_30 : Point 30 99 (bill 30 99) := Or.inl ⟨by decide +kernel,settled99_30⟩
theorem point99_31 : Point 31 99 (bill 31 99) := Or.inl ⟨by decide +kernel,settled99_31⟩
theorem point99_32 : Point 32 99 (bill 32 99) := Or.inl ⟨by decide +kernel,settled99_32⟩
theorem point99_33 : Point 33 99 (bill 33 99) := Or.inl ⟨by decide +kernel,settled99_33⟩
theorem point99_34 : Point 34 99 (bill 34 99) := Or.inl ⟨by decide +kernel,settled99_34⟩
theorem point99_35 : Point 35 99 (bill 35 99) := Or.inl ⟨by decide +kernel,settled99_35⟩
theorem point99_36 : Point 36 99 (bill 36 99) := Or.inl ⟨by decide +kernel,settled99_36⟩
theorem point99_37 : Point 37 99 (bill 37 99) := Or.inl ⟨by decide +kernel,settled99_37⟩
theorem point99_38 : Point 38 99 (bill 38 99) := Or.inl ⟨by decide +kernel,settled99_38⟩
theorem point99_39 : Point 39 99 (bill 39 99) := Or.inl ⟨by decide +kernel,settled99_39⟩
theorem point99_40 : Point 40 99 (bill 40 99) := Or.inl ⟨by decide +kernel,settled99_40⟩
theorem point99_41 : Point 41 99 (bill 41 99) := Or.inl ⟨by decide +kernel,settled99_41⟩
theorem point99_42 : Point 42 99 (bill 42 99) := Or.inl ⟨by decide +kernel,settled99_42⟩
theorem point99_43 : Point 43 99 (bill 43 99) := Or.inl ⟨by decide +kernel,settled99_43⟩
theorem point99_44 : Point 44 99 (bill 44 99) := Or.inl ⟨by decide +kernel,settled99_44⟩
theorem point99_45 : Point 45 99 (bill 45 99) := Or.inl ⟨by decide +kernel,settled99_45⟩
theorem point99_46 : Point 46 99 (bill 46 99) := Or.inl ⟨by decide +kernel,settled99_46⟩
theorem point99_47 : Point 47 99 (bill 47 99) := Or.inl ⟨by decide +kernel,settled99_47⟩
theorem point99_48 : Point 48 99 (bill 48 99) := Or.inl ⟨by decide +kernel,settled99_48⟩
theorem point99_49 : Point 49 99 (bill 49 99) := Or.inl ⟨by decide +kernel,settled99_49⟩
theorem point99_50 : Point 50 99 (bill 50 99) := Or.inl ⟨by decide +kernel,settled99_50⟩
theorem point99_51 : Point 51 99 (bill 51 99) := Or.inl ⟨by decide +kernel,settled99_51⟩
theorem point99_52 : Point 52 99 (bill 52 99) := Or.inl ⟨by decide +kernel,settled99_52⟩
theorem point99_53 : Point 53 99 (bill 53 99) := Or.inl ⟨by decide +kernel,settled99_53⟩
theorem point99_54 : Point 54 99 (bill 54 99) := Or.inl ⟨by decide +kernel,settled99_54⟩
theorem point99_55 : Point 55 99 (bill 55 99) := Or.inl ⟨by decide +kernel,settled99_55⟩
theorem point99_56 : Point 56 99 (bill 56 99) := Or.inl ⟨by decide +kernel,settled99_56⟩
theorem point99_57 : Point 57 99 (bill 57 99) := Or.inl ⟨by decide +kernel,settled99_57⟩
theorem point99_58 : Point 58 99 (bill 58 99) := Or.inl ⟨by decide +kernel,settled99_58⟩
theorem point99_59 : Point 59 99 (bill 59 99) := Or.inl ⟨by decide +kernel,settled99_59⟩
theorem point99_60 : Point 60 99 (bill 60 99) := Or.inl ⟨by decide +kernel,settled99_60⟩
theorem point99_61 : Point 61 99 (bill 61 99) := Or.inl ⟨by decide +kernel,settled99_61⟩
theorem point99_62 : Point 62 99 (bill 62 99) := Or.inl ⟨by decide +kernel,settled99_62⟩
theorem point99_63 : Point 63 99 (bill 63 99) := Or.inl ⟨by decide +kernel,settled99_63⟩
theorem point99_64 : Point 64 99 (bill 64 99) := Or.inl ⟨by decide +kernel,settled99_64⟩
theorem point99_65 : Point 65 99 (bill 65 99) := Or.inl ⟨by decide +kernel,settled99_65⟩
theorem point99_66 : Point 66 99 (bill 66 99) := Or.inl ⟨by decide +kernel,settled99_66⟩
theorem point99_67 : Point 67 99 (bill 67 99) := Or.inl ⟨by decide +kernel,settled99_67⟩
theorem point99_68 : Point 68 99 (bill 68 99) := Or.inl ⟨by decide +kernel,settled99_68⟩
theorem point99_69 : Point 69 99 (bill 69 99) := Or.inl ⟨by decide +kernel,settled99_69⟩
theorem point99_70 : Point 70 99 (bill 70 99) := Or.inl ⟨by decide +kernel,settled99_70⟩
theorem point99_71 : Point 71 99 (bill 71 99) := Or.inl ⟨by decide +kernel,settled99_71⟩
theorem point99_72 : Point 72 99 (bill 72 99) := Or.inl ⟨by decide +kernel,settled99_72⟩
theorem point99_73 : Point 73 99 (bill 73 99) := Or.inl ⟨by decide +kernel,settled99_73⟩
theorem charges99 : ∀ i, i < 74 → A.floorIndex 99 ≤ i → Point i 99 (bill i 99) :=
  extend (p:=fun i => Point i 99 (bill i 99)) (n:=25) point99_25 (extend point99_26 (extend point99_27 (extend point99_28 (extend point99_29 (extend point99_30 (extend point99_31 (extend point99_32 (extend point99_33 (extend point99_34 (extend point99_35 (extend point99_36 (extend point99_37 (extend point99_38 (extend point99_39 (extend point99_40 (extend point99_41 (extend point99_42 (extend point99_43 (extend point99_44 (extend point99_45 (extend point99_46 (extend point99_47 (extend point99_48 (extend point99_49 (extend point99_50 (extend point99_51 (extend point99_52 (extend point99_53 (extend point99_54 (extend point99_55 (extend point99_56 (extend point99_57 (extend point99_58 (extend point99_59 (extend point99_60 (extend point99_61 (extend point99_62 (extend point99_63 (extend point99_64 (extend point99_65 (extend point99_66 (extend point99_67 (extend point99_68 (extend point99_69 (extend point99_70 (extend point99_71 (extend point99_72 (extend point99_73 bottom))))))))))))))))))))))))))))))))))))))))))))))))
end Wits.Gaussian.V14.P1B94.Debit
end
