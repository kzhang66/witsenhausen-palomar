/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.P94Point
public import WitsBenchmark.BWDebitB
public import WitsBenchmark.P94Sheet86_M

@[expose] public section

/-! ### BWCharges90 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled90_40 : Wide.settled 40 90 (Weighted.first 40 90) (Weighted.second 40 90) (dCode 90) (RangePrice.mark 40 90) 467364 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_41 : Wide.settled 41 90 (Weighted.first 41 90) (Weighted.second 41 90) (dCode 90) (RangePrice.mark 41 90) 469531 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_42 : Wide.settled 42 90 (Weighted.first 42 90) (Weighted.second 42 90) (dCode 90) (RangePrice.mark 42 90) 471870 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_43 : Wide.settled 43 90 (Weighted.first 43 90) (Weighted.second 43 90) (dCode 90) (RangePrice.mark 43 90) 474058 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_44 : Wide.settled 44 90 (Weighted.first 44 90) (Weighted.second 44 90) (dCode 90) (RangePrice.mark 44 90) 476420 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_45 : Wide.settled 45 90 (Weighted.first 45 90) (Weighted.second 45 90) (dCode 90) (RangePrice.mark 45 90) 478628 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_46 : Wide.settled 46 90 (Weighted.first 46 90) (Weighted.second 46 90) (dCode 90) (RangePrice.mark 46 90) 481011 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_47 : Wide.settled 47 90 (Weighted.first 47 90) (Weighted.second 47 90) (dCode 90) (RangePrice.mark 47 90) 483238 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_48 : Wide.settled 48 90 (Weighted.first 48 90) (Weighted.second 48 90) (dCode 90) (RangePrice.mark 48 90) 485642 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_49 : Wide.settled 49 90 (Weighted.first 49 90) (Weighted.second 49 90) (dCode 90) (RangePrice.mark 49 90) 487888 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_50 : Wide.settled 50 90 (Weighted.first 50 90) (Weighted.second 50 90) (dCode 90) (RangePrice.mark 50 90) 490290 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_51 : Wide.settled 51 90 (Weighted.first 51 90) (Weighted.second 51 90) (dCode 90) (RangePrice.mark 51 90) 492552 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_52 : Wide.settled 52 90 (Weighted.first 52 90) (Weighted.second 52 90) (dCode 90) (RangePrice.mark 52 90) 494995 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_53 : Wide.settled 53 90 (Weighted.first 53 90) (Weighted.second 53 90) (dCode 90) (RangePrice.mark 53 90) 497274 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_54 : Wide.settled 54 90 (Weighted.first 54 90) (Weighted.second 54 90) (dCode 90) (RangePrice.mark 54 90) 499735 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_55 : Wide.settled 55 90 (Weighted.first 55 90) (Weighted.second 55 90) (dCode 90) (RangePrice.mark 55 90) 502029 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_56 : Wide.settled 56 90 (Weighted.first 56 90) (Weighted.second 56 90) (dCode 90) (RangePrice.mark 56 90) 504508 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_57 : Wide.settled 57 90 (Weighted.first 57 90) (Weighted.second 57 90) (dCode 90) (RangePrice.mark 57 90) 506818 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_58 : Wide.settled 58 90 (Weighted.first 58 90) (Weighted.second 58 90) (dCode 90) (RangePrice.mark 58 90) 509313 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_59 : Wide.settled 59 90 (Weighted.first 59 90) (Weighted.second 59 90) (dCode 90) (RangePrice.mark 59 90) 511637 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_60 : Wide.settled 60 90 (Weighted.first 60 90) (Weighted.second 60 90) (dCode 90) (RangePrice.mark 60 90) 514149 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_61 : Wide.settled 61 90 (Weighted.first 61 90) (Weighted.second 61 90) (dCode 90) (RangePrice.mark 61 90) 516487 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_62 : Wide.settled 62 90 (Weighted.first 62 90) (Weighted.second 62 90) (dCode 90) (RangePrice.mark 62 90) 519015 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_63 : Wide.settled 63 90 (Weighted.first 63 90) (Weighted.second 63 90) (dCode 90) (RangePrice.mark 63 90) 521365 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_64 : Wide.settled 64 90 (Weighted.first 64 90) (Weighted.second 64 90) (dCode 90) (RangePrice.mark 64 90) 523884 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_65 : Wide.settled 65 90 (Weighted.first 65 90) (Weighted.second 65 90) (dCode 90) (RangePrice.mark 65 90) 526247 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_66 : Wide.settled 66 90 (Weighted.first 66 90) (Weighted.second 66 90) (dCode 90) (RangePrice.mark 66 90) 528804 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_67 : Wide.settled 67 90 (Weighted.first 67 90) (Weighted.second 67 90) (dCode 90) (RangePrice.mark 67 90) 531180 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_68 : Wide.settled 68 90 (Weighted.first 68 90) (Weighted.second 68 90) (dCode 90) (RangePrice.mark 68 90) 533751 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_69 : Wide.settled 69 90 (Weighted.first 69 90) (Weighted.second 69 90) (dCode 90) (RangePrice.mark 69 90) 536138 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_70 : Wide.settled 70 90 (Weighted.first 70 90) (Weighted.second 70 90) (dCode 90) (RangePrice.mark 70 90) 538723 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_71 : Wide.settled 71 90 (Weighted.first 71 90) (Weighted.second 71 90) (dCode 90) (RangePrice.mark 71 90) 541121 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_72 : Wide.settled 72 90 (Weighted.first 72 90) (Weighted.second 72 90) (dCode 90) (RangePrice.mark 72 90) 543720 := BW.Debit.settled_of (by decide +kernel)
theorem settled90_73 : Wide.settled 73 90 (Weighted.first 73 90) (Weighted.second 73 90) (dCode 90) (RangePrice.mark 73 90) 546129 := BW.Debit.settled_of (by decide +kernel)
open Wits.Gaussian.V14.P1B94.Isolated.B90
theorem point90_40 : Point 40 90 (bill 40 90) := Or.inl ⟨by decide +kernel,settled90_40⟩
theorem point90_41 : Point 41 90 (bill 41 90) := Or.inl ⟨by decide +kernel,settled90_41⟩
theorem point90_42 : Point 42 90 (bill 42 90) := Or.inl ⟨by decide +kernel,settled90_42⟩
theorem point90_43 : Point 43 90 (bill 43 90) := Or.inl ⟨by decide +kernel,settled90_43⟩
theorem point90_44 : Point 44 90 (bill 44 90) := Or.inl ⟨by decide +kernel,settled90_44⟩
theorem point90_45 : Point 45 90 (bill 45 90) := Or.inl ⟨by decide +kernel,settled90_45⟩
theorem point90_46 : Point 46 90 (bill 46 90) := Or.inl ⟨by decide +kernel,settled90_46⟩
theorem point90_47 : Point 47 90 (bill 47 90) := Or.inl ⟨by decide +kernel,settled90_47⟩
theorem point90_48 : Point 48 90 (bill 48 90) := Or.inl ⟨by decide +kernel,settled90_48⟩
theorem point90_49 : Point 49 90 (bill 49 90) := Or.inl ⟨by decide +kernel,settled90_49⟩
theorem point90_50 : Point 50 90 (bill 50 90) := Or.inl ⟨by decide +kernel,settled90_50⟩
theorem point90_51 : Point 51 90 (bill 51 90) := Or.inl ⟨by decide +kernel,settled90_51⟩
theorem point90_52 : Point 52 90 (bill 52 90) := Or.inl ⟨by decide +kernel,settled90_52⟩
theorem point90_53 : Point 53 90 (bill 53 90) := Or.inl ⟨by decide +kernel,settled90_53⟩
theorem point90_54 : Point 54 90 (bill 54 90) := Or.inl ⟨by decide +kernel,settled90_54⟩
theorem point90_55 : Point 55 90 (bill 55 90) := Or.inl ⟨by decide +kernel,settled90_55⟩
theorem point90_56 : Point 56 90 (bill 56 90) := Or.inl ⟨by decide +kernel,settled90_56⟩
theorem point90_57 : Point 57 90 (bill 57 90) := Or.inl ⟨by decide +kernel,settled90_57⟩
theorem point90_58 : Point 58 90 (bill 58 90) := Or.inl ⟨by decide +kernel,settled90_58⟩
theorem point90_59 : Point 59 90 (bill 59 90) := Or.inl ⟨by decide +kernel,settled90_59⟩
theorem point90_60 : Point 60 90 (bill 60 90) := Or.inl ⟨by decide +kernel,settled90_60⟩
theorem point90_61 : Point 61 90 (bill 61 90) := Or.inl ⟨by decide +kernel,settled90_61⟩
theorem point90_62 : Point 62 90 (bill 62 90) := Or.inl ⟨by decide +kernel,settled90_62⟩
theorem point90_63 : Point 63 90 (bill 63 90) := Or.inl ⟨by decide +kernel,settled90_63⟩
theorem point90_64 : Point 64 90 (bill 64 90) := Or.inl ⟨by decide +kernel,settled90_64⟩
theorem point90_65 : Point 65 90 (bill 65 90) := Or.inl ⟨by decide +kernel,settled90_65⟩
theorem point90_66 : Point 66 90 (bill 66 90) := Or.inl ⟨by decide +kernel,settled90_66⟩
theorem point90_67 : Point 67 90 (bill 67 90) := Or.inl ⟨by decide +kernel,settled90_67⟩
theorem point90_68 : Point 68 90 (bill 68 90) := Or.inl ⟨by decide +kernel,settled90_68⟩
theorem point90_69 : Point 69 90 (bill 69 90) := Or.inl ⟨by decide +kernel,settled90_69⟩
theorem point90_70 : Point 70 90 (bill 70 90) := Or.inl ⟨by decide +kernel,settled90_70⟩
theorem point90_71 : Point 71 90 (bill 71 90) := Or.inl ⟨by decide +kernel,settled90_71⟩
theorem point90_72 : Point 72 90 (bill 72 90) := Or.inl ⟨by decide +kernel,settled90_72⟩
theorem point90_73 : Point 73 90 (bill 73 90) := Or.inl ⟨by decide +kernel,settled90_73⟩
theorem charges90 : ∀ i, i < 74 → A.floorIndex 90 ≤ i → Point i 90 (bill i 90) :=
  extend (p:=fun i => Point i 90 (bill i 90)) (n:=40) point90_40 (extend point90_41 (extend point90_42 (extend point90_43 (extend point90_44 (extend point90_45 (extend point90_46 (extend point90_47 (extend point90_48 (extend point90_49 (extend point90_50 (extend point90_51 (extend point90_52 (extend point90_53 (extend point90_54 (extend point90_55 (extend point90_56 (extend point90_57 (extend point90_58 (extend point90_59 (extend point90_60 (extend point90_61 (extend point90_62 (extend point90_63 (extend point90_64 (extend point90_65 (extend point90_66 (extend point90_67 (extend point90_68 (extend point90_69 (extend point90_70 (extend point90_71 (extend point90_72 (extend point90_73 bottom)))))))))))))))))))))))))))))))))
end Wits.Gaussian.V14.P1B94.Debit
end

/-! ### BWCharges91 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled91_25 : Wide.settled 25 91 (Weighted.first 25 91) (Weighted.second 25 91) (dCode 91) (RangePrice.mark 25 91) 431730 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_26 : Wide.settled 26 91 (Weighted.first 26 91) (Weighted.second 26 91) (dCode 91) (RangePrice.mark 26 91) 433825 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_27 : Wide.settled 27 91 (Weighted.first 27 91) (Weighted.second 27 91) (dCode 91) (RangePrice.mark 27 91) 435789 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_28 : Wide.settled 28 91 (Weighted.first 28 91) (Weighted.second 28 91) (dCode 91) (RangePrice.mark 28 91) 437917 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_29 : Wide.settled 29 91 (Weighted.first 29 91) (Weighted.second 29 91) (dCode 91) (RangePrice.mark 29 91) 439913 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_30 : Wide.settled 30 91 (Weighted.first 30 91) (Weighted.second 30 91) (dCode 91) (RangePrice.mark 30 91) 442073 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_31 : Wide.settled 31 91 (Weighted.first 31 91) (Weighted.second 31 91) (dCode 91) (RangePrice.mark 31 91) 444097 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_32 : Wide.settled 32 91 (Weighted.first 32 91) (Weighted.second 32 91) (dCode 91) (RangePrice.mark 32 91) 446287 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_33 : Wide.settled 33 91 (Weighted.first 33 91) (Weighted.second 33 91) (dCode 91) (RangePrice.mark 33 91) 448339 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_34 : Wide.settled 34 91 (Weighted.first 34 91) (Weighted.second 34 91) (dCode 91) (RangePrice.mark 34 91) 450558 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_35 : Wide.settled 35 91 (Weighted.first 35 91) (Weighted.second 35 91) (dCode 91) (RangePrice.mark 35 91) 452636 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_36 : Wide.settled 36 91 (Weighted.first 36 91) (Weighted.second 36 91) (dCode 91) (RangePrice.mark 36 91) 454883 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_37 : Wide.settled 37 91 (Weighted.first 37 91) (Weighted.second 37 91) (dCode 91) (RangePrice.mark 37 91) 456986 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_38 : Wide.settled 38 91 (Weighted.first 38 91) (Weighted.second 38 91) (dCode 91) (RangePrice.mark 38 91) 459258 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_39 : Wide.settled 39 91 (Weighted.first 39 91) (Weighted.second 39 91) (dCode 91) (RangePrice.mark 39 91) 461365 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_40 : Wide.settled 40 91 (Weighted.first 40 91) (Weighted.second 40 91) (dCode 91) (RangePrice.mark 40 91) 463662 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_41 : Wide.settled 41 91 (Weighted.first 41 91) (Weighted.second 41 91) (dCode 91) (RangePrice.mark 41 91) 465811 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_42 : Wide.settled 42 91 (Weighted.first 42 91) (Weighted.second 42 91) (dCode 91) (RangePrice.mark 42 91) 468132 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_43 : Wide.settled 43 91 (Weighted.first 43 91) (Weighted.second 43 91) (dCode 91) (RangePrice.mark 43 91) 470302 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_44 : Wide.settled 44 91 (Weighted.first 44 91) (Weighted.second 44 91) (dCode 91) (RangePrice.mark 44 91) 472646 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_45 : Wide.settled 45 91 (Weighted.first 45 91) (Weighted.second 45 91) (dCode 91) (RangePrice.mark 45 91) 474836 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_46 : Wide.settled 46 91 (Weighted.first 46 91) (Weighted.second 46 91) (dCode 91) (RangePrice.mark 46 91) 477202 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_47 : Wide.settled 47 91 (Weighted.first 47 91) (Weighted.second 47 91) (dCode 91) (RangePrice.mark 47 91) 479412 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_48 : Wide.settled 48 91 (Weighted.first 48 91) (Weighted.second 48 91) (dCode 91) (RangePrice.mark 48 91) 481798 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_49 : Wide.settled 49 91 (Weighted.first 49 91) (Weighted.second 49 91) (dCode 91) (RangePrice.mark 49 91) 484026 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_50 : Wide.settled 50 91 (Weighted.first 50 91) (Weighted.second 50 91) (dCode 91) (RangePrice.mark 50 91) 486432 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_51 : Wide.settled 51 91 (Weighted.first 51 91) (Weighted.second 51 91) (dCode 91) (RangePrice.mark 51 91) 488678 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_52 : Wide.settled 52 91 (Weighted.first 52 91) (Weighted.second 52 91) (dCode 91) (RangePrice.mark 52 91) 491103 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_53 : Wide.settled 53 91 (Weighted.first 53 91) (Weighted.second 53 91) (dCode 91) (RangePrice.mark 53 91) 493366 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_54 : Wide.settled 54 91 (Weighted.first 54 91) (Weighted.second 54 91) (dCode 91) (RangePrice.mark 54 91) 495787 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_55 : Wide.settled 55 91 (Weighted.first 55 91) (Weighted.second 55 91) (dCode 91) (RangePrice.mark 55 91) 498065 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_56 : Wide.settled 56 91 (Weighted.first 56 91) (Weighted.second 56 91) (dCode 91) (RangePrice.mark 56 91) 500526 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_57 : Wide.settled 57 91 (Weighted.first 57 91) (Weighted.second 57 91) (dCode 91) (RangePrice.mark 57 91) 502820 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_58 : Wide.settled 58 91 (Weighted.first 58 91) (Weighted.second 58 91) (dCode 91) (RangePrice.mark 58 91) 505298 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_59 : Wide.settled 59 91 (Weighted.first 59 91) (Weighted.second 59 91) (dCode 91) (RangePrice.mark 59 91) 507606 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_60 : Wide.settled 60 91 (Weighted.first 60 91) (Weighted.second 60 91) (dCode 91) (RangePrice.mark 60 91) 510101 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_61 : Wide.settled 61 91 (Weighted.first 61 91) (Weighted.second 61 91) (dCode 91) (RangePrice.mark 61 91) 512422 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_62 : Wide.settled 62 91 (Weighted.first 62 91) (Weighted.second 62 91) (dCode 91) (RangePrice.mark 62 91) 514933 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_63 : Wide.settled 63 91 (Weighted.first 63 91) (Weighted.second 63 91) (dCode 91) (RangePrice.mark 63 91) 517268 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_64 : Wide.settled 64 91 (Weighted.first 64 91) (Weighted.second 64 91) (dCode 91) (RangePrice.mark 64 91) 519794 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_65 : Wide.settled 65 91 (Weighted.first 65 91) (Weighted.second 65 91) (dCode 91) (RangePrice.mark 65 91) 522142 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_66 : Wide.settled 66 91 (Weighted.first 66 91) (Weighted.second 66 91) (dCode 91) (RangePrice.mark 66 91) 524683 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_67 : Wide.settled 67 91 (Weighted.first 67 91) (Weighted.second 67 91) (dCode 91) (RangePrice.mark 67 91) 527043 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_68 : Wide.settled 68 91 (Weighted.first 68 91) (Weighted.second 68 91) (dCode 91) (RangePrice.mark 68 91) 529573 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_69 : Wide.settled 69 91 (Weighted.first 69 91) (Weighted.second 69 91) (dCode 91) (RangePrice.mark 69 91) 531945 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_70 : Wide.settled 70 91 (Weighted.first 70 91) (Weighted.second 70 91) (dCode 91) (RangePrice.mark 70 91) 534514 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_71 : Wide.settled 71 91 (Weighted.first 71 91) (Weighted.second 71 91) (dCode 91) (RangePrice.mark 71 91) 536897 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_72 : Wide.settled 72 91 (Weighted.first 72 91) (Weighted.second 72 91) (dCode 91) (RangePrice.mark 72 91) 539480 := BW.Debit.settled_of (by decide +kernel)
theorem settled91_73 : Wide.settled 73 91 (Weighted.first 73 91) (Weighted.second 73 91) (dCode 91) (RangePrice.mark 73 91) 541874 := BW.Debit.settled_of (by decide +kernel)
open Wits.Gaussian.V14.P1B94.Isolated.B90
theorem point91_25 : Point 25 91 (bill 25 91) := Or.inl ⟨by decide +kernel,settled91_25⟩
theorem point91_26 : Point 26 91 (bill 26 91) := Or.inl ⟨by decide +kernel,settled91_26⟩
theorem point91_27 : Point 27 91 (bill 27 91) := Or.inl ⟨by decide +kernel,settled91_27⟩
theorem point91_28 : Point 28 91 (bill 28 91) := Or.inl ⟨by decide +kernel,settled91_28⟩
theorem point91_29 : Point 29 91 (bill 29 91) := Or.inl ⟨by decide +kernel,settled91_29⟩
theorem point91_30 : Point 30 91 (bill 30 91) := Or.inl ⟨by decide +kernel,settled91_30⟩
theorem point91_31 : Point 31 91 (bill 31 91) := Or.inl ⟨by decide +kernel,settled91_31⟩
theorem point91_32 : Point 32 91 (bill 32 91) := Or.inl ⟨by decide +kernel,settled91_32⟩
theorem point91_33 : Point 33 91 (bill 33 91) := Or.inl ⟨by decide +kernel,settled91_33⟩
theorem point91_34 : Point 34 91 (bill 34 91) := Or.inl ⟨by decide +kernel,settled91_34⟩
theorem point91_35 : Point 35 91 (bill 35 91) := Or.inl ⟨by decide +kernel,settled91_35⟩
theorem point91_36 : Point 36 91 (bill 36 91) := Or.inl ⟨by decide +kernel,settled91_36⟩
theorem point91_37 : Point 37 91 (bill 37 91) := Or.inl ⟨by decide +kernel,settled91_37⟩
theorem point91_38 : Point 38 91 (bill 38 91) := Or.inl ⟨by decide +kernel,settled91_38⟩
theorem point91_39 : Point 39 91 (bill 39 91) := Or.inl ⟨by decide +kernel,settled91_39⟩
theorem point91_40 : Point 40 91 (bill 40 91) := Or.inl ⟨by decide +kernel,settled91_40⟩
theorem point91_41 : Point 41 91 (bill 41 91) := Or.inl ⟨by decide +kernel,settled91_41⟩
theorem point91_42 : Point 42 91 (bill 42 91) := Or.inl ⟨by decide +kernel,settled91_42⟩
theorem point91_43 : Point 43 91 (bill 43 91) := Or.inl ⟨by decide +kernel,settled91_43⟩
theorem point91_44 : Point 44 91 (bill 44 91) := Or.inl ⟨by decide +kernel,settled91_44⟩
theorem point91_45 : Point 45 91 (bill 45 91) := Or.inl ⟨by decide +kernel,settled91_45⟩
theorem point91_46 : Point 46 91 (bill 46 91) := Or.inl ⟨by decide +kernel,settled91_46⟩
theorem point91_47 : Point 47 91 (bill 47 91) := Or.inl ⟨by decide +kernel,settled91_47⟩
theorem point91_48 : Point 48 91 (bill 48 91) := Or.inl ⟨by decide +kernel,settled91_48⟩
theorem point91_49 : Point 49 91 (bill 49 91) := Or.inl ⟨by decide +kernel,settled91_49⟩
theorem point91_50 : Point 50 91 (bill 50 91) := Or.inl ⟨by decide +kernel,settled91_50⟩
theorem point91_51 : Point 51 91 (bill 51 91) := Or.inl ⟨by decide +kernel,settled91_51⟩
theorem point91_52 : Point 52 91 (bill 52 91) := Or.inl ⟨by decide +kernel,settled91_52⟩
theorem point91_53 : Point 53 91 (bill 53 91) := Or.inl ⟨by decide +kernel,settled91_53⟩
theorem point91_54 : Point 54 91 (bill 54 91) := Or.inl ⟨by decide +kernel,settled91_54⟩
theorem point91_55 : Point 55 91 (bill 55 91) := Or.inl ⟨by decide +kernel,settled91_55⟩
theorem point91_56 : Point 56 91 (bill 56 91) := Or.inl ⟨by decide +kernel,settled91_56⟩
theorem point91_57 : Point 57 91 (bill 57 91) := Or.inl ⟨by decide +kernel,settled91_57⟩
theorem point91_58 : Point 58 91 (bill 58 91) := Or.inl ⟨by decide +kernel,settled91_58⟩
theorem point91_59 : Point 59 91 (bill 59 91) := Or.inl ⟨by decide +kernel,settled91_59⟩
theorem point91_60 : Point 60 91 (bill 60 91) := Or.inl ⟨by decide +kernel,settled91_60⟩
theorem point91_61 : Point 61 91 (bill 61 91) := Or.inl ⟨by decide +kernel,settled91_61⟩
theorem point91_62 : Point 62 91 (bill 62 91) := Or.inl ⟨by decide +kernel,settled91_62⟩
theorem point91_63 : Point 63 91 (bill 63 91) := Or.inl ⟨by decide +kernel,settled91_63⟩
theorem point91_64 : Point 64 91 (bill 64 91) := Or.inl ⟨by decide +kernel,settled91_64⟩
theorem point91_65 : Point 65 91 (bill 65 91) := Or.inl ⟨by decide +kernel,settled91_65⟩
theorem point91_66 : Point 66 91 (bill 66 91) := Or.inl ⟨by decide +kernel,settled91_66⟩
theorem point91_67 : Point 67 91 (bill 67 91) := Or.inl ⟨by decide +kernel,settled91_67⟩
theorem point91_68 : Point 68 91 (bill 68 91) := Or.inl ⟨by decide +kernel,settled91_68⟩
theorem point91_69 : Point 69 91 (bill 69 91) := Or.inl ⟨by decide +kernel,settled91_69⟩
theorem point91_70 : Point 70 91 (bill 70 91) := Or.inl ⟨by decide +kernel,settled91_70⟩
theorem point91_71 : Point 71 91 (bill 71 91) := Or.inl ⟨by decide +kernel,settled91_71⟩
theorem point91_72 : Point 72 91 (bill 72 91) := Or.inl ⟨by decide +kernel,settled91_72⟩
theorem point91_73 : Point 73 91 (bill 73 91) := Or.inl ⟨by decide +kernel,settled91_73⟩
theorem charges91 : ∀ i, i < 74 → A.floorIndex 91 ≤ i → Point i 91 (bill i 91) :=
  extend (p:=fun i => Point i 91 (bill i 91)) (n:=25) point91_25 (extend point91_26 (extend point91_27 (extend point91_28 (extend point91_29 (extend point91_30 (extend point91_31 (extend point91_32 (extend point91_33 (extend point91_34 (extend point91_35 (extend point91_36 (extend point91_37 (extend point91_38 (extend point91_39 (extend point91_40 (extend point91_41 (extend point91_42 (extend point91_43 (extend point91_44 (extend point91_45 (extend point91_46 (extend point91_47 (extend point91_48 (extend point91_49 (extend point91_50 (extend point91_51 (extend point91_52 (extend point91_53 (extend point91_54 (extend point91_55 (extend point91_56 (extend point91_57 (extend point91_58 (extend point91_59 (extend point91_60 (extend point91_61 (extend point91_62 (extend point91_63 (extend point91_64 (extend point91_65 (extend point91_66 (extend point91_67 (extend point91_68 (extend point91_69 (extend point91_70 (extend point91_71 (extend point91_72 (extend point91_73 bottom))))))))))))))))))))))))))))))))))))))))))))))))
end Wits.Gaussian.V14.P1B94.Debit
end
