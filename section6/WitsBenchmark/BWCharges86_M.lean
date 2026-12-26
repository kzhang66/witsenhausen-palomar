/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.P94Point
public import WitsBenchmark.BWDebitB
public import WitsBenchmark.P94Sheet86_M

@[expose] public section

/-! ### BWCharges86 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled86_40 : Wide.settled 40 86 (Weighted.first 40 86) (Weighted.second 40 86) (dCode 86) (RangePrice.mark 40 86) 482350 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_41 : Wide.settled 41 86 (Weighted.first 41 86) (Weighted.second 41 86) (dCode 86) (RangePrice.mark 41 86) 484587 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_42 : Wide.settled 42 86 (Weighted.first 42 86) (Weighted.second 42 86) (dCode 86) (RangePrice.mark 42 86) 487001 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_43 : Wide.settled 43 86 (Weighted.first 43 86) (Weighted.second 43 86) (dCode 86) (RangePrice.mark 43 86) 489258 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_44 : Wide.settled 44 86 (Weighted.first 44 86) (Weighted.second 44 86) (dCode 86) (RangePrice.mark 44 86) 491693 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_45 : Wide.settled 45 86 (Weighted.first 45 86) (Weighted.second 45 86) (dCode 86) (RangePrice.mark 45 86) 493970 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_46 : Wide.settled 46 86 (Weighted.first 46 86) (Weighted.second 46 86) (dCode 86) (RangePrice.mark 46 86) 496426 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_47 : Wide.settled 47 86 (Weighted.first 47 86) (Weighted.second 47 86) (dCode 86) (RangePrice.mark 47 86) 498721 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_48 : Wide.settled 48 86 (Weighted.first 48 86) (Weighted.second 48 86) (dCode 86) (RangePrice.mark 48 86) 501176 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_49 : Wide.settled 49 86 (Weighted.first 49 86) (Weighted.second 49 86) (dCode 86) (RangePrice.mark 49 86) 503488 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_50 : Wide.settled 50 86 (Weighted.first 50 86) (Weighted.second 50 86) (dCode 86) (RangePrice.mark 50 86) 505983 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_51 : Wide.settled 51 86 (Weighted.first 51 86) (Weighted.second 51 86) (dCode 86) (RangePrice.mark 51 86) 508313 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_52 : Wide.settled 52 86 (Weighted.first 52 86) (Weighted.second 52 86) (dCode 86) (RangePrice.mark 52 86) 510826 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_53 : Wide.settled 53 86 (Weighted.first 53 86) (Weighted.second 53 86) (dCode 86) (RangePrice.mark 53 86) 513171 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_54 : Wide.settled 54 86 (Weighted.first 54 86) (Weighted.second 54 86) (dCode 86) (RangePrice.mark 54 86) 515703 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_55 : Wide.settled 55 86 (Weighted.first 55 86) (Weighted.second 55 86) (dCode 86) (RangePrice.mark 55 86) 518063 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_56 : Wide.settled 56 86 (Weighted.first 56 86) (Weighted.second 56 86) (dCode 86) (RangePrice.mark 56 86) 520611 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_57 : Wide.settled 57 86 (Weighted.first 57 86) (Weighted.second 57 86) (dCode 86) (RangePrice.mark 57 86) 522986 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_58 : Wide.settled 58 86 (Weighted.first 58 86) (Weighted.second 58 86) (dCode 86) (RangePrice.mark 58 86) 525550 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_59 : Wide.settled 59 86 (Weighted.first 59 86) (Weighted.second 59 86) (dCode 86) (RangePrice.mark 59 86) 527938 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_60 : Wide.settled 60 86 (Weighted.first 60 86) (Weighted.second 60 86) (dCode 86) (RangePrice.mark 60 86) 530518 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_61 : Wide.settled 61 86 (Weighted.first 61 86) (Weighted.second 61 86) (dCode 86) (RangePrice.mark 61 86) 532919 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_62 : Wide.settled 62 86 (Weighted.first 62 86) (Weighted.second 62 86) (dCode 86) (RangePrice.mark 62 86) 535490 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_63 : Wide.settled 63 86 (Weighted.first 63 86) (Weighted.second 63 86) (dCode 86) (RangePrice.mark 63 86) 537903 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_64 : Wide.settled 64 86 (Weighted.first 64 86) (Weighted.second 64 86) (dCode 86) (RangePrice.mark 64 86) 540513 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_65 : Wide.settled 65 86 (Weighted.first 65 86) (Weighted.second 65 86) (dCode 86) (RangePrice.mark 65 86) 542938 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_66 : Wide.settled 66 86 (Weighted.first 66 86) (Weighted.second 66 86) (dCode 86) (RangePrice.mark 66 86) 545561 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_67 : Wide.settled 67 86 (Weighted.first 67 86) (Weighted.second 67 86) (dCode 86) (RangePrice.mark 67 86) 547998 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_68 : Wide.settled 68 86 (Weighted.first 68 86) (Weighted.second 68 86) (dCode 86) (RangePrice.mark 68 86) 550635 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_69 : Wide.settled 69 86 (Weighted.first 69 86) (Weighted.second 69 86) (dCode 86) (RangePrice.mark 69 86) 553083 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_70 : Wide.settled 70 86 (Weighted.first 70 86) (Weighted.second 70 86) (dCode 86) (RangePrice.mark 70 86) 555733 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_71 : Wide.settled 71 86 (Weighted.first 71 86) (Weighted.second 71 86) (dCode 86) (RangePrice.mark 71 86) 558191 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_72 : Wide.settled 72 86 (Weighted.first 72 86) (Weighted.second 72 86) (dCode 86) (RangePrice.mark 72 86) 560854 := BW.Debit.settled_of (by decide +kernel)
theorem settled86_73 : Wide.settled 73 86 (Weighted.first 73 86) (Weighted.second 73 86) (dCode 86) (RangePrice.mark 73 86) 563322 := BW.Debit.settled_of (by decide +kernel)
open Wits.Gaussian.V14.P1B94.Isolated.B86
theorem point86_40 : Point 40 86 (bill 40 86) := Or.inl ⟨by decide +kernel,settled86_40⟩
theorem point86_41 : Point 41 86 (bill 41 86) := Or.inl ⟨by decide +kernel,settled86_41⟩
theorem point86_42 : Point 42 86 (bill 42 86) := Or.inl ⟨by decide +kernel,settled86_42⟩
theorem point86_43 : Point 43 86 (bill 43 86) := Or.inl ⟨by decide +kernel,settled86_43⟩
theorem point86_44 : Point 44 86 (bill 44 86) := Or.inl ⟨by decide +kernel,settled86_44⟩
theorem point86_45 : Point 45 86 (bill 45 86) := Or.inl ⟨by decide +kernel,settled86_45⟩
theorem point86_46 : Point 46 86 (bill 46 86) := Or.inl ⟨by decide +kernel,settled86_46⟩
theorem point86_47 : Point 47 86 (bill 47 86) := Or.inl ⟨by decide +kernel,settled86_47⟩
theorem point86_48 : Point 48 86 (bill 48 86) := Or.inl ⟨by decide +kernel,settled86_48⟩
theorem point86_49 : Point 49 86 (bill 49 86) := Or.inl ⟨by decide +kernel,settled86_49⟩
theorem point86_50 : Point 50 86 (bill 50 86) := Or.inl ⟨by decide +kernel,settled86_50⟩
theorem point86_51 : Point 51 86 (bill 51 86) := Or.inl ⟨by decide +kernel,settled86_51⟩
theorem point86_52 : Point 52 86 (bill 52 86) := Or.inl ⟨by decide +kernel,settled86_52⟩
theorem point86_53 : Point 53 86 (bill 53 86) := Or.inl ⟨by decide +kernel,settled86_53⟩
theorem point86_54 : Point 54 86 (bill 54 86) := Or.inl ⟨by decide +kernel,settled86_54⟩
theorem point86_55 : Point 55 86 (bill 55 86) := Or.inl ⟨by decide +kernel,settled86_55⟩
theorem point86_56 : Point 56 86 (bill 56 86) := Or.inl ⟨by decide +kernel,settled86_56⟩
theorem point86_57 : Point 57 86 (bill 57 86) := Or.inl ⟨by decide +kernel,settled86_57⟩
theorem point86_58 : Point 58 86 (bill 58 86) := Or.inl ⟨by decide +kernel,settled86_58⟩
theorem point86_59 : Point 59 86 (bill 59 86) := Or.inl ⟨by decide +kernel,settled86_59⟩
theorem point86_60 : Point 60 86 (bill 60 86) := Or.inl ⟨by decide +kernel,settled86_60⟩
theorem point86_61 : Point 61 86 (bill 61 86) := Or.inl ⟨by decide +kernel,settled86_61⟩
theorem point86_62 : Point 62 86 (bill 62 86) := Or.inl ⟨by decide +kernel,settled86_62⟩
theorem point86_63 : Point 63 86 (bill 63 86) := Or.inl ⟨by decide +kernel,settled86_63⟩
theorem point86_64 : Point 64 86 (bill 64 86) := Or.inl ⟨by decide +kernel,settled86_64⟩
theorem point86_65 : Point 65 86 (bill 65 86) := Or.inl ⟨by decide +kernel,settled86_65⟩
theorem point86_66 : Point 66 86 (bill 66 86) := Or.inl ⟨by decide +kernel,settled86_66⟩
theorem point86_67 : Point 67 86 (bill 67 86) := Or.inl ⟨by decide +kernel,settled86_67⟩
theorem point86_68 : Point 68 86 (bill 68 86) := Or.inl ⟨by decide +kernel,settled86_68⟩
theorem point86_69 : Point 69 86 (bill 69 86) := Or.inl ⟨by decide +kernel,settled86_69⟩
theorem point86_70 : Point 70 86 (bill 70 86) := Or.inl ⟨by decide +kernel,settled86_70⟩
theorem point86_71 : Point 71 86 (bill 71 86) := Or.inl ⟨by decide +kernel,settled86_71⟩
theorem point86_72 : Point 72 86 (bill 72 86) := Or.inl ⟨by decide +kernel,settled86_72⟩
theorem point86_73 : Point 73 86 (bill 73 86) := Or.inl ⟨by decide +kernel,settled86_73⟩
theorem charges86 : ∀ i, i < 74 → A.floorIndex 86 ≤ i → Point i 86 (bill i 86) :=
  extend (p:=fun i => Point i 86 (bill i 86)) (n:=40) point86_40 (extend point86_41 (extend point86_42 (extend point86_43 (extend point86_44 (extend point86_45 (extend point86_46 (extend point86_47 (extend point86_48 (extend point86_49 (extend point86_50 (extend point86_51 (extend point86_52 (extend point86_53 (extend point86_54 (extend point86_55 (extend point86_56 (extend point86_57 (extend point86_58 (extend point86_59 (extend point86_60 (extend point86_61 (extend point86_62 (extend point86_63 (extend point86_64 (extend point86_65 (extend point86_66 (extend point86_67 (extend point86_68 (extend point86_69 (extend point86_70 (extend point86_71 (extend point86_72 (extend point86_73 bottom)))))))))))))))))))))))))))))))))
end Wits.Gaussian.V14.P1B94.Debit
end

/-! ### BWCharges87 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled87_40 : Wide.settled 40 87 (Weighted.first 40 87) (Weighted.second 40 87) (dCode 87) (RangePrice.mark 40 87) 478569 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_41 : Wide.settled 41 87 (Weighted.first 41 87) (Weighted.second 41 87) (dCode 87) (RangePrice.mark 41 87) 480788 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_42 : Wide.settled 42 87 (Weighted.first 42 87) (Weighted.second 42 87) (dCode 87) (RangePrice.mark 42 87) 483183 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_43 : Wide.settled 43 87 (Weighted.first 43 87) (Weighted.second 43 87) (dCode 87) (RangePrice.mark 43 87) 485423 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_44 : Wide.settled 44 87 (Weighted.first 44 87) (Weighted.second 44 87) (dCode 87) (RangePrice.mark 44 87) 487840 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_45 : Wide.settled 45 87 (Weighted.first 45 87) (Weighted.second 45 87) (dCode 87) (RangePrice.mark 45 87) 490099 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_46 : Wide.settled 46 87 (Weighted.first 46 87) (Weighted.second 46 87) (dCode 87) (RangePrice.mark 46 87) 492538 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_47 : Wide.settled 47 87 (Weighted.first 47 87) (Weighted.second 47 87) (dCode 87) (RangePrice.mark 47 87) 494816 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_48 : Wide.settled 48 87 (Weighted.first 48 87) (Weighted.second 48 87) (dCode 87) (RangePrice.mark 48 87) 497274 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_49 : Wide.settled 49 87 (Weighted.first 49 87) (Weighted.second 49 87) (dCode 87) (RangePrice.mark 49 87) 499570 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_50 : Wide.settled 50 87 (Weighted.first 50 87) (Weighted.second 50 87) (dCode 87) (RangePrice.mark 50 87) 502048 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_51 : Wide.settled 51 87 (Weighted.first 51 87) (Weighted.second 51 87) (dCode 87) (RangePrice.mark 51 87) 504360 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_52 : Wide.settled 52 87 (Weighted.first 52 87) (Weighted.second 52 87) (dCode 87) (RangePrice.mark 52 87) 506834 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_53 : Wide.settled 53 87 (Weighted.first 53 87) (Weighted.second 53 87) (dCode 87) (RangePrice.mark 53 87) 509162 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_54 : Wide.settled 54 87 (Weighted.first 54 87) (Weighted.second 54 87) (dCode 87) (RangePrice.mark 54 87) 511676 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_55 : Wide.settled 55 87 (Weighted.first 55 87) (Weighted.second 55 87) (dCode 87) (RangePrice.mark 55 87) 514019 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_56 : Wide.settled 56 87 (Weighted.first 56 87) (Weighted.second 56 87) (dCode 87) (RangePrice.mark 56 87) 516550 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_57 : Wide.settled 57 87 (Weighted.first 57 87) (Weighted.second 57 87) (dCode 87) (RangePrice.mark 57 87) 518908 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_58 : Wide.settled 58 87 (Weighted.first 58 87) (Weighted.second 58 87) (dCode 87) (RangePrice.mark 58 87) 521456 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_59 : Wide.settled 59 87 (Weighted.first 59 87) (Weighted.second 59 87) (dCode 87) (RangePrice.mark 59 87) 523828 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_60 : Wide.settled 60 87 (Weighted.first 60 87) (Weighted.second 60 87) (dCode 87) (RangePrice.mark 60 87) 526391 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_61 : Wide.settled 61 87 (Weighted.first 61 87) (Weighted.second 61 87) (dCode 87) (RangePrice.mark 61 87) 528776 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_62 : Wide.settled 62 87 (Weighted.first 62 87) (Weighted.second 62 87) (dCode 87) (RangePrice.mark 62 87) 531354 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_63 : Wide.settled 63 87 (Weighted.first 63 87) (Weighted.second 63 87) (dCode 87) (RangePrice.mark 63 87) 533752 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_64 : Wide.settled 64 87 (Weighted.first 64 87) (Weighted.second 64 87) (dCode 87) (RangePrice.mark 64 87) 536345 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_65 : Wide.settled 65 87 (Weighted.first 65 87) (Weighted.second 65 87) (dCode 87) (RangePrice.mark 65 87) 538730 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_66 : Wide.settled 66 87 (Weighted.first 66 87) (Weighted.second 66 87) (dCode 87) (RangePrice.mark 66 87) 541336 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_67 : Wide.settled 67 87 (Weighted.first 67 87) (Weighted.second 67 87) (dCode 87) (RangePrice.mark 67 87) 543758 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_68 : Wide.settled 68 87 (Weighted.first 68 87) (Weighted.second 68 87) (dCode 87) (RangePrice.mark 68 87) 546378 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_69 : Wide.settled 69 87 (Weighted.first 69 87) (Weighted.second 69 87) (dCode 87) (RangePrice.mark 69 87) 548811 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_70 : Wide.settled 70 87 (Weighted.first 70 87) (Weighted.second 70 87) (dCode 87) (RangePrice.mark 70 87) 551444 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_71 : Wide.settled 71 87 (Weighted.first 71 87) (Weighted.second 71 87) (dCode 87) (RangePrice.mark 71 87) 553887 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_72 : Wide.settled 72 87 (Weighted.first 72 87) (Weighted.second 72 87) (dCode 87) (RangePrice.mark 72 87) 556534 := BW.Debit.settled_of (by decide +kernel)
theorem settled87_73 : Wide.settled 73 87 (Weighted.first 73 87) (Weighted.second 73 87) (dCode 87) (RangePrice.mark 73 87) 558988 := BW.Debit.settled_of (by decide +kernel)
open Wits.Gaussian.V14.P1B94.Isolated.B86
theorem point87_40 : Point 40 87 (bill 40 87) := Or.inl ⟨by decide +kernel,settled87_40⟩
theorem point87_41 : Point 41 87 (bill 41 87) := Or.inl ⟨by decide +kernel,settled87_41⟩
theorem point87_42 : Point 42 87 (bill 42 87) := Or.inl ⟨by decide +kernel,settled87_42⟩
theorem point87_43 : Point 43 87 (bill 43 87) := Or.inl ⟨by decide +kernel,settled87_43⟩
theorem point87_44 : Point 44 87 (bill 44 87) := Or.inl ⟨by decide +kernel,settled87_44⟩
theorem point87_45 : Point 45 87 (bill 45 87) := Or.inl ⟨by decide +kernel,settled87_45⟩
theorem point87_46 : Point 46 87 (bill 46 87) := Or.inl ⟨by decide +kernel,settled87_46⟩
theorem point87_47 : Point 47 87 (bill 47 87) := Or.inl ⟨by decide +kernel,settled87_47⟩
theorem point87_48 : Point 48 87 (bill 48 87) := Or.inl ⟨by decide +kernel,settled87_48⟩
theorem point87_49 : Point 49 87 (bill 49 87) := Or.inl ⟨by decide +kernel,settled87_49⟩
theorem point87_50 : Point 50 87 (bill 50 87) := Or.inl ⟨by decide +kernel,settled87_50⟩
theorem point87_51 : Point 51 87 (bill 51 87) := Or.inl ⟨by decide +kernel,settled87_51⟩
theorem point87_52 : Point 52 87 (bill 52 87) := Or.inl ⟨by decide +kernel,settled87_52⟩
theorem point87_53 : Point 53 87 (bill 53 87) := Or.inl ⟨by decide +kernel,settled87_53⟩
theorem point87_54 : Point 54 87 (bill 54 87) := Or.inl ⟨by decide +kernel,settled87_54⟩
theorem point87_55 : Point 55 87 (bill 55 87) := Or.inl ⟨by decide +kernel,settled87_55⟩
theorem point87_56 : Point 56 87 (bill 56 87) := Or.inl ⟨by decide +kernel,settled87_56⟩
theorem point87_57 : Point 57 87 (bill 57 87) := Or.inl ⟨by decide +kernel,settled87_57⟩
theorem point87_58 : Point 58 87 (bill 58 87) := Or.inl ⟨by decide +kernel,settled87_58⟩
theorem point87_59 : Point 59 87 (bill 59 87) := Or.inl ⟨by decide +kernel,settled87_59⟩
theorem point87_60 : Point 60 87 (bill 60 87) := Or.inl ⟨by decide +kernel,settled87_60⟩
theorem point87_61 : Point 61 87 (bill 61 87) := Or.inl ⟨by decide +kernel,settled87_61⟩
theorem point87_62 : Point 62 87 (bill 62 87) := Or.inl ⟨by decide +kernel,settled87_62⟩
theorem point87_63 : Point 63 87 (bill 63 87) := Or.inl ⟨by decide +kernel,settled87_63⟩
theorem point87_64 : Point 64 87 (bill 64 87) := Or.inl ⟨by decide +kernel,settled87_64⟩
theorem point87_65 : Point 65 87 (bill 65 87) := Or.inl ⟨by decide +kernel,settled87_65⟩
theorem point87_66 : Point 66 87 (bill 66 87) := Or.inl ⟨by decide +kernel,settled87_66⟩
theorem point87_67 : Point 67 87 (bill 67 87) := Or.inl ⟨by decide +kernel,settled87_67⟩
theorem point87_68 : Point 68 87 (bill 68 87) := Or.inl ⟨by decide +kernel,settled87_68⟩
theorem point87_69 : Point 69 87 (bill 69 87) := Or.inl ⟨by decide +kernel,settled87_69⟩
theorem point87_70 : Point 70 87 (bill 70 87) := Or.inl ⟨by decide +kernel,settled87_70⟩
theorem point87_71 : Point 71 87 (bill 71 87) := Or.inl ⟨by decide +kernel,settled87_71⟩
theorem point87_72 : Point 72 87 (bill 72 87) := Or.inl ⟨by decide +kernel,settled87_72⟩
theorem point87_73 : Point 73 87 (bill 73 87) := Or.inl ⟨by decide +kernel,settled87_73⟩
theorem charges87 : ∀ i, i < 74 → A.floorIndex 87 ≤ i → Point i 87 (bill i 87) :=
  extend (p:=fun i => Point i 87 (bill i 87)) (n:=40) point87_40 (extend point87_41 (extend point87_42 (extend point87_43 (extend point87_44 (extend point87_45 (extend point87_46 (extend point87_47 (extend point87_48 (extend point87_49 (extend point87_50 (extend point87_51 (extend point87_52 (extend point87_53 (extend point87_54 (extend point87_55 (extend point87_56 (extend point87_57 (extend point87_58 (extend point87_59 (extend point87_60 (extend point87_61 (extend point87_62 (extend point87_63 (extend point87_64 (extend point87_65 (extend point87_66 (extend point87_67 (extend point87_68 (extend point87_69 (extend point87_70 (extend point87_71 (extend point87_72 (extend point87_73 bottom)))))))))))))))))))))))))))))))))
end Wits.Gaussian.V14.P1B94.Debit
end
