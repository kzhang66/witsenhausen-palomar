/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.P94Point
public import WitsBenchmark.BWDebitB
public import WitsBenchmark.P94Sheet86_M

@[expose] public section

/-! ### BWCharges88 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled88_40 : Wide.settled 40 88 (Weighted.first 40 88) (Weighted.second 40 88) (dCode 88) (RangePrice.mark 40 88) 474828 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_41 : Wide.settled 41 88 (Weighted.first 41 88) (Weighted.second 41 88) (dCode 88) (RangePrice.mark 41 88) 477030 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_42 : Wide.settled 42 88 (Weighted.first 42 88) (Weighted.second 42 88) (dCode 88) (RangePrice.mark 42 88) 479385 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_43 : Wide.settled 43 88 (Weighted.first 43 88) (Weighted.second 43 88) (dCode 88) (RangePrice.mark 43 88) 481608 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_44 : Wide.settled 44 88 (Weighted.first 44 88) (Weighted.second 44 88) (dCode 88) (RangePrice.mark 44 88) 484006 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_45 : Wide.settled 45 88 (Weighted.first 45 88) (Weighted.second 45 88) (dCode 88) (RangePrice.mark 45 88) 486248 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_46 : Wide.settled 46 88 (Weighted.first 46 88) (Weighted.second 46 88) (dCode 88) (RangePrice.mark 46 88) 488668 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_47 : Wide.settled 47 88 (Weighted.first 47 88) (Weighted.second 47 88) (dCode 88) (RangePrice.mark 47 88) 490929 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_48 : Wide.settled 48 88 (Weighted.first 48 88) (Weighted.second 48 88) (dCode 88) (RangePrice.mark 48 88) 493370 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_49 : Wide.settled 49 88 (Weighted.first 49 88) (Weighted.second 49 88) (dCode 88) (RangePrice.mark 49 88) 495648 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_50 : Wide.settled 50 88 (Weighted.first 50 88) (Weighted.second 50 88) (dCode 88) (RangePrice.mark 50 88) 498108 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_51 : Wide.settled 51 88 (Weighted.first 51 88) (Weighted.second 51 88) (dCode 88) (RangePrice.mark 51 88) 500404 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_52 : Wide.settled 52 88 (Weighted.first 52 88) (Weighted.second 52 88) (dCode 88) (RangePrice.mark 52 88) 502883 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_53 : Wide.settled 53 88 (Weighted.first 53 88) (Weighted.second 53 88) (dCode 88) (RangePrice.mark 53 88) 505194 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_54 : Wide.settled 54 88 (Weighted.first 54 88) (Weighted.second 54 88) (dCode 88) (RangePrice.mark 54 88) 507691 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_55 : Wide.settled 55 88 (Weighted.first 55 88) (Weighted.second 55 88) (dCode 88) (RangePrice.mark 55 88) 510018 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_56 : Wide.settled 56 88 (Weighted.first 56 88) (Weighted.second 56 88) (dCode 88) (RangePrice.mark 56 88) 512509 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_57 : Wide.settled 57 88 (Weighted.first 57 88) (Weighted.second 57 88) (dCode 88) (RangePrice.mark 57 88) 514850 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_58 : Wide.settled 58 88 (Weighted.first 58 88) (Weighted.second 58 88) (dCode 88) (RangePrice.mark 58 88) 517380 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_59 : Wide.settled 59 88 (Weighted.first 59 88) (Weighted.second 59 88) (dCode 88) (RangePrice.mark 59 88) 519736 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_60 : Wide.settled 60 88 (Weighted.first 60 88) (Weighted.second 60 88) (dCode 88) (RangePrice.mark 60 88) 522282 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_61 : Wide.settled 61 88 (Weighted.first 61 88) (Weighted.second 61 88) (dCode 88) (RangePrice.mark 61 88) 524652 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_62 : Wide.settled 62 88 (Weighted.first 62 88) (Weighted.second 62 88) (dCode 88) (RangePrice.mark 62 88) 527213 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_63 : Wide.settled 63 88 (Weighted.first 63 88) (Weighted.second 63 88) (dCode 88) (RangePrice.mark 63 88) 529595 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_64 : Wide.settled 64 88 (Weighted.first 64 88) (Weighted.second 64 88) (dCode 88) (RangePrice.mark 64 88) 532171 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_65 : Wide.settled 65 88 (Weighted.first 65 88) (Weighted.second 65 88) (dCode 88) (RangePrice.mark 65 88) 534565 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_66 : Wide.settled 66 88 (Weighted.first 66 88) (Weighted.second 66 88) (dCode 88) (RangePrice.mark 66 88) 537156 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_67 : Wide.settled 67 88 (Weighted.first 67 88) (Weighted.second 67 88) (dCode 88) (RangePrice.mark 67 88) 539562 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_68 : Wide.settled 68 88 (Weighted.first 68 88) (Weighted.second 68 88) (dCode 88) (RangePrice.mark 68 88) 542141 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_69 : Wide.settled 69 88 (Weighted.first 69 88) (Weighted.second 69 88) (dCode 88) (RangePrice.mark 69 88) 544558 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_70 : Wide.settled 70 88 (Weighted.first 70 88) (Weighted.second 70 88) (dCode 88) (RangePrice.mark 70 88) 547176 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_71 : Wide.settled 71 88 (Weighted.first 71 88) (Weighted.second 71 88) (dCode 88) (RangePrice.mark 71 88) 549604 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_72 : Wide.settled 72 88 (Weighted.first 72 88) (Weighted.second 72 88) (dCode 88) (RangePrice.mark 72 88) 552234 := BW.Debit.settled_of (by decide +kernel)
theorem settled88_73 : Wide.settled 73 88 (Weighted.first 73 88) (Weighted.second 73 88) (dCode 88) (RangePrice.mark 73 88) 554673 := BW.Debit.settled_of (by decide +kernel)
open Wits.Gaussian.V14.P1B94.Isolated.B88
theorem point88_40 : Point 40 88 (bill 40 88) := Or.inl ⟨by decide +kernel,settled88_40⟩
theorem point88_41 : Point 41 88 (bill 41 88) := Or.inl ⟨by decide +kernel,settled88_41⟩
theorem point88_42 : Point 42 88 (bill 42 88) := Or.inl ⟨by decide +kernel,settled88_42⟩
theorem point88_43 : Point 43 88 (bill 43 88) := Or.inl ⟨by decide +kernel,settled88_43⟩
theorem point88_44 : Point 44 88 (bill 44 88) := Or.inl ⟨by decide +kernel,settled88_44⟩
theorem point88_45 : Point 45 88 (bill 45 88) := Or.inl ⟨by decide +kernel,settled88_45⟩
theorem point88_46 : Point 46 88 (bill 46 88) := Or.inl ⟨by decide +kernel,settled88_46⟩
theorem point88_47 : Point 47 88 (bill 47 88) := Or.inl ⟨by decide +kernel,settled88_47⟩
theorem point88_48 : Point 48 88 (bill 48 88) := Or.inl ⟨by decide +kernel,settled88_48⟩
theorem point88_49 : Point 49 88 (bill 49 88) := Or.inl ⟨by decide +kernel,settled88_49⟩
theorem point88_50 : Point 50 88 (bill 50 88) := Or.inl ⟨by decide +kernel,settled88_50⟩
theorem point88_51 : Point 51 88 (bill 51 88) := Or.inl ⟨by decide +kernel,settled88_51⟩
theorem point88_52 : Point 52 88 (bill 52 88) := Or.inl ⟨by decide +kernel,settled88_52⟩
theorem point88_53 : Point 53 88 (bill 53 88) := Or.inl ⟨by decide +kernel,settled88_53⟩
theorem point88_54 : Point 54 88 (bill 54 88) := Or.inl ⟨by decide +kernel,settled88_54⟩
theorem point88_55 : Point 55 88 (bill 55 88) := Or.inl ⟨by decide +kernel,settled88_55⟩
theorem point88_56 : Point 56 88 (bill 56 88) := Or.inl ⟨by decide +kernel,settled88_56⟩
theorem point88_57 : Point 57 88 (bill 57 88) := Or.inl ⟨by decide +kernel,settled88_57⟩
theorem point88_58 : Point 58 88 (bill 58 88) := Or.inl ⟨by decide +kernel,settled88_58⟩
theorem point88_59 : Point 59 88 (bill 59 88) := Or.inl ⟨by decide +kernel,settled88_59⟩
theorem point88_60 : Point 60 88 (bill 60 88) := Or.inl ⟨by decide +kernel,settled88_60⟩
theorem point88_61 : Point 61 88 (bill 61 88) := Or.inl ⟨by decide +kernel,settled88_61⟩
theorem point88_62 : Point 62 88 (bill 62 88) := Or.inl ⟨by decide +kernel,settled88_62⟩
theorem point88_63 : Point 63 88 (bill 63 88) := Or.inl ⟨by decide +kernel,settled88_63⟩
theorem point88_64 : Point 64 88 (bill 64 88) := Or.inl ⟨by decide +kernel,settled88_64⟩
theorem point88_65 : Point 65 88 (bill 65 88) := Or.inl ⟨by decide +kernel,settled88_65⟩
theorem point88_66 : Point 66 88 (bill 66 88) := Or.inl ⟨by decide +kernel,settled88_66⟩
theorem point88_67 : Point 67 88 (bill 67 88) := Or.inl ⟨by decide +kernel,settled88_67⟩
theorem point88_68 : Point 68 88 (bill 68 88) := Or.inl ⟨by decide +kernel,settled88_68⟩
theorem point88_69 : Point 69 88 (bill 69 88) := Or.inl ⟨by decide +kernel,settled88_69⟩
theorem point88_70 : Point 70 88 (bill 70 88) := Or.inl ⟨by decide +kernel,settled88_70⟩
theorem point88_71 : Point 71 88 (bill 71 88) := Or.inl ⟨by decide +kernel,settled88_71⟩
theorem point88_72 : Point 72 88 (bill 72 88) := Or.inl ⟨by decide +kernel,settled88_72⟩
theorem point88_73 : Point 73 88 (bill 73 88) := Or.inl ⟨by decide +kernel,settled88_73⟩
theorem charges88 : ∀ i, i < 74 → A.floorIndex 88 ≤ i → Point i 88 (bill i 88) :=
  extend (p:=fun i => Point i 88 (bill i 88)) (n:=40) point88_40 (extend point88_41 (extend point88_42 (extend point88_43 (extend point88_44 (extend point88_45 (extend point88_46 (extend point88_47 (extend point88_48 (extend point88_49 (extend point88_50 (extend point88_51 (extend point88_52 (extend point88_53 (extend point88_54 (extend point88_55 (extend point88_56 (extend point88_57 (extend point88_58 (extend point88_59 (extend point88_60 (extend point88_61 (extend point88_62 (extend point88_63 (extend point88_64 (extend point88_65 (extend point88_66 (extend point88_67 (extend point88_68 (extend point88_69 (extend point88_70 (extend point88_71 (extend point88_72 (extend point88_73 bottom)))))))))))))))))))))))))))))))))
end Wits.Gaussian.V14.P1B94.Debit
end

/-! ### BWCharges89 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled89_40 : Wide.settled 40 89 (Weighted.first 40 89) (Weighted.second 40 89) (dCode 89) (RangePrice.mark 40 89) 471086 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_41 : Wide.settled 41 89 (Weighted.first 41 89) (Weighted.second 41 89) (dCode 89) (RangePrice.mark 41 89) 473270 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_42 : Wide.settled 42 89 (Weighted.first 42 89) (Weighted.second 42 89) (dCode 89) (RangePrice.mark 42 89) 475628 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_43 : Wide.settled 43 89 (Weighted.first 43 89) (Weighted.second 43 89) (dCode 89) (RangePrice.mark 43 89) 477833 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_44 : Wide.settled 44 89 (Weighted.first 44 89) (Weighted.second 44 89) (dCode 89) (RangePrice.mark 44 89) 480214 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_45 : Wide.settled 45 89 (Weighted.first 45 89) (Weighted.second 45 89) (dCode 89) (RangePrice.mark 45 89) 482439 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_46 : Wide.settled 46 89 (Weighted.first 46 89) (Weighted.second 46 89) (dCode 89) (RangePrice.mark 46 89) 484819 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_47 : Wide.settled 47 89 (Weighted.first 47 89) (Weighted.second 47 89) (dCode 89) (RangePrice.mark 47 89) 487063 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_48 : Wide.settled 48 89 (Weighted.first 48 89) (Weighted.second 48 89) (dCode 89) (RangePrice.mark 48 89) 489485 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_49 : Wide.settled 49 89 (Weighted.first 49 89) (Weighted.second 49 89) (dCode 89) (RangePrice.mark 49 89) 491747 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_50 : Wide.settled 50 89 (Weighted.first 50 89) (Weighted.second 50 89) (dCode 89) (RangePrice.mark 50 89) 494189 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_51 : Wide.settled 51 89 (Weighted.first 51 89) (Weighted.second 51 89) (dCode 89) (RangePrice.mark 51 89) 496468 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_52 : Wide.settled 52 89 (Weighted.first 52 89) (Weighted.second 52 89) (dCode 89) (RangePrice.mark 52 89) 498929 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_53 : Wide.settled 53 89 (Weighted.first 53 89) (Weighted.second 53 89) (dCode 89) (RangePrice.mark 53 89) 501224 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_54 : Wide.settled 54 89 (Weighted.first 54 89) (Weighted.second 54 89) (dCode 89) (RangePrice.mark 54 89) 503703 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_55 : Wide.settled 55 89 (Weighted.first 55 89) (Weighted.second 55 89) (dCode 89) (RangePrice.mark 55 89) 506014 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_56 : Wide.settled 56 89 (Weighted.first 56 89) (Weighted.second 56 89) (dCode 89) (RangePrice.mark 56 89) 508510 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_57 : Wide.settled 57 89 (Weighted.first 57 89) (Weighted.second 57 89) (dCode 89) (RangePrice.mark 57 89) 510836 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_58 : Wide.settled 58 89 (Weighted.first 58 89) (Weighted.second 58 89) (dCode 89) (RangePrice.mark 58 89) 513349 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_59 : Wide.settled 59 89 (Weighted.first 59 89) (Weighted.second 59 89) (dCode 89) (RangePrice.mark 59 89) 515689 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_60 : Wide.settled 60 89 (Weighted.first 60 89) (Weighted.second 60 89) (dCode 89) (RangePrice.mark 60 89) 518194 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_61 : Wide.settled 61 89 (Weighted.first 61 89) (Weighted.second 61 89) (dCode 89) (RangePrice.mark 61 89) 520547 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_62 : Wide.settled 62 89 (Weighted.first 62 89) (Weighted.second 62 89) (dCode 89) (RangePrice.mark 62 89) 523092 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_63 : Wide.settled 63 89 (Weighted.first 63 89) (Weighted.second 63 89) (dCode 89) (RangePrice.mark 63 89) 525458 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_64 : Wide.settled 64 89 (Weighted.first 64 89) (Weighted.second 64 89) (dCode 89) (RangePrice.mark 64 89) 528017 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_65 : Wide.settled 65 89 (Weighted.first 65 89) (Weighted.second 65 89) (dCode 89) (RangePrice.mark 65 89) 530396 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_66 : Wide.settled 66 89 (Weighted.first 66 89) (Weighted.second 66 89) (dCode 89) (RangePrice.mark 66 89) 532970 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_67 : Wide.settled 67 89 (Weighted.first 67 89) (Weighted.second 67 89) (dCode 89) (RangePrice.mark 67 89) 535361 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_68 : Wide.settled 68 89 (Weighted.first 68 89) (Weighted.second 68 89) (dCode 89) (RangePrice.mark 68 89) 537949 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_69 : Wide.settled 69 89 (Weighted.first 69 89) (Weighted.second 69 89) (dCode 89) (RangePrice.mark 69 89) 540351 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_70 : Wide.settled 70 89 (Weighted.first 70 89) (Weighted.second 70 89) (dCode 89) (RangePrice.mark 70 89) 542952 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_71 : Wide.settled 71 89 (Weighted.first 71 89) (Weighted.second 71 89) (dCode 89) (RangePrice.mark 71 89) 545365 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_72 : Wide.settled 72 89 (Weighted.first 72 89) (Weighted.second 72 89) (dCode 89) (RangePrice.mark 72 89) 547954 := BW.Debit.settled_of (by decide +kernel)
theorem settled89_73 : Wide.settled 73 89 (Weighted.first 73 89) (Weighted.second 73 89) (dCode 89) (RangePrice.mark 73 89) 550378 := BW.Debit.settled_of (by decide +kernel)
open Wits.Gaussian.V14.P1B94.Isolated.B88
theorem point89_40 : Point 40 89 (bill 40 89) := Or.inl ⟨by decide +kernel,settled89_40⟩
theorem point89_41 : Point 41 89 (bill 41 89) := Or.inl ⟨by decide +kernel,settled89_41⟩
theorem point89_42 : Point 42 89 (bill 42 89) := Or.inl ⟨by decide +kernel,settled89_42⟩
theorem point89_43 : Point 43 89 (bill 43 89) := Or.inl ⟨by decide +kernel,settled89_43⟩
theorem point89_44 : Point 44 89 (bill 44 89) := Or.inl ⟨by decide +kernel,settled89_44⟩
theorem point89_45 : Point 45 89 (bill 45 89) := Or.inl ⟨by decide +kernel,settled89_45⟩
theorem point89_46 : Point 46 89 (bill 46 89) := Or.inl ⟨by decide +kernel,settled89_46⟩
theorem point89_47 : Point 47 89 (bill 47 89) := Or.inl ⟨by decide +kernel,settled89_47⟩
theorem point89_48 : Point 48 89 (bill 48 89) := Or.inl ⟨by decide +kernel,settled89_48⟩
theorem point89_49 : Point 49 89 (bill 49 89) := Or.inl ⟨by decide +kernel,settled89_49⟩
theorem point89_50 : Point 50 89 (bill 50 89) := Or.inl ⟨by decide +kernel,settled89_50⟩
theorem point89_51 : Point 51 89 (bill 51 89) := Or.inl ⟨by decide +kernel,settled89_51⟩
theorem point89_52 : Point 52 89 (bill 52 89) := Or.inl ⟨by decide +kernel,settled89_52⟩
theorem point89_53 : Point 53 89 (bill 53 89) := Or.inl ⟨by decide +kernel,settled89_53⟩
theorem point89_54 : Point 54 89 (bill 54 89) := Or.inl ⟨by decide +kernel,settled89_54⟩
theorem point89_55 : Point 55 89 (bill 55 89) := Or.inl ⟨by decide +kernel,settled89_55⟩
theorem point89_56 : Point 56 89 (bill 56 89) := Or.inl ⟨by decide +kernel,settled89_56⟩
theorem point89_57 : Point 57 89 (bill 57 89) := Or.inl ⟨by decide +kernel,settled89_57⟩
theorem point89_58 : Point 58 89 (bill 58 89) := Or.inl ⟨by decide +kernel,settled89_58⟩
theorem point89_59 : Point 59 89 (bill 59 89) := Or.inl ⟨by decide +kernel,settled89_59⟩
theorem point89_60 : Point 60 89 (bill 60 89) := Or.inl ⟨by decide +kernel,settled89_60⟩
theorem point89_61 : Point 61 89 (bill 61 89) := Or.inl ⟨by decide +kernel,settled89_61⟩
theorem point89_62 : Point 62 89 (bill 62 89) := Or.inl ⟨by decide +kernel,settled89_62⟩
theorem point89_63 : Point 63 89 (bill 63 89) := Or.inl ⟨by decide +kernel,settled89_63⟩
theorem point89_64 : Point 64 89 (bill 64 89) := Or.inl ⟨by decide +kernel,settled89_64⟩
theorem point89_65 : Point 65 89 (bill 65 89) := Or.inl ⟨by decide +kernel,settled89_65⟩
theorem point89_66 : Point 66 89 (bill 66 89) := Or.inl ⟨by decide +kernel,settled89_66⟩
theorem point89_67 : Point 67 89 (bill 67 89) := Or.inl ⟨by decide +kernel,settled89_67⟩
theorem point89_68 : Point 68 89 (bill 68 89) := Or.inl ⟨by decide +kernel,settled89_68⟩
theorem point89_69 : Point 69 89 (bill 69 89) := Or.inl ⟨by decide +kernel,settled89_69⟩
theorem point89_70 : Point 70 89 (bill 70 89) := Or.inl ⟨by decide +kernel,settled89_70⟩
theorem point89_71 : Point 71 89 (bill 71 89) := Or.inl ⟨by decide +kernel,settled89_71⟩
theorem point89_72 : Point 72 89 (bill 72 89) := Or.inl ⟨by decide +kernel,settled89_72⟩
theorem point89_73 : Point 73 89 (bill 73 89) := Or.inl ⟨by decide +kernel,settled89_73⟩
theorem charges89 : ∀ i, i < 74 → A.floorIndex 89 ≤ i → Point i 89 (bill i 89) :=
  extend (p:=fun i => Point i 89 (bill i 89)) (n:=40) point89_40 (extend point89_41 (extend point89_42 (extend point89_43 (extend point89_44 (extend point89_45 (extend point89_46 (extend point89_47 (extend point89_48 (extend point89_49 (extend point89_50 (extend point89_51 (extend point89_52 (extend point89_53 (extend point89_54 (extend point89_55 (extend point89_56 (extend point89_57 (extend point89_58 (extend point89_59 (extend point89_60 (extend point89_61 (extend point89_62 (extend point89_63 (extend point89_64 (extend point89_65 (extend point89_66 (extend point89_67 (extend point89_68 (extend point89_69 (extend point89_70 (extend point89_71 (extend point89_72 (extend point89_73 bottom)))))))))))))))))))))))))))))))))
end Wits.Gaussian.V14.P1B94.Debit
end
