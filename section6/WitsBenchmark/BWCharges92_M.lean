/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.P94Point
public import WitsBenchmark.BWDebitB
public import WitsBenchmark.P94Sheet86_M

@[expose] public section

/-! ### BWCharges92 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled92_25 : Wide.settled 25 92 (Weighted.first 25 92) (Weighted.second 25 92) (dCode 92) (RangePrice.mark 25 92) 428345 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_26 : Wide.settled 26 92 (Weighted.first 26 92) (Weighted.second 26 92) (dCode 92) (RangePrice.mark 26 92) 430420 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_27 : Wide.settled 27 92 (Weighted.first 27 92) (Weighted.second 27 92) (dCode 92) (RangePrice.mark 27 92) 432348 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_28 : Wide.settled 28 92 (Weighted.first 28 92) (Weighted.second 28 92) (dCode 92) (RangePrice.mark 28 92) 434456 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_29 : Wide.settled 29 92 (Weighted.first 29 92) (Weighted.second 29 92) (dCode 92) (RangePrice.mark 29 92) 436433 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_30 : Wide.settled 30 92 (Weighted.first 30 92) (Weighted.second 30 92) (dCode 92) (RangePrice.mark 30 92) 438574 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_31 : Wide.settled 31 92 (Weighted.first 31 92) (Weighted.second 31 92) (dCode 92) (RangePrice.mark 31 92) 440580 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_32 : Wide.settled 32 92 (Weighted.first 32 92) (Weighted.second 32 92) (dCode 92) (RangePrice.mark 32 92) 442751 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_33 : Wide.settled 33 92 (Weighted.first 33 92) (Weighted.second 33 92) (dCode 92) (RangePrice.mark 33 92) 444785 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_34 : Wide.settled 34 92 (Weighted.first 34 92) (Weighted.second 34 92) (dCode 92) (RangePrice.mark 34 92) 446984 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_35 : Wide.settled 35 92 (Weighted.first 35 92) (Weighted.second 35 92) (dCode 92) (RangePrice.mark 35 92) 449045 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_36 : Wide.settled 36 92 (Weighted.first 36 92) (Weighted.second 36 92) (dCode 92) (RangePrice.mark 36 92) 451272 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_37 : Wide.settled 37 92 (Weighted.first 37 92) (Weighted.second 37 92) (dCode 92) (RangePrice.mark 37 92) 453357 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_38 : Wide.settled 38 92 (Weighted.first 38 92) (Weighted.second 38 92) (dCode 92) (RangePrice.mark 38 92) 455611 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_39 : Wide.settled 39 92 (Weighted.first 39 92) (Weighted.second 39 92) (dCode 92) (RangePrice.mark 39 92) 457720 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_40 : Wide.settled 40 92 (Weighted.first 40 92) (Weighted.second 40 92) (dCode 92) (RangePrice.mark 40 92) 459998 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_41 : Wide.settled 41 92 (Weighted.first 41 92) (Weighted.second 41 92) (dCode 92) (RangePrice.mark 41 92) 462130 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_42 : Wide.settled 42 92 (Weighted.first 42 92) (Weighted.second 42 92) (dCode 92) (RangePrice.mark 42 92) 464433 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_43 : Wide.settled 43 92 (Weighted.first 43 92) (Weighted.second 43 92) (dCode 92) (RangePrice.mark 43 92) 466586 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_44 : Wide.settled 44 92 (Weighted.first 44 92) (Weighted.second 44 92) (dCode 92) (RangePrice.mark 44 92) 468890 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_45 : Wide.settled 45 92 (Weighted.first 45 92) (Weighted.second 45 92) (dCode 92) (RangePrice.mark 45 92) 471064 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_46 : Wide.settled 46 92 (Weighted.first 46 92) (Weighted.second 46 92) (dCode 92) (RangePrice.mark 46 92) 473411 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_47 : Wide.settled 47 92 (Weighted.first 47 92) (Weighted.second 47 92) (dCode 92) (RangePrice.mark 47 92) 475604 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_48 : Wide.settled 48 92 (Weighted.first 48 92) (Weighted.second 48 92) (dCode 92) (RangePrice.mark 48 92) 477972 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_49 : Wide.settled 49 92 (Weighted.first 49 92) (Weighted.second 49 92) (dCode 92) (RangePrice.mark 49 92) 480183 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_50 : Wide.settled 50 92 (Weighted.first 50 92) (Weighted.second 50 92) (dCode 92) (RangePrice.mark 50 92) 482571 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_51 : Wide.settled 51 92 (Weighted.first 51 92) (Weighted.second 51 92) (dCode 92) (RangePrice.mark 51 92) 484800 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_52 : Wide.settled 52 92 (Weighted.first 52 92) (Weighted.second 52 92) (dCode 92) (RangePrice.mark 52 92) 487208 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_53 : Wide.settled 53 92 (Weighted.first 53 92) (Weighted.second 53 92) (dCode 92) (RangePrice.mark 53 92) 489454 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_54 : Wide.settled 54 92 (Weighted.first 54 92) (Weighted.second 54 92) (dCode 92) (RangePrice.mark 54 92) 491880 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_55 : Wide.settled 55 92 (Weighted.first 55 92) (Weighted.second 55 92) (dCode 92) (RangePrice.mark 55 92) 494142 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_56 : Wide.settled 56 92 (Weighted.first 56 92) (Weighted.second 56 92) (dCode 92) (RangePrice.mark 56 92) 496586 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_57 : Wide.settled 57 92 (Weighted.first 57 92) (Weighted.second 57 92) (dCode 92) (RangePrice.mark 57 92) 498863 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_58 : Wide.settled 58 92 (Weighted.first 58 92) (Weighted.second 58 92) (dCode 92) (RangePrice.mark 58 92) 501302 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_59 : Wide.settled 59 92 (Weighted.first 59 92) (Weighted.second 59 92) (dCode 92) (RangePrice.mark 59 92) 503593 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_60 : Wide.settled 60 92 (Weighted.first 60 92) (Weighted.second 60 92) (dCode 92) (RangePrice.mark 60 92) 506071 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_61 : Wide.settled 61 92 (Weighted.first 61 92) (Weighted.second 61 92) (dCode 92) (RangePrice.mark 61 92) 508377 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_62 : Wide.settled 62 92 (Weighted.first 62 92) (Weighted.second 62 92) (dCode 92) (RangePrice.mark 62 92) 510871 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_63 : Wide.settled 63 92 (Weighted.first 63 92) (Weighted.second 63 92) (dCode 92) (RangePrice.mark 63 92) 513190 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_64 : Wide.settled 64 92 (Weighted.first 64 92) (Weighted.second 64 92) (dCode 92) (RangePrice.mark 64 92) 515699 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_65 : Wide.settled 65 92 (Weighted.first 65 92) (Weighted.second 65 92) (dCode 92) (RangePrice.mark 65 92) 518032 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_66 : Wide.settled 66 92 (Weighted.first 66 92) (Weighted.second 66 92) (dCode 92) (RangePrice.mark 66 92) 520556 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_67 : Wide.settled 67 92 (Weighted.first 67 92) (Weighted.second 67 92) (dCode 92) (RangePrice.mark 67 92) 522901 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_68 : Wide.settled 68 92 (Weighted.first 68 92) (Weighted.second 68 92) (dCode 92) (RangePrice.mark 68 92) 525440 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_69 : Wide.settled 69 92 (Weighted.first 69 92) (Weighted.second 69 92) (dCode 92) (RangePrice.mark 69 92) 527796 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_70 : Wide.settled 70 92 (Weighted.first 70 92) (Weighted.second 70 92) (dCode 92) (RangePrice.mark 70 92) 530349 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_71 : Wide.settled 71 92 (Weighted.first 71 92) (Weighted.second 71 92) (dCode 92) (RangePrice.mark 71 92) 532717 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_72 : Wide.settled 72 92 (Weighted.first 72 92) (Weighted.second 72 92) (dCode 92) (RangePrice.mark 72 92) 535259 := BW.Debit.settled_of (by decide +kernel)
theorem settled92_73 : Wide.settled 73 92 (Weighted.first 73 92) (Weighted.second 73 92) (dCode 92) (RangePrice.mark 73 92) 537638 := BW.Debit.settled_of (by decide +kernel)
open Wits.Gaussian.V14.P1B94.Isolated.B92
theorem point92_25 : Point 25 92 (bill 25 92) := Or.inl ⟨by decide +kernel,settled92_25⟩
theorem point92_26 : Point 26 92 (bill 26 92) := Or.inl ⟨by decide +kernel,settled92_26⟩
theorem point92_27 : Point 27 92 (bill 27 92) := Or.inl ⟨by decide +kernel,settled92_27⟩
theorem point92_28 : Point 28 92 (bill 28 92) := Or.inl ⟨by decide +kernel,settled92_28⟩
theorem point92_29 : Point 29 92 (bill 29 92) := Or.inl ⟨by decide +kernel,settled92_29⟩
theorem point92_30 : Point 30 92 (bill 30 92) := Or.inl ⟨by decide +kernel,settled92_30⟩
theorem point92_31 : Point 31 92 (bill 31 92) := Or.inl ⟨by decide +kernel,settled92_31⟩
theorem point92_32 : Point 32 92 (bill 32 92) := Or.inl ⟨by decide +kernel,settled92_32⟩
theorem point92_33 : Point 33 92 (bill 33 92) := Or.inl ⟨by decide +kernel,settled92_33⟩
theorem point92_34 : Point 34 92 (bill 34 92) := Or.inl ⟨by decide +kernel,settled92_34⟩
theorem point92_35 : Point 35 92 (bill 35 92) := Or.inl ⟨by decide +kernel,settled92_35⟩
theorem point92_36 : Point 36 92 (bill 36 92) := Or.inl ⟨by decide +kernel,settled92_36⟩
theorem point92_37 : Point 37 92 (bill 37 92) := Or.inl ⟨by decide +kernel,settled92_37⟩
theorem point92_38 : Point 38 92 (bill 38 92) := Or.inl ⟨by decide +kernel,settled92_38⟩
theorem point92_39 : Point 39 92 (bill 39 92) := Or.inl ⟨by decide +kernel,settled92_39⟩
theorem point92_40 : Point 40 92 (bill 40 92) := Or.inl ⟨by decide +kernel,settled92_40⟩
theorem point92_41 : Point 41 92 (bill 41 92) := Or.inl ⟨by decide +kernel,settled92_41⟩
theorem point92_42 : Point 42 92 (bill 42 92) := Or.inl ⟨by decide +kernel,settled92_42⟩
theorem point92_43 : Point 43 92 (bill 43 92) := Or.inl ⟨by decide +kernel,settled92_43⟩
theorem point92_44 : Point 44 92 (bill 44 92) := Or.inl ⟨by decide +kernel,settled92_44⟩
theorem point92_45 : Point 45 92 (bill 45 92) := Or.inl ⟨by decide +kernel,settled92_45⟩
theorem point92_46 : Point 46 92 (bill 46 92) := Or.inl ⟨by decide +kernel,settled92_46⟩
theorem point92_47 : Point 47 92 (bill 47 92) := Or.inl ⟨by decide +kernel,settled92_47⟩
theorem point92_48 : Point 48 92 (bill 48 92) := Or.inl ⟨by decide +kernel,settled92_48⟩
theorem point92_49 : Point 49 92 (bill 49 92) := Or.inl ⟨by decide +kernel,settled92_49⟩
theorem point92_50 : Point 50 92 (bill 50 92) := Or.inl ⟨by decide +kernel,settled92_50⟩
theorem point92_51 : Point 51 92 (bill 51 92) := Or.inl ⟨by decide +kernel,settled92_51⟩
theorem point92_52 : Point 52 92 (bill 52 92) := Or.inl ⟨by decide +kernel,settled92_52⟩
theorem point92_53 : Point 53 92 (bill 53 92) := Or.inl ⟨by decide +kernel,settled92_53⟩
theorem point92_54 : Point 54 92 (bill 54 92) := Or.inl ⟨by decide +kernel,settled92_54⟩
theorem point92_55 : Point 55 92 (bill 55 92) := Or.inl ⟨by decide +kernel,settled92_55⟩
theorem point92_56 : Point 56 92 (bill 56 92) := Or.inl ⟨by decide +kernel,settled92_56⟩
theorem point92_57 : Point 57 92 (bill 57 92) := Or.inl ⟨by decide +kernel,settled92_57⟩
theorem point92_58 : Point 58 92 (bill 58 92) := Or.inl ⟨by decide +kernel,settled92_58⟩
theorem point92_59 : Point 59 92 (bill 59 92) := Or.inl ⟨by decide +kernel,settled92_59⟩
theorem point92_60 : Point 60 92 (bill 60 92) := Or.inl ⟨by decide +kernel,settled92_60⟩
theorem point92_61 : Point 61 92 (bill 61 92) := Or.inl ⟨by decide +kernel,settled92_61⟩
theorem point92_62 : Point 62 92 (bill 62 92) := Or.inl ⟨by decide +kernel,settled92_62⟩
theorem point92_63 : Point 63 92 (bill 63 92) := Or.inl ⟨by decide +kernel,settled92_63⟩
theorem point92_64 : Point 64 92 (bill 64 92) := Or.inl ⟨by decide +kernel,settled92_64⟩
theorem point92_65 : Point 65 92 (bill 65 92) := Or.inl ⟨by decide +kernel,settled92_65⟩
theorem point92_66 : Point 66 92 (bill 66 92) := Or.inl ⟨by decide +kernel,settled92_66⟩
theorem point92_67 : Point 67 92 (bill 67 92) := Or.inl ⟨by decide +kernel,settled92_67⟩
theorem point92_68 : Point 68 92 (bill 68 92) := Or.inl ⟨by decide +kernel,settled92_68⟩
theorem point92_69 : Point 69 92 (bill 69 92) := Or.inl ⟨by decide +kernel,settled92_69⟩
theorem point92_70 : Point 70 92 (bill 70 92) := Or.inl ⟨by decide +kernel,settled92_70⟩
theorem point92_71 : Point 71 92 (bill 71 92) := Or.inl ⟨by decide +kernel,settled92_71⟩
theorem point92_72 : Point 72 92 (bill 72 92) := Or.inl ⟨by decide +kernel,settled92_72⟩
theorem point92_73 : Point 73 92 (bill 73 92) := Or.inl ⟨by decide +kernel,settled92_73⟩
theorem charges92 : ∀ i, i < 74 → A.floorIndex 92 ≤ i → Point i 92 (bill i 92) :=
  extend (p:=fun i => Point i 92 (bill i 92)) (n:=25) point92_25 (extend point92_26 (extend point92_27 (extend point92_28 (extend point92_29 (extend point92_30 (extend point92_31 (extend point92_32 (extend point92_33 (extend point92_34 (extend point92_35 (extend point92_36 (extend point92_37 (extend point92_38 (extend point92_39 (extend point92_40 (extend point92_41 (extend point92_42 (extend point92_43 (extend point92_44 (extend point92_45 (extend point92_46 (extend point92_47 (extend point92_48 (extend point92_49 (extend point92_50 (extend point92_51 (extend point92_52 (extend point92_53 (extend point92_54 (extend point92_55 (extend point92_56 (extend point92_57 (extend point92_58 (extend point92_59 (extend point92_60 (extend point92_61 (extend point92_62 (extend point92_63 (extend point92_64 (extend point92_65 (extend point92_66 (extend point92_67 (extend point92_68 (extend point92_69 (extend point92_70 (extend point92_71 (extend point92_72 (extend point92_73 bottom))))))))))))))))))))))))))))))))))))))))))))))))
end Wits.Gaussian.V14.P1B94.Debit
end

/-! ### BWCharges93 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled93_25 : Wide.settled 25 93 (Weighted.first 25 93) (Weighted.second 25 93) (dCode 93) (RangePrice.mark 25 93) 424961 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_26 : Wide.settled 26 93 (Weighted.first 26 93) (Weighted.second 26 93) (dCode 93) (RangePrice.mark 26 93) 427016 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_27 : Wide.settled 27 93 (Weighted.first 27 93) (Weighted.second 27 93) (dCode 93) (RangePrice.mark 27 93) 428944 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_28 : Wide.settled 28 93 (Weighted.first 28 93) (Weighted.second 28 93) (dCode 93) (RangePrice.mark 28 93) 431033 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_29 : Wide.settled 29 93 (Weighted.first 29 93) (Weighted.second 29 93) (dCode 93) (RangePrice.mark 29 93) 432992 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_30 : Wide.settled 30 93 (Weighted.first 30 93) (Weighted.second 30 93) (dCode 93) (RangePrice.mark 30 93) 435113 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_31 : Wide.settled 31 93 (Weighted.first 31 93) (Weighted.second 31 93) (dCode 93) (RangePrice.mark 31 93) 437101 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_32 : Wide.settled 32 93 (Weighted.first 32 93) (Weighted.second 32 93) (dCode 93) (RangePrice.mark 32 93) 439234 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_33 : Wide.settled 33 93 (Weighted.first 33 93) (Weighted.second 33 93) (dCode 93) (RangePrice.mark 33 93) 441250 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_34 : Wide.settled 34 93 (Weighted.first 34 93) (Weighted.second 34 93) (dCode 93) (RangePrice.mark 34 93) 443430 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_35 : Wide.settled 35 93 (Weighted.first 35 93) (Weighted.second 35 93) (dCode 93) (RangePrice.mark 35 93) 445473 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_36 : Wide.settled 36 93 (Weighted.first 36 93) (Weighted.second 36 93) (dCode 93) (RangePrice.mark 36 93) 447681 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_37 : Wide.settled 37 93 (Weighted.first 37 93) (Weighted.second 37 93) (dCode 93) (RangePrice.mark 37 93) 449749 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_38 : Wide.settled 38 93 (Weighted.first 38 93) (Weighted.second 38 93) (dCode 93) (RangePrice.mark 38 93) 451983 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_39 : Wide.settled 39 93 (Weighted.first 39 93) (Weighted.second 39 93) (dCode 93) (RangePrice.mark 39 93) 454075 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_40 : Wide.settled 40 93 (Weighted.first 40 93) (Weighted.second 40 93) (dCode 93) (RangePrice.mark 40 93) 456334 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_41 : Wide.settled 41 93 (Weighted.first 41 93) (Weighted.second 41 93) (dCode 93) (RangePrice.mark 41 93) 458449 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_42 : Wide.settled 42 93 (Weighted.first 42 93) (Weighted.second 42 93) (dCode 93) (RangePrice.mark 42 93) 460732 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_43 : Wide.settled 43 93 (Weighted.first 43 93) (Weighted.second 43 93) (dCode 93) (RangePrice.mark 43 93) 462868 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_44 : Wide.settled 44 93 (Weighted.first 44 93) (Weighted.second 44 93) (dCode 93) (RangePrice.mark 44 93) 465175 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_45 : Wide.settled 45 93 (Weighted.first 45 93) (Weighted.second 45 93) (dCode 93) (RangePrice.mark 45 93) 467332 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_46 : Wide.settled 46 93 (Weighted.first 46 93) (Weighted.second 46 93) (dCode 93) (RangePrice.mark 46 93) 469661 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_47 : Wide.settled 47 93 (Weighted.first 47 93) (Weighted.second 47 93) (dCode 93) (RangePrice.mark 47 93) 471837 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_48 : Wide.settled 48 93 (Weighted.first 48 93) (Weighted.second 48 93) (dCode 93) (RangePrice.mark 48 93) 474166 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_49 : Wide.settled 49 93 (Weighted.first 49 93) (Weighted.second 49 93) (dCode 93) (RangePrice.mark 49 93) 476360 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_50 : Wide.settled 50 93 (Weighted.first 50 93) (Weighted.second 50 93) (dCode 93) (RangePrice.mark 50 93) 478730 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_51 : Wide.settled 51 93 (Weighted.first 51 93) (Weighted.second 51 93) (dCode 93) (RangePrice.mark 51 93) 480943 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_52 : Wide.settled 52 93 (Weighted.first 52 93) (Weighted.second 52 93) (dCode 93) (RangePrice.mark 52 93) 483333 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_53 : Wide.settled 53 93 (Weighted.first 53 93) (Weighted.second 53 93) (dCode 93) (RangePrice.mark 53 93) 485562 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_54 : Wide.settled 54 93 (Weighted.first 54 93) (Weighted.second 54 93) (dCode 93) (RangePrice.mark 54 93) 487971 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_55 : Wide.settled 55 93 (Weighted.first 55 93) (Weighted.second 55 93) (dCode 93) (RangePrice.mark 55 93) 490216 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_56 : Wide.settled 56 93 (Weighted.first 56 93) (Weighted.second 56 93) (dCode 93) (RangePrice.mark 56 93) 492643 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_57 : Wide.settled 57 93 (Weighted.first 57 93) (Weighted.second 57 93) (dCode 93) (RangePrice.mark 57 93) 494904 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_58 : Wide.settled 58 93 (Weighted.first 58 93) (Weighted.second 58 93) (dCode 93) (RangePrice.mark 58 93) 497348 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_59 : Wide.settled 59 93 (Weighted.first 59 93) (Weighted.second 59 93) (dCode 93) (RangePrice.mark 59 93) 499624 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_60 : Wide.settled 60 93 (Weighted.first 60 93) (Weighted.second 60 93) (dCode 93) (RangePrice.mark 60 93) 502085 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_61 : Wide.settled 61 93 (Weighted.first 61 93) (Weighted.second 61 93) (dCode 93) (RangePrice.mark 61 93) 504375 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_62 : Wide.settled 62 93 (Weighted.first 62 93) (Weighted.second 62 93) (dCode 93) (RangePrice.mark 62 93) 506828 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_63 : Wide.settled 63 93 (Weighted.first 63 93) (Weighted.second 63 93) (dCode 93) (RangePrice.mark 63 93) 509132 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_64 : Wide.settled 64 93 (Weighted.first 64 93) (Weighted.second 64 93) (dCode 93) (RangePrice.mark 64 93) 511624 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_65 : Wide.settled 65 93 (Weighted.first 65 93) (Weighted.second 65 93) (dCode 93) (RangePrice.mark 65 93) 513941 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_66 : Wide.settled 66 93 (Weighted.first 66 93) (Weighted.second 66 93) (dCode 93) (RangePrice.mark 66 93) 516449 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_67 : Wide.settled 67 93 (Weighted.first 67 93) (Weighted.second 67 93) (dCode 93) (RangePrice.mark 67 93) 518778 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_68 : Wide.settled 68 93 (Weighted.first 68 93) (Weighted.second 68 93) (dCode 93) (RangePrice.mark 68 93) 521301 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_69 : Wide.settled 69 93 (Weighted.first 69 93) (Weighted.second 69 93) (dCode 93) (RangePrice.mark 69 93) 523642 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_70 : Wide.settled 70 93 (Weighted.first 70 93) (Weighted.second 70 93) (dCode 93) (RangePrice.mark 70 93) 526179 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_71 : Wide.settled 71 93 (Weighted.first 71 93) (Weighted.second 71 93) (dCode 93) (RangePrice.mark 71 93) 528532 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_72 : Wide.settled 72 93 (Weighted.first 72 93) (Weighted.second 72 93) (dCode 93) (RangePrice.mark 72 93) 531083 := BW.Debit.settled_of (by decide +kernel)
theorem settled93_73 : Wide.settled 73 93 (Weighted.first 73 93) (Weighted.second 73 93) (dCode 93) (RangePrice.mark 73 93) 533447 := BW.Debit.settled_of (by decide +kernel)
open Wits.Gaussian.V14.P1B94.Isolated.B92
theorem point93_25 : Point 25 93 (bill 25 93) := Or.inl ⟨by decide +kernel,settled93_25⟩
theorem point93_26 : Point 26 93 (bill 26 93) := Or.inl ⟨by decide +kernel,settled93_26⟩
theorem point93_27 : Point 27 93 (bill 27 93) := Or.inl ⟨by decide +kernel,settled93_27⟩
theorem point93_28 : Point 28 93 (bill 28 93) := Or.inl ⟨by decide +kernel,settled93_28⟩
theorem point93_29 : Point 29 93 (bill 29 93) := Or.inl ⟨by decide +kernel,settled93_29⟩
theorem point93_30 : Point 30 93 (bill 30 93) := Or.inl ⟨by decide +kernel,settled93_30⟩
theorem point93_31 : Point 31 93 (bill 31 93) := Or.inl ⟨by decide +kernel,settled93_31⟩
theorem point93_32 : Point 32 93 (bill 32 93) := Or.inl ⟨by decide +kernel,settled93_32⟩
theorem point93_33 : Point 33 93 (bill 33 93) := Or.inl ⟨by decide +kernel,settled93_33⟩
theorem point93_34 : Point 34 93 (bill 34 93) := Or.inl ⟨by decide +kernel,settled93_34⟩
theorem point93_35 : Point 35 93 (bill 35 93) := Or.inl ⟨by decide +kernel,settled93_35⟩
theorem point93_36 : Point 36 93 (bill 36 93) := Or.inl ⟨by decide +kernel,settled93_36⟩
theorem point93_37 : Point 37 93 (bill 37 93) := Or.inl ⟨by decide +kernel,settled93_37⟩
theorem point93_38 : Point 38 93 (bill 38 93) := Or.inl ⟨by decide +kernel,settled93_38⟩
theorem point93_39 : Point 39 93 (bill 39 93) := Or.inl ⟨by decide +kernel,settled93_39⟩
theorem point93_40 : Point 40 93 (bill 40 93) := Or.inl ⟨by decide +kernel,settled93_40⟩
theorem point93_41 : Point 41 93 (bill 41 93) := Or.inl ⟨by decide +kernel,settled93_41⟩
theorem point93_42 : Point 42 93 (bill 42 93) := Or.inl ⟨by decide +kernel,settled93_42⟩
theorem point93_43 : Point 43 93 (bill 43 93) := Or.inl ⟨by decide +kernel,settled93_43⟩
theorem point93_44 : Point 44 93 (bill 44 93) := Or.inl ⟨by decide +kernel,settled93_44⟩
theorem point93_45 : Point 45 93 (bill 45 93) := Or.inl ⟨by decide +kernel,settled93_45⟩
theorem point93_46 : Point 46 93 (bill 46 93) := Or.inl ⟨by decide +kernel,settled93_46⟩
theorem point93_47 : Point 47 93 (bill 47 93) := Or.inl ⟨by decide +kernel,settled93_47⟩
theorem point93_48 : Point 48 93 (bill 48 93) := Or.inl ⟨by decide +kernel,settled93_48⟩
theorem point93_49 : Point 49 93 (bill 49 93) := Or.inl ⟨by decide +kernel,settled93_49⟩
theorem point93_50 : Point 50 93 (bill 50 93) := Or.inl ⟨by decide +kernel,settled93_50⟩
theorem point93_51 : Point 51 93 (bill 51 93) := Or.inl ⟨by decide +kernel,settled93_51⟩
theorem point93_52 : Point 52 93 (bill 52 93) := Or.inl ⟨by decide +kernel,settled93_52⟩
theorem point93_53 : Point 53 93 (bill 53 93) := Or.inl ⟨by decide +kernel,settled93_53⟩
theorem point93_54 : Point 54 93 (bill 54 93) := Or.inl ⟨by decide +kernel,settled93_54⟩
theorem point93_55 : Point 55 93 (bill 55 93) := Or.inl ⟨by decide +kernel,settled93_55⟩
theorem point93_56 : Point 56 93 (bill 56 93) := Or.inl ⟨by decide +kernel,settled93_56⟩
theorem point93_57 : Point 57 93 (bill 57 93) := Or.inl ⟨by decide +kernel,settled93_57⟩
theorem point93_58 : Point 58 93 (bill 58 93) := Or.inl ⟨by decide +kernel,settled93_58⟩
theorem point93_59 : Point 59 93 (bill 59 93) := Or.inl ⟨by decide +kernel,settled93_59⟩
theorem point93_60 : Point 60 93 (bill 60 93) := Or.inl ⟨by decide +kernel,settled93_60⟩
theorem point93_61 : Point 61 93 (bill 61 93) := Or.inl ⟨by decide +kernel,settled93_61⟩
theorem point93_62 : Point 62 93 (bill 62 93) := Or.inl ⟨by decide +kernel,settled93_62⟩
theorem point93_63 : Point 63 93 (bill 63 93) := Or.inl ⟨by decide +kernel,settled93_63⟩
theorem point93_64 : Point 64 93 (bill 64 93) := Or.inl ⟨by decide +kernel,settled93_64⟩
theorem point93_65 : Point 65 93 (bill 65 93) := Or.inl ⟨by decide +kernel,settled93_65⟩
theorem point93_66 : Point 66 93 (bill 66 93) := Or.inl ⟨by decide +kernel,settled93_66⟩
theorem point93_67 : Point 67 93 (bill 67 93) := Or.inl ⟨by decide +kernel,settled93_67⟩
theorem point93_68 : Point 68 93 (bill 68 93) := Or.inl ⟨by decide +kernel,settled93_68⟩
theorem point93_69 : Point 69 93 (bill 69 93) := Or.inl ⟨by decide +kernel,settled93_69⟩
theorem point93_70 : Point 70 93 (bill 70 93) := Or.inl ⟨by decide +kernel,settled93_70⟩
theorem point93_71 : Point 71 93 (bill 71 93) := Or.inl ⟨by decide +kernel,settled93_71⟩
theorem point93_72 : Point 72 93 (bill 72 93) := Or.inl ⟨by decide +kernel,settled93_72⟩
theorem point93_73 : Point 73 93 (bill 73 93) := Or.inl ⟨by decide +kernel,settled93_73⟩
theorem charges93 : ∀ i, i < 74 → A.floorIndex 93 ≤ i → Point i 93 (bill i 93) :=
  extend (p:=fun i => Point i 93 (bill i 93)) (n:=25) point93_25 (extend point93_26 (extend point93_27 (extend point93_28 (extend point93_29 (extend point93_30 (extend point93_31 (extend point93_32 (extend point93_33 (extend point93_34 (extend point93_35 (extend point93_36 (extend point93_37 (extend point93_38 (extend point93_39 (extend point93_40 (extend point93_41 (extend point93_42 (extend point93_43 (extend point93_44 (extend point93_45 (extend point93_46 (extend point93_47 (extend point93_48 (extend point93_49 (extend point93_50 (extend point93_51 (extend point93_52 (extend point93_53 (extend point93_54 (extend point93_55 (extend point93_56 (extend point93_57 (extend point93_58 (extend point93_59 (extend point93_60 (extend point93_61 (extend point93_62 (extend point93_63 (extend point93_64 (extend point93_65 (extend point93_66 (extend point93_67 (extend point93_68 (extend point93_69 (extend point93_70 (extend point93_71 (extend point93_72 (extend point93_73 bottom))))))))))))))))))))))))))))))))))))))))))))))))
end Wits.Gaussian.V14.P1B94.Debit
end
