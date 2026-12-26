/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Cover
public import WitsBenchmark.P94Sheet136
public import WitsBenchmark.BWCharges136_M

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
open Wits.Gaussian.V14.P1B94.Isolated.B136
theorem done136_0 : Amount 0 136 (bill 0 136) := Or.inl ⟨by decide +kernel,settled136_0⟩
theorem done136_1 : Amount 1 136 (bill 1 136) := Or.inl ⟨by decide +kernel,settled136_1⟩
theorem done136_2 : Amount 2 136 (bill 2 136) := Or.inl ⟨by decide +kernel,settled136_2⟩
theorem done136_3 : Amount 3 136 (bill 3 136) := Or.inl ⟨by decide +kernel,settled136_3⟩
theorem done136_4 : Amount 4 136 (bill 4 136) := Or.inl ⟨by decide +kernel,settled136_4⟩
theorem done136_5 : Amount 5 136 (bill 5 136) := Or.inl ⟨by decide +kernel,settled136_5⟩
theorem done136_6 : Amount 6 136 (bill 6 136) := Or.inl ⟨by decide +kernel,settled136_6⟩
theorem done136_7 : Amount 7 136 (bill 7 136) := Or.inl ⟨by decide +kernel,settled136_7⟩
theorem done136_8 : Amount 8 136 (bill 8 136) := Or.inl ⟨by decide +kernel,settled136_8⟩
theorem done136_9 : Amount 9 136 (bill 9 136) := Or.inl ⟨by decide +kernel,settled136_9⟩
theorem done136_10 : Amount 10 136 (bill 10 136) := Or.inl ⟨by decide +kernel,settled136_10⟩
theorem done136_11 : Amount 11 136 (bill 11 136) := Or.inl ⟨by decide +kernel,settled136_11⟩
theorem done136_12 : Amount 12 136 (bill 12 136) := Or.inl ⟨by decide +kernel,settled136_12⟩
theorem done136_13 : Amount 13 136 (bill 13 136) := Or.inl ⟨by decide +kernel,settled136_13⟩
theorem done136_14 : Amount 14 136 (bill 14 136) := Or.inl ⟨by decide +kernel,settled136_14⟩
theorem done136_15 : Amount 15 136 (bill 15 136) := Or.inl ⟨by decide +kernel,settled136_15⟩
theorem done136_16 : Amount 16 136 (bill 16 136) := Or.inl ⟨by decide +kernel,settled136_16⟩
theorem done136_17 : Amount 17 136 (bill 17 136) := Or.inl ⟨by decide +kernel,settled136_17⟩
theorem done136_18 : Amount 18 136 (bill 18 136) := Or.inl ⟨by decide +kernel,settled136_18⟩
theorem done136_19 : Amount 19 136 (bill 19 136) := Or.inl ⟨by decide +kernel,settled136_19⟩
theorem done136_20 : Amount 20 136 (bill 20 136) := Or.inl ⟨by decide +kernel,settled136_20⟩
theorem done136_21 : Amount 21 136 (bill 21 136) := Or.inl ⟨by decide +kernel,settled136_21⟩
theorem done136_22 : Amount 22 136 (bill 22 136) := Or.inl ⟨by decide +kernel,settled136_22⟩
theorem done136_23 : Amount 23 136 (bill 23 136) := Or.inl ⟨by decide +kernel,settled136_23⟩
theorem done136_24 : Amount 24 136 (bill 24 136) := Or.inl ⟨by decide +kernel,settled136_24⟩
theorem done136_25 : Amount 25 136 (bill 25 136) := Or.inl ⟨by decide +kernel,settled136_25⟩
theorem done136_26 : Amount 26 136 (bill 26 136) := Or.inl ⟨by decide +kernel,settled136_26⟩
theorem done136_27 : Amount 27 136 (bill 27 136) := Or.inl ⟨by decide +kernel,settled136_27⟩
theorem done136_28 : Amount 28 136 (bill 28 136) := Or.inl ⟨by decide +kernel,settled136_28⟩
theorem done136_29 : Amount 29 136 (bill 29 136) := Or.inl ⟨by decide +kernel,settled136_29⟩
theorem done136_30 : Amount 30 136 (bill 30 136) := Or.inl ⟨by decide +kernel,settled136_30⟩
theorem done136_31 : Amount 31 136 (bill 31 136) := Or.inl ⟨by decide +kernel,settled136_31⟩
theorem done136_32 : Amount 32 136 (bill 32 136) := Or.inl ⟨by decide +kernel,settled136_32⟩
theorem done136_33 : Amount 33 136 (bill 33 136) := Or.inl ⟨by decide +kernel,settled136_33⟩
theorem done136_34 : Amount 34 136 (bill 34 136) := Or.inl ⟨by decide +kernel,settled136_34⟩
theorem done136_35 : Amount 35 136 (bill 35 136) := Or.inl ⟨by decide +kernel,settled136_35⟩
theorem done136_36 : Amount 36 136 (bill 36 136) := Or.inl ⟨by decide +kernel,settled136_36⟩
theorem done136_37 : Amount 37 136 (bill 37 136) := Or.inl ⟨by decide +kernel,settled136_37⟩
theorem done136_38 : Amount 38 136 (bill 38 136) := Or.inl ⟨by decide +kernel,settled136_38⟩
theorem done136_39 : Amount 39 136 (bill 39 136) := Or.inl ⟨by decide +kernel,settled136_39⟩
theorem done136_40 : Amount 40 136 (bill 40 136) := Or.inl ⟨by decide +kernel,settled136_40⟩
theorem done136_41 : Amount 41 136 (bill 41 136) := Or.inl ⟨by decide +kernel,settled136_41⟩
theorem done136_42 : Amount 42 136 (bill 42 136) := Or.inl ⟨by decide +kernel,settled136_42⟩
theorem done136_43 : Amount 43 136 (bill 43 136) := Or.inl ⟨by decide +kernel,settled136_43⟩
theorem done136_44 : Amount 44 136 (bill 44 136) := Or.inl ⟨by decide +kernel,settled136_44⟩
theorem done136_45 : Amount 45 136 (bill 45 136) := Or.inl ⟨by decide +kernel,settled136_45⟩
theorem done136_46 : Amount 46 136 (bill 46 136) := Or.inl ⟨by decide +kernel,settled136_46⟩
theorem done136_47 : Amount 47 136 (bill 47 136) := Or.inl ⟨by decide +kernel,settled136_47⟩
theorem done136_48 : Amount 48 136 (bill 48 136) := Or.inl ⟨by decide +kernel,settled136_48⟩
theorem done136_49 : Amount 49 136 (bill 49 136) := Or.inl ⟨by decide +kernel,settled136_49⟩
theorem done136_50 : Amount 50 136 (bill 50 136) := Or.inl ⟨by decide +kernel,settled136_50⟩
theorem done136_51 : Amount 51 136 (bill 51 136) := Or.inl ⟨by decide +kernel,settled136_51⟩
theorem done136_52 : Amount 52 136 (bill 52 136) := Or.inl ⟨by decide +kernel,settled136_52⟩
theorem done136_53 : Amount 53 136 (bill 53 136) := Or.inl ⟨by decide +kernel,settled136_53⟩
theorem done136_54 : Amount 54 136 (bill 54 136) := Or.inl ⟨by decide +kernel,settled136_54⟩
theorem done136_55 : Amount 55 136 (bill 55 136) := Or.inl ⟨by decide +kernel,settled136_55⟩
theorem done136_56 : Amount 56 136 (bill 56 136) := Or.inl ⟨by decide +kernel,settled136_56⟩
theorem done136_57 : Amount 57 136 (bill 57 136) := Or.inl ⟨by decide +kernel,settled136_57⟩
theorem done136_58 : Amount 58 136 (bill 58 136) := Or.inl ⟨by decide +kernel,settled136_58⟩
theorem done136_59 : Amount 59 136 (bill 59 136) := Or.inl ⟨by decide +kernel,settled136_59⟩
theorem done136_60 : Amount 60 136 (bill 60 136) := Or.inl ⟨by decide +kernel,settled136_60⟩
theorem done136_61 : Amount 61 136 (bill 61 136) := Or.inl ⟨by decide +kernel,settled136_61⟩
theorem done136_62 : Amount 62 136 (bill 62 136) := Or.inl ⟨by decide +kernel,settled136_62⟩
theorem done136_63 : Amount 63 136 (bill 63 136) := Or.inr ⟨by decide +kernel,settled136_63⟩
theorem done136_64 : Amount 64 136 (bill 64 136) := Or.inl ⟨by decide +kernel,settled136_64⟩
theorem done136_65 : Amount 65 136 (bill 65 136) := Or.inl ⟨by decide +kernel,settled136_65⟩
theorem done136_66 : Amount 66 136 (bill 66 136) := Or.inl ⟨by decide +kernel,settled136_66⟩
theorem done136_67 : Amount 67 136 (bill 67 136) := Or.inl ⟨by decide +kernel,settled136_67⟩
theorem done136_68 : Amount 68 136 (bill 68 136) := Or.inl ⟨by decide +kernel,settled136_68⟩
theorem done136_69 : Amount 69 136 (bill 69 136) := Or.inl ⟨by decide +kernel,settled136_69⟩
theorem done136_70 : Amount 70 136 (bill 70 136) := Or.inl ⟨by decide +kernel,settled136_70⟩
theorem done136_71 : Amount 71 136 (bill 71 136) := Or.inl ⟨by decide +kernel,settled136_71⟩
theorem done136_72 : Amount 72 136 (bill 72 136) := Or.inl ⟨by decide +kernel,settled136_72⟩
theorem done136_73 : Amount 73 136 (bill 73 136) := Or.inl ⟨by decide +kernel,settled136_73⟩
theorem covered136 : Covered A bill 136 :=
  extend (p:=fun i => Amount i 136 (bill i 136)) (n:=0) done136_0 (extend done136_1 (extend done136_2 (extend done136_3 (extend done136_4 (extend done136_5 (extend done136_6 (extend done136_7 (extend done136_8 (extend done136_9 (extend done136_10 (extend done136_11 (extend done136_12 (extend done136_13 (extend done136_14 (extend done136_15 (extend done136_16 (extend done136_17 (extend done136_18 (extend done136_19 (extend done136_20 (extend done136_21 (extend done136_22 (extend done136_23 (extend done136_24 (extend done136_25 (extend done136_26 (extend done136_27 (extend done136_28 (extend done136_29 (extend done136_30 (extend done136_31 (extend done136_32 (extend done136_33 (extend done136_34 (extend done136_35 (extend done136_36 (extend done136_37 (extend done136_38 (extend done136_39 (extend done136_40 (extend done136_41 (extend done136_42 (extend done136_43 (extend done136_44 (extend done136_45 (extend done136_46 (extend done136_47 (extend done136_48 (extend done136_49 (extend done136_50 (extend done136_51 (extend done136_52 (extend done136_53 (extend done136_54 (extend done136_55 (extend done136_56 (extend done136_57 (extend done136_58 (extend done136_59 (extend done136_60 (extend done136_61 (extend done136_62 (extend done136_63 (extend done136_64 (extend done136_65 (extend done136_66 (extend done136_67 (extend done136_68 (extend done136_69 (extend done136_70 (extend done136_71 (extend done136_72 (extend done136_73 bottom)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Wits.Gaussian.V14.P1B94.Debit
