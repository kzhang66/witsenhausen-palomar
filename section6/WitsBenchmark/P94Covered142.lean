/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Cover
public import WitsBenchmark.P94Sheet142
public import WitsBenchmark.BWCharges136_M

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
open Wits.Gaussian.V14.P1B94.Isolated.B142
theorem done142_0 : Amount 0 142 (bill 0 142) := Or.inl ⟨by decide +kernel,settled142_0⟩
theorem done142_1 : Amount 1 142 (bill 1 142) := Or.inl ⟨by decide +kernel,settled142_1⟩
theorem done142_2 : Amount 2 142 (bill 2 142) := Or.inl ⟨by decide +kernel,settled142_2⟩
theorem done142_3 : Amount 3 142 (bill 3 142) := Or.inl ⟨by decide +kernel,settled142_3⟩
theorem done142_4 : Amount 4 142 (bill 4 142) := Or.inl ⟨by decide +kernel,settled142_4⟩
theorem done142_5 : Amount 5 142 (bill 5 142) := Or.inl ⟨by decide +kernel,settled142_5⟩
theorem done142_6 : Amount 6 142 (bill 6 142) := Or.inl ⟨by decide +kernel,settled142_6⟩
theorem done142_7 : Amount 7 142 (bill 7 142) := Or.inl ⟨by decide +kernel,settled142_7⟩
theorem done142_8 : Amount 8 142 (bill 8 142) := Or.inl ⟨by decide +kernel,settled142_8⟩
theorem done142_9 : Amount 9 142 (bill 9 142) := Or.inl ⟨by decide +kernel,settled142_9⟩
theorem done142_10 : Amount 10 142 (bill 10 142) := Or.inl ⟨by decide +kernel,settled142_10⟩
theorem done142_11 : Amount 11 142 (bill 11 142) := Or.inl ⟨by decide +kernel,settled142_11⟩
theorem done142_12 : Amount 12 142 (bill 12 142) := Or.inl ⟨by decide +kernel,settled142_12⟩
theorem done142_13 : Amount 13 142 (bill 13 142) := Or.inl ⟨by decide +kernel,settled142_13⟩
theorem done142_14 : Amount 14 142 (bill 14 142) := Or.inl ⟨by decide +kernel,settled142_14⟩
theorem done142_15 : Amount 15 142 (bill 15 142) := Or.inl ⟨by decide +kernel,settled142_15⟩
theorem done142_16 : Amount 16 142 (bill 16 142) := Or.inl ⟨by decide +kernel,settled142_16⟩
theorem done142_17 : Amount 17 142 (bill 17 142) := Or.inl ⟨by decide +kernel,settled142_17⟩
theorem done142_18 : Amount 18 142 (bill 18 142) := Or.inl ⟨by decide +kernel,settled142_18⟩
theorem done142_19 : Amount 19 142 (bill 19 142) := Or.inl ⟨by decide +kernel,settled142_19⟩
theorem done142_20 : Amount 20 142 (bill 20 142) := Or.inl ⟨by decide +kernel,settled142_20⟩
theorem done142_21 : Amount 21 142 (bill 21 142) := Or.inl ⟨by decide +kernel,settled142_21⟩
theorem done142_22 : Amount 22 142 (bill 22 142) := Or.inl ⟨by decide +kernel,settled142_22⟩
theorem done142_23 : Amount 23 142 (bill 23 142) := Or.inl ⟨by decide +kernel,settled142_23⟩
theorem done142_24 : Amount 24 142 (bill 24 142) := Or.inl ⟨by decide +kernel,settled142_24⟩
theorem done142_25 : Amount 25 142 (bill 25 142) := Or.inl ⟨by decide +kernel,settled142_25⟩
theorem done142_26 : Amount 26 142 (bill 26 142) := Or.inl ⟨by decide +kernel,settled142_26⟩
theorem done142_27 : Amount 27 142 (bill 27 142) := Or.inl ⟨by decide +kernel,settled142_27⟩
theorem done142_28 : Amount 28 142 (bill 28 142) := Or.inl ⟨by decide +kernel,settled142_28⟩
theorem done142_29 : Amount 29 142 (bill 29 142) := Or.inl ⟨by decide +kernel,settled142_29⟩
theorem done142_30 : Amount 30 142 (bill 30 142) := Or.inl ⟨by decide +kernel,settled142_30⟩
theorem done142_31 : Amount 31 142 (bill 31 142) := Or.inl ⟨by decide +kernel,settled142_31⟩
theorem done142_32 : Amount 32 142 (bill 32 142) := Or.inl ⟨by decide +kernel,settled142_32⟩
theorem done142_33 : Amount 33 142 (bill 33 142) := Or.inl ⟨by decide +kernel,settled142_33⟩
theorem done142_34 : Amount 34 142 (bill 34 142) := Or.inl ⟨by decide +kernel,settled142_34⟩
theorem done142_35 : Amount 35 142 (bill 35 142) := Or.inl ⟨by decide +kernel,settled142_35⟩
theorem done142_36 : Amount 36 142 (bill 36 142) := Or.inl ⟨by decide +kernel,settled142_36⟩
theorem done142_37 : Amount 37 142 (bill 37 142) := Or.inl ⟨by decide +kernel,settled142_37⟩
theorem done142_38 : Amount 38 142 (bill 38 142) := Or.inl ⟨by decide +kernel,settled142_38⟩
theorem done142_39 : Amount 39 142 (bill 39 142) := Or.inl ⟨by decide +kernel,settled142_39⟩
theorem done142_40 : Amount 40 142 (bill 40 142) := Or.inl ⟨by decide +kernel,settled142_40⟩
theorem done142_41 : Amount 41 142 (bill 41 142) := Or.inl ⟨by decide +kernel,settled142_41⟩
theorem done142_42 : Amount 42 142 (bill 42 142) := Or.inl ⟨by decide +kernel,settled142_42⟩
theorem done142_43 : Amount 43 142 (bill 43 142) := Or.inl ⟨by decide +kernel,settled142_43⟩
theorem done142_44 : Amount 44 142 (bill 44 142) := Or.inl ⟨by decide +kernel,settled142_44⟩
theorem done142_45 : Amount 45 142 (bill 45 142) := Or.inl ⟨by decide +kernel,settled142_45⟩
theorem done142_46 : Amount 46 142 (bill 46 142) := Or.inl ⟨by decide +kernel,settled142_46⟩
theorem done142_47 : Amount 47 142 (bill 47 142) := Or.inl ⟨by decide +kernel,settled142_47⟩
theorem done142_48 : Amount 48 142 (bill 48 142) := Or.inl ⟨by decide +kernel,settled142_48⟩
theorem done142_49 : Amount 49 142 (bill 49 142) := Or.inl ⟨by decide +kernel,settled142_49⟩
theorem done142_50 : Amount 50 142 (bill 50 142) := Or.inl ⟨by decide +kernel,settled142_50⟩
theorem done142_51 : Amount 51 142 (bill 51 142) := Or.inl ⟨by decide +kernel,settled142_51⟩
theorem done142_52 : Amount 52 142 (bill 52 142) := Or.inl ⟨by decide +kernel,settled142_52⟩
theorem done142_53 : Amount 53 142 (bill 53 142) := Or.inl ⟨by decide +kernel,settled142_53⟩
theorem done142_54 : Amount 54 142 (bill 54 142) := Or.inl ⟨by decide +kernel,settled142_54⟩
theorem done142_55 : Amount 55 142 (bill 55 142) := Or.inl ⟨by decide +kernel,settled142_55⟩
theorem done142_56 : Amount 56 142 (bill 56 142) := Or.inl ⟨by decide +kernel,settled142_56⟩
theorem done142_57 : Amount 57 142 (bill 57 142) := Or.inl ⟨by decide +kernel,settled142_57⟩
theorem done142_58 : Amount 58 142 (bill 58 142) := Or.inl ⟨by decide +kernel,settled142_58⟩
theorem done142_59 : Amount 59 142 (bill 59 142) := Or.inl ⟨by decide +kernel,settled142_59⟩
theorem done142_60 : Amount 60 142 (bill 60 142) := Or.inl ⟨by decide +kernel,settled142_60⟩
theorem done142_61 : Amount 61 142 (bill 61 142) := Or.inl ⟨by decide +kernel,settled142_61⟩
theorem done142_62 : Amount 62 142 (bill 62 142) := Or.inl ⟨by decide +kernel,settled142_62⟩
theorem done142_63 : Amount 63 142 (bill 63 142) := Or.inl ⟨by decide +kernel,settled142_63⟩
theorem done142_64 : Amount 64 142 (bill 64 142) := Or.inl ⟨by decide +kernel,settled142_64⟩
theorem done142_65 : Amount 65 142 (bill 65 142) := Or.inl ⟨by decide +kernel,settled142_65⟩
theorem done142_66 : Amount 66 142 (bill 66 142) := Or.inl ⟨by decide +kernel,settled142_66⟩
theorem done142_67 : Amount 67 142 (bill 67 142) := Or.inl ⟨by decide +kernel,settled142_67⟩
theorem done142_68 : Amount 68 142 (bill 68 142) := Or.inl ⟨by decide +kernel,settled142_68⟩
theorem done142_69 : Amount 69 142 (bill 69 142) := Or.inl ⟨by decide +kernel,settled142_69⟩
theorem done142_70 : Amount 70 142 (bill 70 142) := Or.inl ⟨by decide +kernel,settled142_70⟩
theorem done142_71 : Amount 71 142 (bill 71 142) := Or.inl ⟨by decide +kernel,settled142_71⟩
theorem done142_72 : Amount 72 142 (bill 72 142) := Or.inl ⟨by decide +kernel,settled142_72⟩
theorem done142_73 : Amount 73 142 (bill 73 142) := Or.inl ⟨by decide +kernel,settled142_73⟩
theorem covered142 : Covered A bill 142 :=
  extend (p:=fun i => Amount i 142 (bill i 142)) (n:=0) done142_0 (extend done142_1 (extend done142_2 (extend done142_3 (extend done142_4 (extend done142_5 (extend done142_6 (extend done142_7 (extend done142_8 (extend done142_9 (extend done142_10 (extend done142_11 (extend done142_12 (extend done142_13 (extend done142_14 (extend done142_15 (extend done142_16 (extend done142_17 (extend done142_18 (extend done142_19 (extend done142_20 (extend done142_21 (extend done142_22 (extend done142_23 (extend done142_24 (extend done142_25 (extend done142_26 (extend done142_27 (extend done142_28 (extend done142_29 (extend done142_30 (extend done142_31 (extend done142_32 (extend done142_33 (extend done142_34 (extend done142_35 (extend done142_36 (extend done142_37 (extend done142_38 (extend done142_39 (extend done142_40 (extend done142_41 (extend done142_42 (extend done142_43 (extend done142_44 (extend done142_45 (extend done142_46 (extend done142_47 (extend done142_48 (extend done142_49 (extend done142_50 (extend done142_51 (extend done142_52 (extend done142_53 (extend done142_54 (extend done142_55 (extend done142_56 (extend done142_57 (extend done142_58 (extend done142_59 (extend done142_60 (extend done142_61 (extend done142_62 (extend done142_63 (extend done142_64 (extend done142_65 (extend done142_66 (extend done142_67 (extend done142_68 (extend done142_69 (extend done142_70 (extend done142_71 (extend done142_72 (extend done142_73 bottom)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Wits.Gaussian.V14.P1B94.Debit
