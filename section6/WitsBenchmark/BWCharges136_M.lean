/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.P94Point
public import WitsBenchmark.BWDebitB

@[expose] public section

/-! ### BWCharges136 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled136_0 : Wide.settled 0 136 (Weighted.first 0 136) (Weighted.second 0 136) (dCode 136) (RangePrice.mark 0 136) 274668 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_1 : Wide.settled 1 136 (Weighted.first 1 136) (Weighted.second 1 136) (dCode 136) (RangePrice.mark 1 136) 275176 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_2 : Wide.settled 2 136 (Weighted.first 2 136) (Weighted.second 2 136) (dCode 136) (RangePrice.mark 2 136) 275805 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_3 : Wide.settled 3 136 (Weighted.first 3 136) (Weighted.second 3 136) (dCode 136) (RangePrice.mark 3 136) 276377 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_4 : Wide.settled 4 136 (Weighted.first 4 136) (Weighted.second 4 136) (dCode 136) (RangePrice.mark 4 136) 277071 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_5 : Wide.settled 5 136 (Weighted.first 5 136) (Weighted.second 5 136) (dCode 136) (RangePrice.mark 5 136) 277705 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_6 : Wide.settled 6 136 (Weighted.first 6 136) (Weighted.second 6 136) (dCode 136) (RangePrice.mark 6 136) 278460 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_7 : Wide.settled 7 136 (Weighted.first 7 136) (Weighted.second 7 136) (dCode 136) (RangePrice.mark 7 136) 279152 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_8 : Wide.settled 8 136 (Weighted.first 8 136) (Weighted.second 8 136) (dCode 136) (RangePrice.mark 8 136) 279966 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_9 : Wide.settled 9 136 (Weighted.first 9 136) (Weighted.second 9 136) (dCode 136) (RangePrice.mark 9 136) 280716 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_10 : Wide.settled 10 136 (Weighted.first 10 136) (Weighted.second 10 136) (dCode 136) (RangePrice.mark 10 136) 281586 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_11 : Wide.settled 11 136 (Weighted.first 11 136) (Weighted.second 11 136) (dCode 136) (RangePrice.mark 11 136) 282389 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_12 : Wide.settled 12 136 (Weighted.first 12 136) (Weighted.second 12 136) (dCode 136) (RangePrice.mark 12 136) 283313 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_13 : Wide.settled 13 136 (Weighted.first 13 136) (Weighted.second 13 136) (dCode 136) (RangePrice.mark 13 136) 284167 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_14 : Wide.settled 14 136 (Weighted.first 14 136) (Weighted.second 14 136) (dCode 136) (RangePrice.mark 14 136) 285143 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_15 : Wide.settled 15 136 (Weighted.first 15 136) (Weighted.second 15 136) (dCode 136) (RangePrice.mark 15 136) 286047 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_16 : Wide.settled 16 136 (Weighted.first 16 136) (Weighted.second 16 136) (dCode 136) (RangePrice.mark 16 136) 287073 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_17 : Wide.settled 17 136 (Weighted.first 17 136) (Weighted.second 17 136) (dCode 136) (RangePrice.mark 17 136) 288023 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_18 : Wide.settled 18 136 (Weighted.first 18 136) (Weighted.second 18 136) (dCode 136) (RangePrice.mark 18 136) 289096 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_19 : Wide.settled 19 136 (Weighted.first 19 136) (Weighted.second 19 136) (dCode 136) (RangePrice.mark 19 136) 290080 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_20 : Wide.settled 20 136 (Weighted.first 20 136) (Weighted.second 20 136) (dCode 136) (RangePrice.mark 20 136) 291186 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_21 : Wide.settled 21 136 (Weighted.first 21 136) (Weighted.second 21 136) (dCode 136) (RangePrice.mark 21 136) 292213 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_22 : Wide.settled 22 136 (Weighted.first 22 136) (Weighted.second 22 136) (dCode 136) (RangePrice.mark 22 136) 293363 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_23 : Wide.settled 23 136 (Weighted.first 23 136) (Weighted.second 23 136) (dCode 136) (RangePrice.mark 23 136) 294443 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_24 : Wide.settled 24 136 (Weighted.first 24 136) (Weighted.second 24 136) (dCode 136) (RangePrice.mark 24 136) 295647 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_25 : Wide.settled 25 136 (Weighted.first 25 136) (Weighted.second 25 136) (dCode 136) (RangePrice.mark 25 136) 296766 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_26 : Wide.settled 26 136 (Weighted.first 26 136) (Weighted.second 26 136) (dCode 136) (RangePrice.mark 26 136) 297998 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_27 : Wide.settled 27 136 (Weighted.first 27 136) (Weighted.second 27 136) (dCode 136) (RangePrice.mark 27 136) 299155 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_28 : Wide.settled 28 136 (Weighted.first 28 136) (Weighted.second 28 136) (dCode 136) (RangePrice.mark 28 136) 300438 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_29 : Wide.settled 29 136 (Weighted.first 29 136) (Weighted.second 29 136) (dCode 136) (RangePrice.mark 29 136) 301632 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_30 : Wide.settled 30 136 (Weighted.first 30 136) (Weighted.second 30 136) (dCode 136) (RangePrice.mark 30 136) 302952 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_31 : Wide.settled 31 136 (Weighted.first 31 136) (Weighted.second 31 136) (dCode 136) (RangePrice.mark 31 136) 304181 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_32 : Wide.settled 32 136 (Weighted.first 32 136) (Weighted.second 32 136) (dCode 136) (RangePrice.mark 32 136) 305537 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_33 : Wide.settled 33 136 (Weighted.first 33 136) (Weighted.second 33 136) (dCode 136) (RangePrice.mark 33 136) 306799 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_34 : Wide.settled 34 136 (Weighted.first 34 136) (Weighted.second 34 136) (dCode 136) (RangePrice.mark 34 136) 308190 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_35 : Wide.settled 35 136 (Weighted.first 35 136) (Weighted.second 35 136) (dCode 136) (RangePrice.mark 35 136) 309485 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_36 : Wide.settled 36 136 (Weighted.first 36 136) (Weighted.second 36 136) (dCode 136) (RangePrice.mark 36 136) 310909 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_37 : Wide.settled 37 136 (Weighted.first 37 136) (Weighted.second 37 136) (dCode 136) (RangePrice.mark 37 136) 312235 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_38 : Wide.settled 38 136 (Weighted.first 38 136) (Weighted.second 38 136) (dCode 136) (RangePrice.mark 38 136) 313692 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_39 : Wide.settled 39 136 (Weighted.first 39 136) (Weighted.second 39 136) (dCode 136) (RangePrice.mark 39 136) 315047 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_40 : Wide.settled 40 136 (Weighted.first 40 136) (Weighted.second 40 136) (dCode 136) (RangePrice.mark 40 136) 316535 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_41 : Wide.settled 41 136 (Weighted.first 41 136) (Weighted.second 41 136) (dCode 136) (RangePrice.mark 41 136) 317919 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_42 : Wide.settled 42 136 (Weighted.first 42 136) (Weighted.second 42 136) (dCode 136) (RangePrice.mark 42 136) 319437 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_43 : Wide.settled 43 136 (Weighted.first 43 136) (Weighted.second 43 136) (dCode 136) (RangePrice.mark 43 136) 320849 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_44 : Wide.settled 44 136 (Weighted.first 44 136) (Weighted.second 44 136) (dCode 136) (RangePrice.mark 44 136) 322396 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_45 : Wide.settled 45 136 (Weighted.first 45 136) (Weighted.second 45 136) (dCode 136) (RangePrice.mark 45 136) 323835 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_46 : Wide.settled 46 136 (Weighted.first 46 136) (Weighted.second 46 136) (dCode 136) (RangePrice.mark 46 136) 325410 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_47 : Wide.settled 47 136 (Weighted.first 47 136) (Weighted.second 47 136) (dCode 136) (RangePrice.mark 47 136) 326875 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_48 : Wide.settled 48 136 (Weighted.first 48 136) (Weighted.second 48 136) (dCode 136) (RangePrice.mark 48 136) 328478 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_49 : Wide.settled 49 136 (Weighted.first 49 136) (Weighted.second 49 136) (dCode 136) (RangePrice.mark 49 136) 329967 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_50 : Wide.settled 50 136 (Weighted.first 50 136) (Weighted.second 50 136) (dCode 136) (RangePrice.mark 50 136) 331597 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_51 : Wide.settled 51 136 (Weighted.first 51 136) (Weighted.second 51 136) (dCode 136) (RangePrice.mark 51 136) 333110 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_52 : Wide.settled 52 136 (Weighted.first 52 136) (Weighted.second 52 136) (dCode 136) (RangePrice.mark 52 136) 334766 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_53 : Wide.settled 53 136 (Weighted.first 53 136) (Weighted.second 53 136) (dCode 136) (RangePrice.mark 53 136) 336302 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_54 : Wide.settled 54 136 (Weighted.first 54 136) (Weighted.second 54 136) (dCode 136) (RangePrice.mark 54 136) 337983 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_55 : Wide.settled 55 136 (Weighted.first 55 136) (Weighted.second 55 136) (dCode 136) (RangePrice.mark 55 136) 339542 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_56 : Wide.settled 56 136 (Weighted.first 56 136) (Weighted.second 56 136) (dCode 136) (RangePrice.mark 56 136) 341247 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_57 : Wide.settled 57 136 (Weighted.first 57 136) (Weighted.second 57 136) (dCode 136) (RangePrice.mark 57 136) 342828 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_58 : Wide.settled 58 136 (Weighted.first 58 136) (Weighted.second 58 136) (dCode 136) (RangePrice.mark 58 136) 344557 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_59 : Wide.settled 59 136 (Weighted.first 59 136) (Weighted.second 59 136) (dCode 136) (RangePrice.mark 59 136) 346160 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_60 : Wide.settled 60 136 (Weighted.first 60 136) (Weighted.second 60 136) (dCode 136) (RangePrice.mark 60 136) 347911 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_61 : Wide.settled 61 136 (Weighted.first 61 136) (Weighted.second 61 136) (dCode 136) (RangePrice.mark 61 136) 349535 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_62 : Wide.settled 62 136 (Weighted.first 62 136) (Weighted.second 62 136) (dCode 136) (RangePrice.mark 62 136) 351309 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_63 : Peak.settled 63 136 352651 := by decide +kernel
theorem settled136_64 : Wide.settled 64 136 (Weighted.first 64 136) (Weighted.second 64 136) (dCode 136) (RangePrice.mark 64 136) 354749 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_65 : Wide.settled 65 136 (Weighted.first 65 136) (Weighted.second 65 136) (dCode 136) (RangePrice.mark 65 136) 356412 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_66 : Wide.settled 66 136 (Weighted.first 66 136) (Weighted.second 66 136) (dCode 136) (RangePrice.mark 66 136) 358212 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_67 : Wide.settled 67 136 (Weighted.first 67 136) (Weighted.second 67 136) (dCode 136) (RangePrice.mark 67 136) 359912 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_68 : Wide.settled 68 136 (Weighted.first 68 136) (Weighted.second 68 136) (dCode 136) (RangePrice.mark 68 136) 361733 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_69 : Wide.settled 69 136 (Weighted.first 69 136) (Weighted.second 69 136) (dCode 136) (RangePrice.mark 69 136) 363434 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_70 : Wide.settled 70 136 (Weighted.first 70 136) (Weighted.second 70 136) (dCode 136) (RangePrice.mark 70 136) 365293 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_71 : Wide.settled 71 136 (Weighted.first 71 136) (Weighted.second 71 136) (dCode 136) (RangePrice.mark 71 136) 367012 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_72 : Wide.settled 72 136 (Weighted.first 72 136) (Weighted.second 72 136) (dCode 136) (RangePrice.mark 72 136) 368892 := BW.Debit.settled_of (by decide +kernel)
theorem settled136_73 : Wide.settled 73 136 (Weighted.first 73 136) (Weighted.second 73 136) (dCode 136) (RangePrice.mark 73 136) 370629 := BW.Debit.settled_of (by decide +kernel)
end Wits.Gaussian.V14.P1B94.Debit
end

/-! ### BWCharges137 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled137_0 : Wide.settled 0 137 (Weighted.first 0 137) (Weighted.second 0 137) (dCode 137) (RangePrice.mark 0 137) 272519 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_1 : Wide.settled 1 137 (Weighted.first 1 137) (Weighted.second 1 137) (dCode 137) (RangePrice.mark 1 137) 273009 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_2 : Wide.settled 2 137 (Weighted.first 2 137) (Weighted.second 2 137) (dCode 137) (RangePrice.mark 2 137) 273619 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_3 : Wide.settled 3 137 (Weighted.first 3 137) (Weighted.second 3 137) (dCode 137) (RangePrice.mark 3 137) 274173 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_4 : Wide.settled 4 137 (Weighted.first 4 137) (Weighted.second 4 137) (dCode 137) (RangePrice.mark 4 137) 274848 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_5 : Wide.settled 5 137 (Weighted.first 5 137) (Weighted.second 5 137) (dCode 137) (RangePrice.mark 5 137) 275464 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_6 : Wide.settled 6 137 (Weighted.first 6 137) (Weighted.second 6 137) (dCode 137) (RangePrice.mark 6 137) 276200 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_7 : Wide.settled 7 137 (Weighted.first 7 137) (Weighted.second 7 137) (dCode 137) (RangePrice.mark 7 137) 276875 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_8 : Wide.settled 8 137 (Weighted.first 8 137) (Weighted.second 8 137) (dCode 137) (RangePrice.mark 8 137) 277671 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_9 : Wide.settled 9 137 (Weighted.first 9 137) (Weighted.second 9 137) (dCode 137) (RangePrice.mark 9 137) 278402 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_10 : Wide.settled 10 137 (Weighted.first 10 137) (Weighted.second 10 137) (dCode 137) (RangePrice.mark 10 137) 279254 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_11 : Wide.settled 11 137 (Weighted.first 11 137) (Weighted.second 11 137) (dCode 137) (RangePrice.mark 11 137) 280039 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_12 : Wide.settled 12 137 (Weighted.first 12 137) (Weighted.second 12 137) (dCode 137) (RangePrice.mark 12 137) 280945 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_13 : Wide.settled 13 137 (Weighted.first 13 137) (Weighted.second 13 137) (dCode 137) (RangePrice.mark 13 137) 281782 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_14 : Wide.settled 14 137 (Weighted.first 14 137) (Weighted.second 14 137) (dCode 137) (RangePrice.mark 14 137) 282739 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_15 : Wide.settled 15 137 (Weighted.first 15 137) (Weighted.second 15 137) (dCode 137) (RangePrice.mark 15 137) 283625 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_16 : Wide.settled 16 137 (Weighted.first 16 137) (Weighted.second 16 137) (dCode 137) (RangePrice.mark 16 137) 284632 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_17 : Wide.settled 17 137 (Weighted.first 17 137) (Weighted.second 17 137) (dCode 137) (RangePrice.mark 17 137) 285565 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_18 : Wide.settled 18 137 (Weighted.first 18 137) (Weighted.second 18 137) (dCode 137) (RangePrice.mark 18 137) 286609 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_19 : Wide.settled 19 137 (Weighted.first 19 137) (Weighted.second 19 137) (dCode 137) (RangePrice.mark 19 137) 287575 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_20 : Wide.settled 20 137 (Weighted.first 20 137) (Weighted.second 20 137) (dCode 137) (RangePrice.mark 20 137) 288664 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_21 : Wide.settled 21 137 (Weighted.first 21 137) (Weighted.second 21 137) (dCode 137) (RangePrice.mark 21 137) 289673 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_22 : Wide.settled 22 137 (Weighted.first 22 137) (Weighted.second 22 137) (dCode 137) (RangePrice.mark 22 137) 290817 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_23 : Wide.settled 23 137 (Weighted.first 23 137) (Weighted.second 23 137) (dCode 137) (RangePrice.mark 23 137) 291879 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_24 : Wide.settled 24 137 (Weighted.first 24 137) (Weighted.second 24 137) (dCode 137) (RangePrice.mark 24 137) 293065 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_25 : Wide.settled 25 137 (Weighted.first 25 137) (Weighted.second 25 137) (dCode 137) (RangePrice.mark 25 137) 294167 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_26 : Wide.settled 26 137 (Weighted.first 26 137) (Weighted.second 26 137) (dCode 137) (RangePrice.mark 26 137) 295394 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_27 : Wide.settled 27 137 (Weighted.first 27 137) (Weighted.second 27 137) (dCode 137) (RangePrice.mark 27 137) 296534 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_28 : Wide.settled 28 137 (Weighted.first 28 137) (Weighted.second 28 137) (dCode 137) (RangePrice.mark 28 137) 297800 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_29 : Wide.settled 29 137 (Weighted.first 29 137) (Weighted.second 29 137) (dCode 137) (RangePrice.mark 29 137) 298976 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_30 : Wide.settled 30 137 (Weighted.first 30 137) (Weighted.second 30 137) (dCode 137) (RangePrice.mark 30 137) 300280 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_31 : Wide.settled 31 137 (Weighted.first 31 137) (Weighted.second 31 137) (dCode 137) (RangePrice.mark 31 137) 301491 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_32 : Wide.settled 32 137 (Weighted.first 32 137) (Weighted.second 32 137) (dCode 137) (RangePrice.mark 32 137) 302831 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_33 : Wide.settled 33 137 (Weighted.first 33 137) (Weighted.second 33 137) (dCode 137) (RangePrice.mark 33 137) 304076 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_34 : Wide.settled 34 137 (Weighted.first 34 137) (Weighted.second 34 137) (dCode 137) (RangePrice.mark 34 137) 305450 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_35 : Wide.settled 35 137 (Weighted.first 35 137) (Weighted.second 35 137) (dCode 137) (RangePrice.mark 35 137) 306728 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_36 : Wide.settled 36 137 (Weighted.first 36 137) (Weighted.second 36 137) (dCode 137) (RangePrice.mark 36 137) 308122 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_37 : Wide.settled 37 137 (Weighted.first 37 137) (Weighted.second 37 137) (dCode 137) (RangePrice.mark 37 137) 309431 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_38 : Wide.settled 38 137 (Weighted.first 38 137) (Weighted.second 38 137) (dCode 137) (RangePrice.mark 38 137) 310871 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_39 : Wide.settled 39 137 (Weighted.first 39 137) (Weighted.second 39 137) (dCode 137) (RangePrice.mark 39 137) 312210 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_40 : Wide.settled 40 137 (Weighted.first 40 137) (Weighted.second 40 137) (dCode 137) (RangePrice.mark 40 137) 313681 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_41 : Wide.settled 41 137 (Weighted.first 41 137) (Weighted.second 41 137) (dCode 137) (RangePrice.mark 41 137) 315049 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_42 : Wide.settled 42 137 (Weighted.first 42 137) (Weighted.second 42 137) (dCode 137) (RangePrice.mark 42 137) 316550 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_43 : Wide.settled 43 137 (Weighted.first 43 137) (Weighted.second 43 137) (dCode 137) (RangePrice.mark 43 137) 317946 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_44 : Wide.settled 44 137 (Weighted.first 44 137) (Weighted.second 44 137) (dCode 137) (RangePrice.mark 44 137) 319476 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_45 : Wide.settled 45 137 (Weighted.first 45 137) (Weighted.second 45 137) (dCode 137) (RangePrice.mark 45 137) 320899 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_46 : Wide.settled 46 137 (Weighted.first 46 137) (Weighted.second 46 137) (dCode 137) (RangePrice.mark 46 137) 322458 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_47 : Wide.settled 47 137 (Weighted.first 47 137) (Weighted.second 47 137) (dCode 137) (RangePrice.mark 47 137) 323906 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_48 : Wide.settled 48 137 (Weighted.first 48 137) (Weighted.second 48 137) (dCode 137) (RangePrice.mark 48 137) 325493 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_49 : Wide.settled 49 137 (Weighted.first 49 137) (Weighted.second 49 137) (dCode 137) (RangePrice.mark 49 137) 326966 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_50 : Wide.settled 50 137 (Weighted.first 50 137) (Weighted.second 50 137) (dCode 137) (RangePrice.mark 50 137) 328579 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_51 : Wide.settled 51 137 (Weighted.first 51 137) (Weighted.second 51 137) (dCode 137) (RangePrice.mark 51 137) 330077 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_52 : Wide.settled 52 137 (Weighted.first 52 137) (Weighted.second 52 137) (dCode 137) (RangePrice.mark 52 137) 331716 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_53 : Wide.settled 53 137 (Weighted.first 53 137) (Weighted.second 53 137) (dCode 137) (RangePrice.mark 53 137) 333238 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_54 : Wide.settled 54 137 (Weighted.first 54 137) (Weighted.second 54 137) (dCode 137) (RangePrice.mark 54 137) 334902 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_55 : Wide.settled 55 137 (Weighted.first 55 137) (Weighted.second 55 137) (dCode 137) (RangePrice.mark 55 137) 336446 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_56 : Wide.settled 56 137 (Weighted.first 56 137) (Weighted.second 56 137) (dCode 137) (RangePrice.mark 56 137) 338135 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_57 : Wide.settled 57 137 (Weighted.first 57 137) (Weighted.second 57 137) (dCode 137) (RangePrice.mark 57 137) 339701 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_58 : Wide.settled 58 137 (Weighted.first 58 137) (Weighted.second 58 137) (dCode 137) (RangePrice.mark 58 137) 341414 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_59 : Wide.settled 59 137 (Weighted.first 59 137) (Weighted.second 59 137) (dCode 137) (RangePrice.mark 59 137) 343001 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_60 : Wide.settled 60 137 (Weighted.first 60 137) (Weighted.second 60 137) (dCode 137) (RangePrice.mark 60 137) 344737 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_61 : Wide.settled 61 137 (Weighted.first 61 137) (Weighted.second 61 137) (dCode 137) (RangePrice.mark 61 137) 346345 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_62 : Wide.settled 62 137 (Weighted.first 62 137) (Weighted.second 62 137) (dCode 137) (RangePrice.mark 62 137) 348104 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_63 : Peak.settled 63 137 349442 := by decide +kernel
theorem settled137_64 : Wide.settled 64 137 (Weighted.first 64 137) (Weighted.second 64 137) (dCode 137) (RangePrice.mark 64 137) 351513 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_65 : Wide.settled 65 137 (Weighted.first 65 137) (Weighted.second 65 137) (dCode 137) (RangePrice.mark 65 137) 353162 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_66 : Wide.settled 66 137 (Weighted.first 66 137) (Weighted.second 66 137) (dCode 137) (RangePrice.mark 66 137) 354964 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_67 : Wide.settled 67 137 (Weighted.first 67 137) (Weighted.second 67 137) (dCode 137) (RangePrice.mark 67 137) 356632 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_68 : Wide.settled 68 137 (Weighted.first 68 137) (Weighted.second 68 137) (dCode 137) (RangePrice.mark 68 137) 358455 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_69 : Wide.settled 69 137 (Weighted.first 69 137) (Weighted.second 69 137) (dCode 137) (RangePrice.mark 69 137) 360142 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_70 : Wide.settled 70 137 (Weighted.first 70 137) (Weighted.second 70 137) (dCode 137) (RangePrice.mark 70 137) 361986 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_71 : Wide.settled 71 137 (Weighted.first 71 137) (Weighted.second 71 137) (dCode 137) (RangePrice.mark 71 137) 363691 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_72 : Wide.settled 72 137 (Weighted.first 72 137) (Weighted.second 72 137) (dCode 137) (RangePrice.mark 72 137) 365555 := BW.Debit.settled_of (by decide +kernel)
theorem settled137_73 : Wide.settled 73 137 (Weighted.first 73 137) (Weighted.second 73 137) (dCode 137) (RangePrice.mark 73 137) 367278 := BW.Debit.settled_of (by decide +kernel)
end Wits.Gaussian.V14.P1B94.Debit
end

/-! ### BWCharges138 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled138_0 : Wide.settled 0 138 (Weighted.first 0 138) (Weighted.second 0 138) (dCode 138) (RangePrice.mark 0 138) 270396 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_1 : Wide.settled 1 138 (Weighted.first 1 138) (Weighted.second 1 138) (dCode 138) (RangePrice.mark 1 138) 270868 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_2 : Wide.settled 2 138 (Weighted.first 2 138) (Weighted.second 2 138) (dCode 138) (RangePrice.mark 2 138) 271450 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_3 : Wide.settled 3 138 (Weighted.first 3 138) (Weighted.second 3 138) (dCode 138) (RangePrice.mark 3 138) 271996 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_4 : Wide.settled 4 138 (Weighted.first 4 138) (Weighted.second 4 138) (dCode 138) (RangePrice.mark 4 138) 272642 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_5 : Wide.settled 5 138 (Weighted.first 5 138) (Weighted.second 5 138) (dCode 138) (RangePrice.mark 5 138) 273240 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_6 : Wide.settled 6 138 (Weighted.first 6 138) (Weighted.second 6 138) (dCode 138) (RangePrice.mark 6 138) 273958 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_7 : Wide.settled 7 138 (Weighted.first 7 138) (Weighted.second 7 138) (dCode 138) (RangePrice.mark 7 138) 274615 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_8 : Wide.settled 8 138 (Weighted.first 8 138) (Weighted.second 8 138) (dCode 138) (RangePrice.mark 8 138) 275392 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_9 : Wide.settled 9 138 (Weighted.first 9 138) (Weighted.second 9 138) (dCode 138) (RangePrice.mark 9 138) 276105 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_10 : Wide.settled 10 138 (Weighted.first 10 138) (Weighted.second 10 138) (dCode 138) (RangePrice.mark 10 138) 276939 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_11 : Wide.settled 11 138 (Weighted.first 11 138) (Weighted.second 11 138) (dCode 138) (RangePrice.mark 11 138) 277706 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_12 : Wide.settled 12 138 (Weighted.first 12 138) (Weighted.second 12 138) (dCode 138) (RangePrice.mark 12 138) 278594 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_13 : Wide.settled 13 138 (Weighted.first 13 138) (Weighted.second 13 138) (dCode 138) (RangePrice.mark 13 138) 279413 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_14 : Wide.settled 14 138 (Weighted.first 14 138) (Weighted.second 14 138) (dCode 138) (RangePrice.mark 14 138) 280352 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_15 : Wide.settled 15 138 (Weighted.first 15 138) (Weighted.second 15 138) (dCode 138) (RangePrice.mark 15 138) 281220 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_16 : Wide.settled 16 138 (Weighted.first 16 138) (Weighted.second 16 138) (dCode 138) (RangePrice.mark 16 138) 282209 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_17 : Wide.settled 17 138 (Weighted.first 17 138) (Weighted.second 17 138) (dCode 138) (RangePrice.mark 17 138) 283113 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_18 : Wide.settled 18 138 (Weighted.first 18 138) (Weighted.second 18 138) (dCode 138) (RangePrice.mark 18 138) 284139 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_19 : Wide.settled 19 138 (Weighted.first 19 138) (Weighted.second 19 138) (dCode 138) (RangePrice.mark 19 138) 285088 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_20 : Wide.settled 20 138 (Weighted.first 20 138) (Weighted.second 20 138) (dCode 138) (RangePrice.mark 20 138) 286158 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_21 : Wide.settled 21 138 (Weighted.first 21 138) (Weighted.second 21 138) (dCode 138) (RangePrice.mark 21 138) 287162 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_22 : Wide.settled 22 138 (Weighted.first 22 138) (Weighted.second 22 138) (dCode 138) (RangePrice.mark 22 138) 288288 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_23 : Wide.settled 23 138 (Weighted.first 23 138) (Weighted.second 23 138) (dCode 138) (RangePrice.mark 23 138) 289333 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_24 : Wide.settled 24 138 (Weighted.first 24 138) (Weighted.second 24 138) (dCode 138) (RangePrice.mark 24 138) 290502 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_25 : Wide.settled 25 138 (Weighted.first 25 138) (Weighted.second 25 138) (dCode 138) (RangePrice.mark 25 138) 291587 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_26 : Wide.settled 26 138 (Weighted.first 26 138) (Weighted.second 26 138) (dCode 138) (RangePrice.mark 26 138) 292796 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_27 : Wide.settled 27 138 (Weighted.first 27 138) (Weighted.second 27 138) (dCode 138) (RangePrice.mark 27 138) 293919 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_28 : Wide.settled 28 138 (Weighted.first 28 138) (Weighted.second 28 138) (dCode 138) (RangePrice.mark 28 138) 295167 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_29 : Wide.settled 29 138 (Weighted.first 29 138) (Weighted.second 29 138) (dCode 138) (RangePrice.mark 29 138) 296326 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_30 : Wide.settled 30 138 (Weighted.first 30 138) (Weighted.second 30 138) (dCode 138) (RangePrice.mark 30 138) 297612 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_31 : Wide.settled 31 138 (Weighted.first 31 138) (Weighted.second 31 138) (dCode 138) (RangePrice.mark 31 138) 298807 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_32 : Wide.settled 32 138 (Weighted.first 32 138) (Weighted.second 32 138) (dCode 138) (RangePrice.mark 32 138) 300129 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_33 : Wide.settled 33 138 (Weighted.first 33 138) (Weighted.second 33 138) (dCode 138) (RangePrice.mark 33 138) 301358 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_34 : Wide.settled 34 138 (Weighted.first 34 138) (Weighted.second 34 138) (dCode 138) (RangePrice.mark 34 138) 302714 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_35 : Wide.settled 35 138 (Weighted.first 35 138) (Weighted.second 35 138) (dCode 138) (RangePrice.mark 35 138) 303976 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_36 : Wide.settled 36 138 (Weighted.first 36 138) (Weighted.second 36 138) (dCode 138) (RangePrice.mark 36 138) 305366 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_37 : Wide.settled 37 138 (Weighted.first 37 138) (Weighted.second 37 138) (dCode 138) (RangePrice.mark 37 138) 306658 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_38 : Wide.settled 38 138 (Weighted.first 38 138) (Weighted.second 38 138) (dCode 138) (RangePrice.mark 38 138) 308081 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_39 : Wide.settled 39 138 (Weighted.first 39 138) (Weighted.second 39 138) (dCode 138) (RangePrice.mark 39 138) 309404 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_40 : Wide.settled 40 138 (Weighted.first 40 138) (Weighted.second 40 138) (dCode 138) (RangePrice.mark 40 138) 310858 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_41 : Wide.settled 41 138 (Weighted.first 41 138) (Weighted.second 41 138) (dCode 138) (RangePrice.mark 41 138) 312210 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_42 : Wide.settled 42 138 (Weighted.first 42 138) (Weighted.second 42 138) (dCode 138) (RangePrice.mark 42 138) 313695 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_43 : Wide.settled 43 138 (Weighted.first 43 138) (Weighted.second 43 138) (dCode 138) (RangePrice.mark 43 138) 315074 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_44 : Wide.settled 44 138 (Weighted.first 44 138) (Weighted.second 44 138) (dCode 138) (RangePrice.mark 44 138) 316588 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_45 : Wide.settled 45 138 (Weighted.first 45 138) (Weighted.second 45 138) (dCode 138) (RangePrice.mark 45 138) 317995 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_46 : Wide.settled 46 138 (Weighted.first 46 138) (Weighted.second 46 138) (dCode 138) (RangePrice.mark 46 138) 319523 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_47 : Wide.settled 47 138 (Weighted.first 47 138) (Weighted.second 47 138) (dCode 138) (RangePrice.mark 47 138) 320956 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_48 : Wide.settled 48 138 (Weighted.first 48 138) (Weighted.second 48 138) (dCode 138) (RangePrice.mark 48 138) 322526 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_49 : Wide.settled 49 138 (Weighted.first 49 138) (Weighted.second 49 138) (dCode 138) (RangePrice.mark 49 138) 323984 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_50 : Wide.settled 50 138 (Weighted.first 50 138) (Weighted.second 50 138) (dCode 138) (RangePrice.mark 50 138) 325581 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_51 : Wide.settled 51 138 (Weighted.first 51 138) (Weighted.second 51 138) (dCode 138) (RangePrice.mark 51 138) 327063 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_52 : Wide.settled 52 138 (Weighted.first 52 138) (Weighted.second 52 138) (dCode 138) (RangePrice.mark 52 138) 328686 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_53 : Wide.settled 53 138 (Weighted.first 53 138) (Weighted.second 53 138) (dCode 138) (RangePrice.mark 53 138) 330192 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_54 : Wide.settled 54 138 (Weighted.first 54 138) (Weighted.second 54 138) (dCode 138) (RangePrice.mark 54 138) 331840 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_55 : Wide.settled 55 138 (Weighted.first 55 138) (Weighted.second 55 138) (dCode 138) (RangePrice.mark 55 138) 333369 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_56 : Wide.settled 56 138 (Weighted.first 56 138) (Weighted.second 56 138) (dCode 138) (RangePrice.mark 56 138) 335041 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_57 : Wide.settled 57 138 (Weighted.first 57 138) (Weighted.second 57 138) (dCode 138) (RangePrice.mark 57 138) 336593 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_58 : Wide.settled 58 138 (Weighted.first 58 138) (Weighted.second 58 138) (dCode 138) (RangePrice.mark 58 138) 338289 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_59 : Wide.settled 59 138 (Weighted.first 59 138) (Weighted.second 59 138) (dCode 138) (RangePrice.mark 59 138) 339862 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_60 : Wide.settled 60 138 (Weighted.first 60 138) (Weighted.second 60 138) (dCode 138) (RangePrice.mark 60 138) 341582 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_61 : Wide.settled 61 138 (Weighted.first 61 138) (Weighted.second 61 138) (dCode 138) (RangePrice.mark 61 138) 343175 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_62 : Peak.settled 62 138 344539 := by decide +kernel
theorem settled138_63 : Peak.settled 63 138 346236 := by decide +kernel
theorem settled138_64 : Wide.settled 64 138 (Weighted.first 64 138) (Weighted.second 64 138) (dCode 138) (RangePrice.mark 64 138) 348297 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_65 : Wide.settled 65 138 (Weighted.first 65 138) (Weighted.second 65 138) (dCode 138) (RangePrice.mark 65 138) 349931 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_66 : Peak.settled 66 138 351342 := by decide +kernel
theorem settled138_67 : Wide.settled 67 138 (Weighted.first 67 138) (Weighted.second 67 138) (dCode 138) (RangePrice.mark 67 138) 353371 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_68 : Wide.settled 68 138 (Weighted.first 68 138) (Weighted.second 68 138) (dCode 138) (RangePrice.mark 68 138) 355179 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_69 : Wide.settled 69 138 (Weighted.first 69 138) (Weighted.second 69 138) (dCode 138) (RangePrice.mark 69 138) 356851 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_70 : Wide.settled 70 138 (Weighted.first 70 138) (Weighted.second 70 138) (dCode 138) (RangePrice.mark 70 138) 358680 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_71 : Wide.settled 71 138 (Weighted.first 71 138) (Weighted.second 71 138) (dCode 138) (RangePrice.mark 71 138) 360371 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_72 : Wide.settled 72 138 (Weighted.first 72 138) (Weighted.second 72 138) (dCode 138) (RangePrice.mark 72 138) 362220 := BW.Debit.settled_of (by decide +kernel)
theorem settled138_73 : Wide.settled 73 138 (Weighted.first 73 138) (Weighted.second 73 138) (dCode 138) (RangePrice.mark 73 138) 363929 := BW.Debit.settled_of (by decide +kernel)
end Wits.Gaussian.V14.P1B94.Debit
end

/-! ### BWCharges139 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled139_0 : Wide.settled 0 139 (Weighted.first 0 139) (Weighted.second 0 139) (dCode 139) (RangePrice.mark 0 139) 268280 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_1 : Wide.settled 1 139 (Weighted.first 1 139) (Weighted.second 1 139) (dCode 139) (RangePrice.mark 1 139) 268733 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_2 : Wide.settled 2 139 (Weighted.first 2 139) (Weighted.second 2 139) (dCode 139) (RangePrice.mark 2 139) 269306 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_3 : Wide.settled 3 139 (Weighted.first 3 139) (Weighted.second 3 139) (dCode 139) (RangePrice.mark 3 139) 269825 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_4 : Wide.settled 4 139 (Weighted.first 4 139) (Weighted.second 4 139) (dCode 139) (RangePrice.mark 4 139) 270462 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_5 : Wide.settled 5 139 (Weighted.first 5 139) (Weighted.second 5 139) (dCode 139) (RangePrice.mark 5 139) 271043 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_6 : Wide.settled 6 139 (Weighted.first 6 139) (Weighted.second 6 139) (dCode 139) (RangePrice.mark 6 139) 271742 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_7 : Wide.settled 7 139 (Weighted.first 7 139) (Weighted.second 7 139) (dCode 139) (RangePrice.mark 7 139) 272382 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_8 : Wide.settled 8 139 (Weighted.first 8 139) (Weighted.second 8 139) (dCode 139) (RangePrice.mark 8 139) 273140 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_9 : Wide.settled 9 139 (Weighted.first 9 139) (Weighted.second 9 139) (dCode 139) (RangePrice.mark 9 139) 273836 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_10 : Wide.settled 10 139 (Weighted.first 10 139) (Weighted.second 10 139) (dCode 139) (RangePrice.mark 10 139) 274651 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_11 : Wide.settled 11 139 (Weighted.first 11 139) (Weighted.second 11 139) (dCode 139) (RangePrice.mark 11 139) 275401 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_12 : Wide.settled 12 139 (Weighted.first 12 139) (Weighted.second 12 139) (dCode 139) (RangePrice.mark 12 139) 276259 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_13 : Wide.settled 13 139 (Weighted.first 13 139) (Weighted.second 13 139) (dCode 139) (RangePrice.mark 13 139) 277060 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_14 : Wide.settled 14 139 (Weighted.first 14 139) (Weighted.second 14 139) (dCode 139) (RangePrice.mark 14 139) 277982 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_15 : Wide.settled 15 139 (Weighted.first 15 139) (Weighted.second 15 139) (dCode 139) (RangePrice.mark 15 139) 278832 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_16 : Wide.settled 16 139 (Weighted.first 16 139) (Weighted.second 16 139) (dCode 139) (RangePrice.mark 16 139) 279792 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_17 : Wide.settled 17 139 (Weighted.first 17 139) (Weighted.second 17 139) (dCode 139) (RangePrice.mark 17 139) 280679 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_18 : Wide.settled 18 139 (Weighted.first 18 139) (Weighted.second 18 139) (dCode 139) (RangePrice.mark 18 139) 281686 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_19 : Wide.settled 19 139 (Weighted.first 19 139) (Weighted.second 19 139) (dCode 139) (RangePrice.mark 19 139) 282618 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_20 : Wide.settled 20 139 (Weighted.first 20 139) (Weighted.second 20 139) (dCode 139) (RangePrice.mark 20 139) 283682 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_21 : Wide.settled 21 139 (Weighted.first 21 139) (Weighted.second 21 139) (dCode 139) (RangePrice.mark 21 139) 284669 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_22 : Wide.settled 22 139 (Weighted.first 22 139) (Weighted.second 22 139) (dCode 139) (RangePrice.mark 22 139) 285777 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_23 : Wide.settled 23 139 (Weighted.first 23 139) (Weighted.second 23 139) (dCode 139) (RangePrice.mark 23 139) 286805 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_24 : Wide.settled 24 139 (Weighted.first 24 139) (Weighted.second 24 139) (dCode 139) (RangePrice.mark 24 139) 287955 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_25 : Wide.settled 25 139 (Weighted.first 25 139) (Weighted.second 25 139) (dCode 139) (RangePrice.mark 25 139) 289023 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_26 : Wide.settled 26 139 (Weighted.first 26 139) (Weighted.second 26 139) (dCode 139) (RangePrice.mark 26 139) 290215 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_27 : Wide.settled 27 139 (Weighted.first 27 139) (Weighted.second 27 139) (dCode 139) (RangePrice.mark 27 139) 291321 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_28 : Wide.settled 28 139 (Weighted.first 28 139) (Weighted.second 28 139) (dCode 139) (RangePrice.mark 28 139) 292551 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_29 : Wide.settled 29 139 (Weighted.first 29 139) (Weighted.second 29 139) (dCode 139) (RangePrice.mark 29 139) 293694 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_30 : Wide.settled 30 139 (Weighted.first 30 139) (Weighted.second 30 139) (dCode 139) (RangePrice.mark 30 139) 294962 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_31 : Wide.settled 31 139 (Weighted.first 31 139) (Weighted.second 31 139) (dCode 139) (RangePrice.mark 31 139) 296141 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_32 : Wide.settled 32 139 (Weighted.first 32 139) (Weighted.second 32 139) (dCode 139) (RangePrice.mark 32 139) 297445 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_33 : Wide.settled 33 139 (Weighted.first 33 139) (Weighted.second 33 139) (dCode 139) (RangePrice.mark 33 139) 298657 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_34 : Wide.settled 34 139 (Weighted.first 34 139) (Weighted.second 34 139) (dCode 139) (RangePrice.mark 34 139) 299997 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_35 : Wide.settled 35 139 (Weighted.first 35 139) (Weighted.second 35 139) (dCode 139) (RangePrice.mark 35 139) 301241 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_36 : Wide.settled 36 139 (Weighted.first 36 139) (Weighted.second 36 139) (dCode 139) (RangePrice.mark 36 139) 302615 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_37 : Wide.settled 37 139 (Weighted.first 37 139) (Weighted.second 37 139) (dCode 139) (RangePrice.mark 37 139) 303891 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_38 : Wide.settled 38 139 (Weighted.first 38 139) (Weighted.second 38 139) (dCode 139) (RangePrice.mark 38 139) 305297 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_39 : Wide.settled 39 139 (Weighted.first 39 139) (Weighted.second 39 139) (dCode 139) (RangePrice.mark 39 139) 306603 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_40 : Wide.settled 40 139 (Weighted.first 40 139) (Weighted.second 40 139) (dCode 139) (RangePrice.mark 40 139) 308040 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_41 : Wide.settled 41 139 (Weighted.first 41 139) (Weighted.second 41 139) (dCode 139) (RangePrice.mark 41 139) 309376 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_42 : Wide.settled 42 139 (Weighted.first 42 139) (Weighted.second 42 139) (dCode 139) (RangePrice.mark 42 139) 310844 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_43 : Wide.settled 43 139 (Weighted.first 43 139) (Weighted.second 43 139) (dCode 139) (RangePrice.mark 43 139) 312208 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_44 : Wide.settled 44 139 (Weighted.first 44 139) (Weighted.second 44 139) (dCode 139) (RangePrice.mark 44 139) 313705 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_45 : Wide.settled 45 139 (Weighted.first 45 139) (Weighted.second 45 139) (dCode 139) (RangePrice.mark 45 139) 315096 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_46 : Wide.settled 46 139 (Weighted.first 46 139) (Weighted.second 46 139) (dCode 139) (RangePrice.mark 46 139) 316622 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_47 : Wide.settled 47 139 (Weighted.first 47 139) (Weighted.second 47 139) (dCode 139) (RangePrice.mark 47 139) 318039 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_48 : Wide.settled 48 139 (Weighted.first 48 139) (Weighted.second 48 139) (dCode 139) (RangePrice.mark 48 139) 319592 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_49 : Wide.settled 49 139 (Weighted.first 49 139) (Weighted.second 49 139) (dCode 139) (RangePrice.mark 49 139) 321035 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_50 : Wide.settled 50 139 (Weighted.first 50 139) (Weighted.second 50 139) (dCode 139) (RangePrice.mark 50 139) 322615 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_51 : Wide.settled 51 139 (Weighted.first 51 139) (Weighted.second 51 139) (dCode 139) (RangePrice.mark 51 139) 324082 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_52 : Wide.settled 52 139 (Weighted.first 52 139) (Weighted.second 52 139) (dCode 139) (RangePrice.mark 52 139) 325689 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_53 : Wide.settled 53 139 (Weighted.first 53 139) (Weighted.second 53 139) (dCode 139) (RangePrice.mark 53 139) 327180 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_54 : Wide.settled 54 139 (Weighted.first 54 139) (Weighted.second 54 139) (dCode 139) (RangePrice.mark 54 139) 328812 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_55 : Wide.settled 55 139 (Weighted.first 55 139) (Weighted.second 55 139) (dCode 139) (RangePrice.mark 55 139) 330326 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_56 : Wide.settled 56 139 (Weighted.first 56 139) (Weighted.second 56 139) (dCode 139) (RangePrice.mark 56 139) 331982 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_57 : Wide.settled 57 139 (Weighted.first 57 139) (Weighted.second 57 139) (dCode 139) (RangePrice.mark 57 139) 333518 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_58 : Wide.settled 58 139 (Weighted.first 58 139) (Weighted.second 58 139) (dCode 139) (RangePrice.mark 58 139) 335184 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_59 : Wide.settled 59 139 (Weighted.first 59 139) (Weighted.second 59 139) (dCode 139) (RangePrice.mark 59 139) 336757 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_60 : Wide.settled 60 139 (Weighted.first 60 139) (Weighted.second 60 139) (dCode 139) (RangePrice.mark 60 139) 338445 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_61 : Wide.settled 61 139 (Weighted.first 61 139) (Weighted.second 61 139) (dCode 139) (RangePrice.mark 61 139) 340024 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_62 : Wide.settled 62 139 (Weighted.first 62 139) (Weighted.second 62 139) (dCode 139) (RangePrice.mark 62 139) 341751 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_63 : Wide.settled 63 139 (Weighted.first 63 139) (Weighted.second 63 139) (dCode 139) (RangePrice.mark 63 139) 343351 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_64 : Wide.settled 64 139 (Weighted.first 64 139) (Weighted.second 64 139) (dCode 139) (RangePrice.mark 64 139) 345100 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_65 : Wide.settled 65 139 (Weighted.first 65 139) (Weighted.second 65 139) (dCode 139) (RangePrice.mark 65 139) 346719 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_66 : Wide.settled 66 139 (Weighted.first 66 139) (Weighted.second 66 139) (dCode 139) (RangePrice.mark 66 139) 348491 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_67 : Wide.settled 67 139 (Weighted.first 67 139) (Weighted.second 67 139) (dCode 139) (RangePrice.mark 67 139) 350129 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_68 : Wide.settled 68 139 (Weighted.first 68 139) (Weighted.second 68 139) (dCode 139) (RangePrice.mark 68 139) 351922 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_69 : Wide.settled 69 139 (Weighted.first 69 139) (Weighted.second 69 139) (dCode 139) (RangePrice.mark 69 139) 353580 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_70 : Wide.settled 70 139 (Weighted.first 70 139) (Weighted.second 70 139) (dCode 139) (RangePrice.mark 70 139) 355394 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_71 : Wide.settled 71 139 (Weighted.first 71 139) (Weighted.second 71 139) (dCode 139) (RangePrice.mark 71 139) 357070 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_72 : Wide.settled 72 139 (Weighted.first 72 139) (Weighted.second 72 139) (dCode 139) (RangePrice.mark 72 139) 358905 := BW.Debit.settled_of (by decide +kernel)
theorem settled139_73 : Wide.settled 73 139 (Weighted.first 73 139) (Weighted.second 73 139) (dCode 139) (RangePrice.mark 73 139) 360599 := BW.Debit.settled_of (by decide +kernel)
end Wits.Gaussian.V14.P1B94.Debit
end

/-! ### BWCharges140 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled140_0 : Wide.settled 0 140 (Weighted.first 0 140) (Weighted.second 0 140) (dCode 140) (RangePrice.mark 0 140) 266200 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_1 : Wide.settled 1 140 (Weighted.first 1 140) (Weighted.second 1 140) (dCode 140) (RangePrice.mark 1 140) 266636 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_2 : Wide.settled 2 140 (Weighted.first 2 140) (Weighted.second 2 140) (dCode 140) (RangePrice.mark 2 140) 267191 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_3 : Wide.settled 3 140 (Weighted.first 3 140) (Weighted.second 3 140) (dCode 140) (RangePrice.mark 3 140) 267691 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_4 : Wide.settled 4 140 (Weighted.first 4 140) (Weighted.second 4 140) (dCode 140) (RangePrice.mark 4 140) 268310 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_5 : Wide.settled 5 140 (Weighted.first 5 140) (Weighted.second 5 140) (dCode 140) (RangePrice.mark 5 140) 268873 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_6 : Wide.settled 6 140 (Weighted.first 6 140) (Weighted.second 6 140) (dCode 140) (RangePrice.mark 6 140) 269554 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_7 : Wide.settled 7 140 (Weighted.first 7 140) (Weighted.second 7 140) (dCode 140) (RangePrice.mark 7 140) 270175 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_8 : Wide.settled 8 140 (Weighted.first 8 140) (Weighted.second 8 140) (dCode 140) (RangePrice.mark 8 140) 270915 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_9 : Wide.settled 9 140 (Weighted.first 9 140) (Weighted.second 9 140) (dCode 140) (RangePrice.mark 9 140) 271593 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_10 : Wide.settled 10 140 (Weighted.first 10 140) (Weighted.second 10 140) (dCode 140) (RangePrice.mark 10 140) 272390 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_11 : Wide.settled 11 140 (Weighted.first 11 140) (Weighted.second 11 140) (dCode 140) (RangePrice.mark 11 140) 273122 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_12 : Wide.settled 12 140 (Weighted.first 12 140) (Weighted.second 12 140) (dCode 140) (RangePrice.mark 12 140) 273973 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_13 : Wide.settled 13 140 (Weighted.first 13 140) (Weighted.second 13 140) (dCode 140) (RangePrice.mark 13 140) 274757 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_14 : Wide.settled 14 140 (Weighted.first 14 140) (Weighted.second 14 140) (dCode 140) (RangePrice.mark 14 140) 275649 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_15 : Wide.settled 15 140 (Weighted.first 15 140) (Weighted.second 15 140) (dCode 140) (RangePrice.mark 15 140) 276471 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_16 : Wide.settled 16 140 (Weighted.first 16 140) (Weighted.second 16 140) (dCode 140) (RangePrice.mark 16 140) 277413 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_17 : Wide.settled 17 140 (Weighted.first 17 140) (Weighted.second 17 140) (dCode 140) (RangePrice.mark 17 140) 278282 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_18 : Wide.settled 18 140 (Weighted.first 18 140) (Weighted.second 18 140) (dCode 140) (RangePrice.mark 18 140) 279283 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_19 : Wide.settled 19 140 (Weighted.first 19 140) (Weighted.second 19 140) (dCode 140) (RangePrice.mark 19 140) 280208 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_20 : Wide.settled 20 140 (Weighted.first 20 140) (Weighted.second 20 140) (dCode 140) (RangePrice.mark 20 140) 281255 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_21 : Wide.settled 21 140 (Weighted.first 21 140) (Weighted.second 21 140) (dCode 140) (RangePrice.mark 21 140) 282224 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_22 : Wide.settled 22 140 (Weighted.first 22 140) (Weighted.second 22 140) (dCode 140) (RangePrice.mark 22 140) 283315 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_23 : Wide.settled 23 140 (Weighted.first 23 140) (Weighted.second 23 140) (dCode 140) (RangePrice.mark 23 140) 284325 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_24 : Wide.settled 24 140 (Weighted.first 24 140) (Weighted.second 24 140) (dCode 140) (RangePrice.mark 24 140) 285447 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_25 : Wide.settled 25 140 (Weighted.first 25 140) (Weighted.second 25 140) (dCode 140) (RangePrice.mark 25 140) 286509 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_26 : Wide.settled 26 140 (Weighted.first 26 140) (Weighted.second 26 140) (dCode 140) (RangePrice.mark 26 140) 287671 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_27 : Wide.settled 27 140 (Weighted.first 27 140) (Weighted.second 27 140) (dCode 140) (RangePrice.mark 27 140) 288760 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_28 : Wide.settled 28 140 (Weighted.first 28 140) (Weighted.second 28 140) (dCode 140) (RangePrice.mark 28 140) 289973 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_29 : Wide.settled 29 140 (Weighted.first 29 140) (Weighted.second 29 140) (dCode 140) (RangePrice.mark 29 140) 291099 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_30 : Wide.settled 30 140 (Weighted.first 30 140) (Weighted.second 30 140) (dCode 140) (RangePrice.mark 30 140) 292350 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_31 : Wide.settled 31 140 (Weighted.first 31 140) (Weighted.second 31 140) (dCode 140) (RangePrice.mark 31 140) 293511 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_32 : Wide.settled 32 140 (Weighted.first 32 140) (Weighted.second 32 140) (dCode 140) (RangePrice.mark 32 140) 294799 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_33 : Wide.settled 33 140 (Weighted.first 33 140) (Weighted.second 33 140) (dCode 140) (RangePrice.mark 33 140) 295994 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_34 : Wide.settled 34 140 (Weighted.first 34 140) (Weighted.second 34 140) (dCode 140) (RangePrice.mark 34 140) 297316 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_35 : Wide.settled 35 140 (Weighted.first 35 140) (Weighted.second 35 140) (dCode 140) (RangePrice.mark 35 140) 298544 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_36 : Wide.settled 36 140 (Weighted.first 36 140) (Weighted.second 36 140) (dCode 140) (RangePrice.mark 36 140) 299901 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_37 : Wide.settled 37 140 (Weighted.first 37 140) (Weighted.second 37 140) (dCode 140) (RangePrice.mark 37 140) 301160 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_38 : Wide.settled 38 140 (Weighted.first 38 140) (Weighted.second 38 140) (dCode 140) (RangePrice.mark 38 140) 302549 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_39 : Wide.settled 39 140 (Weighted.first 39 140) (Weighted.second 39 140) (dCode 140) (RangePrice.mark 39 140) 303839 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_40 : Wide.settled 40 140 (Weighted.first 40 140) (Weighted.second 40 140) (dCode 140) (RangePrice.mark 40 140) 305260 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_41 : Wide.settled 41 140 (Weighted.first 41 140) (Weighted.second 41 140) (dCode 140) (RangePrice.mark 41 140) 306579 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_42 : Wide.settled 42 140 (Weighted.first 42 140) (Weighted.second 42 140) (dCode 140) (RangePrice.mark 42 140) 308030 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_43 : Wide.settled 43 140 (Weighted.first 43 140) (Weighted.second 43 140) (dCode 140) (RangePrice.mark 43 140) 309378 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_44 : Wide.settled 44 140 (Weighted.first 44 140) (Weighted.second 44 140) (dCode 140) (RangePrice.mark 44 140) 310858 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_45 : Wide.settled 45 140 (Weighted.first 45 140) (Weighted.second 45 140) (dCode 140) (RangePrice.mark 45 140) 312233 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_46 : Wide.settled 46 140 (Weighted.first 46 140) (Weighted.second 46 140) (dCode 140) (RangePrice.mark 46 140) 313743 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_47 : Wide.settled 47 140 (Weighted.first 47 140) (Weighted.second 47 140) (dCode 140) (RangePrice.mark 47 140) 315144 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_48 : Wide.settled 48 140 (Weighted.first 48 140) (Weighted.second 48 140) (dCode 140) (RangePrice.mark 48 140) 316681 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_49 : Wide.settled 49 140 (Weighted.first 49 140) (Weighted.second 49 140) (dCode 140) (RangePrice.mark 49 140) 318108 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_50 : Wide.settled 50 140 (Weighted.first 50 140) (Weighted.second 50 140) (dCode 140) (RangePrice.mark 50 140) 319672 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_51 : Wide.settled 51 140 (Weighted.first 51 140) (Weighted.second 51 140) (dCode 140) (RangePrice.mark 51 140) 321123 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_52 : Wide.settled 52 140 (Weighted.first 52 140) (Weighted.second 52 140) (dCode 140) (RangePrice.mark 52 140) 322714 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_53 : Wide.settled 53 140 (Weighted.first 53 140) (Weighted.second 53 140) (dCode 140) (RangePrice.mark 53 140) 324189 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_54 : Wide.settled 54 140 (Weighted.first 54 140) (Weighted.second 54 140) (dCode 140) (RangePrice.mark 54 140) 325805 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_55 : Wide.settled 55 140 (Weighted.first 55 140) (Weighted.second 55 140) (dCode 140) (RangePrice.mark 55 140) 327303 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_56 : Wide.settled 56 140 (Weighted.first 56 140) (Weighted.second 56 140) (dCode 140) (RangePrice.mark 56 140) 328944 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_57 : Wide.settled 57 140 (Weighted.first 57 140) (Weighted.second 57 140) (dCode 140) (RangePrice.mark 57 140) 330465 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_58 : Wide.settled 58 140 (Weighted.first 58 140) (Weighted.second 58 140) (dCode 140) (RangePrice.mark 58 140) 332130 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_59 : Wide.settled 59 140 (Weighted.first 59 140) (Weighted.second 59 140) (dCode 140) (RangePrice.mark 59 140) 333672 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_60 : Wide.settled 60 140 (Weighted.first 60 140) (Weighted.second 60 140) (dCode 140) (RangePrice.mark 60 140) 335361 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_61 : Wide.settled 61 140 (Weighted.first 61 140) (Weighted.second 61 140) (dCode 140) (RangePrice.mark 61 140) 336925 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_62 : Wide.settled 62 140 (Weighted.first 62 140) (Weighted.second 62 140) (dCode 140) (RangePrice.mark 62 140) 338636 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_63 : Wide.settled 63 140 (Weighted.first 63 140) (Weighted.second 63 140) (dCode 140) (RangePrice.mark 63 140) 340221 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_64 : Wide.settled 64 140 (Weighted.first 64 140) (Weighted.second 64 140) (dCode 140) (RangePrice.mark 64 140) 341955 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_65 : Wide.settled 65 140 (Weighted.first 65 140) (Weighted.second 65 140) (dCode 140) (RangePrice.mark 65 140) 343560 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_66 : Wide.settled 66 140 (Weighted.first 66 140) (Weighted.second 66 140) (dCode 140) (RangePrice.mark 66 140) 345316 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_67 : Wide.settled 67 140 (Weighted.first 67 140) (Weighted.second 67 140) (dCode 140) (RangePrice.mark 67 140) 346940 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_68 : Wide.settled 68 140 (Weighted.first 68 140) (Weighted.second 68 140) (dCode 140) (RangePrice.mark 68 140) 348718 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_69 : Wide.settled 69 140 (Weighted.first 69 140) (Weighted.second 69 140) (dCode 140) (RangePrice.mark 69 140) 350361 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_70 : Wide.settled 70 140 (Weighted.first 70 140) (Weighted.second 70 140) (dCode 140) (RangePrice.mark 70 140) 352160 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_71 : Wide.settled 71 140 (Weighted.first 71 140) (Weighted.second 71 140) (dCode 140) (RangePrice.mark 71 140) 353822 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_72 : Wide.settled 72 140 (Weighted.first 72 140) (Weighted.second 72 140) (dCode 140) (RangePrice.mark 72 140) 355642 := BW.Debit.settled_of (by decide +kernel)
theorem settled140_73 : Wide.settled 73 140 (Weighted.first 73 140) (Weighted.second 73 140) (dCode 140) (RangePrice.mark 73 140) 357322 := BW.Debit.settled_of (by decide +kernel)
end Wits.Gaussian.V14.P1B94.Debit
end

/-! ### BWCharges141 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled141_0 : Wide.settled 0 141 (Weighted.first 0 141) (Weighted.second 0 141) (dCode 141) (RangePrice.mark 0 141) 264115 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_1 : Wide.settled 1 141 (Weighted.first 1 141) (Weighted.second 1 141) (dCode 141) (RangePrice.mark 1 141) 264533 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_2 : Wide.settled 2 141 (Weighted.first 2 141) (Weighted.second 2 141) (dCode 141) (RangePrice.mark 2 141) 265069 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_3 : Wide.settled 3 141 (Weighted.first 3 141) (Weighted.second 3 141) (dCode 141) (RangePrice.mark 3 141) 265552 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_4 : Wide.settled 4 141 (Weighted.first 4 141) (Weighted.second 4 141) (dCode 141) (RangePrice.mark 4 141) 266152 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_5 : Wide.settled 5 141 (Weighted.first 5 141) (Weighted.second 5 141) (dCode 141) (RangePrice.mark 5 141) 266697 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_6 : Wide.settled 6 141 (Weighted.first 6 141) (Weighted.second 6 141) (dCode 141) (RangePrice.mark 6 141) 267359 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_7 : Wide.settled 7 141 (Weighted.first 7 141) (Weighted.second 7 141) (dCode 141) (RangePrice.mark 7 141) 267963 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_8 : Wide.settled 8 141 (Weighted.first 8 141) (Weighted.second 8 141) (dCode 141) (RangePrice.mark 8 141) 268685 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_9 : Wide.settled 9 141 (Weighted.first 9 141) (Weighted.second 9 141) (dCode 141) (RangePrice.mark 9 141) 269345 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_10 : Wide.settled 10 141 (Weighted.first 10 141) (Weighted.second 10 141) (dCode 141) (RangePrice.mark 10 141) 270124 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_11 : Wide.settled 11 141 (Weighted.first 11 141) (Weighted.second 11 141) (dCode 141) (RangePrice.mark 11 141) 270839 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_12 : Wide.settled 12 141 (Weighted.first 12 141) (Weighted.second 12 141) (dCode 141) (RangePrice.mark 12 141) 271671 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_13 : Wide.settled 13 141 (Weighted.first 13 141) (Weighted.second 13 141) (dCode 141) (RangePrice.mark 13 141) 272427 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_14 : Wide.settled 14 141 (Weighted.first 14 141) (Weighted.second 14 141) (dCode 141) (RangePrice.mark 14 141) 273301 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_15 : Wide.settled 15 141 (Weighted.first 15 141) (Weighted.second 15 141) (dCode 141) (RangePrice.mark 15 141) 274106 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_16 : Wide.settled 16 141 (Weighted.first 16 141) (Weighted.second 16 141) (dCode 141) (RangePrice.mark 16 141) 275030 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_17 : Wide.settled 17 141 (Weighted.first 17 141) (Weighted.second 17 141) (dCode 141) (RangePrice.mark 17 141) 275893 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_18 : Wide.settled 18 141 (Weighted.first 18 141) (Weighted.second 18 141) (dCode 141) (RangePrice.mark 18 141) 276875 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_19 : Wide.settled 19 141 (Weighted.first 19 141) (Weighted.second 19 141) (dCode 141) (RangePrice.mark 19 141) 277784 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_20 : Wide.settled 20 141 (Weighted.first 20 141) (Weighted.second 20 141) (dCode 141) (RangePrice.mark 20 141) 278812 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_21 : Wide.settled 21 141 (Weighted.first 21 141) (Weighted.second 21 141) (dCode 141) (RangePrice.mark 21 141) 279764 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_22 : Wide.settled 22 141 (Weighted.first 22 141) (Weighted.second 22 141) (dCode 141) (RangePrice.mark 22 141) 280837 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_23 : Wide.settled 23 141 (Weighted.first 23 141) (Weighted.second 23 141) (dCode 141) (RangePrice.mark 23 141) 281831 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_24 : Wide.settled 24 141 (Weighted.first 24 141) (Weighted.second 24 141) (dCode 141) (RangePrice.mark 24 141) 282946 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_25 : Wide.settled 25 141 (Weighted.first 25 141) (Weighted.second 25 141) (dCode 141) (RangePrice.mark 25 141) 283980 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_26 : Wide.settled 26 141 (Weighted.first 26 141) (Weighted.second 26 141) (dCode 141) (RangePrice.mark 26 141) 285136 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_27 : Wide.settled 27 141 (Weighted.first 27 141) (Weighted.second 27 141) (dCode 141) (RangePrice.mark 27 141) 286209 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_28 : Wide.settled 28 141 (Weighted.first 28 141) (Weighted.second 28 141) (dCode 141) (RangePrice.mark 28 141) 287404 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_29 : Wide.settled 29 141 (Weighted.first 29 141) (Weighted.second 29 141) (dCode 141) (RangePrice.mark 29 141) 288514 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_30 : Wide.settled 30 141 (Weighted.first 30 141) (Weighted.second 30 141) (dCode 141) (RangePrice.mark 30 141) 289747 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_31 : Wide.settled 31 141 (Weighted.first 31 141) (Weighted.second 31 141) (dCode 141) (RangePrice.mark 31 141) 290892 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_32 : Wide.settled 32 141 (Weighted.first 32 141) (Weighted.second 32 141) (dCode 141) (RangePrice.mark 32 141) 292162 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_33 : Wide.settled 33 141 (Weighted.first 33 141) (Weighted.second 33 141) (dCode 141) (RangePrice.mark 33 141) 293341 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_34 : Wide.settled 34 141 (Weighted.first 34 141) (Weighted.second 34 141) (dCode 141) (RangePrice.mark 34 141) 294646 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_35 : Wide.settled 35 141 (Weighted.first 35 141) (Weighted.second 35 141) (dCode 141) (RangePrice.mark 35 141) 295858 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_36 : Wide.settled 36 141 (Weighted.first 36 141) (Weighted.second 36 141) (dCode 141) (RangePrice.mark 36 141) 297185 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_37 : Wide.settled 37 141 (Weighted.first 37 141) (Weighted.second 37 141) (dCode 141) (RangePrice.mark 37 141) 298428 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_38 : Wide.settled 38 141 (Weighted.first 38 141) (Weighted.second 38 141) (dCode 141) (RangePrice.mark 38 141) 299800 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_39 : Wide.settled 39 141 (Weighted.first 39 141) (Weighted.second 39 141) (dCode 141) (RangePrice.mark 39 141) 301074 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_40 : Wide.settled 40 141 (Weighted.first 40 141) (Weighted.second 40 141) (dCode 141) (RangePrice.mark 40 141) 302478 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_41 : Wide.settled 41 141 (Weighted.first 41 141) (Weighted.second 41 141) (dCode 141) (RangePrice.mark 41 141) 303781 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_42 : Wide.settled 42 141 (Weighted.first 42 141) (Weighted.second 42 141) (dCode 141) (RangePrice.mark 42 141) 305215 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_43 : Wide.settled 43 141 (Weighted.first 43 141) (Weighted.second 43 141) (dCode 141) (RangePrice.mark 43 141) 306547 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_44 : Wide.settled 44 141 (Weighted.first 44 141) (Weighted.second 44 141) (dCode 141) (RangePrice.mark 44 141) 308011 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_45 : Wide.settled 45 141 (Weighted.first 45 141) (Weighted.second 45 141) (dCode 141) (RangePrice.mark 45 141) 309370 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_46 : Wide.settled 46 141 (Weighted.first 46 141) (Weighted.second 46 141) (dCode 141) (RangePrice.mark 46 141) 310863 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_47 : Wide.settled 47 141 (Weighted.first 47 141) (Weighted.second 47 141) (dCode 141) (RangePrice.mark 47 141) 312249 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_48 : Wide.settled 48 141 (Weighted.first 48 141) (Weighted.second 48 141) (dCode 141) (RangePrice.mark 48 141) 313770 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_49 : Wide.settled 49 141 (Weighted.first 49 141) (Weighted.second 49 141) (dCode 141) (RangePrice.mark 49 141) 315181 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_50 : Wide.settled 50 141 (Weighted.first 50 141) (Weighted.second 50 141) (dCode 141) (RangePrice.mark 50 141) 316729 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_51 : Wide.settled 51 141 (Weighted.first 51 141) (Weighted.second 51 141) (dCode 141) (RangePrice.mark 51 141) 318165 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_52 : Wide.settled 52 141 (Weighted.first 52 141) (Weighted.second 52 141) (dCode 141) (RangePrice.mark 52 141) 319739 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_53 : Wide.settled 53 141 (Weighted.first 53 141) (Weighted.second 53 141) (dCode 141) (RangePrice.mark 53 141) 321199 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_54 : Wide.settled 54 141 (Weighted.first 54 141) (Weighted.second 54 141) (dCode 141) (RangePrice.mark 54 141) 322799 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_55 : Wide.settled 55 141 (Weighted.first 55 141) (Weighted.second 55 141) (dCode 141) (RangePrice.mark 55 141) 324282 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_56 : Wide.settled 56 141 (Weighted.first 56 141) (Weighted.second 56 141) (dCode 141) (RangePrice.mark 56 141) 325907 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_57 : Wide.settled 57 141 (Weighted.first 57 141) (Weighted.second 57 141) (dCode 141) (RangePrice.mark 57 141) 327412 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_58 : Wide.settled 58 141 (Weighted.first 58 141) (Weighted.second 58 141) (dCode 141) (RangePrice.mark 58 141) 329062 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_59 : Wide.settled 59 141 (Weighted.first 59 141) (Weighted.second 59 141) (dCode 141) (RangePrice.mark 59 141) 330589 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_60 : Wide.settled 60 141 (Weighted.first 60 141) (Weighted.second 60 141) (dCode 141) (RangePrice.mark 60 141) 332262 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_61 : Wide.settled 61 141 (Weighted.first 61 141) (Weighted.second 61 141) (dCode 141) (RangePrice.mark 61 141) 333811 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_62 : Wide.settled 62 141 (Weighted.first 62 141) (Weighted.second 62 141) (dCode 141) (RangePrice.mark 62 141) 335507 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_63 : Wide.settled 63 141 (Weighted.first 63 141) (Weighted.second 63 141) (dCode 141) (RangePrice.mark 63 141) 337077 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_64 : Wide.settled 64 141 (Weighted.first 64 141) (Weighted.second 64 141) (dCode 141) (RangePrice.mark 64 141) 338796 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_65 : Wide.settled 65 141 (Weighted.first 65 141) (Weighted.second 65 141) (dCode 141) (RangePrice.mark 65 141) 340386 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_66 : Wide.settled 66 141 (Weighted.first 66 141) (Weighted.second 66 141) (dCode 141) (RangePrice.mark 66 141) 342127 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_67 : Wide.settled 67 141 (Weighted.first 67 141) (Weighted.second 67 141) (dCode 141) (RangePrice.mark 67 141) 343736 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_68 : Wide.settled 68 141 (Weighted.first 68 141) (Weighted.second 68 141) (dCode 141) (RangePrice.mark 68 141) 345499 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_69 : Wide.settled 69 141 (Weighted.first 69 141) (Weighted.second 69 141) (dCode 141) (RangePrice.mark 69 141) 347128 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_70 : Wide.settled 70 141 (Weighted.first 70 141) (Weighted.second 70 141) (dCode 141) (RangePrice.mark 70 141) 348912 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_71 : Wide.settled 71 141 (Weighted.first 71 141) (Weighted.second 71 141) (dCode 141) (RangePrice.mark 71 141) 350559 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_72 : Wide.settled 72 141 (Weighted.first 72 141) (Weighted.second 72 141) (dCode 141) (RangePrice.mark 72 141) 352364 := BW.Debit.settled_of (by decide +kernel)
theorem settled141_73 : Wide.settled 73 141 (Weighted.first 73 141) (Weighted.second 73 141) (dCode 141) (RangePrice.mark 73 141) 354030 := BW.Debit.settled_of (by decide +kernel)
end Wits.Gaussian.V14.P1B94.Debit
end

/-! ### BWCharges142 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled142_0 : Wide.settled 0 142 (Weighted.first 0 142) (Weighted.second 0 142) (dCode 142) (RangePrice.mark 0 142) 262045 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_1 : Wide.settled 1 142 (Weighted.first 1 142) (Weighted.second 1 142) (dCode 142) (RangePrice.mark 1 142) 262445 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_2 : Wide.settled 2 142 (Weighted.first 2 142) (Weighted.second 2 142) (dCode 142) (RangePrice.mark 2 142) 262963 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_3 : Wide.settled 3 142 (Weighted.first 3 142) (Weighted.second 3 142) (dCode 142) (RangePrice.mark 3 142) 263428 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_4 : Wide.settled 4 142 (Weighted.first 4 142) (Weighted.second 4 142) (dCode 142) (RangePrice.mark 4 142) 264010 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_5 : Wide.settled 5 142 (Weighted.first 5 142) (Weighted.second 5 142) (dCode 142) (RangePrice.mark 5 142) 264537 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_6 : Wide.settled 6 142 (Weighted.first 6 142) (Weighted.second 6 142) (dCode 142) (RangePrice.mark 6 142) 265182 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_7 : Wide.settled 7 142 (Weighted.first 7 142) (Weighted.second 7 142) (dCode 142) (RangePrice.mark 7 142) 265768 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_8 : Wide.settled 8 142 (Weighted.first 8 142) (Weighted.second 8 142) (dCode 142) (RangePrice.mark 8 142) 266471 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_9 : Wide.settled 9 142 (Weighted.first 9 142) (Weighted.second 9 142) (dCode 142) (RangePrice.mark 9 142) 267114 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_10 : Wide.settled 10 142 (Weighted.first 10 142) (Weighted.second 10 142) (dCode 142) (RangePrice.mark 10 142) 267875 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_11 : Wide.settled 11 142 (Weighted.first 11 142) (Weighted.second 11 142) (dCode 142) (RangePrice.mark 11 142) 268572 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_12 : Wide.settled 12 142 (Weighted.first 12 142) (Weighted.second 12 142) (dCode 142) (RangePrice.mark 12 142) 269376 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_13 : Wide.settled 13 142 (Weighted.first 13 142) (Weighted.second 13 142) (dCode 142) (RangePrice.mark 13 142) 270114 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_14 : Wide.settled 14 142 (Weighted.first 14 142) (Weighted.second 14 142) (dCode 142) (RangePrice.mark 14 142) 270970 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_15 : Wide.settled 15 142 (Weighted.first 15 142) (Weighted.second 15 142) (dCode 142) (RangePrice.mark 15 142) 271758 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_16 : Wide.settled 16 142 (Weighted.first 16 142) (Weighted.second 16 142) (dCode 142) (RangePrice.mark 16 142) 272674 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_17 : Wide.settled 17 142 (Weighted.first 17 142) (Weighted.second 17 142) (dCode 142) (RangePrice.mark 17 142) 273520 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_18 : Wide.settled 18 142 (Weighted.first 18 142) (Weighted.second 18 142) (dCode 142) (RangePrice.mark 18 142) 274485 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_19 : Wide.settled 19 142 (Weighted.first 19 142) (Weighted.second 19 142) (dCode 142) (RangePrice.mark 19 142) 275376 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_20 : Wide.settled 20 142 (Weighted.first 20 142) (Weighted.second 20 142) (dCode 142) (RangePrice.mark 20 142) 276387 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_21 : Wide.settled 21 142 (Weighted.first 21 142) (Weighted.second 21 142) (dCode 142) (RangePrice.mark 21 142) 277322 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_22 : Wide.settled 22 142 (Weighted.first 22 142) (Weighted.second 22 142) (dCode 142) (RangePrice.mark 22 142) 278377 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_23 : Wide.settled 23 142 (Weighted.first 23 142) (Weighted.second 23 142) (dCode 142) (RangePrice.mark 23 142) 279354 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_24 : Wide.settled 24 142 (Weighted.first 24 142) (Weighted.second 24 142) (dCode 142) (RangePrice.mark 24 142) 280452 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_25 : Wide.settled 25 142 (Weighted.first 25 142) (Weighted.second 25 142) (dCode 142) (RangePrice.mark 25 142) 281469 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_26 : Wide.settled 26 142 (Weighted.first 26 142) (Weighted.second 26 142) (dCode 142) (RangePrice.mark 26 142) 282607 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_27 : Wide.settled 27 142 (Weighted.first 27 142) (Weighted.second 27 142) (dCode 142) (RangePrice.mark 27 142) 283663 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_28 : Wide.settled 28 142 (Weighted.first 28 142) (Weighted.second 28 142) (dCode 142) (RangePrice.mark 28 142) 284841 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_29 : Wide.settled 29 142 (Weighted.first 29 142) (Weighted.second 29 142) (dCode 142) (RangePrice.mark 29 142) 285934 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_30 : Wide.settled 30 142 (Weighted.first 30 142) (Weighted.second 30 142) (dCode 142) (RangePrice.mark 30 142) 287150 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_31 : Wide.settled 31 142 (Weighted.first 31 142) (Weighted.second 31 142) (dCode 142) (RangePrice.mark 31 142) 288278 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_32 : Wide.settled 32 142 (Weighted.first 32 142) (Weighted.second 32 142) (dCode 142) (RangePrice.mark 32 142) 289531 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_33 : Wide.settled 33 142 (Weighted.first 33 142) (Weighted.second 33 142) (dCode 142) (RangePrice.mark 33 142) 290694 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_34 : Wide.settled 34 142 (Weighted.first 34 142) (Weighted.second 34 142) (dCode 142) (RangePrice.mark 34 142) 291982 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_35 : Wide.settled 35 142 (Weighted.first 35 142) (Weighted.second 35 142) (dCode 142) (RangePrice.mark 35 142) 293178 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_36 : Wide.settled 36 142 (Weighted.first 36 142) (Weighted.second 36 142) (dCode 142) (RangePrice.mark 36 142) 294500 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_37 : Wide.settled 37 142 (Weighted.first 37 142) (Weighted.second 37 142) (dCode 142) (RangePrice.mark 37 142) 295727 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_38 : Wide.settled 38 142 (Weighted.first 38 142) (Weighted.second 38 142) (dCode 142) (RangePrice.mark 38 142) 297082 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_39 : Wide.settled 39 142 (Weighted.first 39 142) (Weighted.second 39 142) (dCode 142) (RangePrice.mark 39 142) 298340 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_40 : Wide.settled 40 142 (Weighted.first 40 142) (Weighted.second 40 142) (dCode 142) (RangePrice.mark 40 142) 299727 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_41 : Wide.settled 41 142 (Weighted.first 41 142) (Weighted.second 41 142) (dCode 142) (RangePrice.mark 41 142) 301015 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_42 : Wide.settled 42 142 (Weighted.first 42 142) (Weighted.second 42 142) (dCode 142) (RangePrice.mark 42 142) 302432 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_43 : Wide.settled 43 142 (Weighted.first 43 142) (Weighted.second 43 142) (dCode 142) (RangePrice.mark 43 142) 303748 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_44 : Wide.settled 44 142 (Weighted.first 44 142) (Weighted.second 44 142) (dCode 142) (RangePrice.mark 44 142) 305196 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_45 : Wide.settled 45 142 (Weighted.first 45 142) (Weighted.second 45 142) (dCode 142) (RangePrice.mark 45 142) 306539 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_46 : Wide.settled 46 142 (Weighted.first 46 142) (Weighted.second 46 142) (dCode 142) (RangePrice.mark 46 142) 308016 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_47 : Wide.settled 47 142 (Weighted.first 47 142) (Weighted.second 47 142) (dCode 142) (RangePrice.mark 47 142) 309386 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_48 : Wide.settled 48 142 (Weighted.first 48 142) (Weighted.second 48 142) (dCode 142) (RangePrice.mark 48 142) 310877 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_49 : Wide.settled 49 142 (Weighted.first 49 142) (Weighted.second 49 142) (dCode 142) (RangePrice.mark 49 142) 312286 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_50 : Wide.settled 50 142 (Weighted.first 50 142) (Weighted.second 50 142) (dCode 142) (RangePrice.mark 50 142) 313804 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_51 : Wide.settled 51 142 (Weighted.first 51 142) (Weighted.second 51 142) (dCode 142) (RangePrice.mark 51 142) 315225 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_52 : Wide.settled 52 142 (Weighted.first 52 142) (Weighted.second 52 142) (dCode 142) (RangePrice.mark 52 142) 316783 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_53 : Wide.settled 53 142 (Weighted.first 53 142) (Weighted.second 53 142) (dCode 142) (RangePrice.mark 53 142) 318227 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_54 : Wide.settled 54 142 (Weighted.first 54 142) (Weighted.second 54 142) (dCode 142) (RangePrice.mark 54 142) 319811 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_55 : Wide.settled 55 142 (Weighted.first 55 142) (Weighted.second 55 142) (dCode 142) (RangePrice.mark 55 142) 321279 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_56 : Wide.settled 56 142 (Weighted.first 56 142) (Weighted.second 56 142) (dCode 142) (RangePrice.mark 56 142) 322888 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_57 : Wide.settled 57 142 (Weighted.first 57 142) (Weighted.second 57 142) (dCode 142) (RangePrice.mark 57 142) 324379 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_58 : Wide.settled 58 142 (Weighted.first 58 142) (Weighted.second 58 142) (dCode 142) (RangePrice.mark 58 142) 326012 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_59 : Wide.settled 59 142 (Weighted.first 59 142) (Weighted.second 59 142) (dCode 142) (RangePrice.mark 59 142) 327525 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_60 : Wide.settled 60 142 (Weighted.first 60 142) (Weighted.second 60 142) (dCode 142) (RangePrice.mark 60 142) 329182 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_61 : Wide.settled 61 142 (Weighted.first 61 142) (Weighted.second 61 142) (dCode 142) (RangePrice.mark 61 142) 330717 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_62 : Wide.settled 62 142 (Weighted.first 62 142) (Weighted.second 62 142) (dCode 142) (RangePrice.mark 62 142) 332397 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_63 : Wide.settled 63 142 (Weighted.first 63 142) (Weighted.second 63 142) (dCode 142) (RangePrice.mark 63 142) 333952 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_64 : Wide.settled 64 142 (Weighted.first 64 142) (Weighted.second 64 142) (dCode 142) (RangePrice.mark 64 142) 335656 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_65 : Wide.settled 65 142 (Weighted.first 65 142) (Weighted.second 65 142) (dCode 142) (RangePrice.mark 65 142) 337231 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_66 : Wide.settled 66 142 (Weighted.first 66 142) (Weighted.second 66 142) (dCode 142) (RangePrice.mark 66 142) 338957 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_67 : Wide.settled 67 142 (Weighted.first 67 142) (Weighted.second 67 142) (dCode 142) (RangePrice.mark 67 142) 340552 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_68 : Wide.settled 68 142 (Weighted.first 68 142) (Weighted.second 68 142) (dCode 142) (RangePrice.mark 68 142) 342299 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_69 : Wide.settled 69 142 (Weighted.first 69 142) (Weighted.second 69 142) (dCode 142) (RangePrice.mark 69 142) 343914 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_70 : Wide.settled 70 142 (Weighted.first 70 142) (Weighted.second 70 142) (dCode 142) (RangePrice.mark 70 142) 345683 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_71 : Wide.settled 71 142 (Weighted.first 71 142) (Weighted.second 71 142) (dCode 142) (RangePrice.mark 71 142) 347316 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_72 : Wide.settled 72 142 (Weighted.first 72 142) (Weighted.second 72 142) (dCode 142) (RangePrice.mark 72 142) 349106 := BW.Debit.settled_of (by decide +kernel)
theorem settled142_73 : Wide.settled 73 142 (Weighted.first 73 142) (Weighted.second 73 142) (dCode 142) (RangePrice.mark 73 142) 350758 := BW.Debit.settled_of (by decide +kernel)
end Wits.Gaussian.V14.P1B94.Debit
end

/-! ### BWCharges143 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled143_0 : Wide.settled 0 143 (Weighted.first 0 143) (Weighted.second 0 143) (dCode 143) (RangePrice.mark 0 143) 260001 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_1 : Wide.settled 1 143 (Weighted.first 1 143) (Weighted.second 1 143) (dCode 143) (RangePrice.mark 1 143) 260384 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_2 : Wide.settled 2 143 (Weighted.first 2 143) (Weighted.second 2 143) (dCode 143) (RangePrice.mark 2 143) 260883 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_3 : Wide.settled 3 143 (Weighted.first 3 143) (Weighted.second 3 143) (dCode 143) (RangePrice.mark 3 143) 261331 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_4 : Wide.settled 4 143 (Weighted.first 4 143) (Weighted.second 4 143) (dCode 143) (RangePrice.mark 4 143) 261895 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_5 : Wide.settled 5 143 (Weighted.first 5 143) (Weighted.second 5 143) (dCode 143) (RangePrice.mark 5 143) 262404 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_6 : Wide.settled 6 143 (Weighted.first 6 143) (Weighted.second 6 143) (dCode 143) (RangePrice.mark 6 143) 263031 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_7 : Wide.settled 7 143 (Weighted.first 7 143) (Weighted.second 7 143) (dCode 143) (RangePrice.mark 7 143) 263599 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_8 : Wide.settled 8 143 (Weighted.first 8 143) (Weighted.second 8 143) (dCode 143) (RangePrice.mark 8 143) 264274 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_9 : Wide.settled 9 143 (Weighted.first 9 143) (Weighted.second 9 143) (dCode 143) (RangePrice.mark 9 143) 264910 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_10 : Wide.settled 10 143 (Weighted.first 10 143) (Weighted.second 10 143) (dCode 143) (RangePrice.mark 10 143) 265642 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_11 : Wide.settled 11 143 (Weighted.first 11 143) (Weighted.second 11 143) (dCode 143) (RangePrice.mark 11 143) 266311 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_12 : Wide.settled 12 143 (Weighted.first 12 143) (Weighted.second 12 143) (dCode 143) (RangePrice.mark 12 143) 267097 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_13 : Wide.settled 13 143 (Weighted.first 13 143) (Weighted.second 13 143) (dCode 143) (RangePrice.mark 13 143) 267818 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_14 : Wide.settled 14 143 (Weighted.first 14 143) (Weighted.second 14 143) (dCode 143) (RangePrice.mark 14 143) 268656 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_15 : Wide.settled 15 143 (Weighted.first 15 143) (Weighted.second 15 143) (dCode 143) (RangePrice.mark 15 143) 269437 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_16 : Wide.settled 16 143 (Weighted.first 16 143) (Weighted.second 16 143) (dCode 143) (RangePrice.mark 16 143) 270336 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_17 : Wide.settled 17 143 (Weighted.first 17 143) (Weighted.second 17 143) (dCode 143) (RangePrice.mark 17 143) 271165 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_18 : Wide.settled 18 143 (Weighted.first 18 143) (Weighted.second 18 143) (dCode 143) (RangePrice.mark 18 143) 272112 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_19 : Wide.settled 19 143 (Weighted.first 19 143) (Weighted.second 19 143) (dCode 143) (RangePrice.mark 19 143) 272986 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_20 : Wide.settled 20 143 (Weighted.first 20 143) (Weighted.second 20 143) (dCode 143) (RangePrice.mark 20 143) 273979 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_21 : Wide.settled 21 143 (Weighted.first 21 143) (Weighted.second 21 143) (dCode 143) (RangePrice.mark 21 143) 274897 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_22 : Wide.settled 22 143 (Weighted.first 22 143) (Weighted.second 22 143) (dCode 143) (RangePrice.mark 22 143) 275934 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_23 : Wide.settled 23 143 (Weighted.first 23 143) (Weighted.second 23 143) (dCode 143) (RangePrice.mark 23 143) 276894 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_24 : Wide.settled 24 143 (Weighted.first 24 143) (Weighted.second 24 143) (dCode 143) (RangePrice.mark 24 143) 277974 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_25 : Wide.settled 25 143 (Weighted.first 25 143) (Weighted.second 25 143) (dCode 143) (RangePrice.mark 25 143) 278975 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_26 : Wide.settled 26 143 (Weighted.first 26 143) (Weighted.second 26 143) (dCode 143) (RangePrice.mark 26 143) 280096 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_27 : Wide.settled 27 143 (Weighted.first 27 143) (Weighted.second 27 143) (dCode 143) (RangePrice.mark 27 143) 281135 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_28 : Wide.settled 28 143 (Weighted.first 28 143) (Weighted.second 28 143) (dCode 143) (RangePrice.mark 28 143) 282296 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_29 : Wide.settled 29 143 (Weighted.first 29 143) (Weighted.second 29 143) (dCode 143) (RangePrice.mark 29 143) 283372 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_30 : Wide.settled 30 143 (Weighted.first 30 143) (Weighted.second 30 143) (dCode 143) (RangePrice.mark 30 143) 284571 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_31 : Wide.settled 31 143 (Weighted.first 31 143) (Weighted.second 31 143) (dCode 143) (RangePrice.mark 31 143) 285683 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_32 : Wide.settled 32 143 (Weighted.first 32 143) (Weighted.second 32 143) (dCode 143) (RangePrice.mark 32 143) 286918 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_33 : Wide.settled 33 143 (Weighted.first 33 143) (Weighted.second 33 143) (dCode 143) (RangePrice.mark 33 143) 288064 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_34 : Wide.settled 34 143 (Weighted.first 34 143) (Weighted.second 34 143) (dCode 143) (RangePrice.mark 34 143) 289335 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_35 : Wide.settled 35 143 (Weighted.first 35 143) (Weighted.second 35 143) (dCode 143) (RangePrice.mark 35 143) 290515 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_36 : Wide.settled 36 143 (Weighted.first 36 143) (Weighted.second 36 143) (dCode 143) (RangePrice.mark 36 143) 291820 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_37 : Wide.settled 37 143 (Weighted.first 37 143) (Weighted.second 37 143) (dCode 143) (RangePrice.mark 37 143) 293031 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_38 : Wide.settled 38 143 (Weighted.first 38 143) (Weighted.second 38 143) (dCode 143) (RangePrice.mark 38 143) 294369 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_39 : Wide.settled 39 143 (Weighted.first 39 143) (Weighted.second 39 143) (dCode 143) (RangePrice.mark 39 143) 295611 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_40 : Wide.settled 40 143 (Weighted.first 40 143) (Weighted.second 40 143) (dCode 143) (RangePrice.mark 40 143) 296982 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_41 : Wide.settled 41 143 (Weighted.first 41 143) (Weighted.second 41 143) (dCode 143) (RangePrice.mark 41 143) 298253 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_42 : Wide.settled 42 143 (Weighted.first 42 143) (Weighted.second 42 143) (dCode 143) (RangePrice.mark 42 143) 299654 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_43 : Wide.settled 43 143 (Weighted.first 43 143) (Weighted.second 43 143) (dCode 143) (RangePrice.mark 43 143) 300954 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_44 : Wide.settled 44 143 (Weighted.first 44 143) (Weighted.second 44 143) (dCode 143) (RangePrice.mark 44 143) 302385 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_45 : Wide.settled 45 143 (Weighted.first 45 143) (Weighted.second 45 143) (dCode 143) (RangePrice.mark 45 143) 303713 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_46 : Wide.settled 46 143 (Weighted.first 46 143) (Weighted.second 46 143) (dCode 143) (RangePrice.mark 46 143) 305173 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_47 : Wide.settled 47 143 (Weighted.first 47 143) (Weighted.second 47 143) (dCode 143) (RangePrice.mark 47 143) 306528 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_48 : Wide.settled 48 143 (Weighted.first 48 143) (Weighted.second 48 143) (dCode 143) (RangePrice.mark 48 143) 308016 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_49 : Wide.settled 49 143 (Weighted.first 49 143) (Weighted.second 49 143) (dCode 143) (RangePrice.mark 49 143) 309396 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_50 : Wide.settled 50 143 (Weighted.first 50 143) (Weighted.second 50 143) (dCode 143) (RangePrice.mark 50 143) 310912 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_51 : Wide.settled 51 143 (Weighted.first 51 143) (Weighted.second 51 143) (dCode 143) (RangePrice.mark 51 143) 312317 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_52 : Wide.settled 52 143 (Weighted.first 52 143) (Weighted.second 52 143) (dCode 143) (RangePrice.mark 52 143) 313860 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_53 : Wide.settled 53 143 (Weighted.first 53 143) (Weighted.second 53 143) (dCode 143) (RangePrice.mark 53 143) 315289 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_54 : Wide.settled 54 143 (Weighted.first 54 143) (Weighted.second 54 143) (dCode 143) (RangePrice.mark 54 143) 316857 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_55 : Wide.settled 55 143 (Weighted.first 55 143) (Weighted.second 55 143) (dCode 143) (RangePrice.mark 55 143) 318310 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_56 : Wide.settled 56 143 (Weighted.first 56 143) (Weighted.second 56 143) (dCode 143) (RangePrice.mark 56 143) 319903 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_57 : Wide.settled 57 143 (Weighted.first 57 143) (Weighted.second 57 143) (dCode 143) (RangePrice.mark 57 143) 321379 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_58 : Wide.settled 58 143 (Weighted.first 58 143) (Weighted.second 58 143) (dCode 143) (RangePrice.mark 58 143) 322997 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_59 : Wide.settled 59 143 (Weighted.first 59 143) (Weighted.second 59 143) (dCode 143) (RangePrice.mark 59 143) 324495 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_60 : Wide.settled 60 143 (Weighted.first 60 143) (Weighted.second 60 143) (dCode 143) (RangePrice.mark 60 143) 326137 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_61 : Wide.settled 61 143 (Weighted.first 61 143) (Weighted.second 61 143) (dCode 143) (RangePrice.mark 61 143) 327657 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_62 : Wide.settled 62 143 (Weighted.first 62 143) (Weighted.second 62 143) (dCode 143) (RangePrice.mark 62 143) 329322 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_63 : Wide.settled 63 143 (Weighted.first 63 143) (Weighted.second 63 143) (dCode 143) (RangePrice.mark 63 143) 330862 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_64 : Wide.settled 64 143 (Weighted.first 64 143) (Weighted.second 64 143) (dCode 143) (RangePrice.mark 64 143) 332534 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_65 : Wide.settled 65 143 (Weighted.first 65 143) (Weighted.second 65 143) (dCode 143) (RangePrice.mark 65 143) 334112 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_66 : Wide.settled 66 143 (Weighted.first 66 143) (Weighted.second 66 143) (dCode 143) (RangePrice.mark 66 143) 335806 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_67 : Wide.settled 67 143 (Weighted.first 67 143) (Weighted.second 67 143) (dCode 143) (RangePrice.mark 67 143) 337387 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_68 : Wide.settled 68 143 (Weighted.first 68 143) (Weighted.second 68 143) (dCode 143) (RangePrice.mark 68 143) 339119 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_69 : Wide.settled 69 143 (Weighted.first 69 143) (Weighted.second 69 143) (dCode 143) (RangePrice.mark 69 143) 340719 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_70 : Wide.settled 70 143 (Weighted.first 70 143) (Weighted.second 70 143) (dCode 143) (RangePrice.mark 70 143) 342473 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_71 : Wide.settled 71 143 (Weighted.first 71 143) (Weighted.second 71 143) (dCode 143) (RangePrice.mark 71 143) 344092 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_72 : Wide.settled 72 143 (Weighted.first 72 143) (Weighted.second 72 143) (dCode 143) (RangePrice.mark 72 143) 345867 := BW.Debit.settled_of (by decide +kernel)
theorem settled143_73 : Wide.settled 73 143 (Weighted.first 73 143) (Weighted.second 73 143) (dCode 143) (RangePrice.mark 73 143) 347505 := BW.Debit.settled_of (by decide +kernel)
end Wits.Gaussian.V14.P1B94.Debit
end

/-! ### BWCharges144 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled144_0 : Wide.settled 0 144 (Weighted.first 0 144) (Weighted.second 0 144) (dCode 144) (RangePrice.mark 0 144) 257963 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_1 : Wide.settled 1 144 (Weighted.first 1 144) (Weighted.second 1 144) (dCode 144) (RangePrice.mark 1 144) 258328 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_2 : Wide.settled 2 144 (Weighted.first 2 144) (Weighted.second 2 144) (dCode 144) (RangePrice.mark 2 144) 258809 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_3 : Wide.settled 3 144 (Weighted.first 3 144) (Weighted.second 3 144) (dCode 144) (RangePrice.mark 3 144) 259239 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_4 : Wide.settled 4 144 (Weighted.first 4 144) (Weighted.second 4 144) (dCode 144) (RangePrice.mark 4 144) 259785 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_5 : Wide.settled 5 144 (Weighted.first 5 144) (Weighted.second 5 144) (dCode 144) (RangePrice.mark 5 144) 260277 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_6 : Wide.settled 6 144 (Weighted.first 6 144) (Weighted.second 6 144) (dCode 144) (RangePrice.mark 6 144) 260885 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_7 : Wide.settled 7 144 (Weighted.first 7 144) (Weighted.second 7 144) (dCode 144) (RangePrice.mark 7 144) 261436 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_8 : Wide.settled 8 144 (Weighted.first 8 144) (Weighted.second 8 144) (dCode 144) (RangePrice.mark 8 144) 262103 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_9 : Wide.settled 9 144 (Weighted.first 9 144) (Weighted.second 9 144) (dCode 144) (RangePrice.mark 9 144) 262701 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_10 : Wide.settled 10 144 (Weighted.first 10 144) (Weighted.second 10 144) (dCode 144) (RangePrice.mark 10 144) 263415 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_11 : Wide.settled 11 144 (Weighted.first 11 144) (Weighted.second 11 144) (dCode 144) (RangePrice.mark 11 144) 264067 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_12 : Wide.settled 12 144 (Weighted.first 12 144) (Weighted.second 12 144) (dCode 144) (RangePrice.mark 12 144) 264835 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_13 : Wide.settled 13 144 (Weighted.first 13 144) (Weighted.second 13 144) (dCode 144) (RangePrice.mark 13 144) 265549 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_14 : Wide.settled 14 144 (Weighted.first 14 144) (Weighted.second 14 144) (dCode 144) (RangePrice.mark 14 144) 266380 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_15 : Wide.settled 15 144 (Weighted.first 15 144) (Weighted.second 15 144) (dCode 144) (RangePrice.mark 15 144) 267144 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_16 : Wide.settled 16 144 (Weighted.first 16 144) (Weighted.second 16 144) (dCode 144) (RangePrice.mark 16 144) 268025 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_17 : Wide.settled 17 144 (Weighted.first 17 144) (Weighted.second 17 144) (dCode 144) (RangePrice.mark 17 144) 268836 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_18 : Wide.settled 18 144 (Weighted.first 18 144) (Weighted.second 18 144) (dCode 144) (RangePrice.mark 18 144) 269765 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_19 : Wide.settled 19 144 (Weighted.first 19 144) (Weighted.second 19 144) (dCode 144) (RangePrice.mark 19 144) 270623 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_20 : Wide.settled 20 144 (Weighted.first 20 144) (Weighted.second 20 144) (dCode 144) (RangePrice.mark 20 144) 271598 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_21 : Wide.settled 21 144 (Weighted.first 21 144) (Weighted.second 21 144) (dCode 144) (RangePrice.mark 21 144) 272499 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_22 : Wide.settled 22 144 (Weighted.first 22 144) (Weighted.second 22 144) (dCode 144) (RangePrice.mark 22 144) 273508 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_23 : Wide.settled 23 144 (Weighted.first 23 144) (Weighted.second 23 144) (dCode 144) (RangePrice.mark 23 144) 274463 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_24 : Wide.settled 24 144 (Weighted.first 24 144) (Weighted.second 24 144) (dCode 144) (RangePrice.mark 24 144) 275514 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_25 : Wide.settled 25 144 (Weighted.first 25 144) (Weighted.second 25 144) (dCode 144) (RangePrice.mark 25 144) 276498 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_26 : Wide.settled 26 144 (Weighted.first 26 144) (Weighted.second 26 144) (dCode 144) (RangePrice.mark 26 144) 277601 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_27 : Wide.settled 27 144 (Weighted.first 27 144) (Weighted.second 27 144) (dCode 144) (RangePrice.mark 27 144) 278624 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_28 : Wide.settled 28 144 (Weighted.first 28 144) (Weighted.second 28 144) (dCode 144) (RangePrice.mark 28 144) 279767 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_29 : Wide.settled 29 144 (Weighted.first 29 144) (Weighted.second 29 144) (dCode 144) (RangePrice.mark 29 144) 280827 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_30 : Wide.settled 30 144 (Weighted.first 30 144) (Weighted.second 30 144) (dCode 144) (RangePrice.mark 30 144) 282009 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_31 : Wide.settled 31 144 (Weighted.first 31 144) (Weighted.second 31 144) (dCode 144) (RangePrice.mark 31 144) 283104 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_32 : Wide.settled 32 144 (Weighted.first 32 144) (Weighted.second 32 144) (dCode 144) (RangePrice.mark 32 144) 284322 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_33 : Wide.settled 33 144 (Weighted.first 33 144) (Weighted.second 33 144) (dCode 144) (RangePrice.mark 33 144) 285452 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_34 : Wide.settled 34 144 (Weighted.first 34 144) (Weighted.second 34 144) (dCode 144) (RangePrice.mark 34 144) 286706 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_35 : Wide.settled 35 144 (Weighted.first 35 144) (Weighted.second 35 144) (dCode 144) (RangePrice.mark 35 144) 287869 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_36 : Wide.settled 36 144 (Weighted.first 36 144) (Weighted.second 36 144) (dCode 144) (RangePrice.mark 36 144) 289158 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_37 : Wide.settled 37 144 (Weighted.first 37 144) (Weighted.second 37 144) (dCode 144) (RangePrice.mark 37 144) 290353 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_38 : Wide.settled 38 144 (Weighted.first 38 144) (Weighted.second 38 144) (dCode 144) (RangePrice.mark 38 144) 291674 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_39 : Wide.settled 39 144 (Weighted.first 39 144) (Weighted.second 39 144) (dCode 144) (RangePrice.mark 39 144) 292900 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_40 : Wide.settled 40 144 (Weighted.first 40 144) (Weighted.second 40 144) (dCode 144) (RangePrice.mark 40 144) 294254 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_41 : Wide.settled 41 144 (Weighted.first 41 144) (Weighted.second 41 144) (dCode 144) (RangePrice.mark 41 144) 295509 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_42 : Wide.settled 42 144 (Weighted.first 42 144) (Weighted.second 42 144) (dCode 144) (RangePrice.mark 42 144) 296894 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_43 : Wide.settled 43 144 (Weighted.first 43 144) (Weighted.second 43 144) (dCode 144) (RangePrice.mark 43 144) 298178 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_44 : Wide.settled 44 144 (Weighted.first 44 144) (Weighted.second 44 144) (dCode 144) (RangePrice.mark 44 144) 299593 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_45 : Wide.settled 45 144 (Weighted.first 45 144) (Weighted.second 45 144) (dCode 144) (RangePrice.mark 45 144) 300905 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_46 : Wide.settled 46 144 (Weighted.first 46 144) (Weighted.second 46 144) (dCode 144) (RangePrice.mark 46 144) 302349 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_47 : Wide.settled 47 144 (Weighted.first 47 144) (Weighted.second 47 144) (dCode 144) (RangePrice.mark 47 144) 303688 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_48 : Wide.settled 48 144 (Weighted.first 48 144) (Weighted.second 48 144) (dCode 144) (RangePrice.mark 48 144) 305160 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_49 : Wide.settled 49 144 (Weighted.first 49 144) (Weighted.second 49 144) (dCode 144) (RangePrice.mark 49 144) 306525 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_50 : Wide.settled 50 144 (Weighted.first 50 144) (Weighted.second 50 144) (dCode 144) (RangePrice.mark 50 144) 308024 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_51 : Wide.settled 51 144 (Weighted.first 51 144) (Weighted.second 51 144) (dCode 144) (RangePrice.mark 51 144) 309414 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_52 : Wide.settled 52 144 (Weighted.first 52 144) (Weighted.second 52 144) (dCode 144) (RangePrice.mark 52 144) 310940 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_53 : Wide.settled 53 144 (Weighted.first 53 144) (Weighted.second 53 144) (dCode 144) (RangePrice.mark 53 144) 312355 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_54 : Wide.settled 54 144 (Weighted.first 54 144) (Weighted.second 54 144) (dCode 144) (RangePrice.mark 54 144) 313907 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_55 : Wide.settled 55 144 (Weighted.first 55 144) (Weighted.second 55 144) (dCode 144) (RangePrice.mark 55 144) 315345 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_56 : Wide.settled 56 144 (Weighted.first 56 144) (Weighted.second 56 144) (dCode 144) (RangePrice.mark 56 144) 316922 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_57 : Wide.settled 57 144 (Weighted.first 57 144) (Weighted.second 57 144) (dCode 144) (RangePrice.mark 57 144) 318383 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_58 : Wide.settled 58 144 (Weighted.first 58 144) (Weighted.second 58 144) (dCode 144) (RangePrice.mark 58 144) 319985 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_59 : Wide.settled 59 144 (Weighted.first 59 144) (Weighted.second 59 144) (dCode 144) (RangePrice.mark 59 144) 321469 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_60 : Wide.settled 60 144 (Weighted.first 60 144) (Weighted.second 60 144) (dCode 144) (RangePrice.mark 60 144) 323095 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_61 : Wide.settled 61 144 (Weighted.first 61 144) (Weighted.second 61 144) (dCode 144) (RangePrice.mark 61 144) 324600 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_62 : Wide.settled 62 144 (Weighted.first 62 144) (Weighted.second 62 144) (dCode 144) (RangePrice.mark 62 144) 326249 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_63 : Wide.settled 63 144 (Weighted.first 63 144) (Weighted.second 63 144) (dCode 144) (RangePrice.mark 63 144) 327775 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_64 : Wide.settled 64 144 (Weighted.first 64 144) (Weighted.second 64 144) (dCode 144) (RangePrice.mark 64 144) 329448 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_65 : Wide.settled 65 144 (Weighted.first 65 144) (Weighted.second 65 144) (dCode 144) (RangePrice.mark 65 144) 330995 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_66 : Wide.settled 66 144 (Weighted.first 66 144) (Weighted.second 66 144) (dCode 144) (RangePrice.mark 66 144) 332690 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_67 : Wide.settled 67 144 (Weighted.first 67 144) (Weighted.second 67 144) (dCode 144) (RangePrice.mark 67 144) 334256 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_68 : Wide.settled 68 144 (Weighted.first 68 144) (Weighted.second 68 144) (dCode 144) (RangePrice.mark 68 144) 335974 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_69 : Wide.settled 69 144 (Weighted.first 69 144) (Weighted.second 69 144) (dCode 144) (RangePrice.mark 69 144) 337560 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_70 : Wide.settled 70 144 (Weighted.first 70 144) (Weighted.second 70 144) (dCode 144) (RangePrice.mark 70 144) 339299 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_71 : Wide.settled 71 144 (Weighted.first 71 144) (Weighted.second 71 144) (dCode 144) (RangePrice.mark 71 144) 340904 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_72 : Wide.settled 72 144 (Weighted.first 72 144) (Weighted.second 72 144) (dCode 144) (RangePrice.mark 72 144) 342664 := BW.Debit.settled_of (by decide +kernel)
theorem settled144_73 : Wide.settled 73 144 (Weighted.first 73 144) (Weighted.second 73 144) (dCode 144) (RangePrice.mark 73 144) 344288 := BW.Debit.settled_of (by decide +kernel)
end Wits.Gaussian.V14.P1B94.Debit
end

/-! ### BWCharges145 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled145_0 : Drop.settled 0 145 (Weighted.first 0 145) (Weighted.second 0 145) (dCode 145) (RangePrice.mark 0 145) 257532 := by decide +kernel
theorem settled145_1 : Drop.settled 1 145 (Weighted.first 1 145) (Weighted.second 1 145) (dCode 145) (RangePrice.mark 1 145) 257836 := by decide +kernel
theorem settled145_2 : Drop.settled 2 145 (Weighted.first 2 145) (Weighted.second 2 145) (dCode 145) (RangePrice.mark 2 145) 258264 := by decide +kernel
theorem settled145_3 : Drop.settled 3 145 (Weighted.first 3 145) (Weighted.second 3 145) (dCode 145) (RangePrice.mark 3 145) 258635 := by decide +kernel
theorem settled145_4 : Drop.settled 4 145 (Weighted.first 4 145) (Weighted.second 4 145) (dCode 145) (RangePrice.mark 4 145) 259129 := by decide +kernel
theorem settled145_5 : Drop.settled 5 145 (Weighted.first 5 145) (Weighted.second 5 145) (dCode 145) (RangePrice.mark 5 145) 259563 := by decide +kernel
theorem settled145_6 : Drop.settled 6 145 (Weighted.first 6 145) (Weighted.second 6 145) (dCode 145) (RangePrice.mark 6 145) 260121 := by decide +kernel
theorem settled145_7 : Drop.settled 7 145 (Weighted.first 7 145) (Weighted.second 7 145) (dCode 145) (RangePrice.mark 7 145) 260627 := by decide +kernel
theorem settled145_8 : Drop.settled 8 145 (Weighted.first 8 145) (Weighted.second 8 145) (dCode 145) (RangePrice.mark 8 145) 261256 := by decide +kernel
theorem settled145_9 : Drop.settled 9 145 (Weighted.first 9 145) (Weighted.second 9 145) (dCode 145) (RangePrice.mark 9 145) 261821 := by decide +kernel
theorem settled145_10 : Drop.settled 10 145 (Weighted.first 10 145) (Weighted.second 10 145) (dCode 145) (RangePrice.mark 10 145) 262508 := by decide +kernel
theorem settled145_11 : Drop.settled 11 145 (Weighted.first 11 145) (Weighted.second 11 145) (dCode 145) (RangePrice.mark 11 145) 263129 := by decide +kernel
theorem settled145_12 : Drop.settled 12 145 (Weighted.first 12 145) (Weighted.second 12 145) (dCode 145) (RangePrice.mark 12 145) 263872 := by decide +kernel
theorem settled145_13 : Drop.settled 13 145 (Weighted.first 13 145) (Weighted.second 13 145) (dCode 145) (RangePrice.mark 13 145) 264546 := by decide +kernel
theorem settled145_14 : Drop.settled 14 145 (Weighted.first 14 145) (Weighted.second 14 145) (dCode 145) (RangePrice.mark 14 145) 265332 := by decide +kernel
theorem settled145_15 : Drop.settled 15 145 (Weighted.first 15 145) (Weighted.second 15 145) (dCode 145) (RangePrice.mark 15 145) 266069 := by decide +kernel
theorem settled145_16 : Drop.settled 16 145 (Weighted.first 16 145) (Weighted.second 16 145) (dCode 145) (RangePrice.mark 16 145) 266906 := by decide +kernel
theorem settled145_17 : Drop.settled 17 145 (Weighted.first 17 145) (Weighted.second 17 145) (dCode 145) (RangePrice.mark 17 145) 267681 := by decide +kernel
theorem settled145_18 : Drop.settled 18 145 (Weighted.first 18 145) (Weighted.second 18 145) (dCode 145) (RangePrice.mark 18 145) 268579 := by decide +kernel
theorem settled145_19 : Drop.settled 19 145 (Weighted.first 19 145) (Weighted.second 19 145) (dCode 145) (RangePrice.mark 19 145) 269401 := by decide +kernel
theorem settled145_20 : Drop.settled 20 145 (Weighted.first 20 145) (Weighted.second 20 145) (dCode 145) (RangePrice.mark 20 145) 270346 := by decide +kernel
theorem settled145_21 : Drop.settled 21 145 (Weighted.first 21 145) (Weighted.second 21 145) (dCode 145) (RangePrice.mark 21 145) 271213 := by decide +kernel
theorem settled145_22 : Drop.settled 22 145 (Weighted.first 22 145) (Weighted.second 22 145) (dCode 145) (RangePrice.mark 22 145) 272204 := by decide +kernel
theorem settled145_23 : Drop.settled 23 145 (Weighted.first 23 145) (Weighted.second 23 145) (dCode 145) (RangePrice.mark 23 145) 273115 := by decide +kernel
theorem settled145_24 : Drop.settled 24 145 (Weighted.first 24 145) (Weighted.second 24 145) (dCode 145) (RangePrice.mark 24 145) 274149 := by decide +kernel
theorem settled145_25 : Drop.settled 25 145 (Weighted.first 25 145) (Weighted.second 25 145) (dCode 145) (RangePrice.mark 25 145) 275101 := by decide +kernel
theorem settled145_26 : Drop.settled 26 145 (Weighted.first 26 145) (Weighted.second 26 145) (dCode 145) (RangePrice.mark 26 145) 276178 := by decide +kernel
theorem settled145_27 : Drop.settled 27 145 (Weighted.first 27 145) (Weighted.second 27 145) (dCode 145) (RangePrice.mark 27 145) 277170 := by decide +kernel
theorem settled145_28 : Drop.settled 28 145 (Weighted.first 28 145) (Weighted.second 28 145) (dCode 145) (RangePrice.mark 28 145) 278288 := by decide +kernel
theorem settled145_29 : Drop.settled 29 145 (Weighted.first 29 145) (Weighted.second 29 145) (dCode 145) (RangePrice.mark 29 145) 279318 := by decide +kernel
theorem settled145_30 : Drop.settled 30 145 (Weighted.first 30 145) (Weighted.second 30 145) (dCode 145) (RangePrice.mark 30 145) 280475 := by decide +kernel
theorem settled145_31 : Drop.settled 31 145 (Weighted.first 31 145) (Weighted.second 31 145) (dCode 145) (RangePrice.mark 31 145) 281543 := by decide +kernel
theorem settled145_32 : Drop.settled 32 145 (Weighted.first 32 145) (Weighted.second 32 145) (dCode 145) (RangePrice.mark 32 145) 282737 := by decide +kernel
theorem settled145_33 : Drop.settled 33 145 (Weighted.first 33 145) (Weighted.second 33 145) (dCode 145) (RangePrice.mark 33 145) 283840 := by decide +kernel
theorem settled145_34 : Drop.settled 34 145 (Weighted.first 34 145) (Weighted.second 34 145) (dCode 145) (RangePrice.mark 34 145) 285071 := by decide +kernel
theorem settled145_35 : Drop.settled 35 145 (Weighted.first 35 145) (Weighted.second 35 145) (dCode 145) (RangePrice.mark 35 145) 286208 := by decide +kernel
theorem settled145_36 : Drop.settled 36 145 (Weighted.first 36 145) (Weighted.second 36 145) (dCode 145) (RangePrice.mark 36 145) 287474 := by decide +kernel
theorem settled145_37 : Drop.settled 37 145 (Weighted.first 37 145) (Weighted.second 37 145) (dCode 145) (RangePrice.mark 37 145) 288644 := by decide +kernel
theorem settled145_38 : Drop.settled 38 145 (Weighted.first 38 145) (Weighted.second 38 145) (dCode 145) (RangePrice.mark 38 145) 289944 := by decide +kernel
theorem settled145_39 : Drop.settled 39 145 (Weighted.first 39 145) (Weighted.second 39 145) (dCode 145) (RangePrice.mark 39 145) 291146 := by decide +kernel
theorem settled145_40 : Drop.settled 40 145 (Weighted.first 40 145) (Weighted.second 40 145) (dCode 145) (RangePrice.mark 40 145) 292479 := by decide +kernel
theorem settled145_41 : Drop.settled 41 145 (Weighted.first 41 145) (Weighted.second 41 145) (dCode 145) (RangePrice.mark 41 145) 293712 := by decide +kernel
theorem settled145_42 : Drop.settled 42 145 (Weighted.first 42 145) (Weighted.second 42 145) (dCode 145) (RangePrice.mark 42 145) 295076 := by decide +kernel
theorem settled145_43 : Drop.settled 43 145 (Weighted.first 43 145) (Weighted.second 43 145) (dCode 145) (RangePrice.mark 43 145) 296339 := by decide +kernel
theorem settled145_44 : Drop.settled 44 145 (Weighted.first 44 145) (Weighted.second 44 145) (dCode 145) (RangePrice.mark 44 145) 297734 := by decide +kernel
theorem settled145_45 : Drop.settled 45 145 (Weighted.first 45 145) (Weighted.second 45 145) (dCode 145) (RangePrice.mark 45 145) 299026 := by decide +kernel
theorem settled145_46 : Drop.settled 46 145 (Weighted.first 46 145) (Weighted.second 46 145) (dCode 145) (RangePrice.mark 46 145) 300451 := by decide +kernel
theorem settled145_47 : Drop.settled 47 145 (Weighted.first 47 145) (Weighted.second 47 145) (dCode 145) (RangePrice.mark 47 145) 301770 := by decide +kernel
theorem settled145_48 : Drop.settled 48 145 (Weighted.first 48 145) (Weighted.second 48 145) (dCode 145) (RangePrice.mark 48 145) 303224 := by decide +kernel
theorem settled145_49 : Drop.settled 49 145 (Weighted.first 49 145) (Weighted.second 49 145) (dCode 145) (RangePrice.mark 49 145) 304570 := by decide +kernel
theorem settled145_50 : Drop.settled 50 145 (Weighted.first 50 145) (Weighted.second 50 145) (dCode 145) (RangePrice.mark 50 145) 306053 := by decide +kernel
theorem settled145_51 : Drop.settled 51 145 (Weighted.first 51 145) (Weighted.second 51 145) (dCode 145) (RangePrice.mark 51 145) 307425 := by decide +kernel
theorem settled145_52 : Drop.settled 52 145 (Weighted.first 52 145) (Weighted.second 52 145) (dCode 145) (RangePrice.mark 52 145) 308935 := by decide +kernel
theorem settled145_53 : Drop.settled 53 145 (Weighted.first 53 145) (Weighted.second 53 145) (dCode 145) (RangePrice.mark 53 145) 310332 := by decide +kernel
theorem settled145_54 : Drop.settled 54 145 (Weighted.first 54 145) (Weighted.second 54 145) (dCode 145) (RangePrice.mark 54 145) 311869 := by decide +kernel
theorem settled145_55 : Drop.settled 55 145 (Weighted.first 55 145) (Weighted.second 55 145) (dCode 145) (RangePrice.mark 55 145) 313290 := by decide +kernel
theorem settled145_56 : Drop.settled 56 145 (Weighted.first 56 145) (Weighted.second 56 145) (dCode 145) (RangePrice.mark 56 145) 314853 := by decide +kernel
theorem settled145_57 : Drop.settled 57 145 (Weighted.first 57 145) (Weighted.second 57 145) (dCode 145) (RangePrice.mark 57 145) 316299 := by decide +kernel
theorem settled145_58 : Drop.settled 58 145 (Weighted.first 58 145) (Weighted.second 58 145) (dCode 145) (RangePrice.mark 58 145) 317887 := by decide +kernel
theorem settled145_59 : Drop.settled 59 145 (Weighted.first 59 145) (Weighted.second 59 145) (dCode 145) (RangePrice.mark 59 145) 319356 := by decide +kernel
theorem settled145_60 : Drop.settled 60 145 (Weighted.first 60 145) (Weighted.second 60 145) (dCode 145) (RangePrice.mark 60 145) 320970 := by decide +kernel
theorem settled145_61 : Drop.settled 61 145 (Weighted.first 61 145) (Weighted.second 61 145) (dCode 145) (RangePrice.mark 61 145) 322461 := by decide +kernel
theorem settled145_62 : Drop.settled 62 145 (Weighted.first 62 145) (Weighted.second 62 145) (dCode 145) (RangePrice.mark 62 145) 324099 := by decide +kernel
theorem settled145_63 : Drop.settled 63 145 (Weighted.first 63 145) (Weighted.second 63 145) (dCode 145) (RangePrice.mark 63 145) 325612 := by decide +kernel
theorem settled145_64 : Drop.settled 64 145 (Weighted.first 64 145) (Weighted.second 64 145) (dCode 145) (RangePrice.mark 64 145) 327274 := by decide +kernel
theorem settled145_65 : Drop.settled 65 145 (Weighted.first 65 145) (Weighted.second 65 145) (dCode 145) (RangePrice.mark 65 145) 328809 := by decide +kernel
theorem settled145_66 : Drop.settled 66 145 (Weighted.first 66 145) (Weighted.second 66 145) (dCode 145) (RangePrice.mark 66 145) 330494 := by decide +kernel
theorem settled145_67 : Drop.settled 67 145 (Weighted.first 67 145) (Weighted.second 67 145) (dCode 145) (RangePrice.mark 67 145) 332050 := by decide +kernel
theorem settled145_68 : Drop.settled 68 145 (Weighted.first 68 145) (Weighted.second 68 145) (dCode 145) (RangePrice.mark 68 145) 333741 := by decide +kernel
theorem settled145_69 : Drop.settled 69 145 (Weighted.first 69 145) (Weighted.second 69 145) (dCode 145) (RangePrice.mark 69 145) 335334 := by decide +kernel
theorem settled145_70 : Drop.settled 70 145 (Weighted.first 70 145) (Weighted.second 70 145) (dCode 145) (RangePrice.mark 70 145) 337048 := by decide +kernel
theorem settled145_71 : Drop.settled 71 145 (Weighted.first 71 145) (Weighted.second 71 145) (dCode 145) (RangePrice.mark 71 145) 338644 := by decide +kernel
theorem settled145_72 : Drop.settled 72 145 (Weighted.first 72 145) (Weighted.second 72 145) (dCode 145) (RangePrice.mark 72 145) 340397 := by decide +kernel
theorem settled145_73 : Drop.settled 73 145 (Weighted.first 73 145) (Weighted.second 73 145) (dCode 145) (RangePrice.mark 73 145) 342014 := by decide +kernel
end Wits.Gaussian.V14.P1B94.Debit
end

/-! ### BWCharges146 -/
section
namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
theorem settled146_0 : Drop.settled 0 146 (Weighted.first 0 146) (Weighted.second 0 146) (dCode 146) (RangePrice.mark 0 146) 255446 := by decide +kernel
theorem settled146_1 : Drop.settled 1 146 (Weighted.first 1 146) (Weighted.second 1 146) (dCode 146) (RangePrice.mark 1 146) 255735 := by decide +kernel
theorem settled146_2 : Drop.settled 2 146 (Weighted.first 2 146) (Weighted.second 2 146) (dCode 146) (RangePrice.mark 2 146) 256146 := by decide +kernel
theorem settled146_3 : Drop.settled 3 146 (Weighted.first 3 146) (Weighted.second 3 146) (dCode 146) (RangePrice.mark 3 146) 256501 := by decide +kernel
theorem settled146_4 : Drop.settled 4 146 (Weighted.first 4 146) (Weighted.second 4 146) (dCode 146) (RangePrice.mark 4 146) 256979 := by decide +kernel
theorem settled146_5 : Drop.settled 5 146 (Weighted.first 5 146) (Weighted.second 5 146) (dCode 146) (RangePrice.mark 5 146) 257398 := by decide +kernel
theorem settled146_6 : Drop.settled 6 146 (Weighted.first 6 146) (Weighted.second 6 146) (dCode 146) (RangePrice.mark 6 146) 257949 := by decide +kernel
theorem settled146_7 : Drop.settled 7 146 (Weighted.first 7 146) (Weighted.second 7 146) (dCode 146) (RangePrice.mark 7 146) 258440 := by decide +kernel
theorem settled146_8 : Drop.settled 8 146 (Weighted.first 8 146) (Weighted.second 8 146) (dCode 146) (RangePrice.mark 8 146) 259052 := by decide +kernel
theorem settled146_9 : Drop.settled 9 146 (Weighted.first 9 146) (Weighted.second 9 146) (dCode 146) (RangePrice.mark 9 146) 259601 := by decide +kernel
theorem settled146_10 : Drop.settled 10 146 (Weighted.first 10 146) (Weighted.second 10 146) (dCode 146) (RangePrice.mark 10 146) 260271 := by decide +kernel
theorem settled146_11 : Drop.settled 11 146 (Weighted.first 11 146) (Weighted.second 11 146) (dCode 146) (RangePrice.mark 11 146) 260876 := by decide +kernel
theorem settled146_12 : Drop.settled 12 146 (Weighted.first 12 146) (Weighted.second 12 146) (dCode 146) (RangePrice.mark 12 146) 261603 := by decide +kernel
theorem settled146_13 : Drop.settled 13 146 (Weighted.first 13 146) (Weighted.second 13 146) (dCode 146) (RangePrice.mark 13 146) 262261 := by decide +kernel
theorem settled146_14 : Drop.settled 14 146 (Weighted.first 14 146) (Weighted.second 14 146) (dCode 146) (RangePrice.mark 14 146) 263041 := by decide +kernel
theorem settled146_15 : Drop.settled 15 146 (Weighted.first 15 146) (Weighted.second 15 146) (dCode 146) (RangePrice.mark 15 146) 263751 := by decide +kernel
theorem settled146_16 : Drop.settled 16 146 (Weighted.first 16 146) (Weighted.second 16 146) (dCode 146) (RangePrice.mark 16 146) 264583 := by decide +kernel
theorem settled146_17 : Drop.settled 17 146 (Weighted.first 17 146) (Weighted.second 17 146) (dCode 146) (RangePrice.mark 17 146) 265342 := by decide +kernel
theorem settled146_18 : Drop.settled 18 146 (Weighted.first 18 146) (Weighted.second 18 146) (dCode 146) (RangePrice.mark 18 146) 266223 := by decide +kernel
theorem settled146_19 : Drop.settled 19 146 (Weighted.first 19 146) (Weighted.second 19 146) (dCode 146) (RangePrice.mark 19 146) 267030 := by decide +kernel
theorem settled146_20 : Drop.settled 20 146 (Weighted.first 20 146) (Weighted.second 20 146) (dCode 146) (RangePrice.mark 20 146) 267958 := by decide +kernel
theorem settled146_21 : Drop.settled 21 146 (Weighted.first 21 146) (Weighted.second 21 146) (dCode 146) (RangePrice.mark 21 146) 268810 := by decide +kernel
theorem settled146_22 : Drop.settled 22 146 (Weighted.first 22 146) (Weighted.second 22 146) (dCode 146) (RangePrice.mark 22 146) 269784 := by decide +kernel
theorem settled146_23 : Drop.settled 23 146 (Weighted.first 23 146) (Weighted.second 23 146) (dCode 146) (RangePrice.mark 23 146) 270679 := by decide +kernel
theorem settled146_24 : Drop.settled 24 146 (Weighted.first 24 146) (Weighted.second 24 146) (dCode 146) (RangePrice.mark 24 146) 271685 := by decide +kernel
theorem settled146_25 : Drop.settled 25 146 (Weighted.first 25 146) (Weighted.second 25 146) (dCode 146) (RangePrice.mark 25 146) 272634 := by decide +kernel
theorem settled146_26 : Drop.settled 26 146 (Weighted.first 26 146) (Weighted.second 26 146) (dCode 146) (RangePrice.mark 26 146) 273682 := by decide +kernel
theorem settled146_27 : Drop.settled 27 146 (Weighted.first 27 146) (Weighted.second 27 146) (dCode 146) (RangePrice.mark 27 146) 274659 := by decide +kernel
theorem settled146_28 : Drop.settled 28 146 (Weighted.first 28 146) (Weighted.second 28 146) (dCode 146) (RangePrice.mark 28 146) 275760 := by decide +kernel
theorem settled146_29 : Drop.settled 29 146 (Weighted.first 29 146) (Weighted.second 29 146) (dCode 146) (RangePrice.mark 29 146) 276775 := by decide +kernel
theorem settled146_30 : Drop.settled 30 146 (Weighted.first 30 146) (Weighted.second 30 146) (dCode 146) (RangePrice.mark 30 146) 277915 := by decide +kernel
theorem settled146_31 : Drop.settled 31 146 (Weighted.first 31 146) (Weighted.second 31 146) (dCode 146) (RangePrice.mark 31 146) 278967 := by decide +kernel
theorem settled146_32 : Drop.settled 32 146 (Weighted.first 32 146) (Weighted.second 32 146) (dCode 146) (RangePrice.mark 32 146) 280145 := by decide +kernel
theorem settled146_33 : Drop.settled 33 146 (Weighted.first 33 146) (Weighted.second 33 146) (dCode 146) (RangePrice.mark 33 146) 281233 := by decide +kernel
theorem settled146_34 : Drop.settled 34 146 (Weighted.first 34 146) (Weighted.second 34 146) (dCode 146) (RangePrice.mark 34 146) 282447 := by decide +kernel
theorem settled146_35 : Drop.settled 35 146 (Weighted.first 35 146) (Weighted.second 35 146) (dCode 146) (RangePrice.mark 35 146) 283569 := by decide +kernel
theorem settled146_36 : Drop.settled 36 146 (Weighted.first 36 146) (Weighted.second 36 146) (dCode 146) (RangePrice.mark 36 146) 284819 := by decide +kernel
theorem settled146_37 : Drop.settled 37 146 (Weighted.first 37 146) (Weighted.second 37 146) (dCode 146) (RangePrice.mark 37 146) 285974 := by decide +kernel
theorem settled146_38 : Drop.settled 38 146 (Weighted.first 38 146) (Weighted.second 38 146) (dCode 146) (RangePrice.mark 38 146) 287257 := by decide +kernel
theorem settled146_39 : Drop.settled 39 146 (Weighted.first 39 146) (Weighted.second 39 146) (dCode 146) (RangePrice.mark 39 146) 288444 := by decide +kernel
theorem settled146_40 : Drop.settled 40 146 (Weighted.first 40 146) (Weighted.second 40 146) (dCode 146) (RangePrice.mark 40 146) 289761 := by decide +kernel
theorem settled146_41 : Drop.settled 41 146 (Weighted.first 41 146) (Weighted.second 41 146) (dCode 146) (RangePrice.mark 41 146) 290979 := by decide +kernel
theorem settled146_42 : Drop.settled 42 146 (Weighted.first 42 146) (Weighted.second 42 146) (dCode 146) (RangePrice.mark 42 146) 292327 := by decide +kernel
theorem settled146_43 : Drop.settled 43 146 (Weighted.first 43 146) (Weighted.second 43 146) (dCode 146) (RangePrice.mark 43 146) 293575 := by decide +kernel
theorem settled146_44 : Drop.settled 44 146 (Weighted.first 44 146) (Weighted.second 44 146) (dCode 146) (RangePrice.mark 44 146) 294955 := by decide +kernel
theorem settled146_45 : Drop.settled 45 146 (Weighted.first 45 146) (Weighted.second 45 146) (dCode 146) (RangePrice.mark 45 146) 296231 := by decide +kernel
theorem settled146_46 : Drop.settled 46 146 (Weighted.first 46 146) (Weighted.second 46 146) (dCode 146) (RangePrice.mark 46 146) 297640 := by decide +kernel
theorem settled146_47 : Drop.settled 47 146 (Weighted.first 47 146) (Weighted.second 47 146) (dCode 146) (RangePrice.mark 47 146) 298944 := by decide +kernel
theorem settled146_48 : Drop.settled 48 146 (Weighted.first 48 146) (Weighted.second 48 146) (dCode 146) (RangePrice.mark 48 146) 300383 := by decide +kernel
theorem settled146_49 : Drop.settled 49 146 (Weighted.first 49 146) (Weighted.second 49 146) (dCode 146) (RangePrice.mark 49 146) 301714 := by decide +kernel
theorem settled146_50 : Drop.settled 50 146 (Weighted.first 50 146) (Weighted.second 50 146) (dCode 146) (RangePrice.mark 50 146) 303181 := by decide +kernel
theorem settled146_51 : Drop.settled 51 146 (Weighted.first 51 146) (Weighted.second 51 146) (dCode 146) (RangePrice.mark 51 146) 304538 := by decide +kernel
theorem settled146_52 : Drop.settled 52 146 (Weighted.first 52 146) (Weighted.second 52 146) (dCode 146) (RangePrice.mark 52 146) 306033 := by decide +kernel
theorem settled146_53 : Drop.settled 53 146 (Weighted.first 53 146) (Weighted.second 53 146) (dCode 146) (RangePrice.mark 53 146) 307416 := by decide +kernel
theorem settled146_54 : Drop.settled 54 146 (Weighted.first 54 146) (Weighted.second 54 146) (dCode 146) (RangePrice.mark 54 146) 308937 := by decide +kernel
theorem settled146_55 : Drop.settled 55 146 (Weighted.first 55 146) (Weighted.second 55 146) (dCode 146) (RangePrice.mark 55 146) 310344 := by decide +kernel
theorem settled146_56 : Drop.settled 56 146 (Weighted.first 56 146) (Weighted.second 56 146) (dCode 146) (RangePrice.mark 56 146) 311892 := by decide +kernel
theorem settled146_57 : Drop.settled 57 146 (Weighted.first 57 146) (Weighted.second 57 146) (dCode 146) (RangePrice.mark 57 146) 313323 := by decide +kernel
theorem settled146_58 : Drop.settled 58 146 (Weighted.first 58 146) (Weighted.second 58 146) (dCode 146) (RangePrice.mark 58 146) 314897 := by decide +kernel
theorem settled146_59 : Drop.settled 59 146 (Weighted.first 59 146) (Weighted.second 59 146) (dCode 146) (RangePrice.mark 59 146) 316351 := by decide +kernel
theorem settled146_60 : Drop.settled 60 146 (Weighted.first 60 146) (Weighted.second 60 146) (dCode 146) (RangePrice.mark 60 146) 317949 := by decide +kernel
theorem settled146_61 : Drop.settled 61 146 (Weighted.first 61 146) (Weighted.second 61 146) (dCode 146) (RangePrice.mark 61 146) 319427 := by decide +kernel
theorem settled146_62 : Drop.settled 62 146 (Weighted.first 62 146) (Weighted.second 62 146) (dCode 146) (RangePrice.mark 62 146) 321050 := by decide +kernel
theorem settled146_63 : Drop.settled 63 146 (Weighted.first 63 146) (Weighted.second 63 146) (dCode 146) (RangePrice.mark 63 146) 322549 := by decide +kernel
theorem settled146_64 : Drop.settled 64 146 (Weighted.first 64 146) (Weighted.second 64 146) (dCode 146) (RangePrice.mark 64 146) 324196 := by decide +kernel
theorem settled146_65 : Drop.settled 65 146 (Weighted.first 65 146) (Weighted.second 65 146) (dCode 146) (RangePrice.mark 65 146) 325717 := by decide +kernel
theorem settled146_66 : Drop.settled 66 146 (Weighted.first 66 146) (Weighted.second 66 146) (dCode 146) (RangePrice.mark 66 146) 327387 := by decide +kernel
theorem settled146_67 : Drop.settled 67 146 (Weighted.first 67 146) (Weighted.second 67 146) (dCode 146) (RangePrice.mark 67 146) 328929 := by decide +kernel
theorem settled146_68 : Drop.settled 68 146 (Weighted.first 68 146) (Weighted.second 68 146) (dCode 146) (RangePrice.mark 68 146) 330623 := by decide +kernel
theorem settled146_69 : Drop.settled 69 146 (Weighted.first 69 146) (Weighted.second 69 146) (dCode 146) (RangePrice.mark 69 146) 332186 := by decide +kernel
theorem settled146_70 : Drop.settled 70 146 (Weighted.first 70 146) (Weighted.second 70 146) (dCode 146) (RangePrice.mark 70 146) 333902 := by decide +kernel
theorem settled146_71 : Drop.settled 71 146 (Weighted.first 71 146) (Weighted.second 71 146) (dCode 146) (RangePrice.mark 71 146) 335485 := by decide +kernel
theorem settled146_72 : Drop.settled 72 146 (Weighted.first 72 146) (Weighted.second 72 146) (dCode 146) (RangePrice.mark 72 146) 337224 := by decide +kernel
theorem settled146_73 : Drop.settled 73 146 (Weighted.first 73 146) (Weighted.second 73 146) (dCode 146) (RangePrice.mark 73 146) 338827 := by decide +kernel
end Wits.Gaussian.V14.P1B94.Debit
end
