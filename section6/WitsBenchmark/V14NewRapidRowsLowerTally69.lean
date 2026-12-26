/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows34Bid1_T
public import WitsBenchmark.V14NewRapidRowsLowerBook_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsReserve
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Rows60Rapid Rows60Pack Rows40Pack Rows34Pack RowsWidePack RowsReservePack
set_option maxHeartbeats 300000000
set_option maxRecDepth 65000
set_option Elab.async false
set_option autoImplicit false



private def run60x0 : List Strip :=
   [⟨⟨4,61,3350,2206,40,4000⟩, 5, 158,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14075⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14500⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨6,61,3280,2194,40,4000⟩, 7, 156,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14075⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14625⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨8,61,3200,2156,40,4000⟩, 9, 154,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14175⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15050⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨10,61,3130,2141,40,4000⟩, 11, 152,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14150⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15125⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨12,61,3050,2102,40,4000⟩, 14, 149,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13800⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14050⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14675⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨15,61,2950,2086,40,4000⟩, 17, 146,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13750⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14050⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14800⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨18,61,2840,2045,40,4000⟩, 20, 143,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13775⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14325⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨21,61,2740,2023,40,4000⟩, 23, 140,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13725⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14325⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨24,61,2640,1999,40,4000⟩, 26, 137,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13675⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14325⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨27,61,2540,1972,40,4000⟩, 29, 135,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13675⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14425⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨30,61,2440,1943,40,4000⟩, 33, 136,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13525⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 13850⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14550⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15525⟩]⟩,
    ⟨⟨34,61,2370,2017,40,4000⟩, 36, 136,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13600⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14075⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15150⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15525⟩]⟩,
    ⟨⟨37,61,2310,2054,40,4000⟩, 39, 137,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13475⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 13650⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 14000⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 14825⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15525⟩]⟩,
    ⟨⟨40,61,2260,2107,40,4000⟩, 41, 138,
      [⟨reserve35_60_60, reserve35_60_60_ok, 13675⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 14250⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15525⟩]⟩,
    ⟨⟨42,61,2230,2147,40,4000⟩, 43, 139,
      [⟨reserve35_60_60, reserve35_60_60_ok, 13600⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 13925⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 14675⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15525⟩]⟩,
    ⟨⟨44,61,2190,2167,40,4000⟩, 45, 139,
      [⟨reserve35_60_60, reserve35_60_60_ok, 13525⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 13700⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 14100⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15000⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15525⟩]⟩,
    ⟨⟨46,61,2160,2204,40,4000⟩, 46, 140,
      [⟨reserve35_60_60, reserve35_60_60_ok, 13775⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 14450⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15525⟩]⟩,
    ⟨⟨47,61,2140,2213,40,4000⟩, 47, 140,
      [⟨reserve35_60_60, reserve35_60_60_ok, 13725⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 14300⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15525⟩]⟩,
    ⟨⟨48,61,2130,2240,40,4000⟩, 50, 141,
      [⟨lower41_64, Gain.extend lower41_64_ok, 13900⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 15225⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 15525⟩]⟩,
    ⟨⟨51,61,2080,2282,40,4000⟩, 54, 142,
      [⟨lower42_69, Gain.extend lower42_69_ok, 14175⟩,
      ⟨lower42_69, Gain.extend lower42_69_ok, 15525⟩]⟩,
    ⟨⟨55,61,2020,2414,38,4211⟩, 59, 143,
      [⟨lower42_69, Gain.extend lower42_69_ok, 14050⟩,
      ⟨lower42_69, Gain.extend lower42_69_ok, 15525⟩]⟩,
    ⟨⟨60,61,1950,2535,37,4325⟩, 73, 145,
      [⟨high451, Gain.extend high451_ok, 13775⟩,
      ⟨high451, Gain.extend high451_ok, 14300⟩,
      ⟨high451, Gain.extend high451_ok, 15525⟩]⟩,
    ⟨⟨74,61,1930,3196,34,4706⟩, 92, 151,
      [⟨high51, Gain.extend high51_ok, 15525⟩]⟩,
    ⟨⟨93,61,1930,4002,34,4706⟩, 124, 162,
      [⟨high50, Gain.extend high50_ok, 15525⟩]⟩]

private theorem run60x0_ok : Schedule 6400 35 60 0 4 4 run60x0 := by decide +kernel

theorem closed60x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 60 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run60x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run60x5 : List Strip :=
   [⟨⟨4,61,3350,2206,40,4000⟩, 9, 154,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15700⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17425⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨10,61,3130,2141,40,4000⟩, 15, 148,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15625⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17525⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨16,61,2910,2065,40,4000⟩, 21, 142,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15600⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17725⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 22775⟩]⟩,
    ⟨⟨22,61,2700,2002,40,4000⟩, 28, 135,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15025⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 16050⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 18600⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 22775⟩]⟩,
    ⟨⟨29,61,2470,1946,40,4000⟩, 35, 128,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14775⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15575⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 17675⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 22775⟩]⟩,
    ⟨⟨36,61,2330,2042,40,4000⟩, 41, 128,
      [⟨reserve35_60_60, reserve35_60_60_ok, 14825⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15750⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 18100⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 22775⟩]⟩,
    ⟨⟨42,61,2230,2178,39,4103⟩, 46, 130,
      [⟨reserve35_60_60, reserve35_60_60_ok, 14850⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15675⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 17650⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 22775⟩]⟩,
    ⟨⟨47,61,2140,2277,38,4211⟩, 50, 131,
      [⟨reserve35_60_60, reserve35_60_60_ok, 14925⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 15800⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 17800⟩,
      ⟨reserve35_60_60, reserve35_60_60_ok, 22775⟩]⟩,
    ⟨⟨51,61,2080,2380,37,4325⟩, 54, 133,
      [⟨brief40_64_40, Gain.extend brief40_64_40_ok, 14775⟩,
      ⟨brief40_64_40, Gain.extend brief40_64_40_ok, 15475⟩,
      ⟨brief40_64_40, Gain.extend brief40_64_40_ok, 17850⟩,
      ⟨brief40_64_40, Gain.extend brief40_64_40_ok, 22775⟩]⟩,
    ⟨⟨55,61,2020,2481,36,4445⟩, 64, 135,
      [⟨lower41_64, Gain.extend lower41_64_ok, 15200⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 17125⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 22775⟩]⟩,
    ⟨⟨65,61,1930,2780,35,4572⟩, 78, 139,
      [⟨high451, Gain.extend high451_ok, 16275⟩,
      ⟨high451, Gain.extend high451_ok, 21775⟩,
      ⟨high451, Gain.extend high451_ok, 22775⟩]⟩,
    ⟨⟨79,61,1930,3408,34,4706⟩, 105, 146,
      [⟨high51, Gain.extend high51_ok, 17075⟩,
      ⟨high51, Gain.extend high51_ok, 22775⟩]⟩,
    ⟨⟨106,61,1930,4148,31,5162⟩, 133, 162,
      [⟨high50, Gain.extend high50_ok, 15350⟩,
      ⟨high50, Gain.extend high50_ok, 15500⟩,
      ⟨high50, Gain.extend high50_ok, 15850⟩,
      ⟨high50, Gain.extend high50_ok, 16650⟩,
      ⟨high50, Gain.extend high50_ok, 18700⟩,
      ⟨high50, Gain.extend high50_ok, 22775⟩]⟩]

private theorem run60x5_ok : Schedule 8800 35 60 5 33 4 run60x5 := by decide +kernel

theorem closed60x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 60 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run60x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run61x0 : List Strip :=
   [⟨⟨4,62,3410,2273,40,4000⟩, 5, 158,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14400⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨6,62,3330,2234,40,4000⟩, 8, 155,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14050⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14600⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨9,62,3220,2200,40,4000⟩, 11, 152,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14100⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14950⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨12,62,3110,2164,40,4000⟩, 14, 149,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14125⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15225⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨15,62,3000,2124,40,4000⟩, 18, 145,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13725⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14050⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14850⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨19,62,2870,2105,40,4000⟩, 22, 141,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13650⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14000⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14850⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨23,62,2730,2059,40,4000⟩, 26, 137,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13650⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14225⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨27,62,2600,2029,40,4000⟩, 30, 136,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13725⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14525⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨31,62,2470,1995,40,4000⟩, 35, 137,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13575⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 13950⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14800⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨36,62,2370,2064,40,4000⟩, 39, 138,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13700⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14300⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨40,62,2300,2131,40,4000⟩, 43, 140,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13500⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 13550⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 13650⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 13850⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14250⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15100⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨44,62,2230,2192,40,4000⟩, 46, 141,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13550⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 13650⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 13850⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14225⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14975⟩,
      ⟨brief40_64_40, Gain.extend brief40_64_40_ok, 15525⟩]⟩,
    ⟨⟨47,62,2180,2239,40,4000⟩, 51, 142,
      [⟨lower41_64, Gain.extend lower41_64_ok, 13875⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 15075⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 15525⟩]⟩,
    ⟨⟨52,62,2100,2317,40,4000⟩, 58, 143,
      [⟨lower42_69, Gain.extend lower42_69_ok, 13900⟩,
      ⟨lower42_69, Gain.extend lower42_69_ok, 15025⟩,
      ⟨lower42_69, Gain.extend lower42_69_ok, 15525⟩]⟩,
    ⟨⟨59,62,2000,2539,37,4325⟩, 73, 146,
      [⟨high451, Gain.extend high451_ok, 14100⟩,
      ⟨high451, Gain.extend high451_ok, 15525⟩]⟩,
    ⟨⟨74,62,1930,3082,36,4445⟩, 90, 153,
      [⟨high51, Gain.extend high51_ok, 15525⟩]⟩,
    ⟨⟨91,62,1930,3907,33,4849⟩, 122, 162,
      [⟨high50, Gain.extend high50_ok, 15525⟩]⟩]

private theorem run61x0_ok : Schedule 6400 35 61 0 4 4 run61x0 := by decide +kernel

theorem closed61x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 61 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run61x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run61x5 : List Strip :=
   [⟨⟨4,62,3410,2273,40,4000⟩, 10, 153,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15625⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17225⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22325⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨11,62,3150,2184,40,4000⟩, 18, 145,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15150⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15900⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17925⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨19,62,2870,2105,40,4000⟩, 26, 137,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15000⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15825⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17925⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨27,62,2600,2029,40,4000⟩, 34, 129,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14750⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15425⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17000⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 21075⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨35,62,2390,2051,40,4000⟩, 41, 129,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14900⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15850⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17950⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨42,62,2260,2152,40,4000⟩, 47, 131,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14700⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15075⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15825⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17375⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 20750⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨48,62,2170,2329,38,4211⟩, 51, 133,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14725⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15075⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15725⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 16950⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 19450⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨52,62,2100,2382,38,4211⟩, 63, 135,
      [⟨lower41_64, Gain.extend lower41_64_ok, 15150⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 16925⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 22775⟩]⟩,
    ⟨⟨64,62,1930,2692,35,4572⟩, 77, 140,
      [⟨high451, Gain.extend high451_ok, 18150⟩,
      ⟨high451, Gain.extend high451_ok, 22775⟩]⟩,
    ⟨⟨78,62,1930,3355,33,4849⟩, 100, 147,
      [⟨high51, Gain.extend high51_ok, 21525⟩,
      ⟨high51, Gain.extend high51_ok, 22775⟩]⟩,
    ⟨⟨101,62,1930,4103,31,5162⟩, 132, 160,
      [⟨high50, Gain.extend high50_ok, 17225⟩,
      ⟨high50, Gain.extend high50_ok, 22775⟩]⟩]

private theorem run61x5_ok : Schedule 8800 35 61 5 33 4 run61x5 := by decide +kernel

theorem closed61x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 61 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run61x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run62x0 : List Strip :=
   [⟨⟨4,63,3460,2315,40,4000⟩, 6, 157,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14375⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨7,63,3350,2282,40,4000⟩, 10, 153,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14025⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14600⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨11,63,3200,2224,40,4000⟩, 14, 149,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14075⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15025⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨15,63,3060,2187,40,4000⟩, 18, 145,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14050⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15200⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨19,63,2920,2145,40,4000⟩, 23, 140,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13650⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14050⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15050⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨24,63,2760,2117,40,4000⟩, 28, 137,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13650⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14225⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨29,63,2600,2082,40,4000⟩, 34, 138,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13525⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 13750⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14250⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15400⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨35,63,2430,2073,40,4000⟩, 40, 140,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13650⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14025⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14825⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨41,63,2320,2166,40,4000⟩, 45, 141,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13600⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 13800⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14225⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15075⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨46,63,2230,2224,40,4000⟩, 51, 143,
      [⟨lower41_64, Gain.extend lower41_64_ok, 14150⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 15525⟩]⟩,
    ⟨⟨52,63,2140,2344,40,4000⟩, 59, 145,
      [⟨lower42_69, Gain.extend lower42_69_ok, 14300⟩,
      ⟨lower42_69, Gain.extend lower42_69_ok, 15525⟩]⟩,
    ⟨⟨60,63,2020,2573,37,4325⟩, 72, 148,
      [⟨high451, Gain.extend high451_ok, 15525⟩]⟩,
    ⟨⟨73,63,1930,3029,35,4572⟩, 89, 154,
      [⟨high51, Gain.extend high51_ok, 15525⟩]⟩,
    ⟨⟨90,63,1930,3784,34,4706⟩, 121, 162,
      [⟨high50, Gain.extend high50_ok, 15525⟩]⟩]

private theorem run62x0_ok : Schedule 6400 35 62 0 4 4 run62x0 := by decide +kernel

theorem closed62x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 62 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run62x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run62x5 : List Strip :=
   [⟨⟨4,63,3460,2315,40,4000⟩, 11, 152,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15650⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17350⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨12,63,3170,2228,40,4000⟩, 19, 144,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17400⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨20,63,2890,2144,40,4000⟩, 27, 136,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15375⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17275⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨28,63,2630,2085,40,4000⟩, 36, 129,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14750⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15425⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17000⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 21075⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨37,63,2390,2099,40,4000⟩, 44, 131,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14975⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15975⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 18225⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨45,63,2250,2227,40,4000⟩, 50, 134,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15000⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15825⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17525⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 21225⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨51,63,2150,2350,39,4103⟩, 62, 136,
      [⟨lower41_64, Gain.extend lower41_64_ok, 15950⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 21050⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 22775⟩]⟩,
    ⟨⟨63,63,1980,2696,35,4572⟩, 77, 141,
      [⟨high451, Gain.extend high451_ok, 18700⟩,
      ⟨high451, Gain.extend high451_ok, 22775⟩]⟩,
    ⟨⟨78,63,1930,3345,32,5000⟩, 98, 148,
      [⟨high51, Gain.extend high51_ok, 22775⟩]⟩,
    ⟨⟨99,63,1930,4058,31,5162⟩, 130, 160,
      [⟨high50, Gain.extend high50_ok, 20175⟩,
      ⟨high50, Gain.extend high50_ok, 22775⟩]⟩]

private theorem run62x5_ok : Schedule 8800 35 62 5 33 4 run62x5 := by decide +kernel

theorem closed62x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 62 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run62x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run63x0 : List Strip :=
   [⟨⟨4,64,3520,2388,40,4000⟩, 7, 156,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14300⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨8,64,3370,2331,40,4000⟩, 12, 151,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13975⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14550⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨13,64,3190,2273,40,4000⟩, 17, 146,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13975⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14875⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨18,64,3020,2231,40,4000⟩, 22, 141,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13925⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14975⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨23,64,2850,2181,40,4000⟩, 28, 139,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13700⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14300⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨29,64,2660,2142,40,4000⟩, 34, 140,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13925⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14975⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨35,64,2480,2114,40,4000⟩, 41, 141,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13750⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14300⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15500⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨42,64,2340,2201,40,4000⟩, 47, 143,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13750⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14175⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15025⟩,
      ⟨brief40_64_40, Gain.extend brief40_64_40_ok, 15525⟩]⟩,
    ⟨⟨48,64,2240,2300,40,4000⟩, 56, 145,
      [⟨lower42_69, Gain.extend lower42_69_ok, 14350⟩,
      ⟨lower42_69, Gain.extend lower42_69_ok, 15525⟩]⟩,
    ⟨⟨57,64,2100,2447,40,4000⟩, 71, 148,
      [⟨high451, Gain.extend high451_ok, 15525⟩]⟩,
    ⟨⟨72,64,1930,2976,34,4706⟩, 87, 154,
      [⟨high51, Gain.extend high51_ok, 15525⟩]⟩,
    ⟨⟨88,64,1930,3585,36,4445⟩, 119, 162,
      [⟨high50, Gain.extend high50_ok, 15525⟩]⟩]

private theorem run63x0_ok : Schedule 6400 35 63 0 4 4 run63x0 := by decide +kernel

theorem closed63x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 63 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run63x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run63x5 : List Strip :=
   [⟨⟨4,64,3520,2388,40,4000⟩, 11, 152,
      [⟨reserve35_69_68, reserve35_69_68_ok, 16050⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 19075⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨12,64,3220,2270,40,4000⟩, 21, 142,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15100⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15950⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 18250⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨22,64,2880,2183,40,4000⟩, 31, 132,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14850⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15600⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17475⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨32,64,2560,2089,40,4000⟩, 41, 132,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14925⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15800⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17850⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨42,64,2340,2201,40,4000⟩, 49, 134,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15125⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 16275⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 18775⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨50,64,2210,2368,39,4103⟩, 61, 137,
      [⟨lower41_64, Gain.extend lower41_64_ok, 16650⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 22775⟩]⟩,
    ⟨⟨62,64,2030,2667,36,4445⟩, 76, 142,
      [⟨high451, Gain.extend high451_ok, 19850⟩,
      ⟨high451, Gain.extend high451_ok, 22775⟩]⟩,
    ⟨⟨77,64,1930,3153,35,4572⟩, 97, 149,
      [⟨high51, Gain.extend high51_ok, 22775⟩]⟩,
    ⟨⟨98,64,1930,3944,33,4849⟩, 129, 161,
      [⟨high50, Gain.extend high50_ok, 22775⟩]⟩]

private theorem run63x5_ok : Schedule 8800 35 63 5 33 4 run63x5 := by decide +kernel

theorem closed63x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 63 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run63x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run64x0 : List Strip :=
   [⟨⟨4,65,3570,2434,40,4000⟩, 8, 155,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14275⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15500⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨9,65,3390,2381,40,4000⟩, 14, 149,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13925⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14475⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨15,65,3170,2295,40,4000⟩, 20, 143,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13925⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14900⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨21,65,2970,2249,40,4000⟩, 27, 140,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13700⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14250⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨28,65,2750,2209,40,4000⟩, 35, 141,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13625⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 13925⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14600⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨36,65,2500,2149,40,4000⟩, 43, 143,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13900⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14675⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨44,65,2340,2247,40,4000⟩, 51, 145,
      [⟨lower41_64, Gain.extend lower41_64_ok, 14750⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 15525⟩]⟩,
    ⟨⟨52,65,2210,2381,40,4000⟩, 63, 148,
      [⟨lower42_69, Gain.extend lower42_69_ok, 14450⟩,
      ⟨lower42_69, Gain.extend lower42_69_ok, 15525⟩]⟩,
    ⟨⟨64,65,2030,2675,37,4325⟩, 85, 152,
      [⟨high451, Gain.extend high451_ok, 14250⟩,
      ⟨high451, Gain.extend high451_ok, 15525⟩]⟩,
    ⟨⟨86,65,1930,3559,33,4849⟩, 117, 163,
      [⟨high50, Gain.extend high50_ok, 15525⟩]⟩]

private theorem run64x0_ok : Schedule 6400 35 64 0 4 4 run64x0 := by decide +kernel

theorem closed64x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 64 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run64x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run64x5 : List Strip :=
   [⟨⟨4,65,3570,2434,40,4000⟩, 10, 153,
      [⟨reserve35_69_68, reserve35_69_68_ok, 16975⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨11,65,3310,2335,40,4000⟩, 20, 143,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15550⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17600⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨21,65,2970,2249,40,4000⟩, 29, 134,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15700⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 18750⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨30,65,2680,2180,40,4000⟩, 39, 133,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15400⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17450⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨40,65,2410,2182,40,4000⟩, 49, 135,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15200⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 16500⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 19450⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨50,65,2240,2345,40,4000⟩, 67, 138,
      [⟨lower41_64, Gain.extend lower41_64_ok, 15250⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 17200⟩,
      ⟨lower41_64, Gain.extend lower41_64_ok, 22775⟩]⟩,
    ⟨⟨68,65,1980,2821,35,4572⟩, 95, 146,
      [⟨high451, Gain.extend high451_ok, 15125⟩,
      ⟨high451, Gain.extend high451_ok, 15850⟩,
      ⟨high451, Gain.extend high451_ok, 17950⟩,
      ⟨high451, Gain.extend high451_ok, 22775⟩]⟩,
    ⟨⟨96,65,1930,3968,31,5162⟩, 127, 161,
      [⟨high50, Gain.extend high50_ok, 22775⟩]⟩]

private theorem run64x5_ok : Schedule 8800 35 64 5 33 4 run64x5 := by decide +kernel

theorem closed64x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 64 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run64x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run65x0 : List Strip :=
   [⟨⟨4,66,3620,2483,40,4000⟩, 9, 154,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14275⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨10,66,3400,2403,40,4000⟩, 15, 148,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14300⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨16,66,3190,2341,40,4000⟩, 21, 142,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14275⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨22,66,2990,2291,40,4000⟩, 29, 141,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13825⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14625⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨30,66,2740,2244,40,4000⟩, 38, 143,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13800⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14400⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨39,66,2480,2213,40,4000⟩, 47, 145,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13950⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14700⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨48,66,2310,2334,40,4000⟩, 61, 148,
      [⟨lower42_69, Gain.extend lower42_69_ok, 14175⟩,
      ⟨lower42_69, Gain.extend lower42_69_ok, 15525⟩]⟩,
    ⟨⟨62,66,2100,2609,39,4103⟩, 84, 153,
      [⟨high451, Gain.extend high451_ok, 14525⟩,
      ⟨high451, Gain.extend high451_ok, 15525⟩]⟩,
    ⟨⟨85,66,1930,3437,34,4706⟩, 116, 163,
      [⟨high50, Gain.extend high50_ok, 15525⟩]⟩]

private theorem run65x0_ok : Schedule 6400 35 65 0 4 4 run65x0 := by decide +kernel

theorem closed65x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 65 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run65x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run65x5 : List Strip :=
   [⟨⟨4,66,3620,2483,40,4000⟩, 14, 149,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15550⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17300⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨15,66,3230,2365,40,4000⟩, 26, 137,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14950⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15700⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17725⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨27,66,2830,2256,40,4000⟩, 39, 133,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14675⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14975⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15625⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17200⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 21400⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨40,66,2450,2206,40,4000⟩, 51, 137,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15100⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 16050⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 18125⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨52,66,2250,2440,39,4103⟩, 68, 141,
      [⟨lower42_69, Gain.extend lower42_69_ok, 16975⟩,
      ⟨lower42_69, Gain.extend lower42_69_ok, 22775⟩]⟩,
    ⟨⟨69,66,2000,2789,37,4325⟩, 94, 148,
      [⟨high451, Gain.extend high451_ok, 16800⟩,
      ⟨high451, Gain.extend high451_ok, 22775⟩]⟩,
    ⟨⟨95,66,1930,3853,33,4849⟩, 126, 161,
      [⟨high50, Gain.extend high50_ok, 22775⟩]⟩]

private theorem run65x5_ok : Schedule 8800 35 65 5 33 4 run65x5 := by decide +kernel

theorem closed65x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 65 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run65x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run66x0 : List Strip :=
   [⟨⟨4,67,3670,2533,40,4000⟩, 10, 153,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14250⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨11,67,3420,2455,40,4000⟩, 18, 145,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13825⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14450⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨19,67,3150,2387,40,4000⟩, 27, 142,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13725⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14225⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15500⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨28,67,2860,2319,40,4000⟩, 36, 144,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14150⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨37,67,2590,2270,40,4000⟩, 45, 146,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14350⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨46,67,2380,2320,40,4000⟩, 60, 148,
      [⟨lower42_69, Gain.extend lower42_69_ok, 14300⟩,
      ⟨lower42_69, Gain.extend lower42_69_ok, 15525⟩]⟩,
    ⟨⟨61,67,2140,2594,39,4103⟩, 82, 154,
      [⟨high451, Gain.extend high451_ok, 15525⟩]⟩,
    ⟨⟨83,67,1930,3238,36,4445⟩, 114, 163,
      [⟨high51, Gain.extend high51_ok, 15525⟩]⟩]

private theorem run66x0_ok : Schedule 6400 35 66 0 4 4 run66x0 := by decide +kernel

theorem closed66x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 66 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run66x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run66x5 : List Strip :=
   [⟨⟨4,67,3670,2533,40,4000⟩, 14, 149,
      [⟨reserve35_69_68, reserve35_69_68_ok, 16000⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 19275⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨15,67,3280,2411,40,4000⟩, 26, 137,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15375⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17350⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨27,67,2890,2322,40,4000⟩, 38, 135,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15500⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17775⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨39,67,2530,2257,40,4000⟩, 50, 138,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15625⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17775⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨51,67,2300,2409,40,4000⟩, 63, 142,
      [⟨lower42_69, Gain.extend lower42_69_ok, 19950⟩,
      ⟨lower42_69, Gain.extend lower42_69_ok, 22775⟩]⟩,
    ⟨⟨64,67,2100,2749,36,4445⟩, 92, 147,
      [⟨high451, Gain.extend high451_ok, 16550⟩,
      ⟨high451, Gain.extend high451_ok, 22775⟩]⟩,
    ⟨⟨93,67,1930,3870,30,5334⟩, 124, 162,
      [⟨high50, Gain.extend high50_ok, 22775⟩]⟩]

private theorem run66x5_ok : Schedule 8800 35 66 5 33 4 run66x5 := by decide +kernel

theorem closed66x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 66 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run66x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run67x0 : List Strip :=
   [⟨⟨4,68,3720,2586,40,4000⟩, 7, 156,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨8,68,3580,2551,40,4000⟩, 15, 148,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14200⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨16,68,3300,2460,40,4000⟩, 24, 143,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14000⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15200⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨25,68,3000,2374,40,4000⟩, 34, 145,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14200⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨35,68,2700,2328,40,4000⟩, 44, 147,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14450⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨45,68,2430,2315,40,4000⟩, 57, 149,
      [⟨lower42_69, Gain.extend lower42_69_ok, 15525⟩]⟩,
    ⟨⟨58,68,2220,2534,40,4000⟩, 80, 154,
      [⟨high451, Gain.extend high451_ok, 15525⟩]⟩,
    ⟨⟨81,68,1930,3108,36,4445⟩, 112, 164,
      [⟨high51, Gain.extend high51_ok, 15525⟩]⟩]

private theorem run67x0_ok : Schedule 6400 35 67 0 4 4 run67x0 := by decide +kernel

theorem closed67x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 67 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run67x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run67x5 : List Strip :=
   [⟨⟨4,68,3720,2586,40,4000⟩, 16, 147,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15550⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17475⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨17,68,3270,2461,40,4000⟩, 29, 135,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15325⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17275⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨30,68,2850,2356,40,4000⟩, 44, 137,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14950⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15625⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17250⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 21575⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨45,68,2430,2315,40,4000⟩, 58, 141,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15150⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15950⟩,
      ⟨lower40_68, Gain.extend lower40_68_ok, 18400⟩,
      ⟨lower40_68, Gain.extend lower40_68_ok, 22775⟩]⟩,
    ⟨⟨59,68,2210,2561,40,4000⟩, 90, 146,
      [⟨high451, Gain.extend high451_ok, 16075⟩,
      ⟨high451, Gain.extend high451_ok, 20450⟩,
      ⟨high451, Gain.extend high451_ok, 22775⟩]⟩,
    ⟨⟨91,68,1930,3601,34,4706⟩, 122, 162,
      [⟨high50, Gain.extend high50_ok, 22775⟩]⟩]

private theorem run67x5_ok : Schedule 8800 35 67 5 33 4 run67x5 := by decide +kernel

theorem closed67x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 67 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run67x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run68x0 : List Strip :=
   [⟨⟨4,69,3770,2642,40,4000⟩, 11, 152,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14600⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨12,69,3490,2560,40,4000⟩, 20, 144,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14200⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨21,69,3180,2455,40,4000⟩, 30, 145,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14425⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨31,69,2870,2397,40,4000⟩, 41, 147,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14450⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨42,69,2560,2366,40,4000⟩, 52, 150,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14575⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨53,69,2330,2463,40,4000⟩, 79, 153,
      [⟨high451, Gain.extend high451_ok, 15025⟩,
      ⟨high451, Gain.extend high451_ok, 15525⟩]⟩,
    ⟨⟨80,69,1960,3115,35,4572⟩, 111, 164,
      [⟨high51, Gain.extend high51_ok, 15525⟩]⟩]

private theorem run68x0_ok : Schedule 6400 35 68 0 4 4 run68x0 := by decide +kernel

theorem closed68x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 68 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run68x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run68x5 : List Strip :=
   [⟨⟨4,69,3770,2642,40,4000⟩, 17, 146,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15550⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17575⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨18,69,3280,2483,40,4000⟩, 31, 136,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 18025⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨32,69,2840,2392,40,4000⟩, 45, 139,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15850⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 18775⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨46,69,2450,2352,40,4000⟩, 57, 143,
      [⟨reserve35_69_68, reserve35_69_68_ok, 16475⟩,
      ⟨lower40_68, Gain.extend lower40_68_ok, 22775⟩]⟩,
    ⟨⟨58,69,2260,2595,39,4103⟩, 89, 147,
      [⟨high451, Gain.extend high451_ok, 17000⟩,
      ⟨high451, Gain.extend high451_ok, 22775⟩]⟩,
    ⟨⟨90,69,1930,3514,34,4706⟩, 121, 162,
      [⟨high50, Gain.extend high50_ok, 22775⟩]⟩]

private theorem run68x5_ok : Schedule 8800 35 68 5 33 4 run68x5 := by decide +kernel

theorem closed68x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 68 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run68x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run69x0 : List Strip :=
   [⟨⟨4,70,3810,2661,40,4000⟩, 13, 150,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14225⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨14,70,3470,2588,40,4000⟩, 24, 146,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14175⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨25,70,3110,2495,40,4000⟩, 37, 147,
      [⟨reserve35_69_68, reserve35_69_68_ok, 14000⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14850⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨38,70,2720,2424,40,4000⟩, 51, 150,
      [⟨reserve35_69_68, reserve35_69_68_ok, 13975⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 14525⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 15525⟩]⟩,
    ⟨⟨52,70,2380,2462,40,4000⟩, 77, 154,
      [⟨high451, Gain.extend high451_ok, 15525⟩]⟩,
    ⟨⟨78,70,2010,3083,35,4572⟩, 109, 165,
      [⟨high51, Gain.extend high51_ok, 15525⟩]⟩]

private theorem run69x0_ok : Schedule 6400 35 69 0 4 4 run69x0 := by decide +kernel

theorem closed69x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 69 6400 35)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run69x0_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))


private def run69x5 : List Strip :=
   [⟨⟨4,70,3810,2661,40,4000⟩, 17, 146,
      [⟨reserve35_69_68, reserve35_69_68_ok, 16075⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 20000⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨18,70,3330,2533,40,4000⟩, 33, 138,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15350⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17150⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨34,70,2840,2451,40,4000⟩, 49, 141,
      [⟨reserve35_69_68, reserve35_69_68_ok, 15550⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 17500⟩,
      ⟨reserve35_69_68, reserve35_69_68_ok, 22775⟩]⟩,
    ⟨⟨50,70,2420,2443,40,4000⟩, 63, 145,
      [⟨lower42_69, Gain.extend lower42_69_ok, 22775⟩]⟩,
    ⟨⟨64,70,2200,2707,39,4103⟩, 87, 151,
      [⟨high451, Gain.extend high451_ok, 22775⟩]⟩,
    ⟨⟨88,70,1930,3418,33,4849⟩, 119, 162,
      [⟨high50, Gain.extend high50_ok, 22775⟩]⟩]

private theorem run69x5_ok : Schedule 8800 35 69 5 33 4 run69x5 := by decide +kernel

theorem closed69x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 69 8800 35)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run69x5_ok (first_valid (d:=4) (J:=160) h (by decide +kernel))

/-- Conjunction of the preceding closed branches. Each proof is used directly,
    so the dependency report includes every quoted branch, both spatial ranges. -/
private theorem allClosed69 :
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 60 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 60 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 61 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 61 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 62 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 62 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 63 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 63 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 64 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 64 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 65 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 65 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 66 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 66 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 67 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 67 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 68 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 68 8800 35 → 5 ≤ s → s ≤ 33 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 69 6400 35 → 0 ≤ s → s ≤ 4 → False) ∧
    (∀ {p : Parameters} {s i j : ℕ}, p.σ=5 → Conditions p s i j 69 8800 35 → 5 ≤ s → s ≤ 33 → False) :=
  ⟨@closed60x0,
   @closed60x5,
   @closed61x0,
   @closed61x5,
   @closed62x0,
   @closed62x5,
   @closed63x0,
   @closed63x5,
   @closed64x0,
   @closed64x5,
   @closed65x0,
   @closed65x5,
   @closed66x0,
   @closed66x5,
   @closed67x0,
   @closed67x5,
   @closed68x0,
   @closed68x5,
   @closed69x0,
   @closed69x5⟩

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsReserve
end
