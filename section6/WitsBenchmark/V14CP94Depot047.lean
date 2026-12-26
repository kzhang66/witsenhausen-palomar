/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP94Depot033_T
public import WitsBenchmark.V14CP94Depot041
public import WitsBenchmark.V14CP94Depot046_T
public import WitsBenchmark.V14CP94Depot028_T
public import WitsBenchmark.V14CP94Depot014_T
public import WitsBenchmark.V14CP94Depot015_T
public import WitsBenchmark.V14CP94Depot036_T
public import WitsBenchmark.V14CP94Depot017_T
public import WitsBenchmark.V14CP94Depot034_T

@[expose] public section

/- V14NewAtlasEsc22 -/
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Gain.Fare Gain.Rapid Gain.Rapid.FareGrid Gain.Rapid.FareGrid.After
open Gain (Quote Good)
set_option maxHeartbeats 450000000
set_option maxRecDepth 56000
set_option Elab.async false
theorem doneGoldT0V0 : Block 0 4 76 77 22 22 := removeGoldT0V0 fare24_ok
theorem doneGoldT0V1 : Block 0 4 78 83 22 22 := removeGoldT0V1 fare22_ok
theorem doneGoldT0V2 : Block 0 4 84 89 22 22 := removeGoldT0V2 afterQ4422_ok
theorem doneGoldT0V3 : Block 0 4 90 92 22 22 := removeGoldT0V3 afterQ4422_ok
theorem doneGoldT1V0 : Block 0 4 93 93 22 22 := removeGoldT1V0 afterQ4422_ok
theorem doneGoldT1V1 : Block 0 4 94 95 22 22 := removeGoldT1V1 Gain.Second.Risk27.mint4522_ok
theorem doneGoldT1V2 : Block 0 4 96 97 22 22 := removeGoldT1V2 Gain.Second.Risk27.mint4522_ok
theorem doneGoldT1V3 : Block 0 4 98 98 22 22 := removeGoldT1V3 Gain.Second.Risk27.mint4522_ok Gain.Second.Risk27.mint4622_ok
theorem doneGoldT2V0 : Block 0 4 99 102 22 22 := removeGoldT2V0 Gain.Second.Risk27.mint4722_ok Gain.Second.Risk27.mint4723_ok
theorem doneGoldT2V1 : Block 0 4 103 104 22 22 := removeGoldT2V1 Gain.Second.Risk27.mint4923_ok
theorem doneGoldT2V2 : Block 5 6 76 79 22 22 := removeGoldT2V2 fare24_ok
theorem doneGoldT2V3 : Block 5 6 80 80 22 22 := removeGoldT2V3 fare24_ok
theorem doneGoldT3V0 : Block 5 6 81 89 22 22 := removeGoldT3V0 afterQ4422_ok
theorem doneGoldT3V1 : Block 5 6 90 97 22 22 := removeGoldT3V1 Gain.Second.Risk27.mint4522_ok
theorem doneGoldT3V2 : Block 5 6 98 102 22 22 := removeGoldT3V2 Gain.Second.Risk27.mint4622_ok
theorem doneGoldT3V3 : Block 5 6 103 104 22 22 := removeGoldT3V3 Gain.Second.Risk27.mint4823_ok
theorem doneGoldT4V0 : Block 7 21 76 79 22 22 := removeGoldT4V0 fare24_ok
theorem doneGoldT4V1 : Block 7 21 80 80 22 22 := removeGoldT4V1 fare24_ok
theorem doneGoldT4V2 : Block 7 21 81 89 22 22 := removeGoldT4V2 afterQ4422_ok afterQ4424_ok
theorem doneGoldT4V3 : Block 7 21 90 98 22 22 := removeGoldT4V3 Gain.Second.Risk27.mint4522_ok
theorem doneGoldT5V0 : Block 7 21 99 103 22 22 := removeGoldT5V0 Gain.Second.Risk27.mint4522_ok
theorem doneGoldT5V1 : Block 7 21 104 104 22 22 := removeGoldT5V1 Gain.Second.Risk27.mint4722_ok
theorem doneGoldT5V2 : Block 0 21 105 105 22 22 := removeGoldT5V2 Gain.Second.Risk27.mint4722_ok Gain.Second.Risk27.mint4723_ok
theorem doneGoldT5V3 : Block 0 21 106 109 22 22 := removeGoldT5V3 Gain.Second.Risk27.mint4822_ok Gain.Second.Risk27.mint4823_ok
theorem doneGoldT6V0 : Block 0 21 110 116 22 22 := removeGoldT6V0 Gain.Second.Risk27.mint5022_ok
theorem doneGoldT6V1 : Block 0 21 117 126 22 22 := removeGoldT6V1 Gain.Second.Risk27.mint5323_ok
theorem doneGoldT6V2 : Block 0 21 127 138 22 22 := removeGoldT6V2 Gain.Second.Risk27.mint5623_ok
theorem doneGoldT6V3 : Block 0 21 139 151 22 22 := removeGoldT6V3 Gain.Second.Risk27.mint6023_ok
theorem doneGoldT7V0 : Block 0 21 152 171 22 22 := removeGoldT7V0 Gain.Second.Risk27.mint6722_ok
theorem doneGoldT7V1 : Block 0 21 172 187 22 22 := removeGoldT7V1 Gain.Second.Risk27.mint7622_ok
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s b i j k : ℕ}

theorem exclude22 (hp : p.σ=5) (he : EarlyBand s b) (hg : Key true s b i j k)
    (hn : check p true s b i j k) (hk : k = 22) : False := by
  have hf := early_frame hp he hg hn
  have hl := hf.left
  have hu := hf.right
  have hs : s ≤ 21 := by unfold EarlyBand at he;omega
  by_cases h₁ : i-j ≤ 104
  · by_cases h₂ : s ≤ 4
    · by_cases s0 : i-j ≤ 93
      · by_cases s0a : i-j ≤ 83
        · by_cases s0aa : i-j ≤ 77
          · exact doneGoldT0V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
          exact doneGoldT0V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        by_cases s0ab : i-j ≤ 89
        · exact doneGoldT0V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        by_cases s0abb : i-j ≤ 92
        · exact doneGoldT0V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        exact doneGoldT1V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s0b : i-j ≤ 97
      · by_cases s0ba : i-j ≤ 95
        · exact doneGoldT1V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        exact doneGoldT1V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s0bb : i-j ≤ 98
      · exact doneGoldT1V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s0bbb : i-j ≤ 102
      · exact doneGoldT2V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneGoldT2V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases h₃ : s ≤ 6
    · by_cases s5 : i-j ≤ 89
      · by_cases s5a : i-j ≤ 79
        · exact doneGoldT2V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        by_cases s5ab : i-j ≤ 80
        · exact doneGoldT2V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
        exact doneGoldT3V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s5b : i-j ≤ 97
      · exact doneGoldT3V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s5bb : i-j ≤ 102
      · exact doneGoldT3V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneGoldT3V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases s7 : i-j ≤ 89
    · by_cases s7a : i-j ≤ 79
      · exact doneGoldT4V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      by_cases s7ab : i-j ≤ 80
      · exact doneGoldT4V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneGoldT4V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases s7b : i-j ≤ 98
    · exact doneGoldT4V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases s7bb : i-j ≤ 103
    · exact doneGoldT5V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneGoldT5V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases s0 : i-j ≤ 126
  · by_cases s0a : i-j ≤ 109
    · by_cases s0aa : i-j ≤ 105
      · exact doneGoldT5V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
      exact doneGoldT5V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    by_cases s0ab : i-j ≤ 116
    · exact doneGoldT6V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneGoldT6V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases s0b : i-j ≤ 151
  · by_cases s0ba : i-j ≤ 138
    · exact doneGoldT6V2 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
    exact doneGoldT6V3 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  by_cases s0bb : i-j ≤ 171
  · exact doneGoldT7V0 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le
  exact doneGoldT7V1 hp hg hn hf (by omega) (by omega) (by omega) (by omega) hk.ge hk.le

theorem reduce22 (hp : p.σ=5) (he : EarlyBand s b) (hg : Key true s b i j k)
    (hn : check p true s b i j k) : k < 22 := by
  have hu := reduce23 hp he hg hn
  exact lt_of_not_ge fun h => exclude22 hp he hg hn (by omega)

theorem second_clear (hp : p.σ=5) : Remaining p true := by
  rw [remaining_iff_early hp]
  intro s b i j k he hg hn
  have hk := reduce22 hp he hg hn
  omega
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end
