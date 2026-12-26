/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWFar

@[expose] public section

namespace Wits.Gaussian.Local.Low.Far
set_option maxRecDepth 25000
set_option Elab.async false
private theorem rows : (∀ i < 36, bendOk i = true) ∧ ∀ i < 66, riskPass (36+i) = true := BW.Far.whole_ok (by decide +kernel)
theorem block0 : chunk bendOk 0 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block1 : chunk bendOk 3 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block2 : chunk bendOk 6 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block3 : chunk bendOk 9 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block4 : chunk bendOk 12 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block5 : chunk bendOk 15 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block6 : chunk bendOk 18 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block7 : chunk bendOk 21 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block8 : chunk bendOk 24 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block9 : chunk bendOk 27 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block10 : chunk bendOk 30 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block11 : chunk bendOk 33 3 = true := BW.Far.chunk_of fun i _ hi => rows.1 i (by omega)
theorem block12 : chunk riskPass 36 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block13 : chunk riskPass 39 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block14 : chunk riskPass 42 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block15 : chunk riskPass 45 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block16 : chunk riskPass 48 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block17 : chunk riskPass 51 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block18 : chunk riskPass 54 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block19 : chunk riskPass 57 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block20 : chunk riskPass 60 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block21 : chunk riskPass 63 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block22 : chunk riskPass 66 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block23 : chunk riskPass 69 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block24 : chunk riskPass 72 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block25 : chunk riskPass 75 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block26 : chunk riskPass 78 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block27 : chunk riskPass 81 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block28 : chunk riskPass 84 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block29 : chunk riskPass 87 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block30 : chunk riskPass 90 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block31 : chunk riskPass 93 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block32 : chunk riskPass 96 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
theorem block33 : chunk riskPass 99 3 = true := BW.Far.chunk_of fun i hl hi => by simpa only [Nat.add_sub_of_le (by omega : 36 ≤ i)] using rows.2 (i-36) (by omega)
end Wits.Gaussian.Local.Low.Far
