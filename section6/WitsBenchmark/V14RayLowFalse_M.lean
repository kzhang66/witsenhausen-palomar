/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14RayLowFast

@[expose] public section

/-! ### V14RayLowFalse -/
section
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
set_option maxRecDepth 40000
set_option maxHeartbeats 32000000
set_option Elab.async false

def batches_false : ℕ := 0xde4c44f2bd6070000000000000000021fa85fdaf4fd2700000000000000003770fc204ba6f409000000000000000466e7ca35da041a4b0000000000000045ebe049218a38aa52000000000000036430b8c2e806931a5f00000000000020ec8c3da64b01ff8844000000000000f9f5bce65d5a4bbea5d7000000000005cc550db37c9a4df8367500000000001aef9fcb58eeb5079588c2000000000061e91e4e76ab0be383b6480000000001688387275eb00ce7feabc00000000003229d6a206e69171a617640000000000576a4d721f9582e3405fb40000000000773e2bd760940e2d2f245000000000007f5533297b9619681bca3c00000000006a7142a887ad110e2427d5951000000045a771c88b846c5686de30f0d000000023aece8845189d411ab1ce70e00000000e6bbb912c35d45e4b6d7e1790000000080926f7d562f39612db6f53d0000000b1551e2e12c68fdcda1bce1950000000e359123c89faba7e664ea4477000000027278aac11d215292c5d362c50000000049c7715ad140bc1558370d800000000006c7d720481674724f63e2cb00000000007cb7f5004606b9a442c8c500000000000701083651f9054f19a69c0000000000004ea26cde1ab292ef45ce

theorem low_false_00 : batch false 376 0 = chunk128 batches_false 0 := by decide +kernel
theorem low_false_01 : batch false 376 1 = chunk128 batches_false 1 := by decide +kernel
theorem low_false_02 : batch false 376 2 = chunk128 batches_false 2 := by decide +kernel
theorem low_false_03 : batch false 376 3 = chunk128 batches_false 3 := by decide +kernel
theorem low_false_04 : batch false 376 4 = chunk128 batches_false 4 := by decide +kernel
theorem low_false_05 : batch false 376 5 = chunk128 batches_false 5 := by decide +kernel
theorem low_false_06 : batch false 376 6 = chunk128 batches_false 6 := by decide +kernel
theorem low_false_07 : batch false 376 7 = chunk128 batches_false 7 := by decide +kernel
theorem low_false_08 : batch false 376 8 = chunk128 batches_false 8 := by decide +kernel
theorem low_false_09 : batch false 376 9 = chunk128 batches_false 9 := by decide +kernel
theorem low_false_10 : batch false 376 10 = chunk128 batches_false 10 := by decide +kernel
theorem low_false_11 : batch false 376 11 = chunk128 batches_false 11 := by decide +kernel
theorem low_false_12 : batch false 376 12 = chunk128 batches_false 12 := by decide +kernel
theorem low_false_13 : batch false 376 13 = chunk128 batches_false 13 := by decide +kernel
theorem low_false_14 : batch false 376 14 = chunk128 batches_false 14 := by decide +kernel
theorem low_false_15 : batch false 376 15 = chunk128 batches_false 15 := by decide +kernel
theorem low_false_16 : batch false 376 16 = chunk128 batches_false 16 := by decide +kernel
theorem low_false_17 : batch false 376 17 = chunk128 batches_false 17 := by decide +kernel
theorem low_false_18 : batch false 376 18 = chunk128 batches_false 18 := by decide +kernel
theorem low_false_19 : batch false 376 19 = chunk128 batches_false 19 := by decide +kernel
theorem low_false_20 : batch false 376 20 = chunk128 batches_false 20 := by decide +kernel
theorem low_false_21 : batch false 376 21 = chunk128 batches_false 21 := by decide +kernel
theorem low_false_22 : batch false 376 22 = chunk128 batches_false 22 := by decide +kernel
theorem low_false_23 : batch false 376 23 = chunk128 batches_false 23 := by decide +kernel
theorem low_false_24 : batch false 376 24 = chunk128 batches_false 24 := by decide +kernel
theorem low_false_25 : batch false 376 25 = chunk128 batches_false 25 := by decide +kernel
theorem low_false_26 : batch false 376 26 = chunk128 batches_false 26 := by decide +kernel
theorem low_false_27 : batch false 376 27 = chunk128 batches_false 27 := by decide +kernel
theorem low_false_28 : batch false 376 28 = chunk128 batches_false 28 := by decide +kernel
theorem low_false_29 : batch false 376 29 = chunk128 batches_false 29 := by decide +kernel

theorem complete_false (b : ℕ) (hb : b < 30) : batch false 376 b = chunk128 batches_false b := by
  match b with
  | 0 => exact low_false_00
  | 1 => exact low_false_01
  | 2 => exact low_false_02
  | 3 => exact low_false_03
  | 4 => exact low_false_04
  | 5 => exact low_false_05
  | 6 => exact low_false_06
  | 7 => exact low_false_07
  | 8 => exact low_false_08
  | 9 => exact low_false_09
  | 10 => exact low_false_10
  | 11 => exact low_false_11
  | 12 => exact low_false_12
  | 13 => exact low_false_13
  | 14 => exact low_false_14
  | 15 => exact low_false_15
  | 16 => exact low_false_16
  | 17 => exact low_false_17
  | 18 => exact low_false_18
  | 19 => exact low_false_19
  | 20 => exact low_false_20
  | 21 => exact low_false_21
  | 22 => exact low_false_22
  | 23 => exact low_false_23
  | 24 => exact low_false_24
  | 25 => exact low_false_25
  | 26 => exact low_false_26
  | 27 => exact low_false_27
  | 28 => exact low_false_28
  | 29 => exact low_false_29
  | b+30 => omega

theorem low_tight_false : lowTest false 376 = true := by
  rw [lowTest,by_batches complete_false]
  decide +kernel
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/-! ### V14RayLowTrue -/
section
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
set_option maxRecDepth 40000
set_option maxHeartbeats 32000000
set_option Elab.async false

def batches_true : ℕ := 0x148773af72fab000000000000000000318fc53f4176aa0000000000000000050888812bbab791000000000000000065e7b808cbe7baf600000000000000064c4fc8b94db2db9b000000000000004de4ec18e4c6059b6800000000000002f13e662d5f49659113000000000000164037ed706d869ec7b9000000000000839d2da78e4eb55d1d2a00000000000261082df977f2dc6156730000000000089d1f6e0d4e781aed33ea000000000018d6385c2967dd1e81564e60000000003713fe3d85611d8eee5c7490000000005f9ab279d2a3fb67973933b00000000081e755861c56d7937119e8f0000000008a2cb2753faa79f8673f2df000000000730dcfe2e54f5147d5403605a00000004afeb44d79faca14aeb1199e400000002644bc03d6e17b16cb047537d00000000f66cf414e3839b886ef43ed700000000869741f5ec85227f59f84d5c0000000afcf39305a8afc37e438e07f70000000ddd2a9faf5f01b00a377c6ca0000000025fa875520fef3c13b218fd59000000004747acd4e9e086f62b2daf0100000000068673e32f686e79d3934e840000000000778c6ed6d8d19119077e37000000000006aff012292a50f103de2a0000000000004ac77d19364120f1f106

theorem low_true_00 : batch true 384 0 = chunk128 batches_true 0 := by decide +kernel
theorem low_true_01 : batch true 384 1 = chunk128 batches_true 1 := by decide +kernel
theorem low_true_02 : batch true 384 2 = chunk128 batches_true 2 := by decide +kernel
theorem low_true_03 : batch true 384 3 = chunk128 batches_true 3 := by decide +kernel
theorem low_true_04 : batch true 384 4 = chunk128 batches_true 4 := by decide +kernel
theorem low_true_05 : batch true 384 5 = chunk128 batches_true 5 := by decide +kernel
theorem low_true_06 : batch true 384 6 = chunk128 batches_true 6 := by decide +kernel
theorem low_true_07 : batch true 384 7 = chunk128 batches_true 7 := by decide +kernel
theorem low_true_08 : batch true 384 8 = chunk128 batches_true 8 := by decide +kernel
theorem low_true_09 : batch true 384 9 = chunk128 batches_true 9 := by decide +kernel
theorem low_true_10 : batch true 384 10 = chunk128 batches_true 10 := by decide +kernel
theorem low_true_11 : batch true 384 11 = chunk128 batches_true 11 := by decide +kernel
theorem low_true_12 : batch true 384 12 = chunk128 batches_true 12 := by decide +kernel
theorem low_true_13 : batch true 384 13 = chunk128 batches_true 13 := by decide +kernel
theorem low_true_14 : batch true 384 14 = chunk128 batches_true 14 := by decide +kernel
theorem low_true_15 : batch true 384 15 = chunk128 batches_true 15 := by decide +kernel
theorem low_true_16 : batch true 384 16 = chunk128 batches_true 16 := by decide +kernel
theorem low_true_17 : batch true 384 17 = chunk128 batches_true 17 := by decide +kernel
theorem low_true_18 : batch true 384 18 = chunk128 batches_true 18 := by decide +kernel
theorem low_true_19 : batch true 384 19 = chunk128 batches_true 19 := by decide +kernel
theorem low_true_20 : batch true 384 20 = chunk128 batches_true 20 := by decide +kernel
theorem low_true_21 : batch true 384 21 = chunk128 batches_true 21 := by decide +kernel
theorem low_true_22 : batch true 384 22 = chunk128 batches_true 22 := by decide +kernel
theorem low_true_23 : batch true 384 23 = chunk128 batches_true 23 := by decide +kernel
theorem low_true_24 : batch true 384 24 = chunk128 batches_true 24 := by decide +kernel
theorem low_true_25 : batch true 384 25 = chunk128 batches_true 25 := by decide +kernel
theorem low_true_26 : batch true 384 26 = chunk128 batches_true 26 := by decide +kernel
theorem low_true_27 : batch true 384 27 = chunk128 batches_true 27 := by decide +kernel
theorem low_true_28 : batch true 384 28 = chunk128 batches_true 28 := by decide +kernel
theorem low_true_29 : batch true 384 29 = chunk128 batches_true 29 := by decide +kernel

theorem complete_true (b : ℕ) (hb : b < 30) : batch true 384 b = chunk128 batches_true b := by
  match b with
  | 0 => exact low_true_00
  | 1 => exact low_true_01
  | 2 => exact low_true_02
  | 3 => exact low_true_03
  | 4 => exact low_true_04
  | 5 => exact low_true_05
  | 6 => exact low_true_06
  | 7 => exact low_true_07
  | 8 => exact low_true_08
  | 9 => exact low_true_09
  | 10 => exact low_true_10
  | 11 => exact low_true_11
  | 12 => exact low_true_12
  | 13 => exact low_true_13
  | 14 => exact low_true_14
  | 15 => exact low_true_15
  | 16 => exact low_true_16
  | 17 => exact low_true_17
  | 18 => exact low_true_18
  | 19 => exact low_true_19
  | 20 => exact low_true_20
  | 21 => exact low_true_21
  | 22 => exact low_true_22
  | 23 => exact low_true_23
  | 24 => exact low_true_24
  | 25 => exact low_true_25
  | 26 => exact low_true_26
  | 27 => exact low_true_27
  | 28 => exact low_true_28
  | 29 => exact low_true_29
  | b+30 => omega

theorem low_tight_true : lowTest true 384 = true := by
  rw [lowTest,by_batches complete_true]
  decide +kernel
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end
