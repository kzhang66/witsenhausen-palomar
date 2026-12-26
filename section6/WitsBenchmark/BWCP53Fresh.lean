/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWVerify
public import WitsBenchmark.V14CP46BackCore

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof.EarlyWindow
set_option maxHeartbeats 110000000
set_option maxRecDepth 70000
set_option Elab.async false
private theorem testclock5_16_16_168 : ∀ u : Fin 3, Calc.Quick.Verify 16 5 (168+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 16 (168+u.val)) ((fun s j => 153+(15*s+7*j)/10) 16 (168+u.val)) 4370 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 16 5 168 3 4370 (by decide +kernel)
private theorem clock5_16_16_168 : Window 16 16 5 168 170 4370 :=
  stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) testclock5_16_16_168
private theorem testclock5_16_17_168 : ∀ u : Fin 3, Calc.Quick.Verify 17 5 (168+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 17 (168+u.val)) ((fun s j => 153+(15*s+7*j)/10) 17 (168+u.val)) 4370 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 17 5 168 3 4370 (by decide +kernel)
private theorem clock5_16_17_168 : Window 17 17 5 168 170 4370 :=
  stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) testclock5_16_17_168
private theorem testclock5_16_18_168 : ∀ u : Fin 3, Calc.Quick.Verify 18 5 (168+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 18 (168+u.val)) ((fun s j => 153+(15*s+7*j)/10) 18 (168+u.val)) 4370 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 18 5 168 3 4370 (by decide +kernel)
private theorem clock5_16_18_168 : Window 18 18 5 168 170 4370 :=
  stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) testclock5_16_18_168
theorem clock5_16 : Window 16 18 5 168 170 4370 :=
  (windowS clock5_16_16_168 (windowS clock5_16_17_168 clock5_16_18_168))
private theorem testclock7_7_7_154 : ∀ u : Fin 4, Calc.Quick.Verify 7 7 (154+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (154+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (154+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 154 4 4577 (by decide +kernel)
private theorem clock7_7_7_154 : Window 7 7 7 154 157 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_7_154
private theorem testclock7_7_7_158 : ∀ u : Fin 4, Calc.Quick.Verify 7 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (158+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 158 4 4577 (by decide +kernel)
private theorem clock7_7_7_158 : Window 7 7 7 158 161 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_7_158
private theorem testclock7_7_7_162 : ∀ u : Fin 1, Calc.Quick.Verify 7 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (162+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 162 1 4577 (by decide +kernel)
private theorem clock7_7_7_162 : Window 7 7 7 162 162 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_7_162
private theorem testclock7_7_8_154 : ∀ u : Fin 4, Calc.Quick.Verify 8 7 (154+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (154+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (154+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 154 4 4577 (by decide +kernel)
private theorem clock7_7_8_154 : Window 8 8 7 154 157 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_8_154
private theorem testclock7_7_8_158 : ∀ u : Fin 4, Calc.Quick.Verify 8 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (158+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 158 4 4577 (by decide +kernel)
private theorem clock7_7_8_158 : Window 8 8 7 158 161 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_8_158
private theorem testclock7_7_8_162 : ∀ u : Fin 1, Calc.Quick.Verify 8 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (162+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 162 1 4577 (by decide +kernel)
private theorem clock7_7_8_162 : Window 8 8 7 162 162 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_8_162
private theorem testclock7_7_9_154 : ∀ u : Fin 4, Calc.Quick.Verify 9 7 (154+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (154+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (154+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 154 4 4577 (by decide +kernel)
private theorem clock7_7_9_154 : Window 9 9 7 154 157 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_9_154
private theorem testclock7_7_9_158 : ∀ u : Fin 4, Calc.Quick.Verify 9 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (158+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 158 4 4577 (by decide +kernel)
private theorem clock7_7_9_158 : Window 9 9 7 158 161 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_9_158
private theorem testclock7_7_9_162 : ∀ u : Fin 1, Calc.Quick.Verify 9 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (162+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 162 1 4577 (by decide +kernel)
private theorem clock7_7_9_162 : Window 9 9 7 162 162 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_9_162
private theorem testclock7_7_10_154 : ∀ u : Fin 4, Calc.Quick.Verify 10 7 (154+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (154+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (154+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 154 4 4577 (by decide +kernel)
private theorem clock7_7_10_154 : Window 10 10 7 154 157 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_10_154
private theorem testclock7_7_10_158 : ∀ u : Fin 4, Calc.Quick.Verify 10 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (158+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 158 4 4577 (by decide +kernel)
private theorem clock7_7_10_158 : Window 10 10 7 158 161 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_10_158
private theorem testclock7_7_10_162 : ∀ u : Fin 1, Calc.Quick.Verify 10 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (162+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 162 1 4577 (by decide +kernel)
private theorem clock7_7_10_162 : Window 10 10 7 162 162 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_10_162
private theorem testclock7_7_11_154 : ∀ u : Fin 4, Calc.Quick.Verify 11 7 (154+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (154+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (154+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 154 4 4577 (by decide +kernel)
private theorem clock7_7_11_154 : Window 11 11 7 154 157 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_11_154
private theorem testclock7_7_11_158 : ∀ u : Fin 4, Calc.Quick.Verify 11 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (158+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 158 4 4577 (by decide +kernel)
private theorem clock7_7_11_158 : Window 11 11 7 158 161 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_11_158
private theorem testclock7_7_11_162 : ∀ u : Fin 1, Calc.Quick.Verify 11 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (162+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 162 1 4577 (by decide +kernel)
private theorem clock7_7_11_162 : Window 11 11 7 162 162 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_11_162
private theorem testclock7_7_12_154 : ∀ u : Fin 4, Calc.Quick.Verify 12 7 (154+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (154+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (154+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 154 4 4577 (by decide +kernel)
private theorem clock7_7_12_154 : Window 12 12 7 154 157 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_12_154
private theorem testclock7_7_12_158 : ∀ u : Fin 4, Calc.Quick.Verify 12 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (158+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 158 4 4577 (by decide +kernel)
private theorem clock7_7_12_158 : Window 12 12 7 158 161 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_12_158
private theorem testclock7_7_12_162 : ∀ u : Fin 1, Calc.Quick.Verify 12 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (162+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 162 1 4577 (by decide +kernel)
private theorem clock7_7_12_162 : Window 12 12 7 162 162 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_12_162
private theorem testclock7_7_13_154 : ∀ u : Fin 4, Calc.Quick.Verify 13 7 (154+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (154+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (154+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 154 4 4577 (by decide +kernel)
private theorem clock7_7_13_154 : Window 13 13 7 154 157 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_13_154
private theorem testclock7_7_13_158 : ∀ u : Fin 4, Calc.Quick.Verify 13 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (158+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 158 4 4577 (by decide +kernel)
private theorem clock7_7_13_158 : Window 13 13 7 158 161 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_13_158
private theorem testclock7_7_13_162 : ∀ u : Fin 1, Calc.Quick.Verify 13 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (162+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 162 1 4577 (by decide +kernel)
private theorem clock7_7_13_162 : Window 13 13 7 162 162 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_13_162
private theorem testclock7_7_14_154 : ∀ u : Fin 4, Calc.Quick.Verify 14 7 (154+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (154+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (154+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 154 4 4577 (by decide +kernel)
private theorem clock7_7_14_154 : Window 14 14 7 154 157 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_14_154
private theorem testclock7_7_14_158 : ∀ u : Fin 4, Calc.Quick.Verify 14 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (158+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 158 4 4577 (by decide +kernel)
private theorem clock7_7_14_158 : Window 14 14 7 158 161 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_14_158
private theorem testclock7_7_14_162 : ∀ u : Fin 1, Calc.Quick.Verify 14 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (162+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 162 1 4577 (by decide +kernel)
private theorem clock7_7_14_162 : Window 14 14 7 162 162 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_14_162
private theorem testclock7_7_15_154 : ∀ u : Fin 4, Calc.Quick.Verify 15 7 (154+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (154+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (154+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 154 4 4577 (by decide +kernel)
private theorem clock7_7_15_154 : Window 15 15 7 154 157 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_15_154
private theorem testclock7_7_15_158 : ∀ u : Fin 4, Calc.Quick.Verify 15 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (158+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 158 4 4577 (by decide +kernel)
private theorem clock7_7_15_158 : Window 15 15 7 158 161 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_15_158
private theorem testclock7_7_15_162 : ∀ u : Fin 1, Calc.Quick.Verify 15 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (162+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 162 1 4577 (by decide +kernel)
private theorem clock7_7_15_162 : Window 15 15 7 162 162 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_15_162
private theorem testclock7_7_16_154 : ∀ u : Fin 4, Calc.Quick.Verify 16 7 (154+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (154+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (154+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 154 4 4577 (by decide +kernel)
private theorem clock7_7_16_154 : Window 16 16 7 154 157 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_16_154
private theorem testclock7_7_16_158 : ∀ u : Fin 4, Calc.Quick.Verify 16 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (158+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 158 4 4577 (by decide +kernel)
private theorem clock7_7_16_158 : Window 16 16 7 158 161 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_16_158
private theorem testclock7_7_16_162 : ∀ u : Fin 1, Calc.Quick.Verify 16 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (162+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 162 1 4577 (by decide +kernel)
private theorem clock7_7_16_162 : Window 16 16 7 162 162 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_16_162
private theorem testclock7_7_17_154 : ∀ u : Fin 4, Calc.Quick.Verify 17 7 (154+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (154+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (154+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 154 4 4577 (by decide +kernel)
private theorem clock7_7_17_154 : Window 17 17 7 154 157 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_17_154
private theorem testclock7_7_17_158 : ∀ u : Fin 4, Calc.Quick.Verify 17 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (158+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 158 4 4577 (by decide +kernel)
private theorem clock7_7_17_158 : Window 17 17 7 158 161 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_17_158
private theorem testclock7_7_17_162 : ∀ u : Fin 1, Calc.Quick.Verify 17 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (162+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 162 1 4577 (by decide +kernel)
private theorem clock7_7_17_162 : Window 17 17 7 162 162 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_17_162
private theorem testclock7_7_18_154 : ∀ u : Fin 4, Calc.Quick.Verify 18 7 (154+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (154+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (154+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 154 4 4577 (by decide +kernel)
private theorem clock7_7_18_154 : Window 18 18 7 154 157 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_18_154
private theorem testclock7_7_18_158 : ∀ u : Fin 4, Calc.Quick.Verify 18 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (158+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 158 4 4577 (by decide +kernel)
private theorem clock7_7_18_158 : Window 18 18 7 158 161 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_18_158
private theorem testclock7_7_18_162 : ∀ u : Fin 1, Calc.Quick.Verify 18 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (162+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 162 1 4577 (by decide +kernel)
private theorem clock7_7_18_162 : Window 18 18 7 162 162 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_18_162
private theorem testclock7_7_19_154 : ∀ u : Fin 4, Calc.Quick.Verify 19 7 (154+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (154+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (154+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 154 4 4577 (by decide +kernel)
private theorem clock7_7_19_154 : Window 19 19 7 154 157 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_19_154
private theorem testclock7_7_19_158 : ∀ u : Fin 4, Calc.Quick.Verify 19 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (158+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 158 4 4577 (by decide +kernel)
private theorem clock7_7_19_158 : Window 19 19 7 158 161 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_19_158
private theorem testclock7_7_19_162 : ∀ u : Fin 1, Calc.Quick.Verify 19 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (162+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 162 1 4577 (by decide +kernel)
private theorem clock7_7_19_162 : Window 19 19 7 162 162 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_19_162
private theorem testclock7_7_20_154 : ∀ u : Fin 4, Calc.Quick.Verify 20 7 (154+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (154+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (154+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 154 4 4577 (by decide +kernel)
private theorem clock7_7_20_154 : Window 20 20 7 154 157 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_20_154
private theorem testclock7_7_20_158 : ∀ u : Fin 4, Calc.Quick.Verify 20 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (158+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 158 4 4577 (by decide +kernel)
private theorem clock7_7_20_158 : Window 20 20 7 158 161 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_20_158
private theorem testclock7_7_20_162 : ∀ u : Fin 1, Calc.Quick.Verify 20 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (162+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 162 1 4577 (by decide +kernel)
private theorem clock7_7_20_162 : Window 20 20 7 162 162 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_20_162
private theorem testclock7_7_21_154 : ∀ u : Fin 4, Calc.Quick.Verify 21 7 (154+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (154+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (154+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 154 4 4577 (by decide +kernel)
private theorem clock7_7_21_154 : Window 21 21 7 154 157 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_21_154
private theorem testclock7_7_21_158 : ∀ u : Fin 4, Calc.Quick.Verify 21 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (158+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 158 4 4577 (by decide +kernel)
private theorem clock7_7_21_158 : Window 21 21 7 158 161 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_21_158
private theorem testclock7_7_21_162 : ∀ u : Fin 1, Calc.Quick.Verify 21 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (162+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 162 1 4577 (by decide +kernel)
private theorem clock7_7_21_162 : Window 21 21 7 162 162 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_21_162
private theorem testclock7_7_22_154 : ∀ u : Fin 4, Calc.Quick.Verify 22 7 (154+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (154+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (154+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 154 4 4577 (by decide +kernel)
private theorem clock7_7_22_154 : Window 22 22 7 154 157 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_22_154
private theorem testclock7_7_22_158 : ∀ u : Fin 4, Calc.Quick.Verify 22 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (158+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 158 4 4577 (by decide +kernel)
private theorem clock7_7_22_158 : Window 22 22 7 158 161 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_22_158
private theorem testclock7_7_22_162 : ∀ u : Fin 1, Calc.Quick.Verify 22 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (162+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 162 1 4577 (by decide +kernel)
private theorem clock7_7_22_162 : Window 22 22 7 162 162 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_22_162
private theorem testclock7_7_23_154 : ∀ u : Fin 4, Calc.Quick.Verify 23 7 (154+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (154+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (154+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 154 4 4577 (by decide +kernel)
private theorem clock7_7_23_154 : Window 23 23 7 154 157 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_23_154
private theorem testclock7_7_23_158 : ∀ u : Fin 4, Calc.Quick.Verify 23 7 (158+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (158+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (158+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 158 4 4577 (by decide +kernel)
private theorem clock7_7_23_158 : Window 23 23 7 158 161 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_23_158
private theorem testclock7_7_23_162 : ∀ u : Fin 1, Calc.Quick.Verify 23 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (162+u.val)) 4577 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 162 1 4577 (by decide +kernel)
private theorem clock7_7_23_162 : Window 23 23 7 162 162 4577 :=
  stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) testclock7_7_23_162
theorem clock7_7 : Window 7 23 7 154 162 4577 :=
  (windowS (windowS (windowS (windowS (windowJ clock7_7_7_154 (windowJ clock7_7_7_158 clock7_7_7_162)) (windowJ clock7_7_8_154 (windowJ clock7_7_8_158 clock7_7_8_162))) (windowS (windowJ clock7_7_9_154 (windowJ clock7_7_9_158 clock7_7_9_162)) (windowJ clock7_7_10_154 (windowJ clock7_7_10_158 clock7_7_10_162)))) (windowS (windowS (windowJ clock7_7_11_154 (windowJ clock7_7_11_158 clock7_7_11_162)) (windowJ clock7_7_12_154 (windowJ clock7_7_12_158 clock7_7_12_162))) (windowS (windowJ clock7_7_13_154 (windowJ clock7_7_13_158 clock7_7_13_162)) (windowJ clock7_7_14_154 (windowJ clock7_7_14_158 clock7_7_14_162))))) (windowS (windowS (windowS (windowJ clock7_7_15_154 (windowJ clock7_7_15_158 clock7_7_15_162)) (windowJ clock7_7_16_154 (windowJ clock7_7_16_158 clock7_7_16_162))) (windowS (windowJ clock7_7_17_154 (windowJ clock7_7_17_158 clock7_7_17_162)) (windowJ clock7_7_18_154 (windowJ clock7_7_18_158 clock7_7_18_162)))) (windowS (windowS (windowJ clock7_7_19_154 (windowJ clock7_7_19_158 clock7_7_19_162)) (windowJ clock7_7_20_154 (windowJ clock7_7_20_158 clock7_7_20_162))) (windowS (windowJ clock7_7_21_154 (windowJ clock7_7_21_158 clock7_7_21_162)) (windowS (windowJ clock7_7_22_154 (windowJ clock7_7_22_158 clock7_7_22_162)) (windowJ clock7_7_23_154 (windowJ clock7_7_23_158 clock7_7_23_162)))))))
private theorem testclock10_12_12_155 : ∀ u : Fin 4, Calc.Quick.Verify 12 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (155+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 155 4 4576 (by decide +kernel)
private theorem clock10_12_12_155 : Window 12 12 10 155 158 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_12_155
private theorem testclock10_12_12_159 : ∀ u : Fin 4, Calc.Quick.Verify 12 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (159+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 159 4 4576 (by decide +kernel)
private theorem clock10_12_12_159 : Window 12 12 10 159 162 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_12_159
private theorem testclock10_12_12_163 : ∀ u : Fin 4, Calc.Quick.Verify 12 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (163+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 163 4 4576 (by decide +kernel)
private theorem clock10_12_12_163 : Window 12 12 10 163 166 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_12_163
private theorem testclock10_12_12_167 : ∀ u : Fin 4, Calc.Quick.Verify 12 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (167+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 167 4 4576 (by decide +kernel)
private theorem clock10_12_12_167 : Window 12 12 10 167 170 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_12_167
private theorem testclock10_12_13_155 : ∀ u : Fin 4, Calc.Quick.Verify 13 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (155+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 155 4 4576 (by decide +kernel)
private theorem clock10_12_13_155 : Window 13 13 10 155 158 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_13_155
private theorem testclock10_12_13_159 : ∀ u : Fin 4, Calc.Quick.Verify 13 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (159+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 159 4 4576 (by decide +kernel)
private theorem clock10_12_13_159 : Window 13 13 10 159 162 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_13_159
private theorem testclock10_12_13_163 : ∀ u : Fin 4, Calc.Quick.Verify 13 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (163+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 163 4 4576 (by decide +kernel)
private theorem clock10_12_13_163 : Window 13 13 10 163 166 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_13_163
private theorem testclock10_12_13_167 : ∀ u : Fin 4, Calc.Quick.Verify 13 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (167+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 167 4 4576 (by decide +kernel)
private theorem clock10_12_13_167 : Window 13 13 10 167 170 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_13_167
private theorem testclock10_12_14_155 : ∀ u : Fin 4, Calc.Quick.Verify 14 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (155+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 155 4 4576 (by decide +kernel)
private theorem clock10_12_14_155 : Window 14 14 10 155 158 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_14_155
private theorem testclock10_12_14_159 : ∀ u : Fin 4, Calc.Quick.Verify 14 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (159+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 159 4 4576 (by decide +kernel)
private theorem clock10_12_14_159 : Window 14 14 10 159 162 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_14_159
private theorem testclock10_12_14_163 : ∀ u : Fin 4, Calc.Quick.Verify 14 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (163+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 163 4 4576 (by decide +kernel)
private theorem clock10_12_14_163 : Window 14 14 10 163 166 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_14_163
private theorem testclock10_12_14_167 : ∀ u : Fin 4, Calc.Quick.Verify 14 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (167+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 167 4 4576 (by decide +kernel)
private theorem clock10_12_14_167 : Window 14 14 10 167 170 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_14_167
private theorem testclock10_12_15_155 : ∀ u : Fin 4, Calc.Quick.Verify 15 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (155+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 155 4 4576 (by decide +kernel)
private theorem clock10_12_15_155 : Window 15 15 10 155 158 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_15_155
private theorem testclock10_12_15_159 : ∀ u : Fin 4, Calc.Quick.Verify 15 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (159+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 159 4 4576 (by decide +kernel)
private theorem clock10_12_15_159 : Window 15 15 10 159 162 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_15_159
private theorem testclock10_12_15_163 : ∀ u : Fin 4, Calc.Quick.Verify 15 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (163+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 163 4 4576 (by decide +kernel)
private theorem clock10_12_15_163 : Window 15 15 10 163 166 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_15_163
private theorem testclock10_12_15_167 : ∀ u : Fin 4, Calc.Quick.Verify 15 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (167+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 167 4 4576 (by decide +kernel)
private theorem clock10_12_15_167 : Window 15 15 10 167 170 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_15_167
private theorem testclock10_12_16_155 : ∀ u : Fin 4, Calc.Quick.Verify 16 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (155+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 155 4 4576 (by decide +kernel)
private theorem clock10_12_16_155 : Window 16 16 10 155 158 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_16_155
private theorem testclock10_12_16_159 : ∀ u : Fin 4, Calc.Quick.Verify 16 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (159+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 159 4 4576 (by decide +kernel)
private theorem clock10_12_16_159 : Window 16 16 10 159 162 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_16_159
private theorem testclock10_12_16_163 : ∀ u : Fin 4, Calc.Quick.Verify 16 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (163+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 163 4 4576 (by decide +kernel)
private theorem clock10_12_16_163 : Window 16 16 10 163 166 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_16_163
private theorem testclock10_12_16_167 : ∀ u : Fin 4, Calc.Quick.Verify 16 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (167+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 167 4 4576 (by decide +kernel)
private theorem clock10_12_16_167 : Window 16 16 10 167 170 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_16_167
private theorem testclock10_12_17_155 : ∀ u : Fin 4, Calc.Quick.Verify 17 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (155+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 155 4 4576 (by decide +kernel)
private theorem clock10_12_17_155 : Window 17 17 10 155 158 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_17_155
private theorem testclock10_12_17_159 : ∀ u : Fin 4, Calc.Quick.Verify 17 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (159+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 159 4 4576 (by decide +kernel)
private theorem clock10_12_17_159 : Window 17 17 10 159 162 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_17_159
private theorem testclock10_12_17_163 : ∀ u : Fin 4, Calc.Quick.Verify 17 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (163+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 163 4 4576 (by decide +kernel)
private theorem clock10_12_17_163 : Window 17 17 10 163 166 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_17_163
private theorem testclock10_12_17_167 : ∀ u : Fin 4, Calc.Quick.Verify 17 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (167+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 167 4 4576 (by decide +kernel)
private theorem clock10_12_17_167 : Window 17 17 10 167 170 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_17_167
private theorem testclock10_12_18_155 : ∀ u : Fin 4, Calc.Quick.Verify 18 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (155+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 155 4 4576 (by decide +kernel)
private theorem clock10_12_18_155 : Window 18 18 10 155 158 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_18_155
private theorem testclock10_12_18_159 : ∀ u : Fin 4, Calc.Quick.Verify 18 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (159+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 159 4 4576 (by decide +kernel)
private theorem clock10_12_18_159 : Window 18 18 10 159 162 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_18_159
private theorem testclock10_12_18_163 : ∀ u : Fin 4, Calc.Quick.Verify 18 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (163+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 163 4 4576 (by decide +kernel)
private theorem clock10_12_18_163 : Window 18 18 10 163 166 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_18_163
private theorem testclock10_12_18_167 : ∀ u : Fin 4, Calc.Quick.Verify 18 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (167+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 167 4 4576 (by decide +kernel)
private theorem clock10_12_18_167 : Window 18 18 10 167 170 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_18_167
private theorem testclock10_12_19_155 : ∀ u : Fin 4, Calc.Quick.Verify 19 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (155+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 155 4 4576 (by decide +kernel)
private theorem clock10_12_19_155 : Window 19 19 10 155 158 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_19_155
private theorem testclock10_12_19_159 : ∀ u : Fin 4, Calc.Quick.Verify 19 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (159+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 159 4 4576 (by decide +kernel)
private theorem clock10_12_19_159 : Window 19 19 10 159 162 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_19_159
private theorem testclock10_12_19_163 : ∀ u : Fin 4, Calc.Quick.Verify 19 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (163+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 163 4 4576 (by decide +kernel)
private theorem clock10_12_19_163 : Window 19 19 10 163 166 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_19_163
private theorem testclock10_12_19_167 : ∀ u : Fin 4, Calc.Quick.Verify 19 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (167+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 167 4 4576 (by decide +kernel)
private theorem clock10_12_19_167 : Window 19 19 10 167 170 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_19_167
private theorem testclock10_12_20_155 : ∀ u : Fin 4, Calc.Quick.Verify 20 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (155+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 155 4 4576 (by decide +kernel)
private theorem clock10_12_20_155 : Window 20 20 10 155 158 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_20_155
private theorem testclock10_12_20_159 : ∀ u : Fin 4, Calc.Quick.Verify 20 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (159+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 159 4 4576 (by decide +kernel)
private theorem clock10_12_20_159 : Window 20 20 10 159 162 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_20_159
private theorem testclock10_12_20_163 : ∀ u : Fin 4, Calc.Quick.Verify 20 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (163+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 163 4 4576 (by decide +kernel)
private theorem clock10_12_20_163 : Window 20 20 10 163 166 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_20_163
private theorem testclock10_12_20_167 : ∀ u : Fin 4, Calc.Quick.Verify 20 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (167+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 167 4 4576 (by decide +kernel)
private theorem clock10_12_20_167 : Window 20 20 10 167 170 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_20_167
private theorem testclock10_12_21_155 : ∀ u : Fin 4, Calc.Quick.Verify 21 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (155+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 155 4 4576 (by decide +kernel)
private theorem clock10_12_21_155 : Window 21 21 10 155 158 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_21_155
private theorem testclock10_12_21_159 : ∀ u : Fin 4, Calc.Quick.Verify 21 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (159+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 159 4 4576 (by decide +kernel)
private theorem clock10_12_21_159 : Window 21 21 10 159 162 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_21_159
private theorem testclock10_12_21_163 : ∀ u : Fin 4, Calc.Quick.Verify 21 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (163+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 163 4 4576 (by decide +kernel)
private theorem clock10_12_21_163 : Window 21 21 10 163 166 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_21_163
private theorem testclock10_12_21_167 : ∀ u : Fin 4, Calc.Quick.Verify 21 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (167+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 167 4 4576 (by decide +kernel)
private theorem clock10_12_21_167 : Window 21 21 10 167 170 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_21_167
private theorem testclock10_12_22_155 : ∀ u : Fin 4, Calc.Quick.Verify 22 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (155+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 155 4 4576 (by decide +kernel)
private theorem clock10_12_22_155 : Window 22 22 10 155 158 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_22_155
private theorem testclock10_12_22_159 : ∀ u : Fin 4, Calc.Quick.Verify 22 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (159+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 159 4 4576 (by decide +kernel)
private theorem clock10_12_22_159 : Window 22 22 10 159 162 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_22_159
private theorem testclock10_12_22_163 : ∀ u : Fin 4, Calc.Quick.Verify 22 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (163+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 163 4 4576 (by decide +kernel)
private theorem clock10_12_22_163 : Window 22 22 10 163 166 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_22_163
private theorem testclock10_12_22_167 : ∀ u : Fin 4, Calc.Quick.Verify 22 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (167+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 167 4 4576 (by decide +kernel)
private theorem clock10_12_22_167 : Window 22 22 10 167 170 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_22_167
private theorem testclock10_12_23_155 : ∀ u : Fin 4, Calc.Quick.Verify 23 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (155+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 155 4 4576 (by decide +kernel)
private theorem clock10_12_23_155 : Window 23 23 10 155 158 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_23_155
private theorem testclock10_12_23_159 : ∀ u : Fin 4, Calc.Quick.Verify 23 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (159+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 159 4 4576 (by decide +kernel)
private theorem clock10_12_23_159 : Window 23 23 10 159 162 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_23_159
private theorem testclock10_12_23_163 : ∀ u : Fin 4, Calc.Quick.Verify 23 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (163+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 163 4 4576 (by decide +kernel)
private theorem clock10_12_23_163 : Window 23 23 10 163 166 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_23_163
private theorem testclock10_12_23_167 : ∀ u : Fin 4, Calc.Quick.Verify 23 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (167+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 167 4 4576 (by decide +kernel)
private theorem clock10_12_23_167 : Window 23 23 10 167 170 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_23_167
private theorem testclock10_12_24_155 : ∀ u : Fin 4, Calc.Quick.Verify 24 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (155+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 155 4 4576 (by decide +kernel)
private theorem clock10_12_24_155 : Window 24 24 10 155 158 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_24_155
private theorem testclock10_12_24_159 : ∀ u : Fin 4, Calc.Quick.Verify 24 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (159+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 159 4 4576 (by decide +kernel)
private theorem clock10_12_24_159 : Window 24 24 10 159 162 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_24_159
private theorem testclock10_12_24_163 : ∀ u : Fin 4, Calc.Quick.Verify 24 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (163+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 163 4 4576 (by decide +kernel)
private theorem clock10_12_24_163 : Window 24 24 10 163 166 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_24_163
private theorem testclock10_12_24_167 : ∀ u : Fin 4, Calc.Quick.Verify 24 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (167+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 167 4 4576 (by decide +kernel)
private theorem clock10_12_24_167 : Window 24 24 10 167 170 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_24_167
private theorem testclock10_12_25_155 : ∀ u : Fin 4, Calc.Quick.Verify 25 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (155+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 155 4 4576 (by decide +kernel)
private theorem clock10_12_25_155 : Window 25 25 10 155 158 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_25_155
private theorem testclock10_12_25_159 : ∀ u : Fin 4, Calc.Quick.Verify 25 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (159+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 159 4 4576 (by decide +kernel)
private theorem clock10_12_25_159 : Window 25 25 10 159 162 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_25_159
private theorem testclock10_12_25_163 : ∀ u : Fin 4, Calc.Quick.Verify 25 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (163+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 163 4 4576 (by decide +kernel)
private theorem clock10_12_25_163 : Window 25 25 10 163 166 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_25_163
private theorem testclock10_12_25_167 : ∀ u : Fin 4, Calc.Quick.Verify 25 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (167+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 167 4 4576 (by decide +kernel)
private theorem clock10_12_25_167 : Window 25 25 10 167 170 4576 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_12_25_167
theorem clock10_12 : Window 12 25 10 155 170 4576 :=
  (windowS (windowS (windowS (windowJ (windowJ clock10_12_12_155 clock10_12_12_159) (windowJ clock10_12_12_163 clock10_12_12_167)) (windowS (windowJ (windowJ clock10_12_13_155 clock10_12_13_159) (windowJ clock10_12_13_163 clock10_12_13_167)) (windowJ (windowJ clock10_12_14_155 clock10_12_14_159) (windowJ clock10_12_14_163 clock10_12_14_167)))) (windowS (windowS (windowJ (windowJ clock10_12_15_155 clock10_12_15_159) (windowJ clock10_12_15_163 clock10_12_15_167)) (windowJ (windowJ clock10_12_16_155 clock10_12_16_159) (windowJ clock10_12_16_163 clock10_12_16_167))) (windowS (windowJ (windowJ clock10_12_17_155 clock10_12_17_159) (windowJ clock10_12_17_163 clock10_12_17_167)) (windowJ (windowJ clock10_12_18_155 clock10_12_18_159) (windowJ clock10_12_18_163 clock10_12_18_167))))) (windowS (windowS (windowJ (windowJ clock10_12_19_155 clock10_12_19_159) (windowJ clock10_12_19_163 clock10_12_19_167)) (windowS (windowJ (windowJ clock10_12_20_155 clock10_12_20_159) (windowJ clock10_12_20_163 clock10_12_20_167)) (windowJ (windowJ clock10_12_21_155 clock10_12_21_159) (windowJ clock10_12_21_163 clock10_12_21_167)))) (windowS (windowS (windowJ (windowJ clock10_12_22_155 clock10_12_22_159) (windowJ clock10_12_22_163 clock10_12_22_167)) (windowJ (windowJ clock10_12_23_155 clock10_12_23_159) (windowJ clock10_12_23_163 clock10_12_23_167))) (windowS (windowJ (windowJ clock10_12_24_155 clock10_12_24_159) (windowJ clock10_12_24_163 clock10_12_24_167)) (windowJ (windowJ clock10_12_25_155 clock10_12_25_159) (windowJ clock10_12_25_163 clock10_12_25_167))))))
private theorem testclock10_26_26_155 : ∀ u : Fin 4, Calc.Quick.Verify 26 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (155+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 155 4 4709 (by decide +kernel)
private theorem clock10_26_26_155 : Window 26 26 10 155 158 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_26_155
private theorem testclock10_26_26_159 : ∀ u : Fin 4, Calc.Quick.Verify 26 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (159+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 159 4 4709 (by decide +kernel)
private theorem clock10_26_26_159 : Window 26 26 10 159 162 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_26_159
private theorem testclock10_26_26_163 : ∀ u : Fin 4, Calc.Quick.Verify 26 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (163+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 163 4 4709 (by decide +kernel)
private theorem clock10_26_26_163 : Window 26 26 10 163 166 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_26_163
private theorem testclock10_26_26_167 : ∀ u : Fin 4, Calc.Quick.Verify 26 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (167+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 167 4 4709 (by decide +kernel)
private theorem clock10_26_26_167 : Window 26 26 10 167 170 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_26_167
private theorem testclock10_26_27_155 : ∀ u : Fin 4, Calc.Quick.Verify 27 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (155+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 155 4 4709 (by decide +kernel)
private theorem clock10_26_27_155 : Window 27 27 10 155 158 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_27_155
private theorem testclock10_26_27_159 : ∀ u : Fin 4, Calc.Quick.Verify 27 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (159+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 159 4 4709 (by decide +kernel)
private theorem clock10_26_27_159 : Window 27 27 10 159 162 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_27_159
private theorem testclock10_26_27_163 : ∀ u : Fin 4, Calc.Quick.Verify 27 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (163+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 163 4 4709 (by decide +kernel)
private theorem clock10_26_27_163 : Window 27 27 10 163 166 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_27_163
private theorem testclock10_26_27_167 : ∀ u : Fin 4, Calc.Quick.Verify 27 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (167+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 167 4 4709 (by decide +kernel)
private theorem clock10_26_27_167 : Window 27 27 10 167 170 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_27_167
private theorem testclock10_26_28_155 : ∀ u : Fin 4, Calc.Quick.Verify 28 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (155+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 155 4 4709 (by decide +kernel)
private theorem clock10_26_28_155 : Window 28 28 10 155 158 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_28_155
private theorem testclock10_26_28_159 : ∀ u : Fin 4, Calc.Quick.Verify 28 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (159+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 159 4 4709 (by decide +kernel)
private theorem clock10_26_28_159 : Window 28 28 10 159 162 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_28_159
private theorem testclock10_26_28_163 : ∀ u : Fin 4, Calc.Quick.Verify 28 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (163+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 163 4 4709 (by decide +kernel)
private theorem clock10_26_28_163 : Window 28 28 10 163 166 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_28_163
private theorem testclock10_26_28_167 : ∀ u : Fin 4, Calc.Quick.Verify 28 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (167+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 167 4 4709 (by decide +kernel)
private theorem clock10_26_28_167 : Window 28 28 10 167 170 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_28_167
private theorem testclock10_26_29_155 : ∀ u : Fin 4, Calc.Quick.Verify 29 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (155+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 155 4 4709 (by decide +kernel)
private theorem clock10_26_29_155 : Window 29 29 10 155 158 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_29_155
private theorem testclock10_26_29_159 : ∀ u : Fin 4, Calc.Quick.Verify 29 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (159+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 159 4 4709 (by decide +kernel)
private theorem clock10_26_29_159 : Window 29 29 10 159 162 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_29_159
private theorem testclock10_26_29_163 : ∀ u : Fin 4, Calc.Quick.Verify 29 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (163+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 163 4 4709 (by decide +kernel)
private theorem clock10_26_29_163 : Window 29 29 10 163 166 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_29_163
private theorem testclock10_26_29_167 : ∀ u : Fin 4, Calc.Quick.Verify 29 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (167+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 167 4 4709 (by decide +kernel)
private theorem clock10_26_29_167 : Window 29 29 10 167 170 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_29_167
private theorem testclock10_26_30_155 : ∀ u : Fin 4, Calc.Quick.Verify 30 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (155+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 155 4 4709 (by decide +kernel)
private theorem clock10_26_30_155 : Window 30 30 10 155 158 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_30_155
private theorem testclock10_26_30_159 : ∀ u : Fin 4, Calc.Quick.Verify 30 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (159+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 159 4 4709 (by decide +kernel)
private theorem clock10_26_30_159 : Window 30 30 10 159 162 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_30_159
private theorem testclock10_26_30_163 : ∀ u : Fin 4, Calc.Quick.Verify 30 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (163+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 163 4 4709 (by decide +kernel)
private theorem clock10_26_30_163 : Window 30 30 10 163 166 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_30_163
private theorem testclock10_26_30_167 : ∀ u : Fin 4, Calc.Quick.Verify 30 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (167+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 167 4 4709 (by decide +kernel)
private theorem clock10_26_30_167 : Window 30 30 10 167 170 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_30_167
private theorem testclock10_26_31_155 : ∀ u : Fin 4, Calc.Quick.Verify 31 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (155+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 155 4 4709 (by decide +kernel)
private theorem clock10_26_31_155 : Window 31 31 10 155 158 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_31_155
private theorem testclock10_26_31_159 : ∀ u : Fin 4, Calc.Quick.Verify 31 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (159+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 159 4 4709 (by decide +kernel)
private theorem clock10_26_31_159 : Window 31 31 10 159 162 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_31_159
private theorem testclock10_26_31_163 : ∀ u : Fin 4, Calc.Quick.Verify 31 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (163+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 163 4 4709 (by decide +kernel)
private theorem clock10_26_31_163 : Window 31 31 10 163 166 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_31_163
private theorem testclock10_26_31_167 : ∀ u : Fin 4, Calc.Quick.Verify 31 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (167+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 167 4 4709 (by decide +kernel)
private theorem clock10_26_31_167 : Window 31 31 10 167 170 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_31_167
private theorem testclock10_26_32_155 : ∀ u : Fin 4, Calc.Quick.Verify 32 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (155+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 155 4 4709 (by decide +kernel)
private theorem clock10_26_32_155 : Window 32 32 10 155 158 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_32_155
private theorem testclock10_26_32_159 : ∀ u : Fin 4, Calc.Quick.Verify 32 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (159+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 159 4 4709 (by decide +kernel)
private theorem clock10_26_32_159 : Window 32 32 10 159 162 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_32_159
private theorem testclock10_26_32_163 : ∀ u : Fin 4, Calc.Quick.Verify 32 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (163+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 163 4 4709 (by decide +kernel)
private theorem clock10_26_32_163 : Window 32 32 10 163 166 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_32_163
private theorem testclock10_26_32_167 : ∀ u : Fin 4, Calc.Quick.Verify 32 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (167+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 167 4 4709 (by decide +kernel)
private theorem clock10_26_32_167 : Window 32 32 10 167 170 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_32_167
private theorem testclock10_26_33_155 : ∀ u : Fin 4, Calc.Quick.Verify 33 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (155+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 155 4 4709 (by decide +kernel)
private theorem clock10_26_33_155 : Window 33 33 10 155 158 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_33_155
private theorem testclock10_26_33_159 : ∀ u : Fin 4, Calc.Quick.Verify 33 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (159+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 159 4 4709 (by decide +kernel)
private theorem clock10_26_33_159 : Window 33 33 10 159 162 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_33_159
private theorem testclock10_26_33_163 : ∀ u : Fin 4, Calc.Quick.Verify 33 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (163+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 163 4 4709 (by decide +kernel)
private theorem clock10_26_33_163 : Window 33 33 10 163 166 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_33_163
private theorem testclock10_26_33_167 : ∀ u : Fin 4, Calc.Quick.Verify 33 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (167+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 167 4 4709 (by decide +kernel)
private theorem clock10_26_33_167 : Window 33 33 10 167 170 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_33_167
private theorem testclock10_26_34_155 : ∀ u : Fin 4, Calc.Quick.Verify 34 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (155+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 155 4 4709 (by decide +kernel)
private theorem clock10_26_34_155 : Window 34 34 10 155 158 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_34_155
private theorem testclock10_26_34_159 : ∀ u : Fin 4, Calc.Quick.Verify 34 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (159+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 159 4 4709 (by decide +kernel)
private theorem clock10_26_34_159 : Window 34 34 10 159 162 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_34_159
private theorem testclock10_26_34_163 : ∀ u : Fin 4, Calc.Quick.Verify 34 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (163+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 163 4 4709 (by decide +kernel)
private theorem clock10_26_34_163 : Window 34 34 10 163 166 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_34_163
private theorem testclock10_26_34_167 : ∀ u : Fin 4, Calc.Quick.Verify 34 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (167+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 167 4 4709 (by decide +kernel)
private theorem clock10_26_34_167 : Window 34 34 10 167 170 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_34_167
private theorem testclock10_26_35_155 : ∀ u : Fin 4, Calc.Quick.Verify 35 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (155+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 155 4 4709 (by decide +kernel)
private theorem clock10_26_35_155 : Window 35 35 10 155 158 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_35_155
private theorem testclock10_26_35_159 : ∀ u : Fin 4, Calc.Quick.Verify 35 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (159+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 159 4 4709 (by decide +kernel)
private theorem clock10_26_35_159 : Window 35 35 10 159 162 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_35_159
private theorem testclock10_26_35_163 : ∀ u : Fin 4, Calc.Quick.Verify 35 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (163+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 163 4 4709 (by decide +kernel)
private theorem clock10_26_35_163 : Window 35 35 10 163 166 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_35_163
private theorem testclock10_26_35_167 : ∀ u : Fin 4, Calc.Quick.Verify 35 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (167+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 167 4 4709 (by decide +kernel)
private theorem clock10_26_35_167 : Window 35 35 10 167 170 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_35_167
private theorem testclock10_26_36_155 : ∀ u : Fin 4, Calc.Quick.Verify 36 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (155+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 155 4 4709 (by decide +kernel)
private theorem clock10_26_36_155 : Window 36 36 10 155 158 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_36_155
private theorem testclock10_26_36_159 : ∀ u : Fin 4, Calc.Quick.Verify 36 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (159+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 159 4 4709 (by decide +kernel)
private theorem clock10_26_36_159 : Window 36 36 10 159 162 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_36_159
private theorem testclock10_26_36_163 : ∀ u : Fin 4, Calc.Quick.Verify 36 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (163+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 163 4 4709 (by decide +kernel)
private theorem clock10_26_36_163 : Window 36 36 10 163 166 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_36_163
private theorem testclock10_26_36_167 : ∀ u : Fin 4, Calc.Quick.Verify 36 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (167+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 167 4 4709 (by decide +kernel)
private theorem clock10_26_36_167 : Window 36 36 10 167 170 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_36_167
private theorem testclock10_26_37_155 : ∀ u : Fin 4, Calc.Quick.Verify 37 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (155+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 155 4 4709 (by decide +kernel)
private theorem clock10_26_37_155 : Window 37 37 10 155 158 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_37_155
private theorem testclock10_26_37_159 : ∀ u : Fin 4, Calc.Quick.Verify 37 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (159+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 159 4 4709 (by decide +kernel)
private theorem clock10_26_37_159 : Window 37 37 10 159 162 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_37_159
private theorem testclock10_26_37_163 : ∀ u : Fin 4, Calc.Quick.Verify 37 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (163+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 163 4 4709 (by decide +kernel)
private theorem clock10_26_37_163 : Window 37 37 10 163 166 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_37_163
private theorem testclock10_26_37_167 : ∀ u : Fin 4, Calc.Quick.Verify 37 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (167+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 167 4 4709 (by decide +kernel)
private theorem clock10_26_37_167 : Window 37 37 10 167 170 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_37_167
private theorem testclock10_26_38_155 : ∀ u : Fin 4, Calc.Quick.Verify 38 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (155+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 155 4 4709 (by decide +kernel)
private theorem clock10_26_38_155 : Window 38 38 10 155 158 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_38_155
private theorem testclock10_26_38_159 : ∀ u : Fin 4, Calc.Quick.Verify 38 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (159+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 159 4 4709 (by decide +kernel)
private theorem clock10_26_38_159 : Window 38 38 10 159 162 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_38_159
private theorem testclock10_26_38_163 : ∀ u : Fin 4, Calc.Quick.Verify 38 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (163+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 163 4 4709 (by decide +kernel)
private theorem clock10_26_38_163 : Window 38 38 10 163 166 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_38_163
private theorem testclock10_26_38_167 : ∀ u : Fin 4, Calc.Quick.Verify 38 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (167+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 167 4 4709 (by decide +kernel)
private theorem clock10_26_38_167 : Window 38 38 10 167 170 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_38_167
private theorem testclock10_26_39_155 : ∀ u : Fin 4, Calc.Quick.Verify 39 10 (155+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (155+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 155 4 4709 (by decide +kernel)
private theorem clock10_26_39_155 : Window 39 39 10 155 158 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_39_155
private theorem testclock10_26_39_159 : ∀ u : Fin 4, Calc.Quick.Verify 39 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (159+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 159 4 4709 (by decide +kernel)
private theorem clock10_26_39_159 : Window 39 39 10 159 162 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_39_159
private theorem testclock10_26_39_163 : ∀ u : Fin 4, Calc.Quick.Verify 39 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (163+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 163 4 4709 (by decide +kernel)
private theorem clock10_26_39_163 : Window 39 39 10 163 166 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_39_163
private theorem testclock10_26_39_167 : ∀ u : Fin 4, Calc.Quick.Verify 39 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (167+u.val)) 4709 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 167 4 4709 (by decide +kernel)
private theorem clock10_26_39_167 : Window 39 39 10 167 170 4709 :=
  stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) testclock10_26_39_167
theorem clock10_26 : Window 26 39 10 155 170 4709 :=
  (windowS (windowS (windowS (windowJ (windowJ clock10_26_26_155 clock10_26_26_159) (windowJ clock10_26_26_163 clock10_26_26_167)) (windowS (windowJ (windowJ clock10_26_27_155 clock10_26_27_159) (windowJ clock10_26_27_163 clock10_26_27_167)) (windowJ (windowJ clock10_26_28_155 clock10_26_28_159) (windowJ clock10_26_28_163 clock10_26_28_167)))) (windowS (windowS (windowJ (windowJ clock10_26_29_155 clock10_26_29_159) (windowJ clock10_26_29_163 clock10_26_29_167)) (windowJ (windowJ clock10_26_30_155 clock10_26_30_159) (windowJ clock10_26_30_163 clock10_26_30_167))) (windowS (windowJ (windowJ clock10_26_31_155 clock10_26_31_159) (windowJ clock10_26_31_163 clock10_26_31_167)) (windowJ (windowJ clock10_26_32_155 clock10_26_32_159) (windowJ clock10_26_32_163 clock10_26_32_167))))) (windowS (windowS (windowJ (windowJ clock10_26_33_155 clock10_26_33_159) (windowJ clock10_26_33_163 clock10_26_33_167)) (windowS (windowJ (windowJ clock10_26_34_155 clock10_26_34_159) (windowJ clock10_26_34_163 clock10_26_34_167)) (windowJ (windowJ clock10_26_35_155 clock10_26_35_159) (windowJ clock10_26_35_163 clock10_26_35_167)))) (windowS (windowS (windowJ (windowJ clock10_26_36_155 clock10_26_36_159) (windowJ clock10_26_36_163 clock10_26_36_167)) (windowJ (windowJ clock10_26_37_155 clock10_26_37_159) (windowJ clock10_26_37_163 clock10_26_37_167))) (windowS (windowJ (windowJ clock10_26_38_155 clock10_26_38_159) (windowJ clock10_26_38_163 clock10_26_38_167)) (windowJ (windowJ clock10_26_39_155 clock10_26_39_159) (windowJ clock10_26_39_163 clock10_26_39_167))))))
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof.EarlyWindow
