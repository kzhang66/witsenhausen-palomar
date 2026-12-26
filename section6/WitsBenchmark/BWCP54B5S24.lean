/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWFeeD
public import WitsBenchmark.V14CP53Boxes
public import WitsBenchmark.BWCP53Fresh

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Calc.BackProof Calc.BackProof.EarlyWindow
set_option maxHeartbeats 55000000
set_option maxRecDepth 65000
set_option Elab.async false
private theorem coeffpay5x138s24L142 : Dual 24 138 5 4883 142 163 140 46905 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x138s24L142 : Against 24 138 5 4883 140 142 163 70 :=
  single_box (by decide) coeffpay5x138s24L142
private theorem coeffpay5x138s24L164 : Dual 24 138 5 4883 164 166 140 46905 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x138s24L164 : Against 24 138 5 4883 140 164 166 70 :=
  single_box (by decide) coeffpay5x138s24L164
private theorem pay5x138s24 : Done 24 31 5 138 140 70 :=
  through (d:=26) wBackBandB1 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay5x138s24L142 pay5x138s24L164) (by decide)
private theorem coeffpay5x141s24L145 : Dual 24 141 5 4683 145 170 146 49965 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s24L145 : Against 24 141 5 4683 146 145 170 70 :=
  single_box (by decide) coeffpay5x141s24L145
private theorem coeffpay5x141s24L171 : Dual 24 141 5 4683 171 186 146 49965 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s24L171 : Against 24 141 5 4683 146 171 186 70 :=
  single_box (by decide) coeffpay5x141s24L171
private theorem coeffpay5x141s24L187 : Dual 24 141 5 4683 187 195 146 49965 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s24L187 : Against 24 141 5 4683 146 187 195 70 :=
  single_box (by decide) coeffpay5x141s24L187
private theorem pay5x141s24 : Done 24 31 5 141 146 70 :=
  through (d:=49) wBackBandB2 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay5x141s24L145 (glue_i pay5x141s24L171 pay5x141s24L187)) (by decide)
private theorem coeffpay5x147s24L151 : Dual 24 147 5 4683 151 175 149 56722 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s24L151 : Against 24 147 5 4683 149 151 175 70 :=
  single_box (by decide) coeffpay5x147s24L151
private theorem coeffpay5x147s24L176 : Dual 24 147 5 4683 176 190 149 56722 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s24L176 : Against 24 147 5 4683 149 176 190 70 :=
  single_box (by decide) coeffpay5x147s24L176
private theorem coeffpay5x147s24L191 : Dual 24 147 5 4683 191 198 149 56722 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s24L191 : Against 24 147 5 4683 149 191 198 70 :=
  single_box (by decide) coeffpay5x147s24L191
private theorem coeffpay5x147s24L199 : Dual 24 147 5 4683 199 202 149 56722 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s24L199 : Against 24 147 5 4683 149 199 202 70 :=
  single_box (by decide) coeffpay5x147s24L199
private theorem coeffpay5x147s24L203 : Dual 24 147 5 4683 203 205 149 56722 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s24L203 : Against 24 147 5 4683 149 203 205 70 :=
  single_box (by decide) coeffpay5x147s24L203
private theorem coeffpay5x147s24L206 : Dual 24 147 5 4683 206 206 149 56722 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s24L206 : Against 24 147 5 4683 149 206 206 70 :=
  single_box (by decide) coeffpay5x147s24L206
private theorem pay5x147s24 : Done 24 31 5 147 149 70 :=
  through (d:=57) wBackBandB2 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x147s24L151 (glue_i pay5x147s24L176 pay5x147s24L191)) (glue_i pay5x147s24L199 (glue_i pay5x147s24L203 pay5x147s24L206))) (by decide)
private theorem rawpay5x150s24Bill_24_150 : ∀ u : Fin 4, Calc.Quick.Verify 24 5 (150+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 24 (150+u.val)) ((fun s j => 158+(15*s+7*j)/10) 24 (150+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 24 5 150 4 4513 (by decide +kernel)
private theorem pay5x150s24Bill_24_150 : Window 24 24 5 150 153 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_24_150
private theorem rawpay5x150s24Bill_24_154 : ∀ u : Fin 4, Calc.Quick.Verify 24 5 (154+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 24 (154+u.val)) ((fun s j => 158+(15*s+7*j)/10) 24 (154+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 24 5 154 4 4513 (by decide +kernel)
private theorem pay5x150s24Bill_24_154 : Window 24 24 5 154 157 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_24_154
private theorem rawpay5x150s24Bill_24_158 : ∀ u : Fin 1, Calc.Quick.Verify 24 5 (158+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 24 (158+u.val)) ((fun s j => 158+(15*s+7*j)/10) 24 (158+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 24 5 158 1 4513 (by decide +kernel)
private theorem pay5x150s24Bill_24_158 : Window 24 24 5 158 158 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_24_158
private theorem rawpay5x150s24Bill_25_150 : ∀ u : Fin 4, Calc.Quick.Verify 25 5 (150+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 25 (150+u.val)) ((fun s j => 158+(15*s+7*j)/10) 25 (150+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 25 5 150 4 4513 (by decide +kernel)
private theorem pay5x150s24Bill_25_150 : Window 25 25 5 150 153 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_25_150
private theorem rawpay5x150s24Bill_25_154 : ∀ u : Fin 4, Calc.Quick.Verify 25 5 (154+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 25 (154+u.val)) ((fun s j => 158+(15*s+7*j)/10) 25 (154+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 25 5 154 4 4513 (by decide +kernel)
private theorem pay5x150s24Bill_25_154 : Window 25 25 5 154 157 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_25_154
private theorem rawpay5x150s24Bill_25_158 : ∀ u : Fin 1, Calc.Quick.Verify 25 5 (158+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 25 (158+u.val)) ((fun s j => 158+(15*s+7*j)/10) 25 (158+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 25 5 158 1 4513 (by decide +kernel)
private theorem pay5x150s24Bill_25_158 : Window 25 25 5 158 158 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_25_158
private theorem rawpay5x150s24Bill_26_150 : ∀ u : Fin 4, Calc.Quick.Verify 26 5 (150+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 26 (150+u.val)) ((fun s j => 158+(15*s+7*j)/10) 26 (150+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 26 5 150 4 4513 (by decide +kernel)
private theorem pay5x150s24Bill_26_150 : Window 26 26 5 150 153 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_26_150
private theorem rawpay5x150s24Bill_26_154 : ∀ u : Fin 4, Calc.Quick.Verify 26 5 (154+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 26 (154+u.val)) ((fun s j => 158+(15*s+7*j)/10) 26 (154+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 26 5 154 4 4513 (by decide +kernel)
private theorem pay5x150s24Bill_26_154 : Window 26 26 5 154 157 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_26_154
private theorem rawpay5x150s24Bill_26_158 : ∀ u : Fin 1, Calc.Quick.Verify 26 5 (158+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 26 (158+u.val)) ((fun s j => 158+(15*s+7*j)/10) 26 (158+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 26 5 158 1 4513 (by decide +kernel)
private theorem pay5x150s24Bill_26_158 : Window 26 26 5 158 158 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_26_158
private theorem rawpay5x150s24Bill_27_150 : ∀ u : Fin 4, Calc.Quick.Verify 27 5 (150+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 27 (150+u.val)) ((fun s j => 158+(15*s+7*j)/10) 27 (150+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 27 5 150 4 4513 (by decide +kernel)
private theorem pay5x150s24Bill_27_150 : Window 27 27 5 150 153 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_27_150
private theorem rawpay5x150s24Bill_27_154 : ∀ u : Fin 4, Calc.Quick.Verify 27 5 (154+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 27 (154+u.val)) ((fun s j => 158+(15*s+7*j)/10) 27 (154+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 27 5 154 4 4513 (by decide +kernel)
private theorem pay5x150s24Bill_27_154 : Window 27 27 5 154 157 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_27_154
private theorem rawpay5x150s24Bill_27_158 : ∀ u : Fin 1, Calc.Quick.Verify 27 5 (158+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 27 (158+u.val)) ((fun s j => 158+(15*s+7*j)/10) 27 (158+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 27 5 158 1 4513 (by decide +kernel)
private theorem pay5x150s24Bill_27_158 : Window 27 27 5 158 158 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_27_158
private theorem rawpay5x150s24Bill_28_150 : ∀ u : Fin 4, Calc.Quick.Verify 28 5 (150+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 28 (150+u.val)) ((fun s j => 158+(15*s+7*j)/10) 28 (150+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 28 5 150 4 4513 (by decide +kernel)
private theorem pay5x150s24Bill_28_150 : Window 28 28 5 150 153 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_28_150
private theorem rawpay5x150s24Bill_28_154 : ∀ u : Fin 4, Calc.Quick.Verify 28 5 (154+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 28 (154+u.val)) ((fun s j => 158+(15*s+7*j)/10) 28 (154+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 28 5 154 4 4513 (by decide +kernel)
private theorem pay5x150s24Bill_28_154 : Window 28 28 5 154 157 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_28_154
private theorem rawpay5x150s24Bill_28_158 : ∀ u : Fin 1, Calc.Quick.Verify 28 5 (158+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 28 (158+u.val)) ((fun s j => 158+(15*s+7*j)/10) 28 (158+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 28 5 158 1 4513 (by decide +kernel)
private theorem pay5x150s24Bill_28_158 : Window 28 28 5 158 158 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_28_158
private theorem rawpay5x150s24Bill_29_150 : ∀ u : Fin 4, Calc.Quick.Verify 29 5 (150+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 29 (150+u.val)) ((fun s j => 158+(15*s+7*j)/10) 29 (150+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 29 5 150 4 4513 (by decide +kernel)
private theorem pay5x150s24Bill_29_150 : Window 29 29 5 150 153 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_29_150
private theorem rawpay5x150s24Bill_29_154 : ∀ u : Fin 4, Calc.Quick.Verify 29 5 (154+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 29 (154+u.val)) ((fun s j => 158+(15*s+7*j)/10) 29 (154+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 29 5 154 4 4513 (by decide +kernel)
private theorem pay5x150s24Bill_29_154 : Window 29 29 5 154 157 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_29_154
private theorem rawpay5x150s24Bill_29_158 : ∀ u : Fin 1, Calc.Quick.Verify 29 5 (158+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 29 (158+u.val)) ((fun s j => 158+(15*s+7*j)/10) 29 (158+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 29 5 158 1 4513 (by decide +kernel)
private theorem pay5x150s24Bill_29_158 : Window 29 29 5 158 158 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_29_158
private theorem rawpay5x150s24Bill_30_150 : ∀ u : Fin 4, Calc.Quick.Verify 30 5 (150+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 30 (150+u.val)) ((fun s j => 158+(15*s+7*j)/10) 30 (150+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 30 5 150 4 4513 (by decide +kernel)
private theorem pay5x150s24Bill_30_150 : Window 30 30 5 150 153 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_30_150
private theorem rawpay5x150s24Bill_30_154 : ∀ u : Fin 4, Calc.Quick.Verify 30 5 (154+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 30 (154+u.val)) ((fun s j => 158+(15*s+7*j)/10) 30 (154+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 30 5 154 4 4513 (by decide +kernel)
private theorem pay5x150s24Bill_30_154 : Window 30 30 5 154 157 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_30_154
private theorem rawpay5x150s24Bill_30_158 : ∀ u : Fin 1, Calc.Quick.Verify 30 5 (158+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 30 (158+u.val)) ((fun s j => 158+(15*s+7*j)/10) 30 (158+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 30 5 158 1 4513 (by decide +kernel)
private theorem pay5x150s24Bill_30_158 : Window 30 30 5 158 158 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_30_158
private theorem rawpay5x150s24Bill_31_150 : ∀ u : Fin 4, Calc.Quick.Verify 31 5 (150+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 31 (150+u.val)) ((fun s j => 158+(15*s+7*j)/10) 31 (150+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 31 5 150 4 4513 (by decide +kernel)
private theorem pay5x150s24Bill_31_150 : Window 31 31 5 150 153 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_31_150
private theorem rawpay5x150s24Bill_31_154 : ∀ u : Fin 4, Calc.Quick.Verify 31 5 (154+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 31 (154+u.val)) ((fun s j => 158+(15*s+7*j)/10) 31 (154+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 31 5 154 4 4513 (by decide +kernel)
private theorem pay5x150s24Bill_31_154 : Window 31 31 5 154 157 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_31_154
private theorem rawpay5x150s24Bill_31_158 : ∀ u : Fin 1, Calc.Quick.Verify 31 5 (158+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 31 (158+u.val)) ((fun s j => 158+(15*s+7*j)/10) 31 (158+u.val)) 4513 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 31 5 158 1 4513 (by decide +kernel)
private theorem pay5x150s24Bill_31_158 : Window 31 31 5 158 158 4513 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x150s24Bill_31_158
private theorem pay5x150s24Bill : Window 24 31 5 150 158 4513 :=
  (windowS (windowS (windowS (windowJ pay5x150s24Bill_24_150 (windowJ pay5x150s24Bill_24_154 pay5x150s24Bill_24_158)) (windowJ pay5x150s24Bill_25_150 (windowJ pay5x150s24Bill_25_154 pay5x150s24Bill_25_158))) (windowS (windowJ pay5x150s24Bill_26_150 (windowJ pay5x150s24Bill_26_154 pay5x150s24Bill_26_158)) (windowJ pay5x150s24Bill_27_150 (windowJ pay5x150s24Bill_27_154 pay5x150s24Bill_27_158)))) (windowS (windowS (windowJ pay5x150s24Bill_28_150 (windowJ pay5x150s24Bill_28_154 pay5x150s24Bill_28_158)) (windowJ pay5x150s24Bill_29_150 (windowJ pay5x150s24Bill_29_154 pay5x150s24Bill_29_158))) (windowS (windowJ pay5x150s24Bill_30_150 (windowJ pay5x150s24Bill_30_154 pay5x150s24Bill_30_158)) (windowJ pay5x150s24Bill_31_150 (windowJ pay5x150s24Bill_31_154 pay5x150s24Bill_31_158)))))
private theorem coeffpay5x150s24L154 : Dual 24 150 5 4513 154 182 158 60448 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x150s24L154 : Against 24 150 5 4513 158 154 182 70 :=
  single_box (by decide) coeffpay5x150s24L154
private theorem coeffpay5x150s24L183 : Dual 24 150 5 4513 183 198 158 60448 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x150s24L183 : Against 24 150 5 4513 158 183 198 70 :=
  single_box (by decide) coeffpay5x150s24L183
private theorem coeffpay5x150s24L199 : Dual 24 150 5 4513 199 207 158 60448 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x150s24L199 : Against 24 150 5 4513 158 199 207 70 :=
  single_box (by decide) coeffpay5x150s24L199
private theorem coeffpay5x150s24L208 : Dual 24 150 5 4513 208 213 158 60448 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x150s24L208 : Against 24 150 5 4513 158 208 213 70 :=
  single_box (by decide) coeffpay5x150s24L208
private theorem coeffpay5x150s24L214 : Dual 24 150 5 4513 214 219 158 60448 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x150s24L214 : Against 24 150 5 4513 158 214 219 70 :=
  single_box (by decide) coeffpay5x150s24L214
private theorem coeffpay5x150s24L220 : Dual 24 150 5 4513 220 225 158 60448 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x150s24L220 : Against 24 150 5 4513 158 220 225 70 :=
  single_box (by decide) coeffpay5x150s24L220
private theorem pay5x150s24 : Done 24 31 5 150 158 70 :=
  through (d:=67) pay5x150s24Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x150s24L154 (glue_i pay5x150s24L183 pay5x150s24L199)) (glue_i pay5x150s24L208 (glue_i pay5x150s24L214 pay5x150s24L220))) (by decide)
private theorem rawpay5x159s24Bill_24_159 : ∀ u : Fin 4, Calc.Quick.Verify 24 5 (159+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 24 (159+u.val)) ((fun s j => 153+(15*s+7*j)/10) 24 (159+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 24 5 159 4 4460 (by decide +kernel)
private theorem pay5x159s24Bill_24_159 : Window 24 24 5 159 162 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_24_159
private theorem rawpay5x159s24Bill_24_163 : ∀ u : Fin 4, Calc.Quick.Verify 24 5 (163+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 24 (163+u.val)) ((fun s j => 153+(15*s+7*j)/10) 24 (163+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 24 5 163 4 4460 (by decide +kernel)
private theorem pay5x159s24Bill_24_163 : Window 24 24 5 163 166 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_24_163
private theorem rawpay5x159s24Bill_24_167 : ∀ u : Fin 1, Calc.Quick.Verify 24 5 (167+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 24 (167+u.val)) ((fun s j => 153+(15*s+7*j)/10) 24 (167+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 24 5 167 1 4460 (by decide +kernel)
private theorem pay5x159s24Bill_24_167 : Window 24 24 5 167 167 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_24_167
private theorem rawpay5x159s24Bill_25_159 : ∀ u : Fin 4, Calc.Quick.Verify 25 5 (159+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 25 (159+u.val)) ((fun s j => 153+(15*s+7*j)/10) 25 (159+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 25 5 159 4 4460 (by decide +kernel)
private theorem pay5x159s24Bill_25_159 : Window 25 25 5 159 162 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_25_159
private theorem rawpay5x159s24Bill_25_163 : ∀ u : Fin 4, Calc.Quick.Verify 25 5 (163+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 25 (163+u.val)) ((fun s j => 153+(15*s+7*j)/10) 25 (163+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 25 5 163 4 4460 (by decide +kernel)
private theorem pay5x159s24Bill_25_163 : Window 25 25 5 163 166 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_25_163
private theorem rawpay5x159s24Bill_25_167 : ∀ u : Fin 1, Calc.Quick.Verify 25 5 (167+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 25 (167+u.val)) ((fun s j => 153+(15*s+7*j)/10) 25 (167+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 25 5 167 1 4460 (by decide +kernel)
private theorem pay5x159s24Bill_25_167 : Window 25 25 5 167 167 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_25_167
private theorem rawpay5x159s24Bill_26_159 : ∀ u : Fin 4, Calc.Quick.Verify 26 5 (159+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 26 (159+u.val)) ((fun s j => 153+(15*s+7*j)/10) 26 (159+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 26 5 159 4 4460 (by decide +kernel)
private theorem pay5x159s24Bill_26_159 : Window 26 26 5 159 162 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_26_159
private theorem rawpay5x159s24Bill_26_163 : ∀ u : Fin 4, Calc.Quick.Verify 26 5 (163+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 26 (163+u.val)) ((fun s j => 153+(15*s+7*j)/10) 26 (163+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 26 5 163 4 4460 (by decide +kernel)
private theorem pay5x159s24Bill_26_163 : Window 26 26 5 163 166 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_26_163
private theorem rawpay5x159s24Bill_26_167 : ∀ u : Fin 1, Calc.Quick.Verify 26 5 (167+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 26 (167+u.val)) ((fun s j => 153+(15*s+7*j)/10) 26 (167+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 26 5 167 1 4460 (by decide +kernel)
private theorem pay5x159s24Bill_26_167 : Window 26 26 5 167 167 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_26_167
private theorem rawpay5x159s24Bill_27_159 : ∀ u : Fin 4, Calc.Quick.Verify 27 5 (159+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 27 (159+u.val)) ((fun s j => 153+(15*s+7*j)/10) 27 (159+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 27 5 159 4 4460 (by decide +kernel)
private theorem pay5x159s24Bill_27_159 : Window 27 27 5 159 162 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_27_159
private theorem rawpay5x159s24Bill_27_163 : ∀ u : Fin 4, Calc.Quick.Verify 27 5 (163+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 27 (163+u.val)) ((fun s j => 153+(15*s+7*j)/10) 27 (163+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 27 5 163 4 4460 (by decide +kernel)
private theorem pay5x159s24Bill_27_163 : Window 27 27 5 163 166 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_27_163
private theorem rawpay5x159s24Bill_27_167 : ∀ u : Fin 1, Calc.Quick.Verify 27 5 (167+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 27 (167+u.val)) ((fun s j => 153+(15*s+7*j)/10) 27 (167+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 27 5 167 1 4460 (by decide +kernel)
private theorem pay5x159s24Bill_27_167 : Window 27 27 5 167 167 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_27_167
private theorem rawpay5x159s24Bill_28_159 : ∀ u : Fin 4, Calc.Quick.Verify 28 5 (159+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 28 (159+u.val)) ((fun s j => 153+(15*s+7*j)/10) 28 (159+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 28 5 159 4 4460 (by decide +kernel)
private theorem pay5x159s24Bill_28_159 : Window 28 28 5 159 162 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_28_159
private theorem rawpay5x159s24Bill_28_163 : ∀ u : Fin 4, Calc.Quick.Verify 28 5 (163+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 28 (163+u.val)) ((fun s j => 153+(15*s+7*j)/10) 28 (163+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 28 5 163 4 4460 (by decide +kernel)
private theorem pay5x159s24Bill_28_163 : Window 28 28 5 163 166 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_28_163
private theorem rawpay5x159s24Bill_28_167 : ∀ u : Fin 1, Calc.Quick.Verify 28 5 (167+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 28 (167+u.val)) ((fun s j => 153+(15*s+7*j)/10) 28 (167+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 28 5 167 1 4460 (by decide +kernel)
private theorem pay5x159s24Bill_28_167 : Window 28 28 5 167 167 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_28_167
private theorem rawpay5x159s24Bill_29_159 : ∀ u : Fin 4, Calc.Quick.Verify 29 5 (159+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 29 (159+u.val)) ((fun s j => 153+(15*s+7*j)/10) 29 (159+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 29 5 159 4 4460 (by decide +kernel)
private theorem pay5x159s24Bill_29_159 : Window 29 29 5 159 162 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_29_159
private theorem rawpay5x159s24Bill_29_163 : ∀ u : Fin 4, Calc.Quick.Verify 29 5 (163+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 29 (163+u.val)) ((fun s j => 153+(15*s+7*j)/10) 29 (163+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 29 5 163 4 4460 (by decide +kernel)
private theorem pay5x159s24Bill_29_163 : Window 29 29 5 163 166 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_29_163
private theorem rawpay5x159s24Bill_29_167 : ∀ u : Fin 1, Calc.Quick.Verify 29 5 (167+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 29 (167+u.val)) ((fun s j => 153+(15*s+7*j)/10) 29 (167+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 29 5 167 1 4460 (by decide +kernel)
private theorem pay5x159s24Bill_29_167 : Window 29 29 5 167 167 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_29_167
private theorem rawpay5x159s24Bill_30_159 : ∀ u : Fin 4, Calc.Quick.Verify 30 5 (159+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 30 (159+u.val)) ((fun s j => 153+(15*s+7*j)/10) 30 (159+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 30 5 159 4 4460 (by decide +kernel)
private theorem pay5x159s24Bill_30_159 : Window 30 30 5 159 162 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_30_159
private theorem rawpay5x159s24Bill_30_163 : ∀ u : Fin 4, Calc.Quick.Verify 30 5 (163+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 30 (163+u.val)) ((fun s j => 153+(15*s+7*j)/10) 30 (163+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 30 5 163 4 4460 (by decide +kernel)
private theorem pay5x159s24Bill_30_163 : Window 30 30 5 163 166 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_30_163
private theorem rawpay5x159s24Bill_30_167 : ∀ u : Fin 1, Calc.Quick.Verify 30 5 (167+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 30 (167+u.val)) ((fun s j => 153+(15*s+7*j)/10) 30 (167+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 30 5 167 1 4460 (by decide +kernel)
private theorem pay5x159s24Bill_30_167 : Window 30 30 5 167 167 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_30_167
private theorem rawpay5x159s24Bill_31_159 : ∀ u : Fin 4, Calc.Quick.Verify 31 5 (159+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 31 (159+u.val)) ((fun s j => 153+(15*s+7*j)/10) 31 (159+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 31 5 159 4 4460 (by decide +kernel)
private theorem pay5x159s24Bill_31_159 : Window 31 31 5 159 162 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_31_159
private theorem rawpay5x159s24Bill_31_163 : ∀ u : Fin 4, Calc.Quick.Verify 31 5 (163+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 31 (163+u.val)) ((fun s j => 153+(15*s+7*j)/10) 31 (163+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 31 5 163 4 4460 (by decide +kernel)
private theorem pay5x159s24Bill_31_163 : Window 31 31 5 163 166 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_31_163
private theorem rawpay5x159s24Bill_31_167 : ∀ u : Fin 1, Calc.Quick.Verify 31 5 (167+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 31 (167+u.val)) ((fun s j => 153+(15*s+7*j)/10) 31 (167+u.val)) 4460 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 31 5 167 1 4460 (by decide +kernel)
private theorem pay5x159s24Bill_31_167 : Window 31 31 5 167 167 4460 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x159s24Bill_31_167
private theorem pay5x159s24Bill : Window 24 31 5 159 167 4460 :=
  (windowS (windowS (windowS (windowJ pay5x159s24Bill_24_159 (windowJ pay5x159s24Bill_24_163 pay5x159s24Bill_24_167)) (windowJ pay5x159s24Bill_25_159 (windowJ pay5x159s24Bill_25_163 pay5x159s24Bill_25_167))) (windowS (windowJ pay5x159s24Bill_26_159 (windowJ pay5x159s24Bill_26_163 pay5x159s24Bill_26_167)) (windowJ pay5x159s24Bill_27_159 (windowJ pay5x159s24Bill_27_163 pay5x159s24Bill_27_167)))) (windowS (windowS (windowJ pay5x159s24Bill_28_159 (windowJ pay5x159s24Bill_28_163 pay5x159s24Bill_28_167)) (windowJ pay5x159s24Bill_29_159 (windowJ pay5x159s24Bill_29_163 pay5x159s24Bill_29_167))) (windowS (windowJ pay5x159s24Bill_30_159 (windowJ pay5x159s24Bill_30_163 pay5x159s24Bill_30_167)) (windowJ pay5x159s24Bill_31_159 (windowJ pay5x159s24Bill_31_163 pay5x159s24Bill_31_167)))))
private theorem coeffpay5x159s24L163 : Dual 24 159 5 4460 163 190 167 73230 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x159s24L163 : Against 24 159 5 4460 167 163 190 70 :=
  single_box (by decide) coeffpay5x159s24L163
private theorem coeffpay5x159s24L191 : Dual 24 159 5 4460 191 204 167 73230 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x159s24L191 : Against 24 159 5 4460 167 191 204 70 :=
  single_box (by decide) coeffpay5x159s24L191
private theorem coeffpay5x159s24L205 : Dual 24 159 5 4460 205 212 167 73230 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x159s24L205 : Against 24 159 5 4460 167 205 212 70 :=
  single_box (by decide) coeffpay5x159s24L205
private theorem coeffpay5x159s24L213 : Dual 24 159 5 4460 213 218 167 73230 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x159s24L213 : Against 24 159 5 4460 167 213 218 70 :=
  single_box (by decide) coeffpay5x159s24L213
private theorem coeffpay5x159s24L219 : Dual 24 159 5 4460 219 224 167 73230 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x159s24L219 : Against 24 159 5 4460 167 219 224 70 :=
  single_box (by decide) coeffpay5x159s24L219
private theorem coeffpay5x159s24L225 : Dual 24 159 5 4460 225 228 167 73230 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x159s24L225 : Against 24 159 5 4460 167 225 228 70 :=
  single_box (by decide) coeffpay5x159s24L225
private theorem pay5x159s24 : Done 24 31 5 159 167 70 :=
  through (d:=61) pay5x159s24Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x159s24L163 (glue_i pay5x159s24L191 pay5x159s24L205)) (glue_i pay5x159s24L213 (glue_i pay5x159s24L219 pay5x159s24L225))) (by decide)
private theorem rawpay5x168s24Bill_24_168 : ∀ u : Fin 4, Calc.Quick.Verify 24 5 (168+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 24 (168+u.val)) ((fun s j => 153+(15*s+7*j)/10) 24 (168+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 24 5 168 4 4339 (by decide +kernel)
private theorem pay5x168s24Bill_24_168 : Window 24 24 5 168 171 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_24_168
private theorem rawpay5x168s24Bill_24_172 : ∀ u : Fin 4, Calc.Quick.Verify 24 5 (172+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 24 (172+u.val)) ((fun s j => 153+(15*s+7*j)/10) 24 (172+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 24 5 172 4 4339 (by decide +kernel)
private theorem pay5x168s24Bill_24_172 : Window 24 24 5 172 175 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_24_172
private theorem rawpay5x168s24Bill_24_176 : ∀ u : Fin 1, Calc.Quick.Verify 24 5 (176+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 24 (176+u.val)) ((fun s j => 153+(15*s+7*j)/10) 24 (176+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 24 5 176 1 4339 (by decide +kernel)
private theorem pay5x168s24Bill_24_176 : Window 24 24 5 176 176 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_24_176
private theorem rawpay5x168s24Bill_25_168 : ∀ u : Fin 4, Calc.Quick.Verify 25 5 (168+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 25 (168+u.val)) ((fun s j => 153+(15*s+7*j)/10) 25 (168+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 25 5 168 4 4339 (by decide +kernel)
private theorem pay5x168s24Bill_25_168 : Window 25 25 5 168 171 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_25_168
private theorem rawpay5x168s24Bill_25_172 : ∀ u : Fin 4, Calc.Quick.Verify 25 5 (172+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 25 (172+u.val)) ((fun s j => 153+(15*s+7*j)/10) 25 (172+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 25 5 172 4 4339 (by decide +kernel)
private theorem pay5x168s24Bill_25_172 : Window 25 25 5 172 175 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_25_172
private theorem rawpay5x168s24Bill_25_176 : ∀ u : Fin 1, Calc.Quick.Verify 25 5 (176+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 25 (176+u.val)) ((fun s j => 153+(15*s+7*j)/10) 25 (176+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 25 5 176 1 4339 (by decide +kernel)
private theorem pay5x168s24Bill_25_176 : Window 25 25 5 176 176 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_25_176
private theorem rawpay5x168s24Bill_26_168 : ∀ u : Fin 4, Calc.Quick.Verify 26 5 (168+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 26 (168+u.val)) ((fun s j => 153+(15*s+7*j)/10) 26 (168+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 26 5 168 4 4339 (by decide +kernel)
private theorem pay5x168s24Bill_26_168 : Window 26 26 5 168 171 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_26_168
private theorem rawpay5x168s24Bill_26_172 : ∀ u : Fin 4, Calc.Quick.Verify 26 5 (172+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 26 (172+u.val)) ((fun s j => 153+(15*s+7*j)/10) 26 (172+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 26 5 172 4 4339 (by decide +kernel)
private theorem pay5x168s24Bill_26_172 : Window 26 26 5 172 175 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_26_172
private theorem rawpay5x168s24Bill_26_176 : ∀ u : Fin 1, Calc.Quick.Verify 26 5 (176+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 26 (176+u.val)) ((fun s j => 153+(15*s+7*j)/10) 26 (176+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 26 5 176 1 4339 (by decide +kernel)
private theorem pay5x168s24Bill_26_176 : Window 26 26 5 176 176 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_26_176
private theorem rawpay5x168s24Bill_27_168 : ∀ u : Fin 4, Calc.Quick.Verify 27 5 (168+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 27 (168+u.val)) ((fun s j => 153+(15*s+7*j)/10) 27 (168+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 27 5 168 4 4339 (by decide +kernel)
private theorem pay5x168s24Bill_27_168 : Window 27 27 5 168 171 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_27_168
private theorem rawpay5x168s24Bill_27_172 : ∀ u : Fin 4, Calc.Quick.Verify 27 5 (172+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 27 (172+u.val)) ((fun s j => 153+(15*s+7*j)/10) 27 (172+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 27 5 172 4 4339 (by decide +kernel)
private theorem pay5x168s24Bill_27_172 : Window 27 27 5 172 175 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_27_172
private theorem rawpay5x168s24Bill_27_176 : ∀ u : Fin 1, Calc.Quick.Verify 27 5 (176+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 27 (176+u.val)) ((fun s j => 153+(15*s+7*j)/10) 27 (176+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 27 5 176 1 4339 (by decide +kernel)
private theorem pay5x168s24Bill_27_176 : Window 27 27 5 176 176 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_27_176
private theorem rawpay5x168s24Bill_28_168 : ∀ u : Fin 4, Calc.Quick.Verify 28 5 (168+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 28 (168+u.val)) ((fun s j => 153+(15*s+7*j)/10) 28 (168+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 28 5 168 4 4339 (by decide +kernel)
private theorem pay5x168s24Bill_28_168 : Window 28 28 5 168 171 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_28_168
private theorem rawpay5x168s24Bill_28_172 : ∀ u : Fin 4, Calc.Quick.Verify 28 5 (172+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 28 (172+u.val)) ((fun s j => 153+(15*s+7*j)/10) 28 (172+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 28 5 172 4 4339 (by decide +kernel)
private theorem pay5x168s24Bill_28_172 : Window 28 28 5 172 175 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_28_172
private theorem rawpay5x168s24Bill_28_176 : ∀ u : Fin 1, Calc.Quick.Verify 28 5 (176+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 28 (176+u.val)) ((fun s j => 153+(15*s+7*j)/10) 28 (176+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 28 5 176 1 4339 (by decide +kernel)
private theorem pay5x168s24Bill_28_176 : Window 28 28 5 176 176 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_28_176
private theorem rawpay5x168s24Bill_29_168 : ∀ u : Fin 4, Calc.Quick.Verify 29 5 (168+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 29 (168+u.val)) ((fun s j => 153+(15*s+7*j)/10) 29 (168+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 29 5 168 4 4339 (by decide +kernel)
private theorem pay5x168s24Bill_29_168 : Window 29 29 5 168 171 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_29_168
private theorem rawpay5x168s24Bill_29_172 : ∀ u : Fin 4, Calc.Quick.Verify 29 5 (172+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 29 (172+u.val)) ((fun s j => 153+(15*s+7*j)/10) 29 (172+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 29 5 172 4 4339 (by decide +kernel)
private theorem pay5x168s24Bill_29_172 : Window 29 29 5 172 175 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_29_172
private theorem rawpay5x168s24Bill_29_176 : ∀ u : Fin 1, Calc.Quick.Verify 29 5 (176+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 29 (176+u.val)) ((fun s j => 153+(15*s+7*j)/10) 29 (176+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 29 5 176 1 4339 (by decide +kernel)
private theorem pay5x168s24Bill_29_176 : Window 29 29 5 176 176 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_29_176
private theorem rawpay5x168s24Bill_30_168 : ∀ u : Fin 4, Calc.Quick.Verify 30 5 (168+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 30 (168+u.val)) ((fun s j => 153+(15*s+7*j)/10) 30 (168+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 30 5 168 4 4339 (by decide +kernel)
private theorem pay5x168s24Bill_30_168 : Window 30 30 5 168 171 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_30_168
private theorem rawpay5x168s24Bill_30_172 : ∀ u : Fin 4, Calc.Quick.Verify 30 5 (172+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 30 (172+u.val)) ((fun s j => 153+(15*s+7*j)/10) 30 (172+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 30 5 172 4 4339 (by decide +kernel)
private theorem pay5x168s24Bill_30_172 : Window 30 30 5 172 175 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_30_172
private theorem rawpay5x168s24Bill_30_176 : ∀ u : Fin 1, Calc.Quick.Verify 30 5 (176+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 30 (176+u.val)) ((fun s j => 153+(15*s+7*j)/10) 30 (176+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 30 5 176 1 4339 (by decide +kernel)
private theorem pay5x168s24Bill_30_176 : Window 30 30 5 176 176 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_30_176
private theorem rawpay5x168s24Bill_31_168 : ∀ u : Fin 4, Calc.Quick.Verify 31 5 (168+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 31 (168+u.val)) ((fun s j => 153+(15*s+7*j)/10) 31 (168+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 31 5 168 4 4339 (by decide +kernel)
private theorem pay5x168s24Bill_31_168 : Window 31 31 5 168 171 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_31_168
private theorem rawpay5x168s24Bill_31_172 : ∀ u : Fin 4, Calc.Quick.Verify 31 5 (172+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 31 (172+u.val)) ((fun s j => 153+(15*s+7*j)/10) 31 (172+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 31 5 172 4 4339 (by decide +kernel)
private theorem pay5x168s24Bill_31_172 : Window 31 31 5 172 175 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_31_172
private theorem rawpay5x168s24Bill_31_176 : ∀ u : Fin 1, Calc.Quick.Verify 31 5 (176+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 31 (176+u.val)) ((fun s j => 153+(15*s+7*j)/10) 31 (176+u.val)) 4339 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 31 5 176 1 4339 (by decide +kernel)
private theorem pay5x168s24Bill_31_176 : Window 31 31 5 176 176 4339 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x168s24Bill_31_176
private theorem pay5x168s24Bill : Window 24 31 5 168 176 4339 :=
  (windowS (windowS (windowS (windowJ pay5x168s24Bill_24_168 (windowJ pay5x168s24Bill_24_172 pay5x168s24Bill_24_176)) (windowJ pay5x168s24Bill_25_168 (windowJ pay5x168s24Bill_25_172 pay5x168s24Bill_25_176))) (windowS (windowJ pay5x168s24Bill_26_168 (windowJ pay5x168s24Bill_26_172 pay5x168s24Bill_26_176)) (windowJ pay5x168s24Bill_27_168 (windowJ pay5x168s24Bill_27_172 pay5x168s24Bill_27_176)))) (windowS (windowS (windowJ pay5x168s24Bill_28_168 (windowJ pay5x168s24Bill_28_172 pay5x168s24Bill_28_176)) (windowJ pay5x168s24Bill_29_168 (windowJ pay5x168s24Bill_29_172 pay5x168s24Bill_29_176))) (windowS (windowJ pay5x168s24Bill_30_168 (windowJ pay5x168s24Bill_30_172 pay5x168s24Bill_30_176)) (windowJ pay5x168s24Bill_31_168 (windowJ pay5x168s24Bill_31_172 pay5x168s24Bill_31_176)))))
private theorem coeffpay5x168s24L172 : Dual 24 168 5 4339 172 202 176 88844 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x168s24L172 : Against 24 168 5 4339 176 172 202 70 :=
  single_box (by decide) coeffpay5x168s24L172
private theorem coeffpay5x168s24L203 : Dual 24 168 5 4339 203 218 176 88844 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x168s24L203 : Against 24 168 5 4339 176 203 218 70 :=
  single_box (by decide) coeffpay5x168s24L203
private theorem coeffpay5x168s24L219 : Dual 24 168 5 4339 219 222 176 88844 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x168s24L219 : Against 24 168 5 4339 176 219 222 70 :=
  single_box (by decide) coeffpay5x168s24L219
private theorem pay5x168s24 : Done 24 31 5 168 176 70 :=
  through (d:=46) pay5x168s24Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i pay5x168s24L172 (glue_i pay5x168s24L203 pay5x168s24L219)) (by decide)
private theorem coeffpay5x177s24L181 : Dual 24 177 5 4368 181 206 180 107953 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x177s24L181 : Against 24 177 5 4368 180 181 206 70 :=
  single_box (by decide) coeffpay5x177s24L181
private theorem coeffpay5x177s24L207 : Dual 24 177 5 4368 207 219 180 107953 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x177s24L207 : Against 24 177 5 4368 180 207 219 70 :=
  single_box (by decide) coeffpay5x177s24L207
private theorem coeffpay5x177s24L220 : Dual 24 177 5 4368 220 229 180 107953 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x177s24L220 : Against 24 177 5 4368 180 220 229 70 :=
  single_box (by decide) coeffpay5x177s24L220
private theorem coeffpay5x177s24L230 : Dual 24 177 5 4368 230 230 180 107953 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x177s24L230 : Against 24 177 5 4368 180 230 230 70 :=
  single_box (by decide) coeffpay5x177s24L230
private theorem pay5x177s24 : Done 24 31 5 177 180 70 :=
  through (d:=50) wBackBandB3 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x177s24L181 pay5x177s24L207) (glue_i pay5x177s24L220 pay5x177s24L230)) (by decide)
private theorem coeffpay5x181s24L185 : Dual 24 181 5 4233 185 206 181 117776 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x181s24L185 : Against 24 181 5 4233 181 185 206 70 :=
  single_box (by decide) coeffpay5x181s24L185
private theorem pay5x181s24 : Done 24 31 5 181 181 70 :=
  through (d:=25) wBackBandB4 (by decide) (by decide) (by decide) (by decide)
    pay5x181s24L185 (by decide)
theorem paid5from24 : Done 24 31 5 138 181 70 :=
  (glue_j (glue_j (glue_j pay5x138s24 pay5x141s24) (glue_j pay5x147s24 pay5x150s24)) (glue_j (glue_j pay5x159s24 pay5x168s24) (glue_j pay5x177s24 pay5x181s24)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
