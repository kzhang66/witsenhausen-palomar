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
private theorem coeffpay5x138s12L142 : Dual 12 138 5 4704 142 160 141 25368 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x138s12L142 : Against 12 138 5 4704 141 142 160 70 :=
  single_box (by decide) coeffpay5x138s12L142
private theorem coeffpay5x138s12L161 : Dual 12 138 5 4704 161 172 141 25368 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x138s12L161 : Against 12 138 5 4704 141 161 172 70 :=
  single_box (by decide) coeffpay5x138s12L161
private theorem pay5x138s12 : Done 12 15 5 138 141 70 :=
  through (d:=31) wBackBandA4 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay5x138s12L142 pay5x138s12L161) (by decide)
private theorem coeffpay5x142s12L146 : Dual 12 142 5 4636 146 165 145 27316 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x142s12L146 : Against 12 142 5 4636 145 146 165 70 :=
  single_box (by decide) coeffpay5x142s12L146
private theorem coeffpay5x142s12L166 : Dual 12 142 5 4636 166 178 145 27316 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x142s12L166 : Against 12 142 5 4636 145 166 178 70 :=
  single_box (by decide) coeffpay5x142s12L166
private theorem coeffpay5x142s12L179 : Dual 12 142 5 4636 179 185 145 27316 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x142s12L179 : Against 12 142 5 4636 145 179 185 70 :=
  single_box (by decide) coeffpay5x142s12L179
private theorem coeffpay5x142s12L186 : Dual 12 142 5 4636 186 189 145 27316 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x142s12L186 : Against 12 142 5 4636 145 186 189 70 :=
  single_box (by decide) coeffpay5x142s12L186
private theorem coeffpay5x142s12L190 : Dual 12 142 5 4636 190 190 145 27316 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x142s12L190 : Against 12 142 5 4636 145 190 190 70 :=
  single_box (by decide) coeffpay5x142s12L190
private theorem pay5x142s12 : Done 12 15 5 142 145 70 :=
  through (d:=45) wBackBandA5 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x142s12L146 pay5x142s12L166) (glue_i pay5x142s12L179 (glue_i pay5x142s12L186 pay5x142s12L190))) (by decide)
private theorem rawpay5x146s12Bill_12_146 : ∀ u : Fin 4, Calc.Quick.Verify 12 5 (146+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 12 (146+u.val)) ((fun s j => 163+(15*s+7*j)/10) 12 (146+u.val)) 4524 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 12 5 146 4 4524 (by decide +kernel)
private theorem pay5x146s12Bill_12_146 : Window 12 12 5 146 149 4524 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x146s12Bill_12_146
private theorem rawpay5x146s12Bill_12_150 : ∀ u : Fin 2, Calc.Quick.Verify 12 5 (150+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 12 (150+u.val)) ((fun s j => 163+(15*s+7*j)/10) 12 (150+u.val)) 4524 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 12 5 150 2 4524 (by decide +kernel)
private theorem pay5x146s12Bill_12_150 : Window 12 12 5 150 151 4524 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x146s12Bill_12_150
private theorem rawpay5x146s12Bill_13_146 : ∀ u : Fin 4, Calc.Quick.Verify 13 5 (146+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 13 (146+u.val)) ((fun s j => 163+(15*s+7*j)/10) 13 (146+u.val)) 4524 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 13 5 146 4 4524 (by decide +kernel)
private theorem pay5x146s12Bill_13_146 : Window 13 13 5 146 149 4524 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x146s12Bill_13_146
private theorem rawpay5x146s12Bill_13_150 : ∀ u : Fin 2, Calc.Quick.Verify 13 5 (150+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 13 (150+u.val)) ((fun s j => 163+(15*s+7*j)/10) 13 (150+u.val)) 4524 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 13 5 150 2 4524 (by decide +kernel)
private theorem pay5x146s12Bill_13_150 : Window 13 13 5 150 151 4524 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x146s12Bill_13_150
private theorem rawpay5x146s12Bill_14_146 : ∀ u : Fin 4, Calc.Quick.Verify 14 5 (146+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 14 (146+u.val)) ((fun s j => 163+(15*s+7*j)/10) 14 (146+u.val)) 4524 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 14 5 146 4 4524 (by decide +kernel)
private theorem pay5x146s12Bill_14_146 : Window 14 14 5 146 149 4524 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x146s12Bill_14_146
private theorem rawpay5x146s12Bill_14_150 : ∀ u : Fin 2, Calc.Quick.Verify 14 5 (150+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 14 (150+u.val)) ((fun s j => 163+(15*s+7*j)/10) 14 (150+u.val)) 4524 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 14 5 150 2 4524 (by decide +kernel)
private theorem pay5x146s12Bill_14_150 : Window 14 14 5 150 151 4524 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x146s12Bill_14_150
private theorem rawpay5x146s12Bill_15_146 : ∀ u : Fin 4, Calc.Quick.Verify 15 5 (146+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 15 (146+u.val)) ((fun s j => 163+(15*s+7*j)/10) 15 (146+u.val)) 4524 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 15 5 146 4 4524 (by decide +kernel)
private theorem pay5x146s12Bill_15_146 : Window 15 15 5 146 149 4524 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x146s12Bill_15_146
private theorem rawpay5x146s12Bill_15_150 : ∀ u : Fin 2, Calc.Quick.Verify 15 5 (150+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 15 (150+u.val)) ((fun s j => 163+(15*s+7*j)/10) 15 (150+u.val)) 4524 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 15 5 150 2 4524 (by decide +kernel)
private theorem pay5x146s12Bill_15_150 : Window 15 15 5 150 151 4524 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x146s12Bill_15_150
private theorem pay5x146s12Bill : Window 12 15 5 146 151 4524 :=
  (windowS (windowS (windowJ pay5x146s12Bill_12_146 pay5x146s12Bill_12_150) (windowJ pay5x146s12Bill_13_146 pay5x146s12Bill_13_150)) (windowS (windowJ pay5x146s12Bill_14_146 pay5x146s12Bill_14_150) (windowJ pay5x146s12Bill_15_146 pay5x146s12Bill_15_150)))
private theorem coeffpay5x146s12L150 : Dual 12 146 5 4524 150 171 151 29419 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x146s12L150 : Against 12 146 5 4524 151 150 171 70 :=
  single_box (by decide) coeffpay5x146s12L150
private theorem coeffpay5x146s12L172 : Dual 12 146 5 4524 172 185 151 29419 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x146s12L172 : Against 12 146 5 4524 151 172 185 70 :=
  single_box (by decide) coeffpay5x146s12L172
private theorem coeffpay5x146s12L186 : Dual 12 146 5 4524 186 193 151 29419 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x146s12L186 : Against 12 146 5 4524 151 186 193 70 :=
  single_box (by decide) coeffpay5x146s12L186
private theorem coeffpay5x146s12L194 : Dual 12 146 5 4524 194 198 151 29419 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x146s12L194 : Against 12 146 5 4524 151 194 198 70 :=
  single_box (by decide) coeffpay5x146s12L194
private theorem coeffpay5x146s12L199 : Dual 12 146 5 4524 199 202 151 29419 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x146s12L199 : Against 12 146 5 4524 151 199 202 70 :=
  single_box (by decide) coeffpay5x146s12L199
private theorem coeffpay5x146s12L203 : Dual 12 146 5 4524 203 205 151 29419 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x146s12L203 : Against 12 146 5 4524 151 203 205 70 :=
  single_box (by decide) coeffpay5x146s12L203
private theorem coeffpay5x146s12L206 : Dual 12 146 5 4524 206 208 151 29419 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x146s12L206 : Against 12 146 5 4524 151 206 208 70 :=
  single_box (by decide) coeffpay5x146s12L206
private theorem coeffpay5x146s12L209 : Dual 12 146 5 4524 209 211 151 29419 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x146s12L209 : Against 12 146 5 4524 151 209 211 70 :=
  single_box (by decide) coeffpay5x146s12L209
private theorem coeffpay5x146s12L212 : Dual 12 146 5 4524 212 213 151 29419 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x146s12L212 : Against 12 146 5 4524 151 212 213 70 :=
  single_box (by decide) coeffpay5x146s12L212
private theorem pay5x146s12 : Done 12 15 5 146 151 70 :=
  through (d:=62) pay5x146s12Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay5x146s12L150 pay5x146s12L172) (glue_i pay5x146s12L186 pay5x146s12L194)) (glue_i (glue_i pay5x146s12L199 pay5x146s12L203) (glue_i pay5x146s12L206 (glue_i pay5x146s12L209 pay5x146s12L212)))) (by decide)
private theorem rawpay5x152s12Bill_12_152 : ∀ u : Fin 4, Calc.Quick.Verify 12 5 (152+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 12 (152+u.val)) ((fun s j => 163+(15*s+7*j)/10) 12 (152+u.val)) 4440 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 12 5 152 4 4440 (by decide +kernel)
private theorem pay5x152s12Bill_12_152 : Window 12 12 5 152 155 4440 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x152s12Bill_12_152
private theorem rawpay5x152s12Bill_12_156 : ∀ u : Fin 4, Calc.Quick.Verify 12 5 (156+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 12 (156+u.val)) ((fun s j => 163+(15*s+7*j)/10) 12 (156+u.val)) 4440 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 12 5 156 4 4440 (by decide +kernel)
private theorem pay5x152s12Bill_12_156 : Window 12 12 5 156 159 4440 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x152s12Bill_12_156
private theorem rawpay5x152s12Bill_12_160 : ∀ u : Fin 1, Calc.Quick.Verify 12 5 (160+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 12 (160+u.val)) ((fun s j => 163+(15*s+7*j)/10) 12 (160+u.val)) 4440 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 12 5 160 1 4440 (by decide +kernel)
private theorem pay5x152s12Bill_12_160 : Window 12 12 5 160 160 4440 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x152s12Bill_12_160
private theorem rawpay5x152s12Bill_13_152 : ∀ u : Fin 4, Calc.Quick.Verify 13 5 (152+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 13 (152+u.val)) ((fun s j => 163+(15*s+7*j)/10) 13 (152+u.val)) 4440 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 13 5 152 4 4440 (by decide +kernel)
private theorem pay5x152s12Bill_13_152 : Window 13 13 5 152 155 4440 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x152s12Bill_13_152
private theorem rawpay5x152s12Bill_13_156 : ∀ u : Fin 4, Calc.Quick.Verify 13 5 (156+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 13 (156+u.val)) ((fun s j => 163+(15*s+7*j)/10) 13 (156+u.val)) 4440 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 13 5 156 4 4440 (by decide +kernel)
private theorem pay5x152s12Bill_13_156 : Window 13 13 5 156 159 4440 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x152s12Bill_13_156
private theorem rawpay5x152s12Bill_13_160 : ∀ u : Fin 1, Calc.Quick.Verify 13 5 (160+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 13 (160+u.val)) ((fun s j => 163+(15*s+7*j)/10) 13 (160+u.val)) 4440 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 13 5 160 1 4440 (by decide +kernel)
private theorem pay5x152s12Bill_13_160 : Window 13 13 5 160 160 4440 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x152s12Bill_13_160
private theorem rawpay5x152s12Bill_14_152 : ∀ u : Fin 4, Calc.Quick.Verify 14 5 (152+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 14 (152+u.val)) ((fun s j => 163+(15*s+7*j)/10) 14 (152+u.val)) 4440 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 14 5 152 4 4440 (by decide +kernel)
private theorem pay5x152s12Bill_14_152 : Window 14 14 5 152 155 4440 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x152s12Bill_14_152
private theorem rawpay5x152s12Bill_14_156 : ∀ u : Fin 4, Calc.Quick.Verify 14 5 (156+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 14 (156+u.val)) ((fun s j => 163+(15*s+7*j)/10) 14 (156+u.val)) 4440 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 14 5 156 4 4440 (by decide +kernel)
private theorem pay5x152s12Bill_14_156 : Window 14 14 5 156 159 4440 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x152s12Bill_14_156
private theorem rawpay5x152s12Bill_14_160 : ∀ u : Fin 1, Calc.Quick.Verify 14 5 (160+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 14 (160+u.val)) ((fun s j => 163+(15*s+7*j)/10) 14 (160+u.val)) 4440 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 14 5 160 1 4440 (by decide +kernel)
private theorem pay5x152s12Bill_14_160 : Window 14 14 5 160 160 4440 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x152s12Bill_14_160
private theorem rawpay5x152s12Bill_15_152 : ∀ u : Fin 4, Calc.Quick.Verify 15 5 (152+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 15 (152+u.val)) ((fun s j => 163+(15*s+7*j)/10) 15 (152+u.val)) 4440 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 15 5 152 4 4440 (by decide +kernel)
private theorem pay5x152s12Bill_15_152 : Window 15 15 5 152 155 4440 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x152s12Bill_15_152
private theorem rawpay5x152s12Bill_15_156 : ∀ u : Fin 4, Calc.Quick.Verify 15 5 (156+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 15 (156+u.val)) ((fun s j => 163+(15*s+7*j)/10) 15 (156+u.val)) 4440 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 15 5 156 4 4440 (by decide +kernel)
private theorem pay5x152s12Bill_15_156 : Window 15 15 5 156 159 4440 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x152s12Bill_15_156
private theorem rawpay5x152s12Bill_15_160 : ∀ u : Fin 1, Calc.Quick.Verify 15 5 (160+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 15 (160+u.val)) ((fun s j => 163+(15*s+7*j)/10) 15 (160+u.val)) 4440 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 15 5 160 1 4440 (by decide +kernel)
private theorem pay5x152s12Bill_15_160 : Window 15 15 5 160 160 4440 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x152s12Bill_15_160
private theorem pay5x152s12Bill : Window 12 15 5 152 160 4440 :=
  (windowS (windowS (windowJ pay5x152s12Bill_12_152 (windowJ pay5x152s12Bill_12_156 pay5x152s12Bill_12_160)) (windowJ pay5x152s12Bill_13_152 (windowJ pay5x152s12Bill_13_156 pay5x152s12Bill_13_160))) (windowS (windowJ pay5x152s12Bill_14_152 (windowJ pay5x152s12Bill_14_156 pay5x152s12Bill_14_160)) (windowJ pay5x152s12Bill_15_152 (windowJ pay5x152s12Bill_15_156 pay5x152s12Bill_15_160))))
private theorem coeffpay5x152s12L156 : Dual 12 152 5 4440 156 179 160 32894 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x152s12L156 : Against 12 152 5 4440 160 156 179 70 :=
  single_box (by decide) coeffpay5x152s12L156
private theorem coeffpay5x152s12L180 : Dual 12 152 5 4440 180 192 160 32894 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x152s12L180 : Against 12 152 5 4440 160 180 192 70 :=
  single_box (by decide) coeffpay5x152s12L180
private theorem coeffpay5x152s12L193 : Dual 12 152 5 4440 193 200 160 32894 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x152s12L193 : Against 12 152 5 4440 160 193 200 70 :=
  single_box (by decide) coeffpay5x152s12L193
private theorem coeffpay5x152s12L201 : Dual 12 152 5 4440 201 206 160 32894 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x152s12L201 : Against 12 152 5 4440 160 201 206 70 :=
  single_box (by decide) coeffpay5x152s12L201
private theorem coeffpay5x152s12L207 : Dual 12 152 5 4440 207 211 160 32894 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x152s12L207 : Against 12 152 5 4440 160 207 211 70 :=
  single_box (by decide) coeffpay5x152s12L207
private theorem coeffpay5x152s12L212 : Dual 12 152 5 4440 212 218 160 32894 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x152s12L212 : Against 12 152 5 4440 160 212 218 70 :=
  single_box (by decide) coeffpay5x152s12L212
private theorem coeffpay5x152s12L219 : Dual 12 152 5 4440 219 219 160 32894 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x152s12L219 : Against 12 152 5 4440 160 219 219 70 :=
  single_box (by decide) coeffpay5x152s12L219
private theorem pay5x152s12 : Done 12 15 5 152 160 70 :=
  through (d:=59) pay5x152s12Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x152s12L156 (glue_i pay5x152s12L180 pay5x152s12L193)) (glue_i (glue_i pay5x152s12L201 pay5x152s12L207) (glue_i pay5x152s12L212 pay5x152s12L219))) (by decide)
private theorem rawpay5x161s12Bill_12_161 : ∀ u : Fin 4, Calc.Quick.Verify 12 5 (161+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 12 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 12 (161+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 12 5 161 4 4394 (by decide +kernel)
private theorem pay5x161s12Bill_12_161 : Window 12 12 5 161 164 4394 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x161s12Bill_12_161
private theorem rawpay5x161s12Bill_12_165 : ∀ u : Fin 4, Calc.Quick.Verify 12 5 (165+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 12 (165+u.val)) ((fun s j => 158+(15*s+7*j)/10) 12 (165+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 12 5 165 4 4394 (by decide +kernel)
private theorem pay5x161s12Bill_12_165 : Window 12 12 5 165 168 4394 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x161s12Bill_12_165
private theorem rawpay5x161s12Bill_12_169 : ∀ u : Fin 1, Calc.Quick.Verify 12 5 (169+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 12 (169+u.val)) ((fun s j => 158+(15*s+7*j)/10) 12 (169+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 12 5 169 1 4394 (by decide +kernel)
private theorem pay5x161s12Bill_12_169 : Window 12 12 5 169 169 4394 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x161s12Bill_12_169
private theorem rawpay5x161s12Bill_13_161 : ∀ u : Fin 4, Calc.Quick.Verify 13 5 (161+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 13 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 13 (161+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 13 5 161 4 4394 (by decide +kernel)
private theorem pay5x161s12Bill_13_161 : Window 13 13 5 161 164 4394 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x161s12Bill_13_161
private theorem rawpay5x161s12Bill_13_165 : ∀ u : Fin 4, Calc.Quick.Verify 13 5 (165+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 13 (165+u.val)) ((fun s j => 158+(15*s+7*j)/10) 13 (165+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 13 5 165 4 4394 (by decide +kernel)
private theorem pay5x161s12Bill_13_165 : Window 13 13 5 165 168 4394 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x161s12Bill_13_165
private theorem rawpay5x161s12Bill_13_169 : ∀ u : Fin 1, Calc.Quick.Verify 13 5 (169+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 13 (169+u.val)) ((fun s j => 158+(15*s+7*j)/10) 13 (169+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 13 5 169 1 4394 (by decide +kernel)
private theorem pay5x161s12Bill_13_169 : Window 13 13 5 169 169 4394 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x161s12Bill_13_169
private theorem rawpay5x161s12Bill_14_161 : ∀ u : Fin 4, Calc.Quick.Verify 14 5 (161+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 14 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 14 (161+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 14 5 161 4 4394 (by decide +kernel)
private theorem pay5x161s12Bill_14_161 : Window 14 14 5 161 164 4394 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x161s12Bill_14_161
private theorem rawpay5x161s12Bill_14_165 : ∀ u : Fin 4, Calc.Quick.Verify 14 5 (165+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 14 (165+u.val)) ((fun s j => 158+(15*s+7*j)/10) 14 (165+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 14 5 165 4 4394 (by decide +kernel)
private theorem pay5x161s12Bill_14_165 : Window 14 14 5 165 168 4394 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x161s12Bill_14_165
private theorem rawpay5x161s12Bill_14_169 : ∀ u : Fin 1, Calc.Quick.Verify 14 5 (169+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 14 (169+u.val)) ((fun s j => 158+(15*s+7*j)/10) 14 (169+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 14 5 169 1 4394 (by decide +kernel)
private theorem pay5x161s12Bill_14_169 : Window 14 14 5 169 169 4394 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x161s12Bill_14_169
private theorem rawpay5x161s12Bill_15_161 : ∀ u : Fin 4, Calc.Quick.Verify 15 5 (161+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 15 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 15 (161+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 15 5 161 4 4394 (by decide +kernel)
private theorem pay5x161s12Bill_15_161 : Window 15 15 5 161 164 4394 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x161s12Bill_15_161
private theorem rawpay5x161s12Bill_15_165 : ∀ u : Fin 4, Calc.Quick.Verify 15 5 (165+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 15 (165+u.val)) ((fun s j => 158+(15*s+7*j)/10) 15 (165+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 15 5 165 4 4394 (by decide +kernel)
private theorem pay5x161s12Bill_15_165 : Window 15 15 5 165 168 4394 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x161s12Bill_15_165
private theorem rawpay5x161s12Bill_15_169 : ∀ u : Fin 1, Calc.Quick.Verify 15 5 (169+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 15 (169+u.val)) ((fun s j => 158+(15*s+7*j)/10) 15 (169+u.val)) 4394 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 15 5 169 1 4394 (by decide +kernel)
private theorem pay5x161s12Bill_15_169 : Window 15 15 5 169 169 4394 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x161s12Bill_15_169
private theorem pay5x161s12Bill : Window 12 15 5 161 169 4394 :=
  (windowS (windowS (windowJ pay5x161s12Bill_12_161 (windowJ pay5x161s12Bill_12_165 pay5x161s12Bill_12_169)) (windowJ pay5x161s12Bill_13_161 (windowJ pay5x161s12Bill_13_165 pay5x161s12Bill_13_169))) (windowS (windowJ pay5x161s12Bill_14_161 (windowJ pay5x161s12Bill_14_165 pay5x161s12Bill_14_169)) (windowJ pay5x161s12Bill_15_161 (windowJ pay5x161s12Bill_15_165 pay5x161s12Bill_15_169))))
private theorem coeffpay5x161s12L165 : Dual 12 161 5 4394 165 187 169 38928 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x161s12L165 : Against 12 161 5 4394 169 165 187 70 :=
  single_box (by decide) coeffpay5x161s12L165
private theorem coeffpay5x161s12L188 : Dual 12 161 5 4394 188 199 169 38928 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x161s12L188 : Against 12 161 5 4394 169 188 199 70 :=
  single_box (by decide) coeffpay5x161s12L188
private theorem coeffpay5x161s12L200 : Dual 12 161 5 4394 200 206 169 38928 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x161s12L200 : Against 12 161 5 4394 169 200 206 70 :=
  single_box (by decide) coeffpay5x161s12L200
private theorem coeffpay5x161s12L207 : Dual 12 161 5 4394 207 212 169 38928 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x161s12L207 : Against 12 161 5 4394 169 207 212 70 :=
  single_box (by decide) coeffpay5x161s12L207
private theorem coeffpay5x161s12L213 : Dual 12 161 5 4394 213 218 169 38928 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x161s12L213 : Against 12 161 5 4394 169 213 218 70 :=
  single_box (by decide) coeffpay5x161s12L213
private theorem coeffpay5x161s12L219 : Dual 12 161 5 4394 219 222 169 38928 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x161s12L219 : Against 12 161 5 4394 169 219 222 70 :=
  single_box (by decide) coeffpay5x161s12L219
private theorem pay5x161s12 : Done 12 15 5 161 169 70 :=
  through (d:=53) pay5x161s12Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x161s12L165 (glue_i pay5x161s12L188 pay5x161s12L200)) (glue_i pay5x161s12L207 (glue_i pay5x161s12L213 pay5x161s12L219))) (by decide)
private theorem rawpay5x170s12Bill_12_170 : ∀ u : Fin 4, Calc.Quick.Verify 12 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 12 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 12 (170+u.val)) 4376 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 12 5 170 4 4376 (by decide +kernel)
private theorem pay5x170s12Bill_12_170 : Window 12 12 5 170 173 4376 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x170s12Bill_12_170
private theorem rawpay5x170s12Bill_12_174 : ∀ u : Fin 4, Calc.Quick.Verify 12 5 (174+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 12 (174+u.val)) ((fun s j => 153+(15*s+7*j)/10) 12 (174+u.val)) 4376 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 12 5 174 4 4376 (by decide +kernel)
private theorem pay5x170s12Bill_12_174 : Window 12 12 5 174 177 4376 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x170s12Bill_12_174
private theorem rawpay5x170s12Bill_12_178 : ∀ u : Fin 1, Calc.Quick.Verify 12 5 (178+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 12 (178+u.val)) ((fun s j => 153+(15*s+7*j)/10) 12 (178+u.val)) 4376 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 12 5 178 1 4376 (by decide +kernel)
private theorem pay5x170s12Bill_12_178 : Window 12 12 5 178 178 4376 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x170s12Bill_12_178
private theorem rawpay5x170s12Bill_13_170 : ∀ u : Fin 4, Calc.Quick.Verify 13 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 13 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 13 (170+u.val)) 4376 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 13 5 170 4 4376 (by decide +kernel)
private theorem pay5x170s12Bill_13_170 : Window 13 13 5 170 173 4376 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x170s12Bill_13_170
private theorem rawpay5x170s12Bill_13_174 : ∀ u : Fin 4, Calc.Quick.Verify 13 5 (174+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 13 (174+u.val)) ((fun s j => 153+(15*s+7*j)/10) 13 (174+u.val)) 4376 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 13 5 174 4 4376 (by decide +kernel)
private theorem pay5x170s12Bill_13_174 : Window 13 13 5 174 177 4376 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x170s12Bill_13_174
private theorem rawpay5x170s12Bill_13_178 : ∀ u : Fin 1, Calc.Quick.Verify 13 5 (178+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 13 (178+u.val)) ((fun s j => 153+(15*s+7*j)/10) 13 (178+u.val)) 4376 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 13 5 178 1 4376 (by decide +kernel)
private theorem pay5x170s12Bill_13_178 : Window 13 13 5 178 178 4376 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x170s12Bill_13_178
private theorem rawpay5x170s12Bill_14_170 : ∀ u : Fin 4, Calc.Quick.Verify 14 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 14 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 14 (170+u.val)) 4376 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 14 5 170 4 4376 (by decide +kernel)
private theorem pay5x170s12Bill_14_170 : Window 14 14 5 170 173 4376 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x170s12Bill_14_170
private theorem rawpay5x170s12Bill_14_174 : ∀ u : Fin 4, Calc.Quick.Verify 14 5 (174+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 14 (174+u.val)) ((fun s j => 153+(15*s+7*j)/10) 14 (174+u.val)) 4376 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 14 5 174 4 4376 (by decide +kernel)
private theorem pay5x170s12Bill_14_174 : Window 14 14 5 174 177 4376 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x170s12Bill_14_174
private theorem rawpay5x170s12Bill_14_178 : ∀ u : Fin 1, Calc.Quick.Verify 14 5 (178+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 14 (178+u.val)) ((fun s j => 153+(15*s+7*j)/10) 14 (178+u.val)) 4376 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 14 5 178 1 4376 (by decide +kernel)
private theorem pay5x170s12Bill_14_178 : Window 14 14 5 178 178 4376 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x170s12Bill_14_178
private theorem rawpay5x170s12Bill_15_170 : ∀ u : Fin 4, Calc.Quick.Verify 15 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 15 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 15 (170+u.val)) 4376 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 15 5 170 4 4376 (by decide +kernel)
private theorem pay5x170s12Bill_15_170 : Window 15 15 5 170 173 4376 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x170s12Bill_15_170
private theorem rawpay5x170s12Bill_15_174 : ∀ u : Fin 4, Calc.Quick.Verify 15 5 (174+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 15 (174+u.val)) ((fun s j => 153+(15*s+7*j)/10) 15 (174+u.val)) 4376 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 15 5 174 4 4376 (by decide +kernel)
private theorem pay5x170s12Bill_15_174 : Window 15 15 5 174 177 4376 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x170s12Bill_15_174
private theorem rawpay5x170s12Bill_15_178 : ∀ u : Fin 1, Calc.Quick.Verify 15 5 (178+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 15 (178+u.val)) ((fun s j => 153+(15*s+7*j)/10) 15 (178+u.val)) 4376 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 15 5 178 1 4376 (by decide +kernel)
private theorem pay5x170s12Bill_15_178 : Window 15 15 5 178 178 4376 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x170s12Bill_15_178
private theorem pay5x170s12Bill : Window 12 15 5 170 178 4376 :=
  (windowS (windowS (windowJ pay5x170s12Bill_12_170 (windowJ pay5x170s12Bill_12_174 pay5x170s12Bill_12_178)) (windowJ pay5x170s12Bill_13_170 (windowJ pay5x170s12Bill_13_174 pay5x170s12Bill_13_178))) (windowS (windowJ pay5x170s12Bill_14_170 (windowJ pay5x170s12Bill_14_174 pay5x170s12Bill_14_178)) (windowJ pay5x170s12Bill_15_170 (windowJ pay5x170s12Bill_15_174 pay5x170s12Bill_15_178))))
private theorem coeffpay5x170s12L174 : Dual 12 170 5 4376 174 193 178 46126 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s12L174 : Against 12 170 5 4376 178 174 193 70 :=
  single_box (by decide) coeffpay5x170s12L174
private theorem coeffpay5x170s12L194 : Dual 12 170 5 4376 194 203 178 46126 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s12L194 : Against 12 170 5 4376 178 194 203 70 :=
  single_box (by decide) coeffpay5x170s12L194
private theorem coeffpay5x170s12L204 : Dual 12 170 5 4376 204 209 178 46126 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s12L204 : Against 12 170 5 4376 178 204 209 70 :=
  single_box (by decide) coeffpay5x170s12L204
private theorem coeffpay5x170s12L210 : Dual 12 170 5 4376 210 213 178 46126 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s12L210 : Against 12 170 5 4376 178 210 213 70 :=
  single_box (by decide) coeffpay5x170s12L210
private theorem coeffpay5x170s12L214 : Dual 12 170 5 4376 214 216 178 46126 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s12L214 : Against 12 170 5 4376 178 214 216 70 :=
  single_box (by decide) coeffpay5x170s12L214
private theorem coeffpay5x170s12L217 : Dual 12 170 5 4376 217 219 178 46126 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s12L217 : Against 12 170 5 4376 178 217 219 70 :=
  single_box (by decide) coeffpay5x170s12L217
private theorem coeffpay5x170s12L220 : Dual 12 170 5 4376 220 222 178 46126 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s12L220 : Against 12 170 5 4376 178 220 222 70 :=
  single_box (by decide) coeffpay5x170s12L220
private theorem coeffpay5x170s12L223 : Dual 12 170 5 4376 223 226 178 46126 32 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s12L223 : Against 12 170 5 4376 178 223 226 70 :=
  single_box (by decide) coeffpay5x170s12L223
private theorem coeffpay5x170s12L227 : Dual 12 170 5 4376 227 229 178 46126 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s12L227 : Against 12 170 5 4376 178 227 229 70 :=
  single_box (by decide) coeffpay5x170s12L227
private theorem pay5x170s12 : Done 12 15 5 170 178 70 :=
  through (d:=51) pay5x170s12Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay5x170s12L174 pay5x170s12L194) (glue_i pay5x170s12L204 pay5x170s12L210)) (glue_i (glue_i pay5x170s12L214 pay5x170s12L217) (glue_i pay5x170s12L220 (glue_i pay5x170s12L223 pay5x170s12L227)))) (by decide)
theorem paid5from12 : Done 12 15 5 138 178 70 :=
  (glue_j (glue_j pay5x138s12 (glue_j pay5x142s12 pay5x146s12)) (glue_j pay5x152s12 (glue_j pay5x161s12 pay5x170s12)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
