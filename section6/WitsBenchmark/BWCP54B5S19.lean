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
private theorem coeffpay5x138s19L142 : Dual 19 138 5 4883 142 160 140 36300 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x138s19L142 : Against 19 138 5 4883 140 142 160 70 :=
  single_box (by decide) coeffpay5x138s19L142
private theorem coeffpay5x138s19L161 : Dual 19 138 5 4883 161 166 140 36300 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x138s19L161 : Against 19 138 5 4883 140 161 166 70 :=
  single_box (by decide) coeffpay5x138s19L161
private theorem pay5x138s19 : Done 19 23 5 138 140 70 :=
  through (d:=26) wBackBandB1 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay5x138s19L142 pay5x138s19L161) (by decide)
private theorem coeffpay5x141s19L145 : Dual 19 141 5 4683 145 167 146 38542 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s19L145 : Against 19 141 5 4683 146 145 167 70 :=
  single_box (by decide) coeffpay5x141s19L145
private theorem coeffpay5x141s19L168 : Dual 19 141 5 4683 168 181 146 38542 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s19L168 : Against 19 141 5 4683 146 168 181 70 :=
  single_box (by decide) coeffpay5x141s19L168
private theorem coeffpay5x141s19L182 : Dual 19 141 5 4683 182 189 146 38542 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s19L182 : Against 19 141 5 4683 146 182 189 70 :=
  single_box (by decide) coeffpay5x141s19L182
private theorem coeffpay5x141s19L190 : Dual 19 141 5 4683 190 194 146 38542 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s19L190 : Against 19 141 5 4683 146 190 194 70 :=
  single_box (by decide) coeffpay5x141s19L190
private theorem coeffpay5x141s19L195 : Dual 19 141 5 4683 195 195 146 38542 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s19L195 : Against 19 141 5 4683 146 195 195 70 :=
  single_box (by decide) coeffpay5x141s19L195
private theorem pay5x141s19 : Done 19 23 5 141 146 70 :=
  through (d:=49) wBackBandB2 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x141s19L145 pay5x141s19L168) (glue_i pay5x141s19L182 (glue_i pay5x141s19L190 pay5x141s19L195))) (by decide)
private theorem rawpay5x147s19Bill_19_147 : ∀ u : Fin 4, Calc.Quick.Verify 19 5 (147+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 19 (147+u.val)) ((fun s j => 158+(15*s+7*j)/10) 19 (147+u.val)) 4549 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 19 5 147 4 4549 (by decide +kernel)
private theorem pay5x147s19Bill_19_147 : Window 19 19 5 147 150 4549 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x147s19Bill_19_147
private theorem rawpay5x147s19Bill_19_151 : ∀ u : Fin 2, Calc.Quick.Verify 19 5 (151+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 19 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 19 (151+u.val)) 4549 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 19 5 151 2 4549 (by decide +kernel)
private theorem pay5x147s19Bill_19_151 : Window 19 19 5 151 152 4549 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x147s19Bill_19_151
private theorem rawpay5x147s19Bill_20_147 : ∀ u : Fin 4, Calc.Quick.Verify 20 5 (147+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 20 (147+u.val)) ((fun s j => 158+(15*s+7*j)/10) 20 (147+u.val)) 4549 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 20 5 147 4 4549 (by decide +kernel)
private theorem pay5x147s19Bill_20_147 : Window 20 20 5 147 150 4549 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x147s19Bill_20_147
private theorem rawpay5x147s19Bill_20_151 : ∀ u : Fin 2, Calc.Quick.Verify 20 5 (151+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 20 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 20 (151+u.val)) 4549 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 20 5 151 2 4549 (by decide +kernel)
private theorem pay5x147s19Bill_20_151 : Window 20 20 5 151 152 4549 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x147s19Bill_20_151
private theorem rawpay5x147s19Bill_21_147 : ∀ u : Fin 4, Calc.Quick.Verify 21 5 (147+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 21 (147+u.val)) ((fun s j => 158+(15*s+7*j)/10) 21 (147+u.val)) 4549 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 21 5 147 4 4549 (by decide +kernel)
private theorem pay5x147s19Bill_21_147 : Window 21 21 5 147 150 4549 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x147s19Bill_21_147
private theorem rawpay5x147s19Bill_21_151 : ∀ u : Fin 2, Calc.Quick.Verify 21 5 (151+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 21 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 21 (151+u.val)) 4549 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 21 5 151 2 4549 (by decide +kernel)
private theorem pay5x147s19Bill_21_151 : Window 21 21 5 151 152 4549 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x147s19Bill_21_151
private theorem rawpay5x147s19Bill_22_147 : ∀ u : Fin 4, Calc.Quick.Verify 22 5 (147+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 22 (147+u.val)) ((fun s j => 158+(15*s+7*j)/10) 22 (147+u.val)) 4549 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 22 5 147 4 4549 (by decide +kernel)
private theorem pay5x147s19Bill_22_147 : Window 22 22 5 147 150 4549 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x147s19Bill_22_147
private theorem rawpay5x147s19Bill_22_151 : ∀ u : Fin 2, Calc.Quick.Verify 22 5 (151+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 22 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 22 (151+u.val)) 4549 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 22 5 151 2 4549 (by decide +kernel)
private theorem pay5x147s19Bill_22_151 : Window 22 22 5 151 152 4549 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x147s19Bill_22_151
private theorem rawpay5x147s19Bill_23_147 : ∀ u : Fin 4, Calc.Quick.Verify 23 5 (147+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 23 (147+u.val)) ((fun s j => 158+(15*s+7*j)/10) 23 (147+u.val)) 4549 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 23 5 147 4 4549 (by decide +kernel)
private theorem pay5x147s19Bill_23_147 : Window 23 23 5 147 150 4549 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x147s19Bill_23_147
private theorem rawpay5x147s19Bill_23_151 : ∀ u : Fin 2, Calc.Quick.Verify 23 5 (151+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 23 (151+u.val)) ((fun s j => 158+(15*s+7*j)/10) 23 (151+u.val)) 4549 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 23 5 151 2 4549 (by decide +kernel)
private theorem pay5x147s19Bill_23_151 : Window 23 23 5 151 152 4549 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x147s19Bill_23_151
private theorem pay5x147s19Bill : Window 19 23 5 147 152 4549 :=
  (windowS (windowS (windowJ pay5x147s19Bill_19_147 pay5x147s19Bill_19_151) (windowJ pay5x147s19Bill_20_147 pay5x147s19Bill_20_151)) (windowS (windowJ pay5x147s19Bill_21_147 pay5x147s19Bill_21_151) (windowS (windowJ pay5x147s19Bill_22_147 pay5x147s19Bill_22_151) (windowJ pay5x147s19Bill_23_147 pay5x147s19Bill_23_151))))
private theorem coeffpay5x147s19L151 : Dual 19 147 5 4549 151 176 152 43466 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s19L151 : Against 19 147 5 4549 152 151 176 70 :=
  single_box (by decide) coeffpay5x147s19L151
private theorem coeffpay5x147s19L177 : Dual 19 147 5 4549 177 191 152 43466 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s19L177 : Against 19 147 5 4549 152 177 191 70 :=
  single_box (by decide) coeffpay5x147s19L177
private theorem coeffpay5x147s19L192 : Dual 19 147 5 4549 192 200 152 43466 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s19L192 : Against 19 147 5 4549 152 192 200 70 :=
  single_box (by decide) coeffpay5x147s19L192
private theorem coeffpay5x147s19L201 : Dual 19 147 5 4549 201 206 152 43466 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s19L201 : Against 19 147 5 4549 152 201 206 70 :=
  single_box (by decide) coeffpay5x147s19L201
private theorem coeffpay5x147s19L207 : Dual 19 147 5 4549 207 210 152 43466 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s19L207 : Against 19 147 5 4549 152 207 210 70 :=
  single_box (by decide) coeffpay5x147s19L207
private theorem coeffpay5x147s19L211 : Dual 19 147 5 4549 211 214 152 43466 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s19L211 : Against 19 147 5 4549 152 211 214 70 :=
  single_box (by decide) coeffpay5x147s19L211
private theorem coeffpay5x147s19L215 : Dual 19 147 5 4549 215 216 152 43466 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s19L215 : Against 19 147 5 4549 152 215 216 70 :=
  single_box (by decide) coeffpay5x147s19L215
private theorem pay5x147s19 : Done 19 23 5 147 152 70 :=
  through (d:=64) pay5x147s19Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x147s19L151 (glue_i pay5x147s19L177 pay5x147s19L192)) (glue_i (glue_i pay5x147s19L201 pay5x147s19L207) (glue_i pay5x147s19L211 pay5x147s19L215))) (by decide)
private theorem rawpay5x153s19Bill_19_153 : ∀ u : Fin 4, Calc.Quick.Verify 19 5 (153+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 19 (153+u.val)) ((fun s j => 158+(15*s+7*j)/10) 19 (153+u.val)) 4464 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 19 5 153 4 4464 (by decide +kernel)
private theorem pay5x153s19Bill_19_153 : Window 19 19 5 153 156 4464 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x153s19Bill_19_153
private theorem rawpay5x153s19Bill_19_157 : ∀ u : Fin 4, Calc.Quick.Verify 19 5 (157+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 19 (157+u.val)) ((fun s j => 158+(15*s+7*j)/10) 19 (157+u.val)) 4464 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 19 5 157 4 4464 (by decide +kernel)
private theorem pay5x153s19Bill_19_157 : Window 19 19 5 157 160 4464 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x153s19Bill_19_157
private theorem rawpay5x153s19Bill_19_161 : ∀ u : Fin 1, Calc.Quick.Verify 19 5 (161+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 19 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 19 (161+u.val)) 4464 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 19 5 161 1 4464 (by decide +kernel)
private theorem pay5x153s19Bill_19_161 : Window 19 19 5 161 161 4464 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x153s19Bill_19_161
private theorem rawpay5x153s19Bill_20_153 : ∀ u : Fin 4, Calc.Quick.Verify 20 5 (153+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 20 (153+u.val)) ((fun s j => 158+(15*s+7*j)/10) 20 (153+u.val)) 4464 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 20 5 153 4 4464 (by decide +kernel)
private theorem pay5x153s19Bill_20_153 : Window 20 20 5 153 156 4464 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x153s19Bill_20_153
private theorem rawpay5x153s19Bill_20_157 : ∀ u : Fin 4, Calc.Quick.Verify 20 5 (157+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 20 (157+u.val)) ((fun s j => 158+(15*s+7*j)/10) 20 (157+u.val)) 4464 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 20 5 157 4 4464 (by decide +kernel)
private theorem pay5x153s19Bill_20_157 : Window 20 20 5 157 160 4464 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x153s19Bill_20_157
private theorem rawpay5x153s19Bill_20_161 : ∀ u : Fin 1, Calc.Quick.Verify 20 5 (161+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 20 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 20 (161+u.val)) 4464 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 20 5 161 1 4464 (by decide +kernel)
private theorem pay5x153s19Bill_20_161 : Window 20 20 5 161 161 4464 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x153s19Bill_20_161
private theorem rawpay5x153s19Bill_21_153 : ∀ u : Fin 4, Calc.Quick.Verify 21 5 (153+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 21 (153+u.val)) ((fun s j => 158+(15*s+7*j)/10) 21 (153+u.val)) 4464 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 21 5 153 4 4464 (by decide +kernel)
private theorem pay5x153s19Bill_21_153 : Window 21 21 5 153 156 4464 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x153s19Bill_21_153
private theorem rawpay5x153s19Bill_21_157 : ∀ u : Fin 4, Calc.Quick.Verify 21 5 (157+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 21 (157+u.val)) ((fun s j => 158+(15*s+7*j)/10) 21 (157+u.val)) 4464 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 21 5 157 4 4464 (by decide +kernel)
private theorem pay5x153s19Bill_21_157 : Window 21 21 5 157 160 4464 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x153s19Bill_21_157
private theorem rawpay5x153s19Bill_21_161 : ∀ u : Fin 1, Calc.Quick.Verify 21 5 (161+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 21 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 21 (161+u.val)) 4464 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 21 5 161 1 4464 (by decide +kernel)
private theorem pay5x153s19Bill_21_161 : Window 21 21 5 161 161 4464 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x153s19Bill_21_161
private theorem rawpay5x153s19Bill_22_153 : ∀ u : Fin 4, Calc.Quick.Verify 22 5 (153+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 22 (153+u.val)) ((fun s j => 158+(15*s+7*j)/10) 22 (153+u.val)) 4464 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 22 5 153 4 4464 (by decide +kernel)
private theorem pay5x153s19Bill_22_153 : Window 22 22 5 153 156 4464 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x153s19Bill_22_153
private theorem rawpay5x153s19Bill_22_157 : ∀ u : Fin 4, Calc.Quick.Verify 22 5 (157+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 22 (157+u.val)) ((fun s j => 158+(15*s+7*j)/10) 22 (157+u.val)) 4464 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 22 5 157 4 4464 (by decide +kernel)
private theorem pay5x153s19Bill_22_157 : Window 22 22 5 157 160 4464 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x153s19Bill_22_157
private theorem rawpay5x153s19Bill_22_161 : ∀ u : Fin 1, Calc.Quick.Verify 22 5 (161+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 22 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 22 (161+u.val)) 4464 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 22 5 161 1 4464 (by decide +kernel)
private theorem pay5x153s19Bill_22_161 : Window 22 22 5 161 161 4464 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x153s19Bill_22_161
private theorem rawpay5x153s19Bill_23_153 : ∀ u : Fin 4, Calc.Quick.Verify 23 5 (153+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 23 (153+u.val)) ((fun s j => 158+(15*s+7*j)/10) 23 (153+u.val)) 4464 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 23 5 153 4 4464 (by decide +kernel)
private theorem pay5x153s19Bill_23_153 : Window 23 23 5 153 156 4464 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x153s19Bill_23_153
private theorem rawpay5x153s19Bill_23_157 : ∀ u : Fin 4, Calc.Quick.Verify 23 5 (157+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 23 (157+u.val)) ((fun s j => 158+(15*s+7*j)/10) 23 (157+u.val)) 4464 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 23 5 157 4 4464 (by decide +kernel)
private theorem pay5x153s19Bill_23_157 : Window 23 23 5 157 160 4464 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x153s19Bill_23_157
private theorem rawpay5x153s19Bill_23_161 : ∀ u : Fin 1, Calc.Quick.Verify 23 5 (161+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 23 (161+u.val)) ((fun s j => 158+(15*s+7*j)/10) 23 (161+u.val)) 4464 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 23 5 161 1 4464 (by decide +kernel)
private theorem pay5x153s19Bill_23_161 : Window 23 23 5 161 161 4464 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x153s19Bill_23_161
private theorem pay5x153s19Bill : Window 19 23 5 153 161 4464 :=
  (windowS (windowS (windowJ pay5x153s19Bill_19_153 (windowJ pay5x153s19Bill_19_157 pay5x153s19Bill_19_161)) (windowJ pay5x153s19Bill_20_153 (windowJ pay5x153s19Bill_20_157 pay5x153s19Bill_20_161))) (windowS (windowJ pay5x153s19Bill_21_153 (windowJ pay5x153s19Bill_21_157 pay5x153s19Bill_21_161)) (windowS (windowJ pay5x153s19Bill_22_153 (windowJ pay5x153s19Bill_22_157 pay5x153s19Bill_22_161)) (windowJ pay5x153s19Bill_23_153 (windowJ pay5x153s19Bill_23_157 pay5x153s19Bill_23_161)))))
private theorem coeffpay5x153s19L157 : Dual 19 153 5 4464 157 183 161 49046 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s19L157 : Against 19 153 5 4464 161 157 183 70 :=
  single_box (by decide) coeffpay5x153s19L157
private theorem coeffpay5x153s19L184 : Dual 19 153 5 4464 184 197 161 49046 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s19L184 : Against 19 153 5 4464 161 184 197 70 :=
  single_box (by decide) coeffpay5x153s19L184
private theorem coeffpay5x153s19L198 : Dual 19 153 5 4464 198 206 161 49046 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s19L198 : Against 19 153 5 4464 161 198 206 70 :=
  single_box (by decide) coeffpay5x153s19L198
private theorem coeffpay5x153s19L207 : Dual 19 153 5 4464 207 213 161 49046 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s19L207 : Against 19 153 5 4464 161 207 213 70 :=
  single_box (by decide) coeffpay5x153s19L207
private theorem coeffpay5x153s19L214 : Dual 19 153 5 4464 214 220 161 49046 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s19L214 : Against 19 153 5 4464 161 214 220 70 :=
  single_box (by decide) coeffpay5x153s19L214
private theorem coeffpay5x153s19L221 : Dual 19 153 5 4464 221 223 161 49046 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s19L221 : Against 19 153 5 4464 161 221 223 70 :=
  single_box (by decide) coeffpay5x153s19L221
private theorem pay5x153s19 : Done 19 23 5 153 161 70 :=
  through (d:=62) pay5x153s19Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x153s19L157 (glue_i pay5x153s19L184 pay5x153s19L198)) (glue_i pay5x153s19L207 (glue_i pay5x153s19L214 pay5x153s19L221))) (by decide)
private theorem rawpay5x162s19Bill_19_162 : ∀ u : Fin 4, Calc.Quick.Verify 19 5 (162+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 19 (162+u.val)) ((fun s j => 153+(15*s+7*j)/10) 19 (162+u.val)) 4429 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 19 5 162 4 4429 (by decide +kernel)
private theorem pay5x162s19Bill_19_162 : Window 19 19 5 162 165 4429 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s19Bill_19_162
private theorem rawpay5x162s19Bill_19_166 : ∀ u : Fin 4, Calc.Quick.Verify 19 5 (166+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 19 (166+u.val)) ((fun s j => 153+(15*s+7*j)/10) 19 (166+u.val)) 4429 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 19 5 166 4 4429 (by decide +kernel)
private theorem pay5x162s19Bill_19_166 : Window 19 19 5 166 169 4429 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s19Bill_19_166
private theorem rawpay5x162s19Bill_19_170 : ∀ u : Fin 1, Calc.Quick.Verify 19 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 19 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 19 (170+u.val)) 4429 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 19 5 170 1 4429 (by decide +kernel)
private theorem pay5x162s19Bill_19_170 : Window 19 19 5 170 170 4429 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s19Bill_19_170
private theorem rawpay5x162s19Bill_20_162 : ∀ u : Fin 4, Calc.Quick.Verify 20 5 (162+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 20 (162+u.val)) ((fun s j => 153+(15*s+7*j)/10) 20 (162+u.val)) 4429 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 20 5 162 4 4429 (by decide +kernel)
private theorem pay5x162s19Bill_20_162 : Window 20 20 5 162 165 4429 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s19Bill_20_162
private theorem rawpay5x162s19Bill_20_166 : ∀ u : Fin 4, Calc.Quick.Verify 20 5 (166+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 20 (166+u.val)) ((fun s j => 153+(15*s+7*j)/10) 20 (166+u.val)) 4429 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 20 5 166 4 4429 (by decide +kernel)
private theorem pay5x162s19Bill_20_166 : Window 20 20 5 166 169 4429 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s19Bill_20_166
private theorem rawpay5x162s19Bill_20_170 : ∀ u : Fin 1, Calc.Quick.Verify 20 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 20 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 20 (170+u.val)) 4429 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 20 5 170 1 4429 (by decide +kernel)
private theorem pay5x162s19Bill_20_170 : Window 20 20 5 170 170 4429 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s19Bill_20_170
private theorem rawpay5x162s19Bill_21_162 : ∀ u : Fin 4, Calc.Quick.Verify 21 5 (162+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 21 (162+u.val)) ((fun s j => 153+(15*s+7*j)/10) 21 (162+u.val)) 4429 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 21 5 162 4 4429 (by decide +kernel)
private theorem pay5x162s19Bill_21_162 : Window 21 21 5 162 165 4429 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s19Bill_21_162
private theorem rawpay5x162s19Bill_21_166 : ∀ u : Fin 4, Calc.Quick.Verify 21 5 (166+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 21 (166+u.val)) ((fun s j => 153+(15*s+7*j)/10) 21 (166+u.val)) 4429 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 21 5 166 4 4429 (by decide +kernel)
private theorem pay5x162s19Bill_21_166 : Window 21 21 5 166 169 4429 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s19Bill_21_166
private theorem rawpay5x162s19Bill_21_170 : ∀ u : Fin 1, Calc.Quick.Verify 21 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 21 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 21 (170+u.val)) 4429 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 21 5 170 1 4429 (by decide +kernel)
private theorem pay5x162s19Bill_21_170 : Window 21 21 5 170 170 4429 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s19Bill_21_170
private theorem rawpay5x162s19Bill_22_162 : ∀ u : Fin 4, Calc.Quick.Verify 22 5 (162+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 22 (162+u.val)) ((fun s j => 153+(15*s+7*j)/10) 22 (162+u.val)) 4429 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 22 5 162 4 4429 (by decide +kernel)
private theorem pay5x162s19Bill_22_162 : Window 22 22 5 162 165 4429 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s19Bill_22_162
private theorem rawpay5x162s19Bill_22_166 : ∀ u : Fin 4, Calc.Quick.Verify 22 5 (166+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 22 (166+u.val)) ((fun s j => 153+(15*s+7*j)/10) 22 (166+u.val)) 4429 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 22 5 166 4 4429 (by decide +kernel)
private theorem pay5x162s19Bill_22_166 : Window 22 22 5 166 169 4429 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s19Bill_22_166
private theorem rawpay5x162s19Bill_22_170 : ∀ u : Fin 1, Calc.Quick.Verify 22 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 22 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 22 (170+u.val)) 4429 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 22 5 170 1 4429 (by decide +kernel)
private theorem pay5x162s19Bill_22_170 : Window 22 22 5 170 170 4429 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s19Bill_22_170
private theorem rawpay5x162s19Bill_23_162 : ∀ u : Fin 4, Calc.Quick.Verify 23 5 (162+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 23 (162+u.val)) ((fun s j => 153+(15*s+7*j)/10) 23 (162+u.val)) 4429 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 23 5 162 4 4429 (by decide +kernel)
private theorem pay5x162s19Bill_23_162 : Window 23 23 5 162 165 4429 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s19Bill_23_162
private theorem rawpay5x162s19Bill_23_166 : ∀ u : Fin 4, Calc.Quick.Verify 23 5 (166+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 23 (166+u.val)) ((fun s j => 153+(15*s+7*j)/10) 23 (166+u.val)) 4429 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 23 5 166 4 4429 (by decide +kernel)
private theorem pay5x162s19Bill_23_166 : Window 23 23 5 166 169 4429 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s19Bill_23_166
private theorem rawpay5x162s19Bill_23_170 : ∀ u : Fin 1, Calc.Quick.Verify 23 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 23 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 23 (170+u.val)) 4429 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 23 5 170 1 4429 (by decide +kernel)
private theorem pay5x162s19Bill_23_170 : Window 23 23 5 170 170 4429 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s19Bill_23_170
private theorem pay5x162s19Bill : Window 19 23 5 162 170 4429 :=
  (windowS (windowS (windowJ pay5x162s19Bill_19_162 (windowJ pay5x162s19Bill_19_166 pay5x162s19Bill_19_170)) (windowJ pay5x162s19Bill_20_162 (windowJ pay5x162s19Bill_20_166 pay5x162s19Bill_20_170))) (windowS (windowJ pay5x162s19Bill_21_162 (windowJ pay5x162s19Bill_21_166 pay5x162s19Bill_21_170)) (windowS (windowJ pay5x162s19Bill_22_162 (windowJ pay5x162s19Bill_22_166 pay5x162s19Bill_22_170)) (windowJ pay5x162s19Bill_23_162 (windowJ pay5x162s19Bill_23_166 pay5x162s19Bill_23_170)))))
private theorem coeffpay5x162s19L166 : Dual 19 162 5 4429 166 190 170 58852 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x162s19L166 : Against 19 162 5 4429 170 166 190 70 :=
  single_box (by decide) coeffpay5x162s19L166
private theorem coeffpay5x162s19L191 : Dual 19 162 5 4429 191 203 170 58852 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x162s19L191 : Against 19 162 5 4429 170 191 203 70 :=
  single_box (by decide) coeffpay5x162s19L191
private theorem coeffpay5x162s19L204 : Dual 19 162 5 4429 204 210 170 58852 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x162s19L204 : Against 19 162 5 4429 170 204 210 70 :=
  single_box (by decide) coeffpay5x162s19L204
private theorem coeffpay5x162s19L211 : Dual 19 162 5 4429 211 215 170 58852 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x162s19L211 : Against 19 162 5 4429 170 211 215 70 :=
  single_box (by decide) coeffpay5x162s19L211
private theorem coeffpay5x162s19L216 : Dual 19 162 5 4429 216 220 170 58852 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x162s19L216 : Against 19 162 5 4429 170 216 220 70 :=
  single_box (by decide) coeffpay5x162s19L216
private theorem coeffpay5x162s19L221 : Dual 19 162 5 4429 221 226 170 58852 24 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x162s19L221 : Against 19 162 5 4429 170 221 226 70 :=
  single_box (by decide) coeffpay5x162s19L221
private theorem coeffpay5x162s19L227 : Dual 19 162 5 4429 227 228 170 58852 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x162s19L227 : Against 19 162 5 4429 170 227 228 70 :=
  single_box (by decide) coeffpay5x162s19L227
private theorem pay5x162s19 : Done 19 23 5 162 170 70 :=
  through (d:=58) pay5x162s19Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x162s19L166 (glue_i pay5x162s19L191 pay5x162s19L204)) (glue_i (glue_i pay5x162s19L211 pay5x162s19L216) (glue_i pay5x162s19L221 pay5x162s19L227))) (by decide)
private theorem coeffpay5x171s19L175 : Dual 19 171 5 4368 175 199 179 70716 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x171s19L175 : Against 19 171 5 4368 179 175 199 70 :=
  single_box (by decide) coeffpay5x171s19L175
private theorem coeffpay5x171s19L200 : Dual 19 171 5 4368 200 211 179 70716 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x171s19L200 : Against 19 171 5 4368 179 200 211 70 :=
  single_box (by decide) coeffpay5x171s19L200
private theorem coeffpay5x171s19L212 : Dual 19 171 5 4368 212 219 179 70716 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x171s19L212 : Against 19 171 5 4368 179 212 219 70 :=
  single_box (by decide) coeffpay5x171s19L212
private theorem coeffpay5x171s19L220 : Dual 19 171 5 4368 220 226 179 70716 24 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x171s19L220 : Against 19 171 5 4368 179 220 226 70 :=
  single_box (by decide) coeffpay5x171s19L220
private theorem coeffpay5x171s19L227 : Dual 19 171 5 4368 227 229 179 70716 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x171s19L227 : Against 19 171 5 4368 179 227 229 70 :=
  single_box (by decide) coeffpay5x171s19L227
private theorem pay5x171s19 : Done 19 23 5 171 179 70 :=
  through (d:=50) wBackBandB3 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x171s19L175 pay5x171s19L200) (glue_i pay5x171s19L212 (glue_i pay5x171s19L220 pay5x171s19L227))) (by decide)
private theorem rawpay5x180s19Bill_19_180 : ∀ u : Fin 2, Calc.Quick.Verify 19 5 (180+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 19 (180+u.val)) ((fun s j => 153+(15*s+7*j)/10) 19 (180+u.val)) 4204 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 19 5 180 2 4204 (by decide +kernel)
private theorem pay5x180s19Bill_19_180 : Window 19 19 5 180 181 4204 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x180s19Bill_19_180
private theorem rawpay5x180s19Bill_20_180 : ∀ u : Fin 2, Calc.Quick.Verify 20 5 (180+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 20 (180+u.val)) ((fun s j => 153+(15*s+7*j)/10) 20 (180+u.val)) 4204 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 20 5 180 2 4204 (by decide +kernel)
private theorem pay5x180s19Bill_20_180 : Window 20 20 5 180 181 4204 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x180s19Bill_20_180
private theorem rawpay5x180s19Bill_21_180 : ∀ u : Fin 2, Calc.Quick.Verify 21 5 (180+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 21 (180+u.val)) ((fun s j => 153+(15*s+7*j)/10) 21 (180+u.val)) 4204 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 21 5 180 2 4204 (by decide +kernel)
private theorem pay5x180s19Bill_21_180 : Window 21 21 5 180 181 4204 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x180s19Bill_21_180
private theorem rawpay5x180s19Bill_22_180 : ∀ u : Fin 2, Calc.Quick.Verify 22 5 (180+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 22 (180+u.val)) ((fun s j => 153+(15*s+7*j)/10) 22 (180+u.val)) 4204 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 22 5 180 2 4204 (by decide +kernel)
private theorem pay5x180s19Bill_22_180 : Window 22 22 5 180 181 4204 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x180s19Bill_22_180
private theorem rawpay5x180s19Bill_23_180 : ∀ u : Fin 2, Calc.Quick.Verify 23 5 (180+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 23 (180+u.val)) ((fun s j => 153+(15*s+7*j)/10) 23 (180+u.val)) 4204 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 23 5 180 2 4204 (by decide +kernel)
private theorem pay5x180s19Bill_23_180 : Window 23 23 5 180 181 4204 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x180s19Bill_23_180
private theorem pay5x180s19Bill : Window 19 23 5 180 181 4204 :=
  (windowS (windowS pay5x180s19Bill_19_180 pay5x180s19Bill_20_180) (windowS pay5x180s19Bill_21_180 (windowS pay5x180s19Bill_22_180 pay5x180s19Bill_23_180)))
private theorem coeffpay5x180s19L184 : Dual 19 180 5 4204 184 197 181 85098 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x180s19L184 : Against 19 180 5 4204 181 184 197 70 :=
  single_box (by decide) coeffpay5x180s19L184
private theorem pay5x180s19 : Done 19 23 5 180 181 70 :=
  through (d:=16) pay5x180s19Bill (by decide) (by decide) (by decide) (by decide)
    pay5x180s19L184 (by decide)
theorem paid5from19 : Done 19 23 5 138 181 70 :=
  (glue_j (glue_j pay5x138s19 (glue_j pay5x141s19 pay5x147s19)) (glue_j (glue_j pay5x153s19 pay5x162s19) (glue_j pay5x171s19 pay5x180s19)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
