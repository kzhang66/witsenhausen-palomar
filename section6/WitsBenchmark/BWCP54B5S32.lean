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
private theorem coeffpay5x138s32L142 : Dual 32 138 5 4883 142 166 140 70744 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x138s32L142 : Against 32 138 5 4883 140 142 166 70 :=
  single_box (by decide) coeffpay5x138s32L142
private theorem pay5x138s32 : Done 32 39 5 138 140 70 :=
  through (d:=26) wBackBandB1 (by decide) (by decide) (by decide) (by decide)
    pay5x138s32L142 (by decide)
private theorem coeffpay5x141s32L145 : Dual 32 141 5 4683 145 174 149 75766 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s32L145 : Against 32 141 5 4683 149 145 174 70 :=
  single_box (by decide) coeffpay5x141s32L145
private theorem coeffpay5x141s32L175 : Dual 32 141 5 4683 175 192 149 75766 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s32L175 : Against 32 141 5 4683 149 175 192 70 :=
  single_box (by decide) coeffpay5x141s32L175
private theorem coeffpay5x141s32L193 : Dual 32 141 5 4683 193 202 149 75766 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s32L193 : Against 32 141 5 4683 149 193 202 70 :=
  single_box (by decide) coeffpay5x141s32L193
private theorem coeffpay5x141s32L203 : Dual 32 141 5 4683 203 206 149 75766 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s32L203 : Against 32 141 5 4683 149 203 206 70 :=
  single_box (by decide) coeffpay5x141s32L203
private theorem pay5x141s32 : Done 32 39 5 141 149 70 :=
  through (d:=57) wBackBandB2 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x141s32L145 pay5x141s32L175) (glue_i pay5x141s32L193 pay5x141s32L203)) (by decide)
private theorem coeffpay5x150s32L154 : Dual 32 150 5 4683 154 182 152 93161 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x150s32L154 : Against 32 150 5 4683 152 154 182 70 :=
  single_box (by decide) coeffpay5x150s32L154
private theorem coeffpay5x150s32L183 : Dual 32 150 5 4683 183 198 152 93161 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x150s32L183 : Against 32 150 5 4683 152 183 198 70 :=
  single_box (by decide) coeffpay5x150s32L183
private theorem coeffpay5x150s32L199 : Dual 32 150 5 4683 199 207 152 93161 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x150s32L199 : Against 32 150 5 4683 152 199 207 70 :=
  single_box (by decide) coeffpay5x150s32L199
private theorem coeffpay5x150s32L208 : Dual 32 150 5 4683 208 212 152 93161 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x150s32L208 : Against 32 150 5 4683 152 208 212 70 :=
  single_box (by decide) coeffpay5x150s32L208
private theorem coeffpay5x150s32L213 : Dual 32 150 5 4683 213 215 152 93161 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x150s32L213 : Against 32 150 5 4683 152 213 215 70 :=
  single_box (by decide) coeffpay5x150s32L213
private theorem coeffpay5x150s32L216 : Dual 32 150 5 4683 216 216 152 93161 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x150s32L216 : Against 32 150 5 4683 152 216 216 70 :=
  single_box (by decide) coeffpay5x150s32L216
private theorem pay5x150s32 : Done 32 39 5 150 152 70 :=
  through (d:=64) wBackBandB2 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x150s32L154 (glue_i pay5x150s32L183 pay5x150s32L199)) (glue_i pay5x150s32L208 (glue_i pay5x150s32L213 pay5x150s32L216))) (by decide)
private theorem rawpay5x153s32Bill_32_153 : ∀ u : Fin 4, Calc.Quick.Verify 32 5 (153+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 32 (153+u.val)) ((fun s j => 153+(15*s+7*j)/10) 32 (153+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 32 5 153 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_32_153 : Window 32 32 5 153 156 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_32_153
private theorem rawpay5x153s32Bill_32_157 : ∀ u : Fin 4, Calc.Quick.Verify 32 5 (157+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 32 (157+u.val)) ((fun s j => 153+(15*s+7*j)/10) 32 (157+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 32 5 157 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_32_157 : Window 32 32 5 157 160 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_32_157
private theorem rawpay5x153s32Bill_32_161 : ∀ u : Fin 1, Calc.Quick.Verify 32 5 (161+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 32 (161+u.val)) ((fun s j => 153+(15*s+7*j)/10) 32 (161+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 32 5 161 1 4579 (by decide +kernel)
private theorem pay5x153s32Bill_32_161 : Window 32 32 5 161 161 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_32_161
private theorem rawpay5x153s32Bill_33_153 : ∀ u : Fin 4, Calc.Quick.Verify 33 5 (153+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 33 (153+u.val)) ((fun s j => 153+(15*s+7*j)/10) 33 (153+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 33 5 153 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_33_153 : Window 33 33 5 153 156 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_33_153
private theorem rawpay5x153s32Bill_33_157 : ∀ u : Fin 4, Calc.Quick.Verify 33 5 (157+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 33 (157+u.val)) ((fun s j => 153+(15*s+7*j)/10) 33 (157+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 33 5 157 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_33_157 : Window 33 33 5 157 160 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_33_157
private theorem rawpay5x153s32Bill_33_161 : ∀ u : Fin 1, Calc.Quick.Verify 33 5 (161+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 33 (161+u.val)) ((fun s j => 153+(15*s+7*j)/10) 33 (161+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 33 5 161 1 4579 (by decide +kernel)
private theorem pay5x153s32Bill_33_161 : Window 33 33 5 161 161 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_33_161
private theorem rawpay5x153s32Bill_34_153 : ∀ u : Fin 4, Calc.Quick.Verify 34 5 (153+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 34 (153+u.val)) ((fun s j => 153+(15*s+7*j)/10) 34 (153+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 34 5 153 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_34_153 : Window 34 34 5 153 156 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_34_153
private theorem rawpay5x153s32Bill_34_157 : ∀ u : Fin 4, Calc.Quick.Verify 34 5 (157+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 34 (157+u.val)) ((fun s j => 153+(15*s+7*j)/10) 34 (157+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 34 5 157 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_34_157 : Window 34 34 5 157 160 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_34_157
private theorem rawpay5x153s32Bill_34_161 : ∀ u : Fin 1, Calc.Quick.Verify 34 5 (161+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 34 (161+u.val)) ((fun s j => 153+(15*s+7*j)/10) 34 (161+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 34 5 161 1 4579 (by decide +kernel)
private theorem pay5x153s32Bill_34_161 : Window 34 34 5 161 161 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_34_161
private theorem rawpay5x153s32Bill_35_153 : ∀ u : Fin 4, Calc.Quick.Verify 35 5 (153+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 35 (153+u.val)) ((fun s j => 153+(15*s+7*j)/10) 35 (153+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 35 5 153 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_35_153 : Window 35 35 5 153 156 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_35_153
private theorem rawpay5x153s32Bill_35_157 : ∀ u : Fin 4, Calc.Quick.Verify 35 5 (157+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 35 (157+u.val)) ((fun s j => 153+(15*s+7*j)/10) 35 (157+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 35 5 157 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_35_157 : Window 35 35 5 157 160 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_35_157
private theorem rawpay5x153s32Bill_35_161 : ∀ u : Fin 1, Calc.Quick.Verify 35 5 (161+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 35 (161+u.val)) ((fun s j => 153+(15*s+7*j)/10) 35 (161+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 35 5 161 1 4579 (by decide +kernel)
private theorem pay5x153s32Bill_35_161 : Window 35 35 5 161 161 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_35_161
private theorem rawpay5x153s32Bill_36_153 : ∀ u : Fin 4, Calc.Quick.Verify 36 5 (153+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 36 (153+u.val)) ((fun s j => 153+(15*s+7*j)/10) 36 (153+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 36 5 153 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_36_153 : Window 36 36 5 153 156 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_36_153
private theorem rawpay5x153s32Bill_36_157 : ∀ u : Fin 4, Calc.Quick.Verify 36 5 (157+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 36 (157+u.val)) ((fun s j => 153+(15*s+7*j)/10) 36 (157+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 36 5 157 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_36_157 : Window 36 36 5 157 160 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_36_157
private theorem rawpay5x153s32Bill_36_161 : ∀ u : Fin 1, Calc.Quick.Verify 36 5 (161+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 36 (161+u.val)) ((fun s j => 153+(15*s+7*j)/10) 36 (161+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 36 5 161 1 4579 (by decide +kernel)
private theorem pay5x153s32Bill_36_161 : Window 36 36 5 161 161 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_36_161
private theorem rawpay5x153s32Bill_37_153 : ∀ u : Fin 4, Calc.Quick.Verify 37 5 (153+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 37 (153+u.val)) ((fun s j => 153+(15*s+7*j)/10) 37 (153+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 37 5 153 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_37_153 : Window 37 37 5 153 156 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_37_153
private theorem rawpay5x153s32Bill_37_157 : ∀ u : Fin 4, Calc.Quick.Verify 37 5 (157+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 37 (157+u.val)) ((fun s j => 153+(15*s+7*j)/10) 37 (157+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 37 5 157 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_37_157 : Window 37 37 5 157 160 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_37_157
private theorem rawpay5x153s32Bill_37_161 : ∀ u : Fin 1, Calc.Quick.Verify 37 5 (161+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 37 (161+u.val)) ((fun s j => 153+(15*s+7*j)/10) 37 (161+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 37 5 161 1 4579 (by decide +kernel)
private theorem pay5x153s32Bill_37_161 : Window 37 37 5 161 161 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_37_161
private theorem rawpay5x153s32Bill_38_153 : ∀ u : Fin 4, Calc.Quick.Verify 38 5 (153+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 38 (153+u.val)) ((fun s j => 153+(15*s+7*j)/10) 38 (153+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 38 5 153 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_38_153 : Window 38 38 5 153 156 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_38_153
private theorem rawpay5x153s32Bill_38_157 : ∀ u : Fin 4, Calc.Quick.Verify 38 5 (157+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 38 (157+u.val)) ((fun s j => 153+(15*s+7*j)/10) 38 (157+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 38 5 157 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_38_157 : Window 38 38 5 157 160 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_38_157
private theorem rawpay5x153s32Bill_38_161 : ∀ u : Fin 1, Calc.Quick.Verify 38 5 (161+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 38 (161+u.val)) ((fun s j => 153+(15*s+7*j)/10) 38 (161+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 38 5 161 1 4579 (by decide +kernel)
private theorem pay5x153s32Bill_38_161 : Window 38 38 5 161 161 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_38_161
private theorem rawpay5x153s32Bill_39_153 : ∀ u : Fin 4, Calc.Quick.Verify 39 5 (153+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 39 (153+u.val)) ((fun s j => 153+(15*s+7*j)/10) 39 (153+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 39 5 153 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_39_153 : Window 39 39 5 153 156 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_39_153
private theorem rawpay5x153s32Bill_39_157 : ∀ u : Fin 4, Calc.Quick.Verify 39 5 (157+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 39 (157+u.val)) ((fun s j => 153+(15*s+7*j)/10) 39 (157+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 39 5 157 4 4579 (by decide +kernel)
private theorem pay5x153s32Bill_39_157 : Window 39 39 5 157 160 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_39_157
private theorem rawpay5x153s32Bill_39_161 : ∀ u : Fin 1, Calc.Quick.Verify 39 5 (161+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 39 (161+u.val)) ((fun s j => 153+(15*s+7*j)/10) 39 (161+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 39 5 161 1 4579 (by decide +kernel)
private theorem pay5x153s32Bill_39_161 : Window 39 39 5 161 161 4579 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x153s32Bill_39_161
private theorem pay5x153s32Bill : Window 32 39 5 153 161 4579 :=
  (windowS (windowS (windowS (windowJ pay5x153s32Bill_32_153 (windowJ pay5x153s32Bill_32_157 pay5x153s32Bill_32_161)) (windowJ pay5x153s32Bill_33_153 (windowJ pay5x153s32Bill_33_157 pay5x153s32Bill_33_161))) (windowS (windowJ pay5x153s32Bill_34_153 (windowJ pay5x153s32Bill_34_157 pay5x153s32Bill_34_161)) (windowJ pay5x153s32Bill_35_153 (windowJ pay5x153s32Bill_35_157 pay5x153s32Bill_35_161)))) (windowS (windowS (windowJ pay5x153s32Bill_36_153 (windowJ pay5x153s32Bill_36_157 pay5x153s32Bill_36_161)) (windowJ pay5x153s32Bill_37_153 (windowJ pay5x153s32Bill_37_157 pay5x153s32Bill_37_161))) (windowS (windowJ pay5x153s32Bill_38_153 (windowJ pay5x153s32Bill_38_157 pay5x153s32Bill_38_161)) (windowJ pay5x153s32Bill_39_153 (windowJ pay5x153s32Bill_39_157 pay5x153s32Bill_39_161)))))
private theorem coeffpay5x153s32L157 : Dual 32 153 5 4579 157 186 161 99839 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s32L157 : Against 32 153 5 4579 161 157 186 70 :=
  single_box (by decide) coeffpay5x153s32L157
private theorem coeffpay5x153s32L187 : Dual 32 153 5 4579 187 202 161 99839 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s32L187 : Against 32 153 5 4579 161 187 202 70 :=
  single_box (by decide) coeffpay5x153s32L187
private theorem coeffpay5x153s32L203 : Dual 32 153 5 4579 203 211 161 99839 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s32L203 : Against 32 153 5 4579 161 203 211 70 :=
  single_box (by decide) coeffpay5x153s32L203
private theorem coeffpay5x153s32L212 : Dual 32 153 5 4579 212 216 161 99839 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s32L212 : Against 32 153 5 4579 161 212 216 70 :=
  single_box (by decide) coeffpay5x153s32L212
private theorem coeffpay5x153s32L217 : Dual 32 153 5 4579 217 220 161 99839 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s32L217 : Against 32 153 5 4579 161 217 220 70 :=
  single_box (by decide) coeffpay5x153s32L217
private theorem coeffpay5x153s32L221 : Dual 32 153 5 4579 221 223 161 99839 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s32L221 : Against 32 153 5 4579 161 221 223 70 :=
  single_box (by decide) coeffpay5x153s32L221
private theorem coeffpay5x153s32L224 : Dual 32 153 5 4579 224 226 161 99839 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s32L224 : Against 32 153 5 4579 161 224 226 70 :=
  single_box (by decide) coeffpay5x153s32L224
private theorem coeffpay5x153s32L227 : Dual 32 153 5 4579 227 229 161 99839 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s32L227 : Against 32 153 5 4579 161 227 229 70 :=
  single_box (by decide) coeffpay5x153s32L227
private theorem coeffpay5x153s32L230 : Dual 32 153 5 4579 230 234 161 99839 24 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s32L230 : Against 32 153 5 4579 161 230 234 70 :=
  single_box (by decide) coeffpay5x153s32L230
private theorem coeffpay5x153s32L235 : Dual 32 153 5 4579 235 235 161 99839 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s32L235 : Against 32 153 5 4579 161 235 235 70 :=
  single_box (by decide) coeffpay5x153s32L235
private theorem pay5x153s32 : Done 32 39 5 153 161 70 :=
  through (d:=74) pay5x153s32Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay5x153s32L157 pay5x153s32L187) (glue_i pay5x153s32L203 (glue_i pay5x153s32L212 pay5x153s32L217))) (glue_i (glue_i pay5x153s32L221 pay5x153s32L224) (glue_i pay5x153s32L227 (glue_i pay5x153s32L230 pay5x153s32L235)))) (by decide)
private theorem rawpay5x162s32Bill_32_162 : ∀ u : Fin 4, Calc.Quick.Verify 32 5 (162+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 32 (162+u.val)) ((fun s j => 153+(15*s+7*j)/10) 32 (162+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 32 5 162 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_32_162 : Window 32 32 5 162 165 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_32_162
private theorem rawpay5x162s32Bill_32_166 : ∀ u : Fin 4, Calc.Quick.Verify 32 5 (166+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 32 (166+u.val)) ((fun s j => 153+(15*s+7*j)/10) 32 (166+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 32 5 166 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_32_166 : Window 32 32 5 166 169 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_32_166
private theorem rawpay5x162s32Bill_32_170 : ∀ u : Fin 1, Calc.Quick.Verify 32 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 32 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 32 (170+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 32 5 170 1 4448 (by decide +kernel)
private theorem pay5x162s32Bill_32_170 : Window 32 32 5 170 170 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_32_170
private theorem rawpay5x162s32Bill_33_162 : ∀ u : Fin 4, Calc.Quick.Verify 33 5 (162+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 33 (162+u.val)) ((fun s j => 153+(15*s+7*j)/10) 33 (162+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 33 5 162 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_33_162 : Window 33 33 5 162 165 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_33_162
private theorem rawpay5x162s32Bill_33_166 : ∀ u : Fin 4, Calc.Quick.Verify 33 5 (166+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 33 (166+u.val)) ((fun s j => 153+(15*s+7*j)/10) 33 (166+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 33 5 166 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_33_166 : Window 33 33 5 166 169 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_33_166
private theorem rawpay5x162s32Bill_33_170 : ∀ u : Fin 1, Calc.Quick.Verify 33 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 33 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 33 (170+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 33 5 170 1 4448 (by decide +kernel)
private theorem pay5x162s32Bill_33_170 : Window 33 33 5 170 170 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_33_170
private theorem rawpay5x162s32Bill_34_162 : ∀ u : Fin 4, Calc.Quick.Verify 34 5 (162+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 34 (162+u.val)) ((fun s j => 153+(15*s+7*j)/10) 34 (162+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 34 5 162 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_34_162 : Window 34 34 5 162 165 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_34_162
private theorem rawpay5x162s32Bill_34_166 : ∀ u : Fin 4, Calc.Quick.Verify 34 5 (166+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 34 (166+u.val)) ((fun s j => 153+(15*s+7*j)/10) 34 (166+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 34 5 166 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_34_166 : Window 34 34 5 166 169 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_34_166
private theorem rawpay5x162s32Bill_34_170 : ∀ u : Fin 1, Calc.Quick.Verify 34 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 34 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 34 (170+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 34 5 170 1 4448 (by decide +kernel)
private theorem pay5x162s32Bill_34_170 : Window 34 34 5 170 170 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_34_170
private theorem rawpay5x162s32Bill_35_162 : ∀ u : Fin 4, Calc.Quick.Verify 35 5 (162+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 35 (162+u.val)) ((fun s j => 153+(15*s+7*j)/10) 35 (162+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 35 5 162 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_35_162 : Window 35 35 5 162 165 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_35_162
private theorem rawpay5x162s32Bill_35_166 : ∀ u : Fin 4, Calc.Quick.Verify 35 5 (166+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 35 (166+u.val)) ((fun s j => 153+(15*s+7*j)/10) 35 (166+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 35 5 166 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_35_166 : Window 35 35 5 166 169 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_35_166
private theorem rawpay5x162s32Bill_35_170 : ∀ u : Fin 1, Calc.Quick.Verify 35 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 35 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 35 (170+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 35 5 170 1 4448 (by decide +kernel)
private theorem pay5x162s32Bill_35_170 : Window 35 35 5 170 170 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_35_170
private theorem rawpay5x162s32Bill_36_162 : ∀ u : Fin 4, Calc.Quick.Verify 36 5 (162+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 36 (162+u.val)) ((fun s j => 153+(15*s+7*j)/10) 36 (162+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 36 5 162 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_36_162 : Window 36 36 5 162 165 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_36_162
private theorem rawpay5x162s32Bill_36_166 : ∀ u : Fin 4, Calc.Quick.Verify 36 5 (166+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 36 (166+u.val)) ((fun s j => 153+(15*s+7*j)/10) 36 (166+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 36 5 166 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_36_166 : Window 36 36 5 166 169 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_36_166
private theorem rawpay5x162s32Bill_36_170 : ∀ u : Fin 1, Calc.Quick.Verify 36 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 36 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 36 (170+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 36 5 170 1 4448 (by decide +kernel)
private theorem pay5x162s32Bill_36_170 : Window 36 36 5 170 170 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_36_170
private theorem rawpay5x162s32Bill_37_162 : ∀ u : Fin 4, Calc.Quick.Verify 37 5 (162+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 37 (162+u.val)) ((fun s j => 153+(15*s+7*j)/10) 37 (162+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 37 5 162 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_37_162 : Window 37 37 5 162 165 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_37_162
private theorem rawpay5x162s32Bill_37_166 : ∀ u : Fin 4, Calc.Quick.Verify 37 5 (166+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 37 (166+u.val)) ((fun s j => 153+(15*s+7*j)/10) 37 (166+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 37 5 166 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_37_166 : Window 37 37 5 166 169 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_37_166
private theorem rawpay5x162s32Bill_37_170 : ∀ u : Fin 1, Calc.Quick.Verify 37 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 37 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 37 (170+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 37 5 170 1 4448 (by decide +kernel)
private theorem pay5x162s32Bill_37_170 : Window 37 37 5 170 170 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_37_170
private theorem rawpay5x162s32Bill_38_162 : ∀ u : Fin 4, Calc.Quick.Verify 38 5 (162+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 38 (162+u.val)) ((fun s j => 153+(15*s+7*j)/10) 38 (162+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 38 5 162 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_38_162 : Window 38 38 5 162 165 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_38_162
private theorem rawpay5x162s32Bill_38_166 : ∀ u : Fin 4, Calc.Quick.Verify 38 5 (166+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 38 (166+u.val)) ((fun s j => 153+(15*s+7*j)/10) 38 (166+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 38 5 166 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_38_166 : Window 38 38 5 166 169 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_38_166
private theorem rawpay5x162s32Bill_38_170 : ∀ u : Fin 1, Calc.Quick.Verify 38 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 38 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 38 (170+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 38 5 170 1 4448 (by decide +kernel)
private theorem pay5x162s32Bill_38_170 : Window 38 38 5 170 170 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_38_170
private theorem rawpay5x162s32Bill_39_162 : ∀ u : Fin 4, Calc.Quick.Verify 39 5 (162+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 39 (162+u.val)) ((fun s j => 153+(15*s+7*j)/10) 39 (162+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 39 5 162 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_39_162 : Window 39 39 5 162 165 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_39_162
private theorem rawpay5x162s32Bill_39_166 : ∀ u : Fin 4, Calc.Quick.Verify 39 5 (166+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 39 (166+u.val)) ((fun s j => 153+(15*s+7*j)/10) 39 (166+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 39 5 166 4 4448 (by decide +kernel)
private theorem pay5x162s32Bill_39_166 : Window 39 39 5 166 169 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_39_166
private theorem rawpay5x162s32Bill_39_170 : ∀ u : Fin 1, Calc.Quick.Verify 39 5 (170+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 39 (170+u.val)) ((fun s j => 153+(15*s+7*j)/10) 39 (170+u.val)) 4448 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 39 5 170 1 4448 (by decide +kernel)
private theorem pay5x162s32Bill_39_170 : Window 39 39 5 170 170 4448 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x162s32Bill_39_170
private theorem pay5x162s32Bill : Window 32 39 5 162 170 4448 :=
  (windowS (windowS (windowS (windowJ pay5x162s32Bill_32_162 (windowJ pay5x162s32Bill_32_166 pay5x162s32Bill_32_170)) (windowJ pay5x162s32Bill_33_162 (windowJ pay5x162s32Bill_33_166 pay5x162s32Bill_33_170))) (windowS (windowJ pay5x162s32Bill_34_162 (windowJ pay5x162s32Bill_34_166 pay5x162s32Bill_34_170)) (windowJ pay5x162s32Bill_35_162 (windowJ pay5x162s32Bill_35_166 pay5x162s32Bill_35_170)))) (windowS (windowS (windowJ pay5x162s32Bill_36_162 (windowJ pay5x162s32Bill_36_166 pay5x162s32Bill_36_170)) (windowJ pay5x162s32Bill_37_162 (windowJ pay5x162s32Bill_37_166 pay5x162s32Bill_37_170))) (windowS (windowJ pay5x162s32Bill_38_162 (windowJ pay5x162s32Bill_38_166 pay5x162s32Bill_38_170)) (windowJ pay5x162s32Bill_39_162 (windowJ pay5x162s32Bill_39_166 pay5x162s32Bill_39_170)))))
private theorem coeffpay5x162s32L166 : Dual 32 162 5 4448 166 197 170 123009 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x162s32L166 : Against 32 162 5 4448 170 166 197 70 :=
  single_box (by decide) coeffpay5x162s32L166
private theorem coeffpay5x162s32L198 : Dual 32 162 5 4448 198 213 170 123009 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x162s32L198 : Against 32 162 5 4448 170 198 213 70 :=
  single_box (by decide) coeffpay5x162s32L198
private theorem coeffpay5x162s32L214 : Dual 32 162 5 4448 214 223 170 123009 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x162s32L214 : Against 32 162 5 4448 170 214 223 70 :=
  single_box (by decide) coeffpay5x162s32L214
private theorem coeffpay5x162s32L224 : Dual 32 162 5 4448 224 230 170 123009 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x162s32L224 : Against 32 162 5 4448 170 224 230 70 :=
  single_box (by decide) coeffpay5x162s32L224
private theorem pay5x162s32 : Done 32 39 5 162 170 70 :=
  through (d:=60) pay5x162s32Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x162s32L166 pay5x162s32L198) (glue_i pay5x162s32L214 pay5x162s32L224)) (by decide)
private theorem coeffpay5x171s32L175 : Dual 32 171 5 4368 175 206 179 151801 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x171s32L175 : Against 32 171 5 4368 179 175 206 70 :=
  single_box (by decide) coeffpay5x171s32L175
private theorem coeffpay5x171s32L207 : Dual 32 171 5 4368 207 222 179 151801 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x171s32L207 : Against 32 171 5 4368 179 207 222 70 :=
  single_box (by decide) coeffpay5x171s32L207
private theorem coeffpay5x171s32L223 : Dual 32 171 5 4368 223 229 179 151801 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x171s32L223 : Against 32 171 5 4368 179 223 229 70 :=
  single_box (by decide) coeffpay5x171s32L223
private theorem pay5x171s32 : Done 32 39 5 171 179 70 :=
  through (d:=50) wBackBandB3 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay5x171s32L175 (glue_i pay5x171s32L207 pay5x171s32L223)) (by decide)
private theorem rawpay5x180s32Bill_32_180 : ∀ u : Fin 2, Calc.Quick.Verify 32 5 (180+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 32 (180+u.val)) ((fun s j => 153+(15*s+7*j)/10) 32 (180+u.val)) 4201 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 32 5 180 2 4201 (by decide +kernel)
private theorem pay5x180s32Bill_32_180 : Window 32 32 5 180 181 4201 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x180s32Bill_32_180
private theorem rawpay5x180s32Bill_33_180 : ∀ u : Fin 2, Calc.Quick.Verify 33 5 (180+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 33 (180+u.val)) ((fun s j => 153+(15*s+7*j)/10) 33 (180+u.val)) 4201 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 33 5 180 2 4201 (by decide +kernel)
private theorem pay5x180s32Bill_33_180 : Window 33 33 5 180 181 4201 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x180s32Bill_33_180
private theorem rawpay5x180s32Bill_34_180 : ∀ u : Fin 2, Calc.Quick.Verify 34 5 (180+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 34 (180+u.val)) ((fun s j => 153+(15*s+7*j)/10) 34 (180+u.val)) 4201 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 34 5 180 2 4201 (by decide +kernel)
private theorem pay5x180s32Bill_34_180 : Window 34 34 5 180 181 4201 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x180s32Bill_34_180
private theorem rawpay5x180s32Bill_35_180 : ∀ u : Fin 2, Calc.Quick.Verify 35 5 (180+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 35 (180+u.val)) ((fun s j => 153+(15*s+7*j)/10) 35 (180+u.val)) 4201 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 35 5 180 2 4201 (by decide +kernel)
private theorem pay5x180s32Bill_35_180 : Window 35 35 5 180 181 4201 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x180s32Bill_35_180
private theorem rawpay5x180s32Bill_36_180 : ∀ u : Fin 2, Calc.Quick.Verify 36 5 (180+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 36 (180+u.val)) ((fun s j => 153+(15*s+7*j)/10) 36 (180+u.val)) 4201 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 36 5 180 2 4201 (by decide +kernel)
private theorem pay5x180s32Bill_36_180 : Window 36 36 5 180 181 4201 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x180s32Bill_36_180
private theorem rawpay5x180s32Bill_37_180 : ∀ u : Fin 2, Calc.Quick.Verify 37 5 (180+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 37 (180+u.val)) ((fun s j => 153+(15*s+7*j)/10) 37 (180+u.val)) 4201 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 37 5 180 2 4201 (by decide +kernel)
private theorem pay5x180s32Bill_37_180 : Window 37 37 5 180 181 4201 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x180s32Bill_37_180
private theorem rawpay5x180s32Bill_38_180 : ∀ u : Fin 2, Calc.Quick.Verify 38 5 (180+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 38 (180+u.val)) ((fun s j => 153+(15*s+7*j)/10) 38 (180+u.val)) 4201 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 38 5 180 2 4201 (by decide +kernel)
private theorem pay5x180s32Bill_38_180 : Window 38 38 5 180 181 4201 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x180s32Bill_38_180
private theorem rawpay5x180s32Bill_39_180 : ∀ u : Fin 2, Calc.Quick.Verify 39 5 (180+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 39 (180+u.val)) ((fun s j => 153+(15*s+7*j)/10) 39 (180+u.val)) 4201 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 39 5 180 2 4201 (by decide +kernel)
private theorem pay5x180s32Bill_39_180 : Window 39 39 5 180 181 4201 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x180s32Bill_39_180
private theorem pay5x180s32Bill : Window 32 39 5 180 181 4201 :=
  (windowS (windowS (windowS pay5x180s32Bill_32_180 pay5x180s32Bill_33_180) (windowS pay5x180s32Bill_34_180 pay5x180s32Bill_35_180)) (windowS (windowS pay5x180s32Bill_36_180 pay5x180s32Bill_37_180) (windowS pay5x180s32Bill_38_180 pay5x180s32Bill_39_180)))
private theorem coeffpay5x180s32L184 : Dual 32 180 5 4201 184 196 181 187643 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x180s32L184 : Against 32 180 5 4201 181 184 196 70 :=
  single_box (by decide) coeffpay5x180s32L184
private theorem pay5x180s32 : Done 32 39 5 180 181 70 :=
  through (d:=15) pay5x180s32Bill (by decide) (by decide) (by decide) (by decide)
    pay5x180s32L184 (by decide)
theorem paid5from32 : Done 32 39 5 138 181 70 :=
  (glue_j (glue_j pay5x138s32 (glue_j pay5x141s32 pay5x150s32)) (glue_j (glue_j pay5x153s32 pay5x162s32) (glue_j pay5x171s32 pay5x180s32)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
