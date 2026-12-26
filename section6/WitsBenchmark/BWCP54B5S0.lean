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
private theorem rawpay5x138s0Bill_0_138 : ∀ u : Fin 4, Calc.Quick.Verify 0 5 (138+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 0 (138+u.val)) ((fun s j => 153+(15*s+7*j)/10) 0 (138+u.val)) 4982 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 0 5 138 4 4982 (by decide +kernel)
private theorem pay5x138s0Bill_0_138 : Window 0 0 5 138 141 4982 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x138s0Bill_0_138
private theorem rawpay5x138s0Bill_0_142 : ∀ u : Fin 4, Calc.Quick.Verify 0 5 (142+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 0 (142+u.val)) ((fun s j => 153+(15*s+7*j)/10) 0 (142+u.val)) 4982 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 0 5 142 4 4982 (by decide +kernel)
private theorem pay5x138s0Bill_0_142 : Window 0 0 5 142 145 4982 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x138s0Bill_0_142
private theorem rawpay5x138s0Bill_0_146 : ∀ u : Fin 1, Calc.Quick.Verify 0 5 (146+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 0 (146+u.val)) ((fun s j => 153+(15*s+7*j)/10) 0 (146+u.val)) 4982 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 0 5 146 1 4982 (by decide +kernel)
private theorem pay5x138s0Bill_0_146 : Window 0 0 5 146 146 4982 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x138s0Bill_0_146
private theorem rawpay5x138s0Bill_1_138 : ∀ u : Fin 4, Calc.Quick.Verify 1 5 (138+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 1 (138+u.val)) ((fun s j => 153+(15*s+7*j)/10) 1 (138+u.val)) 4982 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 1 5 138 4 4982 (by decide +kernel)
private theorem pay5x138s0Bill_1_138 : Window 1 1 5 138 141 4982 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x138s0Bill_1_138
private theorem rawpay5x138s0Bill_1_142 : ∀ u : Fin 4, Calc.Quick.Verify 1 5 (142+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 1 (142+u.val)) ((fun s j => 153+(15*s+7*j)/10) 1 (142+u.val)) 4982 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 1 5 142 4 4982 (by decide +kernel)
private theorem pay5x138s0Bill_1_142 : Window 1 1 5 142 145 4982 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x138s0Bill_1_142
private theorem rawpay5x138s0Bill_1_146 : ∀ u : Fin 1, Calc.Quick.Verify 1 5 (146+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 1 (146+u.val)) ((fun s j => 153+(15*s+7*j)/10) 1 (146+u.val)) 4982 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 1 5 146 1 4982 (by decide +kernel)
private theorem pay5x138s0Bill_1_146 : Window 1 1 5 146 146 4982 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x138s0Bill_1_146
private theorem rawpay5x138s0Bill_2_138 : ∀ u : Fin 4, Calc.Quick.Verify 2 5 (138+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 2 (138+u.val)) ((fun s j => 153+(15*s+7*j)/10) 2 (138+u.val)) 4982 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 2 5 138 4 4982 (by decide +kernel)
private theorem pay5x138s0Bill_2_138 : Window 2 2 5 138 141 4982 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x138s0Bill_2_138
private theorem rawpay5x138s0Bill_2_142 : ∀ u : Fin 4, Calc.Quick.Verify 2 5 (142+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 2 (142+u.val)) ((fun s j => 153+(15*s+7*j)/10) 2 (142+u.val)) 4982 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 2 5 142 4 4982 (by decide +kernel)
private theorem pay5x138s0Bill_2_142 : Window 2 2 5 142 145 4982 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x138s0Bill_2_142
private theorem rawpay5x138s0Bill_2_146 : ∀ u : Fin 1, Calc.Quick.Verify 2 5 (146+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 2 (146+u.val)) ((fun s j => 153+(15*s+7*j)/10) 2 (146+u.val)) 4982 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 2 5 146 1 4982 (by decide +kernel)
private theorem pay5x138s0Bill_2_146 : Window 2 2 5 146 146 4982 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x138s0Bill_2_146
private theorem rawpay5x138s0Bill_3_138 : ∀ u : Fin 4, Calc.Quick.Verify 3 5 (138+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 3 (138+u.val)) ((fun s j => 153+(15*s+7*j)/10) 3 (138+u.val)) 4982 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 3 5 138 4 4982 (by decide +kernel)
private theorem pay5x138s0Bill_3_138 : Window 3 3 5 138 141 4982 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x138s0Bill_3_138
private theorem rawpay5x138s0Bill_3_142 : ∀ u : Fin 4, Calc.Quick.Verify 3 5 (142+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 3 (142+u.val)) ((fun s j => 153+(15*s+7*j)/10) 3 (142+u.val)) 4982 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 3 5 142 4 4982 (by decide +kernel)
private theorem pay5x138s0Bill_3_142 : Window 3 3 5 142 145 4982 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x138s0Bill_3_142
private theorem rawpay5x138s0Bill_3_146 : ∀ u : Fin 1, Calc.Quick.Verify 3 5 (146+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 3 (146+u.val)) ((fun s j => 153+(15*s+7*j)/10) 3 (146+u.val)) 4982 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 3 5 146 1 4982 (by decide +kernel)
private theorem pay5x138s0Bill_3_146 : Window 3 3 5 146 146 4982 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x138s0Bill_3_146
private theorem rawpay5x138s0Bill_4_138 : ∀ u : Fin 4, Calc.Quick.Verify 4 5 (138+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 4 (138+u.val)) ((fun s j => 153+(15*s+7*j)/10) 4 (138+u.val)) 4982 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 4 5 138 4 4982 (by decide +kernel)
private theorem pay5x138s0Bill_4_138 : Window 4 4 5 138 141 4982 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x138s0Bill_4_138
private theorem rawpay5x138s0Bill_4_142 : ∀ u : Fin 4, Calc.Quick.Verify 4 5 (142+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 4 (142+u.val)) ((fun s j => 153+(15*s+7*j)/10) 4 (142+u.val)) 4982 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 4 5 142 4 4982 (by decide +kernel)
private theorem pay5x138s0Bill_4_142 : Window 4 4 5 142 145 4982 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x138s0Bill_4_142
private theorem rawpay5x138s0Bill_4_146 : ∀ u : Fin 1, Calc.Quick.Verify 4 5 (146+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 4 (146+u.val)) ((fun s j => 153+(15*s+7*j)/10) 4 (146+u.val)) 4982 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 4 5 146 1 4982 (by decide +kernel)
private theorem pay5x138s0Bill_4_146 : Window 4 4 5 146 146 4982 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x138s0Bill_4_146
private theorem pay5x138s0Bill : Window 0 4 5 138 146 4982 :=
  (windowS (windowS (windowJ pay5x138s0Bill_0_138 (windowJ pay5x138s0Bill_0_142 pay5x138s0Bill_0_146)) (windowJ pay5x138s0Bill_1_138 (windowJ pay5x138s0Bill_1_142 pay5x138s0Bill_1_146))) (windowS (windowJ pay5x138s0Bill_2_138 (windowJ pay5x138s0Bill_2_142 pay5x138s0Bill_2_146)) (windowS (windowJ pay5x138s0Bill_3_138 (windowJ pay5x138s0Bill_3_142 pay5x138s0Bill_3_146)) (windowJ pay5x138s0Bill_4_138 (windowJ pay5x138s0Bill_4_142 pay5x138s0Bill_4_146)))))
private theorem pay5x138s0 : Done 0 4 5 138 146 70 :=
  under pay5x138s0Bill (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem coeffpay5x147s0L151 : Dual 0 147 5 4462 151 167 152 15868 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s0L151 : Against 0 147 5 4462 152 151 167 70 :=
  single_box (by decide) coeffpay5x147s0L151
private theorem coeffpay5x147s0L168 : Dual 0 147 5 4462 168 178 152 15868 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s0L168 : Against 0 147 5 4462 152 168 178 70 :=
  single_box (by decide) coeffpay5x147s0L168
private theorem coeffpay5x147s0L179 : Dual 0 147 5 4462 179 184 152 15868 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s0L179 : Against 0 147 5 4462 152 179 184 70 :=
  single_box (by decide) coeffpay5x147s0L179
private theorem coeffpay5x147s0L185 : Dual 0 147 5 4462 185 188 152 15868 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s0L185 : Against 0 147 5 4462 152 185 188 70 :=
  single_box (by decide) coeffpay5x147s0L185
private theorem coeffpay5x147s0L189 : Dual 0 147 5 4462 189 191 152 15868 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s0L189 : Against 0 147 5 4462 152 189 191 70 :=
  single_box (by decide) coeffpay5x147s0L189
private theorem coeffpay5x147s0L192 : Dual 0 147 5 4462 192 193 152 15868 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s0L192 : Against 0 147 5 4462 152 192 193 70 :=
  single_box (by decide) coeffpay5x147s0L192
private theorem coeffpay5x147s0L194 : Dual 0 147 5 4462 194 194 152 15868 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s0L194 : Against 0 147 5 4462 152 194 194 70 :=
  single_box (by decide) coeffpay5x147s0L194
private theorem pay5x147s0 : Done 0 4 5 147 152 70 :=
  through (d:=42) wBackBase2 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x147s0L151 (glue_i pay5x147s0L168 pay5x147s0L179)) (glue_i (glue_i pay5x147s0L185 pay5x147s0L189) (glue_i pay5x147s0L192 pay5x147s0L194))) (by decide)
private theorem rawpay5x153s0Bill_0_153 : ∀ u : Fin 4, Calc.Quick.Verify 0 5 (153+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 0 (153+u.val)) ((fun s j => 177+(15*s+7*j)/10) 0 (153+u.val)) 4420 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 0 5 153 4 4420 (by decide +kernel)
private theorem pay5x153s0Bill_0_153 : Window 0 0 5 153 156 4420 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x153s0Bill_0_153
private theorem rawpay5x153s0Bill_0_157 : ∀ u : Fin 2, Calc.Quick.Verify 0 5 (157+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 0 (157+u.val)) ((fun s j => 177+(15*s+7*j)/10) 0 (157+u.val)) 4420 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 0 5 157 2 4420 (by decide +kernel)
private theorem pay5x153s0Bill_0_157 : Window 0 0 5 157 158 4420 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x153s0Bill_0_157
private theorem rawpay5x153s0Bill_1_153 : ∀ u : Fin 4, Calc.Quick.Verify 1 5 (153+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 1 (153+u.val)) ((fun s j => 177+(15*s+7*j)/10) 1 (153+u.val)) 4420 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 1 5 153 4 4420 (by decide +kernel)
private theorem pay5x153s0Bill_1_153 : Window 1 1 5 153 156 4420 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x153s0Bill_1_153
private theorem rawpay5x153s0Bill_1_157 : ∀ u : Fin 2, Calc.Quick.Verify 1 5 (157+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 1 (157+u.val)) ((fun s j => 177+(15*s+7*j)/10) 1 (157+u.val)) 4420 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 1 5 157 2 4420 (by decide +kernel)
private theorem pay5x153s0Bill_1_157 : Window 1 1 5 157 158 4420 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x153s0Bill_1_157
private theorem rawpay5x153s0Bill_2_153 : ∀ u : Fin 4, Calc.Quick.Verify 2 5 (153+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 2 (153+u.val)) ((fun s j => 177+(15*s+7*j)/10) 2 (153+u.val)) 4420 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 2 5 153 4 4420 (by decide +kernel)
private theorem pay5x153s0Bill_2_153 : Window 2 2 5 153 156 4420 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x153s0Bill_2_153
private theorem rawpay5x153s0Bill_2_157 : ∀ u : Fin 2, Calc.Quick.Verify 2 5 (157+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 2 (157+u.val)) ((fun s j => 177+(15*s+7*j)/10) 2 (157+u.val)) 4420 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 2 5 157 2 4420 (by decide +kernel)
private theorem pay5x153s0Bill_2_157 : Window 2 2 5 157 158 4420 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x153s0Bill_2_157
private theorem rawpay5x153s0Bill_3_153 : ∀ u : Fin 4, Calc.Quick.Verify 3 5 (153+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 3 (153+u.val)) ((fun s j => 177+(15*s+7*j)/10) 3 (153+u.val)) 4420 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 3 5 153 4 4420 (by decide +kernel)
private theorem pay5x153s0Bill_3_153 : Window 3 3 5 153 156 4420 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x153s0Bill_3_153
private theorem rawpay5x153s0Bill_3_157 : ∀ u : Fin 2, Calc.Quick.Verify 3 5 (157+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 3 (157+u.val)) ((fun s j => 177+(15*s+7*j)/10) 3 (157+u.val)) 4420 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 3 5 157 2 4420 (by decide +kernel)
private theorem pay5x153s0Bill_3_157 : Window 3 3 5 157 158 4420 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x153s0Bill_3_157
private theorem rawpay5x153s0Bill_4_153 : ∀ u : Fin 4, Calc.Quick.Verify 4 5 (153+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 4 (153+u.val)) ((fun s j => 177+(15*s+7*j)/10) 4 (153+u.val)) 4420 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 4 5 153 4 4420 (by decide +kernel)
private theorem pay5x153s0Bill_4_153 : Window 4 4 5 153 156 4420 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x153s0Bill_4_153
private theorem rawpay5x153s0Bill_4_157 : ∀ u : Fin 2, Calc.Quick.Verify 4 5 (157+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 4 (157+u.val)) ((fun s j => 177+(15*s+7*j)/10) 4 (157+u.val)) 4420 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 4 5 157 2 4420 (by decide +kernel)
private theorem pay5x153s0Bill_4_157 : Window 4 4 5 157 158 4420 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x153s0Bill_4_157
private theorem pay5x153s0Bill : Window 0 4 5 153 158 4420 :=
  (windowS (windowS (windowJ pay5x153s0Bill_0_153 pay5x153s0Bill_0_157) (windowJ pay5x153s0Bill_1_153 pay5x153s0Bill_1_157)) (windowS (windowJ pay5x153s0Bill_2_153 pay5x153s0Bill_2_157) (windowS (windowJ pay5x153s0Bill_3_153 pay5x153s0Bill_3_157) (windowJ pay5x153s0Bill_4_153 pay5x153s0Bill_4_157))))
private theorem coeffpay5x153s0L157 : Dual 0 153 5 4420 157 173 158 17485 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s0L157 : Against 0 153 5 4420 158 157 173 70 :=
  single_box (by decide) coeffpay5x153s0L157
private theorem coeffpay5x153s0L174 : Dual 0 153 5 4420 174 183 158 17485 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s0L174 : Against 0 153 5 4420 158 174 183 70 :=
  single_box (by decide) coeffpay5x153s0L174
private theorem coeffpay5x153s0L184 : Dual 0 153 5 4420 184 189 158 17485 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s0L184 : Against 0 153 5 4420 158 184 189 70 :=
  single_box (by decide) coeffpay5x153s0L184
private theorem coeffpay5x153s0L190 : Dual 0 153 5 4420 190 193 158 17485 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s0L190 : Against 0 153 5 4420 158 190 193 70 :=
  single_box (by decide) coeffpay5x153s0L190
private theorem coeffpay5x153s0L194 : Dual 0 153 5 4420 194 196 158 17485 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s0L194 : Against 0 153 5 4420 158 194 196 70 :=
  single_box (by decide) coeffpay5x153s0L194
private theorem coeffpay5x153s0L197 : Dual 0 153 5 4420 197 199 158 17485 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s0L197 : Against 0 153 5 4420 158 197 199 70 :=
  single_box (by decide) coeffpay5x153s0L197
private theorem coeffpay5x153s0L200 : Dual 0 153 5 4420 200 201 158 17485 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s0L200 : Against 0 153 5 4420 158 200 201 70 :=
  single_box (by decide) coeffpay5x153s0L200
private theorem coeffpay5x153s0L202 : Dual 0 153 5 4420 202 203 158 17485 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s0L202 : Against 0 153 5 4420 158 202 203 70 :=
  single_box (by decide) coeffpay5x153s0L202
private theorem coeffpay5x153s0L204 : Dual 0 153 5 4420 204 206 158 17485 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s0L204 : Against 0 153 5 4420 158 204 206 70 :=
  single_box (by decide) coeffpay5x153s0L204
private theorem coeffpay5x153s0L207 : Dual 0 153 5 4420 207 210 158 17485 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s0L207 : Against 0 153 5 4420 158 207 210 70 :=
  single_box (by decide) coeffpay5x153s0L207
private theorem coeffpay5x153s0L211 : Dual 0 153 5 4420 211 215 158 17485 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x153s0L211 : Against 0 153 5 4420 158 211 215 70 :=
  single_box (by decide) coeffpay5x153s0L211
private theorem pay5x153s0 : Done 0 4 5 153 158 70 :=
  through (d:=57) pay5x153s0Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay5x153s0L157 pay5x153s0L174) (glue_i pay5x153s0L184 (glue_i pay5x153s0L190 pay5x153s0L194))) (glue_i (glue_i pay5x153s0L197 (glue_i pay5x153s0L200 pay5x153s0L202)) (glue_i pay5x153s0L204 (glue_i pay5x153s0L207 pay5x153s0L211)))) (by decide)
private theorem rawpay5x159s0Bill_0_159 : ∀ u : Fin 4, Calc.Quick.Verify 0 5 (159+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 0 (159+u.val)) ((fun s j => 177+(15*s+7*j)/10) 0 (159+u.val)) 4347 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 0 5 159 4 4347 (by decide +kernel)
private theorem pay5x159s0Bill_0_159 : Window 0 0 5 159 162 4347 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x159s0Bill_0_159
private theorem rawpay5x159s0Bill_0_163 : ∀ u : Fin 4, Calc.Quick.Verify 0 5 (163+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 0 (163+u.val)) ((fun s j => 177+(15*s+7*j)/10) 0 (163+u.val)) 4347 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 0 5 163 4 4347 (by decide +kernel)
private theorem pay5x159s0Bill_0_163 : Window 0 0 5 163 166 4347 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x159s0Bill_0_163
private theorem rawpay5x159s0Bill_0_167 : ∀ u : Fin 1, Calc.Quick.Verify 0 5 (167+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 0 (167+u.val)) ((fun s j => 177+(15*s+7*j)/10) 0 (167+u.val)) 4347 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 0 5 167 1 4347 (by decide +kernel)
private theorem pay5x159s0Bill_0_167 : Window 0 0 5 167 167 4347 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x159s0Bill_0_167
private theorem rawpay5x159s0Bill_1_159 : ∀ u : Fin 4, Calc.Quick.Verify 1 5 (159+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 1 (159+u.val)) ((fun s j => 177+(15*s+7*j)/10) 1 (159+u.val)) 4347 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 1 5 159 4 4347 (by decide +kernel)
private theorem pay5x159s0Bill_1_159 : Window 1 1 5 159 162 4347 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x159s0Bill_1_159
private theorem rawpay5x159s0Bill_1_163 : ∀ u : Fin 4, Calc.Quick.Verify 1 5 (163+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 1 (163+u.val)) ((fun s j => 177+(15*s+7*j)/10) 1 (163+u.val)) 4347 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 1 5 163 4 4347 (by decide +kernel)
private theorem pay5x159s0Bill_1_163 : Window 1 1 5 163 166 4347 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x159s0Bill_1_163
private theorem rawpay5x159s0Bill_1_167 : ∀ u : Fin 1, Calc.Quick.Verify 1 5 (167+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 1 (167+u.val)) ((fun s j => 177+(15*s+7*j)/10) 1 (167+u.val)) 4347 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 1 5 167 1 4347 (by decide +kernel)
private theorem pay5x159s0Bill_1_167 : Window 1 1 5 167 167 4347 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x159s0Bill_1_167
private theorem rawpay5x159s0Bill_2_159 : ∀ u : Fin 4, Calc.Quick.Verify 2 5 (159+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 2 (159+u.val)) ((fun s j => 177+(15*s+7*j)/10) 2 (159+u.val)) 4347 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 2 5 159 4 4347 (by decide +kernel)
private theorem pay5x159s0Bill_2_159 : Window 2 2 5 159 162 4347 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x159s0Bill_2_159
private theorem rawpay5x159s0Bill_2_163 : ∀ u : Fin 4, Calc.Quick.Verify 2 5 (163+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 2 (163+u.val)) ((fun s j => 177+(15*s+7*j)/10) 2 (163+u.val)) 4347 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 2 5 163 4 4347 (by decide +kernel)
private theorem pay5x159s0Bill_2_163 : Window 2 2 5 163 166 4347 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x159s0Bill_2_163
private theorem rawpay5x159s0Bill_2_167 : ∀ u : Fin 1, Calc.Quick.Verify 2 5 (167+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 2 (167+u.val)) ((fun s j => 177+(15*s+7*j)/10) 2 (167+u.val)) 4347 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 2 5 167 1 4347 (by decide +kernel)
private theorem pay5x159s0Bill_2_167 : Window 2 2 5 167 167 4347 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x159s0Bill_2_167
private theorem rawpay5x159s0Bill_3_159 : ∀ u : Fin 4, Calc.Quick.Verify 3 5 (159+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 3 (159+u.val)) ((fun s j => 177+(15*s+7*j)/10) 3 (159+u.val)) 4347 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 3 5 159 4 4347 (by decide +kernel)
private theorem pay5x159s0Bill_3_159 : Window 3 3 5 159 162 4347 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x159s0Bill_3_159
private theorem rawpay5x159s0Bill_3_163 : ∀ u : Fin 4, Calc.Quick.Verify 3 5 (163+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 3 (163+u.val)) ((fun s j => 177+(15*s+7*j)/10) 3 (163+u.val)) 4347 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 3 5 163 4 4347 (by decide +kernel)
private theorem pay5x159s0Bill_3_163 : Window 3 3 5 163 166 4347 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x159s0Bill_3_163
private theorem rawpay5x159s0Bill_3_167 : ∀ u : Fin 1, Calc.Quick.Verify 3 5 (167+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 3 (167+u.val)) ((fun s j => 177+(15*s+7*j)/10) 3 (167+u.val)) 4347 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 3 5 167 1 4347 (by decide +kernel)
private theorem pay5x159s0Bill_3_167 : Window 3 3 5 167 167 4347 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x159s0Bill_3_167
private theorem rawpay5x159s0Bill_4_159 : ∀ u : Fin 4, Calc.Quick.Verify 4 5 (159+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 4 (159+u.val)) ((fun s j => 177+(15*s+7*j)/10) 4 (159+u.val)) 4347 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 4 5 159 4 4347 (by decide +kernel)
private theorem pay5x159s0Bill_4_159 : Window 4 4 5 159 162 4347 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x159s0Bill_4_159
private theorem rawpay5x159s0Bill_4_163 : ∀ u : Fin 4, Calc.Quick.Verify 4 5 (163+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 4 (163+u.val)) ((fun s j => 177+(15*s+7*j)/10) 4 (163+u.val)) 4347 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 4 5 163 4 4347 (by decide +kernel)
private theorem pay5x159s0Bill_4_163 : Window 4 4 5 163 166 4347 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x159s0Bill_4_163
private theorem rawpay5x159s0Bill_4_167 : ∀ u : Fin 1, Calc.Quick.Verify 4 5 (167+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 4 (167+u.val)) ((fun s j => 177+(15*s+7*j)/10) 4 (167+u.val)) 4347 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 4 5 167 1 4347 (by decide +kernel)
private theorem pay5x159s0Bill_4_167 : Window 4 4 5 167 167 4347 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x159s0Bill_4_167
private theorem pay5x159s0Bill : Window 0 4 5 159 167 4347 :=
  (windowS (windowS (windowJ pay5x159s0Bill_0_159 (windowJ pay5x159s0Bill_0_163 pay5x159s0Bill_0_167)) (windowJ pay5x159s0Bill_1_159 (windowJ pay5x159s0Bill_1_163 pay5x159s0Bill_1_167))) (windowS (windowJ pay5x159s0Bill_2_159 (windowJ pay5x159s0Bill_2_163 pay5x159s0Bill_2_167)) (windowS (windowJ pay5x159s0Bill_3_159 (windowJ pay5x159s0Bill_3_163 pay5x159s0Bill_3_167)) (windowJ pay5x159s0Bill_4_159 (windowJ pay5x159s0Bill_4_163 pay5x159s0Bill_4_167)))))
private theorem coeffpay5x159s0L163 : Dual 0 159 5 4347 163 181 167 19275 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x159s0L163 : Against 0 159 5 4347 167 163 181 70 :=
  single_box (by decide) coeffpay5x159s0L163
private theorem coeffpay5x159s0L182 : Dual 0 159 5 4347 182 192 167 19275 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x159s0L182 : Against 0 159 5 4347 167 182 192 70 :=
  single_box (by decide) coeffpay5x159s0L182
private theorem coeffpay5x159s0L193 : Dual 0 159 5 4347 193 199 167 19275 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x159s0L193 : Against 0 159 5 4347 167 193 199 70 :=
  single_box (by decide) coeffpay5x159s0L193
private theorem coeffpay5x159s0L200 : Dual 0 159 5 4347 200 205 167 19275 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x159s0L200 : Against 0 159 5 4347 167 200 205 70 :=
  single_box (by decide) coeffpay5x159s0L200
private theorem coeffpay5x159s0L206 : Dual 0 159 5 4347 206 211 167 19275 32 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x159s0L206 : Against 0 159 5 4347 167 206 211 70 :=
  single_box (by decide) coeffpay5x159s0L206
private theorem coeffpay5x159s0L212 : Dual 0 159 5 4347 212 214 167 19275 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x159s0L212 : Against 0 159 5 4347 167 212 214 70 :=
  single_box (by decide) coeffpay5x159s0L212
private theorem pay5x159s0 : Done 0 4 5 159 167 70 :=
  through (d:=47) pay5x159s0Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x159s0L163 (glue_i pay5x159s0L182 pay5x159s0L193)) (glue_i pay5x159s0L200 (glue_i pay5x159s0L206 pay5x159s0L212))) (by decide)
private theorem coeffpay5x168s0L172 : Dual 0 168 5 4197 172 189 176 22325 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x168s0L172 : Against 0 168 5 4197 176 172 189 70 :=
  single_box (by decide) coeffpay5x168s0L172
private theorem pay5x168s0 : Done 0 4 5 168 176 70 :=
  through (d:=13) wBackBase3 (by decide) (by decide) (by decide) (by decide)
    pay5x168s0L172 (by decide)
private theorem coeffpay5x177s0L181 : Dual 0 177 5 4197 181 193 180 25884 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x177s0L181 : Against 0 177 5 4197 180 181 193 70 :=
  single_box (by decide) coeffpay5x177s0L181
private theorem pay5x177s0 : Done 0 4 5 177 180 70 :=
  through (d:=13) wBackBase3 (by decide) (by decide) (by decide) (by decide)
    pay5x177s0L181 (by decide)
private theorem pay5x181s0 : Done 0 4 5 181 181 70 :=
  under wBackBase4 (by decide) (by decide) (by decide) (by decide) (by decide)
theorem paid5from0 : Done 0 4 5 138 181 70 :=
  (glue_j (glue_j pay5x138s0 (glue_j pay5x147s0 pay5x153s0)) (glue_j (glue_j pay5x159s0 pay5x168s0) (glue_j pay5x177s0 pay5x181s0)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
