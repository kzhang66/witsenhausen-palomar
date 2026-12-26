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
private theorem coeffpay7x138s32L142 : Dual 32 138 7 4789 142 174 146 122877 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s32L142 : Against 32 138 7 4789 146 142 174 70 :=
  single_box (by decide) coeffpay7x138s32L142
private theorem coeffpay7x138s32L175 : Dual 32 138 7 4789 175 194 146 122877 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s32L175 : Against 32 138 7 4789 146 175 194 70 :=
  single_box (by decide) coeffpay7x138s32L175
private theorem coeffpay7x138s32L195 : Dual 32 138 7 4789 195 195 146 122877 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s32L195 : Against 32 138 7 4789 146 195 195 70 :=
  single_box (by decide) coeffpay7x138s32L195
private theorem pay7x138s32 : Done 32 39 7 138 146 70 :=
  through (d:=49) wBackIIb3 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay7x138s32L142 (glue_i pay7x138s32L175 pay7x138s32L195)) (by decide)
private theorem coeffpay7x147s32L151 : Dual 32 147 7 4789 151 181 152 150849 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s32L151 : Against 32 147 7 4789 152 151 181 70 :=
  single_box (by decide) coeffpay7x147s32L151
private theorem coeffpay7x147s32L182 : Dual 32 147 7 4789 182 198 152 150849 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s32L182 : Against 32 147 7 4789 152 182 198 70 :=
  single_box (by decide) coeffpay7x147s32L182
private theorem coeffpay7x147s32L199 : Dual 32 147 7 4789 199 207 152 150849 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s32L199 : Against 32 147 7 4789 152 199 207 70 :=
  single_box (by decide) coeffpay7x147s32L199
private theorem coeffpay7x147s32L208 : Dual 32 147 7 4789 208 211 152 150849 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s32L208 : Against 32 147 7 4789 152 208 211 70 :=
  single_box (by decide) coeffpay7x147s32L208
private theorem coeffpay7x147s32L212 : Dual 32 147 7 4789 212 213 152 150849 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s32L212 : Against 32 147 7 4789 152 212 213 70 :=
  single_box (by decide) coeffpay7x147s32L212
private theorem coeffpay7x147s32L214 : Dual 32 147 7 4789 214 214 152 150849 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s32L214 : Against 32 147 7 4789 152 214 214 70 :=
  single_box (by decide) coeffpay7x147s32L214
private theorem coeffpay7x147s32L215 : Dual 32 147 7 4789 215 215 152 150849 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s32L215 : Against 32 147 7 4789 152 215 215 70 :=
  single_box (by decide) coeffpay7x147s32L215
private theorem coeffpay7x147s32L216 : Dual 32 147 7 4789 216 216 152 150849 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s32L216 : Against 32 147 7 4789 152 216 216 70 :=
  single_box (by decide) coeffpay7x147s32L216
private theorem pay7x147s32 : Done 32 39 7 147 152 70 :=
  through (d:=64) wBackIIb3 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay7x147s32L151 pay7x147s32L182) (glue_i pay7x147s32L199 pay7x147s32L208)) (glue_i (glue_i pay7x147s32L212 pay7x147s32L214) (glue_i pay7x147s32L215 pay7x147s32L216))) (by decide)
private theorem rawpay7x153s32Bill_32_153 : ∀ u : Fin 4, Calc.Quick.Verify 32 7 (153+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 32 (153+u.val)) ((fun s j => 170+(15*s+7*j)/10) 32 (153+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 32 7 153 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_32_153 : Window 32 32 7 153 156 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_32_153
private theorem rawpay7x153s32Bill_32_157 : ∀ u : Fin 4, Calc.Quick.Verify 32 7 (157+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 32 (157+u.val)) ((fun s j => 170+(15*s+7*j)/10) 32 (157+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 32 7 157 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_32_157 : Window 32 32 7 157 160 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_32_157
private theorem rawpay7x153s32Bill_32_161 : ∀ u : Fin 1, Calc.Quick.Verify 32 7 (161+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 32 (161+u.val)) ((fun s j => 170+(15*s+7*j)/10) 32 (161+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 32 7 161 1 4592 (by decide +kernel)
private theorem pay7x153s32Bill_32_161 : Window 32 32 7 161 161 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_32_161
private theorem rawpay7x153s32Bill_33_153 : ∀ u : Fin 4, Calc.Quick.Verify 33 7 (153+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 33 (153+u.val)) ((fun s j => 170+(15*s+7*j)/10) 33 (153+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 33 7 153 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_33_153 : Window 33 33 7 153 156 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_33_153
private theorem rawpay7x153s32Bill_33_157 : ∀ u : Fin 4, Calc.Quick.Verify 33 7 (157+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 33 (157+u.val)) ((fun s j => 170+(15*s+7*j)/10) 33 (157+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 33 7 157 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_33_157 : Window 33 33 7 157 160 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_33_157
private theorem rawpay7x153s32Bill_33_161 : ∀ u : Fin 1, Calc.Quick.Verify 33 7 (161+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 33 (161+u.val)) ((fun s j => 170+(15*s+7*j)/10) 33 (161+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 33 7 161 1 4592 (by decide +kernel)
private theorem pay7x153s32Bill_33_161 : Window 33 33 7 161 161 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_33_161
private theorem rawpay7x153s32Bill_34_153 : ∀ u : Fin 4, Calc.Quick.Verify 34 7 (153+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 34 (153+u.val)) ((fun s j => 170+(15*s+7*j)/10) 34 (153+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 34 7 153 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_34_153 : Window 34 34 7 153 156 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_34_153
private theorem rawpay7x153s32Bill_34_157 : ∀ u : Fin 4, Calc.Quick.Verify 34 7 (157+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 34 (157+u.val)) ((fun s j => 170+(15*s+7*j)/10) 34 (157+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 34 7 157 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_34_157 : Window 34 34 7 157 160 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_34_157
private theorem rawpay7x153s32Bill_34_161 : ∀ u : Fin 1, Calc.Quick.Verify 34 7 (161+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 34 (161+u.val)) ((fun s j => 170+(15*s+7*j)/10) 34 (161+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 34 7 161 1 4592 (by decide +kernel)
private theorem pay7x153s32Bill_34_161 : Window 34 34 7 161 161 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_34_161
private theorem rawpay7x153s32Bill_35_153 : ∀ u : Fin 4, Calc.Quick.Verify 35 7 (153+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 35 (153+u.val)) ((fun s j => 170+(15*s+7*j)/10) 35 (153+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 35 7 153 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_35_153 : Window 35 35 7 153 156 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_35_153
private theorem rawpay7x153s32Bill_35_157 : ∀ u : Fin 4, Calc.Quick.Verify 35 7 (157+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 35 (157+u.val)) ((fun s j => 170+(15*s+7*j)/10) 35 (157+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 35 7 157 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_35_157 : Window 35 35 7 157 160 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_35_157
private theorem rawpay7x153s32Bill_35_161 : ∀ u : Fin 1, Calc.Quick.Verify 35 7 (161+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 35 (161+u.val)) ((fun s j => 170+(15*s+7*j)/10) 35 (161+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 35 7 161 1 4592 (by decide +kernel)
private theorem pay7x153s32Bill_35_161 : Window 35 35 7 161 161 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_35_161
private theorem rawpay7x153s32Bill_36_153 : ∀ u : Fin 4, Calc.Quick.Verify 36 7 (153+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 36 (153+u.val)) ((fun s j => 170+(15*s+7*j)/10) 36 (153+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 36 7 153 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_36_153 : Window 36 36 7 153 156 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_36_153
private theorem rawpay7x153s32Bill_36_157 : ∀ u : Fin 4, Calc.Quick.Verify 36 7 (157+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 36 (157+u.val)) ((fun s j => 170+(15*s+7*j)/10) 36 (157+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 36 7 157 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_36_157 : Window 36 36 7 157 160 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_36_157
private theorem rawpay7x153s32Bill_36_161 : ∀ u : Fin 1, Calc.Quick.Verify 36 7 (161+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 36 (161+u.val)) ((fun s j => 170+(15*s+7*j)/10) 36 (161+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 36 7 161 1 4592 (by decide +kernel)
private theorem pay7x153s32Bill_36_161 : Window 36 36 7 161 161 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_36_161
private theorem rawpay7x153s32Bill_37_153 : ∀ u : Fin 4, Calc.Quick.Verify 37 7 (153+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 37 (153+u.val)) ((fun s j => 170+(15*s+7*j)/10) 37 (153+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 37 7 153 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_37_153 : Window 37 37 7 153 156 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_37_153
private theorem rawpay7x153s32Bill_37_157 : ∀ u : Fin 4, Calc.Quick.Verify 37 7 (157+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 37 (157+u.val)) ((fun s j => 170+(15*s+7*j)/10) 37 (157+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 37 7 157 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_37_157 : Window 37 37 7 157 160 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_37_157
private theorem rawpay7x153s32Bill_37_161 : ∀ u : Fin 1, Calc.Quick.Verify 37 7 (161+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 37 (161+u.val)) ((fun s j => 170+(15*s+7*j)/10) 37 (161+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 37 7 161 1 4592 (by decide +kernel)
private theorem pay7x153s32Bill_37_161 : Window 37 37 7 161 161 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_37_161
private theorem rawpay7x153s32Bill_38_153 : ∀ u : Fin 4, Calc.Quick.Verify 38 7 (153+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 38 (153+u.val)) ((fun s j => 170+(15*s+7*j)/10) 38 (153+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 38 7 153 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_38_153 : Window 38 38 7 153 156 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_38_153
private theorem rawpay7x153s32Bill_38_157 : ∀ u : Fin 4, Calc.Quick.Verify 38 7 (157+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 38 (157+u.val)) ((fun s j => 170+(15*s+7*j)/10) 38 (157+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 38 7 157 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_38_157 : Window 38 38 7 157 160 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_38_157
private theorem rawpay7x153s32Bill_38_161 : ∀ u : Fin 1, Calc.Quick.Verify 38 7 (161+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 38 (161+u.val)) ((fun s j => 170+(15*s+7*j)/10) 38 (161+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 38 7 161 1 4592 (by decide +kernel)
private theorem pay7x153s32Bill_38_161 : Window 38 38 7 161 161 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_38_161
private theorem rawpay7x153s32Bill_39_153 : ∀ u : Fin 4, Calc.Quick.Verify 39 7 (153+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 39 (153+u.val)) ((fun s j => 170+(15*s+7*j)/10) 39 (153+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 39 7 153 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_39_153 : Window 39 39 7 153 156 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_39_153
private theorem rawpay7x153s32Bill_39_157 : ∀ u : Fin 4, Calc.Quick.Verify 39 7 (157+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 39 (157+u.val)) ((fun s j => 170+(15*s+7*j)/10) 39 (157+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 39 7 157 4 4592 (by decide +kernel)
private theorem pay7x153s32Bill_39_157 : Window 39 39 7 157 160 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_39_157
private theorem rawpay7x153s32Bill_39_161 : ∀ u : Fin 1, Calc.Quick.Verify 39 7 (161+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 39 (161+u.val)) ((fun s j => 170+(15*s+7*j)/10) 39 (161+u.val)) 4592 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 39 7 161 1 4592 (by decide +kernel)
private theorem pay7x153s32Bill_39_161 : Window 39 39 7 161 161 4592 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x153s32Bill_39_161
private theorem pay7x153s32Bill : Window 32 39 7 153 161 4592 :=
  (windowS (windowS (windowS (windowJ pay7x153s32Bill_32_153 (windowJ pay7x153s32Bill_32_157 pay7x153s32Bill_32_161)) (windowJ pay7x153s32Bill_33_153 (windowJ pay7x153s32Bill_33_157 pay7x153s32Bill_33_161))) (windowS (windowJ pay7x153s32Bill_34_153 (windowJ pay7x153s32Bill_34_157 pay7x153s32Bill_34_161)) (windowJ pay7x153s32Bill_35_153 (windowJ pay7x153s32Bill_35_157 pay7x153s32Bill_35_161)))) (windowS (windowS (windowJ pay7x153s32Bill_36_153 (windowJ pay7x153s32Bill_36_157 pay7x153s32Bill_36_161)) (windowJ pay7x153s32Bill_37_153 (windowJ pay7x153s32Bill_37_157 pay7x153s32Bill_37_161))) (windowS (windowJ pay7x153s32Bill_38_153 (windowJ pay7x153s32Bill_38_157 pay7x153s32Bill_38_161)) (windowJ pay7x153s32Bill_39_153 (windowJ pay7x153s32Bill_39_157 pay7x153s32Bill_39_161)))))
private theorem coeffpay7x153s32L157 : Dual 32 153 7 4592 157 190 161 173111 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x153s32L157 : Against 32 153 7 4592 161 157 190 70 :=
  single_box (by decide) coeffpay7x153s32L157
private theorem coeffpay7x153s32L191 : Dual 32 153 7 4592 191 207 161 173111 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x153s32L191 : Against 32 153 7 4592 161 191 207 70 :=
  single_box (by decide) coeffpay7x153s32L191
private theorem coeffpay7x153s32L208 : Dual 32 153 7 4592 208 216 161 173111 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x153s32L208 : Against 32 153 7 4592 161 208 216 70 :=
  single_box (by decide) coeffpay7x153s32L208
private theorem coeffpay7x153s32L217 : Dual 32 153 7 4592 217 222 161 173111 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x153s32L217 : Against 32 153 7 4592 161 217 222 70 :=
  single_box (by decide) coeffpay7x153s32L217
private theorem coeffpay7x153s32L223 : Dual 32 153 7 4592 223 227 161 173111 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x153s32L223 : Against 32 153 7 4592 161 223 227 70 :=
  single_box (by decide) coeffpay7x153s32L223
private theorem coeffpay7x153s32L228 : Dual 32 153 7 4592 228 232 161 173111 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x153s32L228 : Against 32 153 7 4592 161 228 232 70 :=
  single_box (by decide) coeffpay7x153s32L228
private theorem coeffpay7x153s32L233 : Dual 32 153 7 4592 233 236 161 173111 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x153s32L233 : Against 32 153 7 4592 161 233 236 70 :=
  single_box (by decide) coeffpay7x153s32L233
private theorem pay7x153s32 : Done 32 39 7 153 161 70 :=
  through (d:=75) pay7x153s32Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x153s32L157 (glue_i pay7x153s32L191 pay7x153s32L208)) (glue_i (glue_i pay7x153s32L217 pay7x153s32L223) (glue_i pay7x153s32L228 pay7x153s32L233))) (by decide)
private theorem rawpay7x162s32Bill_32_162 : ∀ u : Fin 4, Calc.Quick.Verify 32 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (162+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 162 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_32_162 : Window 32 32 7 162 165 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_32_162
private theorem rawpay7x162s32Bill_32_166 : ∀ u : Fin 4, Calc.Quick.Verify 32 7 (166+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (166+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (166+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 166 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_32_166 : Window 32 32 7 166 169 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_32_166
private theorem rawpay7x162s32Bill_32_170 : ∀ u : Fin 1, Calc.Quick.Verify 32 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (170+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 170 1 4528 (by decide +kernel)
private theorem pay7x162s32Bill_32_170 : Window 32 32 7 170 170 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_32_170
private theorem rawpay7x162s32Bill_33_162 : ∀ u : Fin 4, Calc.Quick.Verify 33 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (162+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 162 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_33_162 : Window 33 33 7 162 165 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_33_162
private theorem rawpay7x162s32Bill_33_166 : ∀ u : Fin 4, Calc.Quick.Verify 33 7 (166+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (166+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (166+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 166 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_33_166 : Window 33 33 7 166 169 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_33_166
private theorem rawpay7x162s32Bill_33_170 : ∀ u : Fin 1, Calc.Quick.Verify 33 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (170+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 170 1 4528 (by decide +kernel)
private theorem pay7x162s32Bill_33_170 : Window 33 33 7 170 170 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_33_170
private theorem rawpay7x162s32Bill_34_162 : ∀ u : Fin 4, Calc.Quick.Verify 34 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (162+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 162 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_34_162 : Window 34 34 7 162 165 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_34_162
private theorem rawpay7x162s32Bill_34_166 : ∀ u : Fin 4, Calc.Quick.Verify 34 7 (166+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (166+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (166+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 166 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_34_166 : Window 34 34 7 166 169 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_34_166
private theorem rawpay7x162s32Bill_34_170 : ∀ u : Fin 1, Calc.Quick.Verify 34 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (170+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 170 1 4528 (by decide +kernel)
private theorem pay7x162s32Bill_34_170 : Window 34 34 7 170 170 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_34_170
private theorem rawpay7x162s32Bill_35_162 : ∀ u : Fin 4, Calc.Quick.Verify 35 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (162+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 162 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_35_162 : Window 35 35 7 162 165 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_35_162
private theorem rawpay7x162s32Bill_35_166 : ∀ u : Fin 4, Calc.Quick.Verify 35 7 (166+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (166+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (166+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 166 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_35_166 : Window 35 35 7 166 169 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_35_166
private theorem rawpay7x162s32Bill_35_170 : ∀ u : Fin 1, Calc.Quick.Verify 35 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (170+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 170 1 4528 (by decide +kernel)
private theorem pay7x162s32Bill_35_170 : Window 35 35 7 170 170 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_35_170
private theorem rawpay7x162s32Bill_36_162 : ∀ u : Fin 4, Calc.Quick.Verify 36 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (162+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 162 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_36_162 : Window 36 36 7 162 165 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_36_162
private theorem rawpay7x162s32Bill_36_166 : ∀ u : Fin 4, Calc.Quick.Verify 36 7 (166+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (166+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (166+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 166 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_36_166 : Window 36 36 7 166 169 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_36_166
private theorem rawpay7x162s32Bill_36_170 : ∀ u : Fin 1, Calc.Quick.Verify 36 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (170+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 170 1 4528 (by decide +kernel)
private theorem pay7x162s32Bill_36_170 : Window 36 36 7 170 170 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_36_170
private theorem rawpay7x162s32Bill_37_162 : ∀ u : Fin 4, Calc.Quick.Verify 37 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (162+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 162 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_37_162 : Window 37 37 7 162 165 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_37_162
private theorem rawpay7x162s32Bill_37_166 : ∀ u : Fin 4, Calc.Quick.Verify 37 7 (166+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (166+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (166+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 166 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_37_166 : Window 37 37 7 166 169 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_37_166
private theorem rawpay7x162s32Bill_37_170 : ∀ u : Fin 1, Calc.Quick.Verify 37 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (170+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 170 1 4528 (by decide +kernel)
private theorem pay7x162s32Bill_37_170 : Window 37 37 7 170 170 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_37_170
private theorem rawpay7x162s32Bill_38_162 : ∀ u : Fin 4, Calc.Quick.Verify 38 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (162+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 162 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_38_162 : Window 38 38 7 162 165 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_38_162
private theorem rawpay7x162s32Bill_38_166 : ∀ u : Fin 4, Calc.Quick.Verify 38 7 (166+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (166+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (166+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 166 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_38_166 : Window 38 38 7 166 169 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_38_166
private theorem rawpay7x162s32Bill_38_170 : ∀ u : Fin 1, Calc.Quick.Verify 38 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (170+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 170 1 4528 (by decide +kernel)
private theorem pay7x162s32Bill_38_170 : Window 38 38 7 170 170 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_38_170
private theorem rawpay7x162s32Bill_39_162 : ∀ u : Fin 4, Calc.Quick.Verify 39 7 (162+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (162+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (162+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 162 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_39_162 : Window 39 39 7 162 165 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_39_162
private theorem rawpay7x162s32Bill_39_166 : ∀ u : Fin 4, Calc.Quick.Verify 39 7 (166+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (166+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (166+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 166 4 4528 (by decide +kernel)
private theorem pay7x162s32Bill_39_166 : Window 39 39 7 166 169 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_39_166
private theorem rawpay7x162s32Bill_39_170 : ∀ u : Fin 1, Calc.Quick.Verify 39 7 (170+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (170+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (170+u.val)) 4528 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 170 1 4528 (by decide +kernel)
private theorem pay7x162s32Bill_39_170 : Window 39 39 7 170 170 4528 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x162s32Bill_39_170
private theorem pay7x162s32Bill : Window 32 39 7 162 170 4528 :=
  (windowS (windowS (windowS (windowJ pay7x162s32Bill_32_162 (windowJ pay7x162s32Bill_32_166 pay7x162s32Bill_32_170)) (windowJ pay7x162s32Bill_33_162 (windowJ pay7x162s32Bill_33_166 pay7x162s32Bill_33_170))) (windowS (windowJ pay7x162s32Bill_34_162 (windowJ pay7x162s32Bill_34_166 pay7x162s32Bill_34_170)) (windowJ pay7x162s32Bill_35_162 (windowJ pay7x162s32Bill_35_166 pay7x162s32Bill_35_170)))) (windowS (windowS (windowJ pay7x162s32Bill_36_162 (windowJ pay7x162s32Bill_36_166 pay7x162s32Bill_36_170)) (windowJ pay7x162s32Bill_37_162 (windowJ pay7x162s32Bill_37_166 pay7x162s32Bill_37_170))) (windowS (windowJ pay7x162s32Bill_38_162 (windowJ pay7x162s32Bill_38_166 pay7x162s32Bill_38_170)) (windowJ pay7x162s32Bill_39_162 (windowJ pay7x162s32Bill_39_166 pay7x162s32Bill_39_170)))))
private theorem coeffpay7x162s32L166 : Dual 32 162 7 4528 166 198 170 213118 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s32L166 : Against 32 162 7 4528 170 166 198 70 :=
  single_box (by decide) coeffpay7x162s32L166
private theorem coeffpay7x162s32L199 : Dual 32 162 7 4528 199 214 170 213118 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s32L199 : Against 32 162 7 4528 170 199 214 70 :=
  single_box (by decide) coeffpay7x162s32L199
private theorem coeffpay7x162s32L215 : Dual 32 162 7 4528 215 222 170 213118 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s32L215 : Against 32 162 7 4528 170 215 222 70 :=
  single_box (by decide) coeffpay7x162s32L215
private theorem coeffpay7x162s32L223 : Dual 32 162 7 4528 223 228 170 213118 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s32L223 : Against 32 162 7 4528 170 223 228 70 :=
  single_box (by decide) coeffpay7x162s32L223
private theorem coeffpay7x162s32L229 : Dual 32 162 7 4528 229 233 170 213118 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s32L229 : Against 32 162 7 4528 170 229 233 70 :=
  single_box (by decide) coeffpay7x162s32L229
private theorem coeffpay7x162s32L234 : Dual 32 162 7 4528 234 239 170 213118 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s32L234 : Against 32 162 7 4528 170 234 239 70 :=
  single_box (by decide) coeffpay7x162s32L234
private theorem pay7x162s32 : Done 32 39 7 162 170 70 :=
  through (d:=69) pay7x162s32Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x162s32L166 (glue_i pay7x162s32L199 pay7x162s32L215)) (glue_i pay7x162s32L223 (glue_i pay7x162s32L229 pay7x162s32L234))) (by decide)
private theorem rawpay7x171s32Bill_32_171 : ∀ u : Fin 4, Calc.Quick.Verify 32 7 (171+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (171+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (171+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 171 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_32_171 : Window 32 32 7 171 174 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_32_171
private theorem rawpay7x171s32Bill_32_175 : ∀ u : Fin 4, Calc.Quick.Verify 32 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (175+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 175 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_32_175 : Window 32 32 7 175 178 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_32_175
private theorem rawpay7x171s32Bill_32_179 : ∀ u : Fin 1, Calc.Quick.Verify 32 7 (179+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (179+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (179+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 179 1 4403 (by decide +kernel)
private theorem pay7x171s32Bill_32_179 : Window 32 32 7 179 179 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_32_179
private theorem rawpay7x171s32Bill_33_171 : ∀ u : Fin 4, Calc.Quick.Verify 33 7 (171+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (171+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (171+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 171 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_33_171 : Window 33 33 7 171 174 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_33_171
private theorem rawpay7x171s32Bill_33_175 : ∀ u : Fin 4, Calc.Quick.Verify 33 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (175+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 175 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_33_175 : Window 33 33 7 175 178 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_33_175
private theorem rawpay7x171s32Bill_33_179 : ∀ u : Fin 1, Calc.Quick.Verify 33 7 (179+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (179+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (179+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 179 1 4403 (by decide +kernel)
private theorem pay7x171s32Bill_33_179 : Window 33 33 7 179 179 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_33_179
private theorem rawpay7x171s32Bill_34_171 : ∀ u : Fin 4, Calc.Quick.Verify 34 7 (171+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (171+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (171+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 171 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_34_171 : Window 34 34 7 171 174 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_34_171
private theorem rawpay7x171s32Bill_34_175 : ∀ u : Fin 4, Calc.Quick.Verify 34 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (175+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 175 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_34_175 : Window 34 34 7 175 178 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_34_175
private theorem rawpay7x171s32Bill_34_179 : ∀ u : Fin 1, Calc.Quick.Verify 34 7 (179+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (179+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (179+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 179 1 4403 (by decide +kernel)
private theorem pay7x171s32Bill_34_179 : Window 34 34 7 179 179 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_34_179
private theorem rawpay7x171s32Bill_35_171 : ∀ u : Fin 4, Calc.Quick.Verify 35 7 (171+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (171+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (171+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 171 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_35_171 : Window 35 35 7 171 174 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_35_171
private theorem rawpay7x171s32Bill_35_175 : ∀ u : Fin 4, Calc.Quick.Verify 35 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (175+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 175 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_35_175 : Window 35 35 7 175 178 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_35_175
private theorem rawpay7x171s32Bill_35_179 : ∀ u : Fin 1, Calc.Quick.Verify 35 7 (179+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (179+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (179+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 179 1 4403 (by decide +kernel)
private theorem pay7x171s32Bill_35_179 : Window 35 35 7 179 179 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_35_179
private theorem rawpay7x171s32Bill_36_171 : ∀ u : Fin 4, Calc.Quick.Verify 36 7 (171+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (171+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (171+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 171 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_36_171 : Window 36 36 7 171 174 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_36_171
private theorem rawpay7x171s32Bill_36_175 : ∀ u : Fin 4, Calc.Quick.Verify 36 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (175+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 175 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_36_175 : Window 36 36 7 175 178 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_36_175
private theorem rawpay7x171s32Bill_36_179 : ∀ u : Fin 1, Calc.Quick.Verify 36 7 (179+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (179+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (179+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 179 1 4403 (by decide +kernel)
private theorem pay7x171s32Bill_36_179 : Window 36 36 7 179 179 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_36_179
private theorem rawpay7x171s32Bill_37_171 : ∀ u : Fin 4, Calc.Quick.Verify 37 7 (171+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (171+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (171+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 171 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_37_171 : Window 37 37 7 171 174 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_37_171
private theorem rawpay7x171s32Bill_37_175 : ∀ u : Fin 4, Calc.Quick.Verify 37 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (175+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 175 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_37_175 : Window 37 37 7 175 178 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_37_175
private theorem rawpay7x171s32Bill_37_179 : ∀ u : Fin 1, Calc.Quick.Verify 37 7 (179+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (179+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (179+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 179 1 4403 (by decide +kernel)
private theorem pay7x171s32Bill_37_179 : Window 37 37 7 179 179 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_37_179
private theorem rawpay7x171s32Bill_38_171 : ∀ u : Fin 4, Calc.Quick.Verify 38 7 (171+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (171+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (171+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 171 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_38_171 : Window 38 38 7 171 174 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_38_171
private theorem rawpay7x171s32Bill_38_175 : ∀ u : Fin 4, Calc.Quick.Verify 38 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (175+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 175 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_38_175 : Window 38 38 7 175 178 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_38_175
private theorem rawpay7x171s32Bill_38_179 : ∀ u : Fin 1, Calc.Quick.Verify 38 7 (179+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (179+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (179+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 179 1 4403 (by decide +kernel)
private theorem pay7x171s32Bill_38_179 : Window 38 38 7 179 179 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_38_179
private theorem rawpay7x171s32Bill_39_171 : ∀ u : Fin 4, Calc.Quick.Verify 39 7 (171+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (171+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (171+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 171 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_39_171 : Window 39 39 7 171 174 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_39_171
private theorem rawpay7x171s32Bill_39_175 : ∀ u : Fin 4, Calc.Quick.Verify 39 7 (175+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (175+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (175+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 175 4 4403 (by decide +kernel)
private theorem pay7x171s32Bill_39_175 : Window 39 39 7 175 178 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_39_175
private theorem rawpay7x171s32Bill_39_179 : ∀ u : Fin 1, Calc.Quick.Verify 39 7 (179+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (179+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (179+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 179 1 4403 (by decide +kernel)
private theorem pay7x171s32Bill_39_179 : Window 39 39 7 179 179 4403 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x171s32Bill_39_179
private theorem pay7x171s32Bill : Window 32 39 7 171 179 4403 :=
  (windowS (windowS (windowS (windowJ pay7x171s32Bill_32_171 (windowJ pay7x171s32Bill_32_175 pay7x171s32Bill_32_179)) (windowJ pay7x171s32Bill_33_171 (windowJ pay7x171s32Bill_33_175 pay7x171s32Bill_33_179))) (windowS (windowJ pay7x171s32Bill_34_171 (windowJ pay7x171s32Bill_34_175 pay7x171s32Bill_34_179)) (windowJ pay7x171s32Bill_35_171 (windowJ pay7x171s32Bill_35_175 pay7x171s32Bill_35_179)))) (windowS (windowS (windowJ pay7x171s32Bill_36_171 (windowJ pay7x171s32Bill_36_175 pay7x171s32Bill_36_179)) (windowJ pay7x171s32Bill_37_171 (windowJ pay7x171s32Bill_37_175 pay7x171s32Bill_37_179))) (windowS (windowJ pay7x171s32Bill_38_171 (windowJ pay7x171s32Bill_38_175 pay7x171s32Bill_38_179)) (windowJ pay7x171s32Bill_39_171 (windowJ pay7x171s32Bill_39_175 pay7x171s32Bill_39_179)))))
private theorem coeffpay7x171s32L175 : Dual 32 171 7 4403 175 208 179 262830 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x171s32L175 : Against 32 171 7 4403 179 175 208 70 :=
  single_box (by decide) coeffpay7x171s32L175
private theorem coeffpay7x171s32L209 : Dual 32 171 7 4403 209 224 179 262830 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x171s32L209 : Against 32 171 7 4403 179 209 224 70 :=
  single_box (by decide) coeffpay7x171s32L209
private theorem coeffpay7x171s32L225 : Dual 32 171 7 4403 225 233 179 262830 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x171s32L225 : Against 32 171 7 4403 179 225 233 70 :=
  single_box (by decide) coeffpay7x171s32L225
private theorem pay7x171s32 : Done 32 39 7 171 179 70 :=
  through (d:=54) pay7x171s32Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i pay7x171s32L175 (glue_i pay7x171s32L209 pay7x171s32L225)) (by decide)
private theorem rawpay7x180s32Bill_32_180 : ∀ u : Fin 2, Calc.Quick.Verify 32 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 32 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 32 (180+u.val)) 4273 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 32 7 180 2 4273 (by decide +kernel)
private theorem pay7x180s32Bill_32_180 : Window 32 32 7 180 181 4273 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x180s32Bill_32_180
private theorem rawpay7x180s32Bill_33_180 : ∀ u : Fin 2, Calc.Quick.Verify 33 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 33 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 33 (180+u.val)) 4273 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 33 7 180 2 4273 (by decide +kernel)
private theorem pay7x180s32Bill_33_180 : Window 33 33 7 180 181 4273 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x180s32Bill_33_180
private theorem rawpay7x180s32Bill_34_180 : ∀ u : Fin 2, Calc.Quick.Verify 34 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 34 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 34 (180+u.val)) 4273 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 34 7 180 2 4273 (by decide +kernel)
private theorem pay7x180s32Bill_34_180 : Window 34 34 7 180 181 4273 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x180s32Bill_34_180
private theorem rawpay7x180s32Bill_35_180 : ∀ u : Fin 2, Calc.Quick.Verify 35 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 35 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 35 (180+u.val)) 4273 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 35 7 180 2 4273 (by decide +kernel)
private theorem pay7x180s32Bill_35_180 : Window 35 35 7 180 181 4273 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x180s32Bill_35_180
private theorem rawpay7x180s32Bill_36_180 : ∀ u : Fin 2, Calc.Quick.Verify 36 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 36 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 36 (180+u.val)) 4273 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 36 7 180 2 4273 (by decide +kernel)
private theorem pay7x180s32Bill_36_180 : Window 36 36 7 180 181 4273 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x180s32Bill_36_180
private theorem rawpay7x180s32Bill_37_180 : ∀ u : Fin 2, Calc.Quick.Verify 37 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 37 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 37 (180+u.val)) 4273 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 37 7 180 2 4273 (by decide +kernel)
private theorem pay7x180s32Bill_37_180 : Window 37 37 7 180 181 4273 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x180s32Bill_37_180
private theorem rawpay7x180s32Bill_38_180 : ∀ u : Fin 2, Calc.Quick.Verify 38 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 38 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 38 (180+u.val)) 4273 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 38 7 180 2 4273 (by decide +kernel)
private theorem pay7x180s32Bill_38_180 : Window 38 38 7 180 181 4273 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x180s32Bill_38_180
private theorem rawpay7x180s32Bill_39_180 : ∀ u : Fin 2, Calc.Quick.Verify 39 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 39 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 39 (180+u.val)) 4273 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 39 7 180 2 4273 (by decide +kernel)
private theorem pay7x180s32Bill_39_180 : Window 39 39 7 180 181 4273 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x180s32Bill_39_180
private theorem pay7x180s32Bill : Window 32 39 7 180 181 4273 :=
  (windowS (windowS (windowS pay7x180s32Bill_32_180 pay7x180s32Bill_33_180) (windowS pay7x180s32Bill_34_180 pay7x180s32Bill_35_180)) (windowS (windowS pay7x180s32Bill_36_180 pay7x180s32Bill_37_180) (windowS pay7x180s32Bill_38_180 pay7x180s32Bill_39_180)))
private theorem coeffpay7x180s32L184 : Dual 32 180 7 4273 184 215 181 324717 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x180s32L184 : Against 32 180 7 4273 181 184 215 70 :=
  single_box (by decide) coeffpay7x180s32L184
private theorem pay7x180s32 : Done 32 39 7 180 181 70 :=
  through (d:=34) pay7x180s32Bill (by decide) (by decide) (by decide) (by decide)
    pay7x180s32L184 (by decide)
theorem paid7from32 : Done 32 39 7 138 181 70 :=
  (glue_j (glue_j pay7x138s32 (glue_j pay7x147s32 pay7x153s32)) (glue_j pay7x162s32 (glue_j pay7x171s32 pay7x180s32)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
