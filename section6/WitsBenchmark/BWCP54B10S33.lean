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
private theorem coeffpay10x138s33L142 : Dual 33 138 10 4880 142 177 146 244664 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x138s33L142 : Against 33 138 10 4880 146 142 177 70 :=
  single_box (by decide) coeffpay10x138s33L142
private theorem coeffpay10x138s33L178 : Dual 33 138 10 4880 178 195 146 244664 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x138s33L178 : Against 33 138 10 4880 146 178 195 70 :=
  single_box (by decide) coeffpay10x138s33L178
private theorem pay10x138s33 : Done 33 39 10 138 146 70 :=
  through (d:=49) wBackIIIb1 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay10x138s33L142 pay10x138s33L178) (by decide)
private theorem coeffpay10x147s33L151 : Dual 33 147 10 4880 151 184 152 300787 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s33L151 : Against 33 147 10 4880 152 151 184 70 :=
  single_box (by decide) coeffpay10x147s33L151
private theorem coeffpay10x147s33L185 : Dual 33 147 10 4880 185 202 152 300787 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s33L185 : Against 33 147 10 4880 152 185 202 70 :=
  single_box (by decide) coeffpay10x147s33L185
private theorem coeffpay10x147s33L203 : Dual 33 147 10 4880 203 210 152 300787 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s33L203 : Against 33 147 10 4880 152 203 210 70 :=
  single_box (by decide) coeffpay10x147s33L203
private theorem coeffpay10x147s33L211 : Dual 33 147 10 4880 211 214 152 300787 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s33L211 : Against 33 147 10 4880 152 211 214 70 :=
  single_box (by decide) coeffpay10x147s33L211
private theorem coeffpay10x147s33L215 : Dual 33 147 10 4880 215 216 152 300787 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s33L215 : Against 33 147 10 4880 152 215 216 70 :=
  single_box (by decide) coeffpay10x147s33L215
private theorem pay10x147s33 : Done 33 39 10 147 152 70 :=
  through (d:=64) wBackIIIb1 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x147s33L151 pay10x147s33L185) (glue_i pay10x147s33L203 (glue_i pay10x147s33L211 pay10x147s33L215))) (by decide)
private theorem rawpay10x153s33Bill_33_153 : ∀ u : Fin 4, Calc.Quick.Verify 33 10 (153+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 33 (153+u.val)) ((fun s j => 180+(15*s+7*j)/10) 33 (153+u.val)) 4670 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 33 10 153 4 4670 (by decide +kernel)
private theorem pay10x153s33Bill_33_153 : Window 33 33 10 153 156 4670 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x153s33Bill_33_153
private theorem rawpay10x153s33Bill_33_157 : ∀ u : Fin 2, Calc.Quick.Verify 33 10 (157+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 33 (157+u.val)) ((fun s j => 180+(15*s+7*j)/10) 33 (157+u.val)) 4670 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 33 10 157 2 4670 (by decide +kernel)
private theorem pay10x153s33Bill_33_157 : Window 33 33 10 157 158 4670 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x153s33Bill_33_157
private theorem rawpay10x153s33Bill_34_153 : ∀ u : Fin 4, Calc.Quick.Verify 34 10 (153+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 34 (153+u.val)) ((fun s j => 180+(15*s+7*j)/10) 34 (153+u.val)) 4670 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 34 10 153 4 4670 (by decide +kernel)
private theorem pay10x153s33Bill_34_153 : Window 34 34 10 153 156 4670 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x153s33Bill_34_153
private theorem rawpay10x153s33Bill_34_157 : ∀ u : Fin 2, Calc.Quick.Verify 34 10 (157+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 34 (157+u.val)) ((fun s j => 180+(15*s+7*j)/10) 34 (157+u.val)) 4670 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 34 10 157 2 4670 (by decide +kernel)
private theorem pay10x153s33Bill_34_157 : Window 34 34 10 157 158 4670 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x153s33Bill_34_157
private theorem rawpay10x153s33Bill_35_153 : ∀ u : Fin 4, Calc.Quick.Verify 35 10 (153+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 35 (153+u.val)) ((fun s j => 180+(15*s+7*j)/10) 35 (153+u.val)) 4670 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 35 10 153 4 4670 (by decide +kernel)
private theorem pay10x153s33Bill_35_153 : Window 35 35 10 153 156 4670 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x153s33Bill_35_153
private theorem rawpay10x153s33Bill_35_157 : ∀ u : Fin 2, Calc.Quick.Verify 35 10 (157+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 35 (157+u.val)) ((fun s j => 180+(15*s+7*j)/10) 35 (157+u.val)) 4670 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 35 10 157 2 4670 (by decide +kernel)
private theorem pay10x153s33Bill_35_157 : Window 35 35 10 157 158 4670 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x153s33Bill_35_157
private theorem rawpay10x153s33Bill_36_153 : ∀ u : Fin 4, Calc.Quick.Verify 36 10 (153+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 36 (153+u.val)) ((fun s j => 180+(15*s+7*j)/10) 36 (153+u.val)) 4670 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 36 10 153 4 4670 (by decide +kernel)
private theorem pay10x153s33Bill_36_153 : Window 36 36 10 153 156 4670 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x153s33Bill_36_153
private theorem rawpay10x153s33Bill_36_157 : ∀ u : Fin 2, Calc.Quick.Verify 36 10 (157+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 36 (157+u.val)) ((fun s j => 180+(15*s+7*j)/10) 36 (157+u.val)) 4670 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 36 10 157 2 4670 (by decide +kernel)
private theorem pay10x153s33Bill_36_157 : Window 36 36 10 157 158 4670 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x153s33Bill_36_157
private theorem rawpay10x153s33Bill_37_153 : ∀ u : Fin 4, Calc.Quick.Verify 37 10 (153+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 37 (153+u.val)) ((fun s j => 180+(15*s+7*j)/10) 37 (153+u.val)) 4670 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 37 10 153 4 4670 (by decide +kernel)
private theorem pay10x153s33Bill_37_153 : Window 37 37 10 153 156 4670 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x153s33Bill_37_153
private theorem rawpay10x153s33Bill_37_157 : ∀ u : Fin 2, Calc.Quick.Verify 37 10 (157+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 37 (157+u.val)) ((fun s j => 180+(15*s+7*j)/10) 37 (157+u.val)) 4670 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 37 10 157 2 4670 (by decide +kernel)
private theorem pay10x153s33Bill_37_157 : Window 37 37 10 157 158 4670 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x153s33Bill_37_157
private theorem rawpay10x153s33Bill_38_153 : ∀ u : Fin 4, Calc.Quick.Verify 38 10 (153+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 38 (153+u.val)) ((fun s j => 180+(15*s+7*j)/10) 38 (153+u.val)) 4670 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 38 10 153 4 4670 (by decide +kernel)
private theorem pay10x153s33Bill_38_153 : Window 38 38 10 153 156 4670 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x153s33Bill_38_153
private theorem rawpay10x153s33Bill_38_157 : ∀ u : Fin 2, Calc.Quick.Verify 38 10 (157+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 38 (157+u.val)) ((fun s j => 180+(15*s+7*j)/10) 38 (157+u.val)) 4670 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 38 10 157 2 4670 (by decide +kernel)
private theorem pay10x153s33Bill_38_157 : Window 38 38 10 157 158 4670 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x153s33Bill_38_157
private theorem rawpay10x153s33Bill_39_153 : ∀ u : Fin 4, Calc.Quick.Verify 39 10 (153+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 39 (153+u.val)) ((fun s j => 180+(15*s+7*j)/10) 39 (153+u.val)) 4670 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 39 10 153 4 4670 (by decide +kernel)
private theorem pay10x153s33Bill_39_153 : Window 39 39 10 153 156 4670 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x153s33Bill_39_153
private theorem rawpay10x153s33Bill_39_157 : ∀ u : Fin 2, Calc.Quick.Verify 39 10 (157+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 39 (157+u.val)) ((fun s j => 180+(15*s+7*j)/10) 39 (157+u.val)) 4670 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 39 10 157 2 4670 (by decide +kernel)
private theorem pay10x153s33Bill_39_157 : Window 39 39 10 157 158 4670 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x153s33Bill_39_157
private theorem pay10x153s33Bill : Window 33 39 10 153 158 4670 :=
  (windowS (windowS (windowJ pay10x153s33Bill_33_153 pay10x153s33Bill_33_157) (windowS (windowJ pay10x153s33Bill_34_153 pay10x153s33Bill_34_157) (windowJ pay10x153s33Bill_35_153 pay10x153s33Bill_35_157))) (windowS (windowS (windowJ pay10x153s33Bill_36_153 pay10x153s33Bill_36_157) (windowJ pay10x153s33Bill_37_153 pay10x153s33Bill_37_157)) (windowS (windowJ pay10x153s33Bill_38_153 pay10x153s33Bill_38_157) (windowJ pay10x153s33Bill_39_153 pay10x153s33Bill_39_157))))
private theorem coeffpay10x153s33L157 : Dual 33 153 10 4670 157 193 158 345530 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x153s33L157 : Against 33 153 10 4670 158 157 193 70 :=
  single_box (by decide) coeffpay10x153s33L157
private theorem coeffpay10x153s33L194 : Dual 33 153 10 4670 194 211 158 345530 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x153s33L194 : Against 33 153 10 4670 158 194 211 70 :=
  single_box (by decide) coeffpay10x153s33L194
private theorem coeffpay10x153s33L212 : Dual 33 153 10 4670 212 220 158 345530 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x153s33L212 : Against 33 153 10 4670 158 212 220 70 :=
  single_box (by decide) coeffpay10x153s33L212
private theorem coeffpay10x153s33L221 : Dual 33 153 10 4670 221 226 158 345530 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x153s33L221 : Against 33 153 10 4670 158 221 226 70 :=
  single_box (by decide) coeffpay10x153s33L221
private theorem coeffpay10x153s33L227 : Dual 33 153 10 4670 227 230 158 345530 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x153s33L227 : Against 33 153 10 4670 158 227 230 70 :=
  single_box (by decide) coeffpay10x153s33L227
private theorem coeffpay10x153s33L231 : Dual 33 153 10 4670 231 234 158 345530 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x153s33L231 : Against 33 153 10 4670 158 231 234 70 :=
  single_box (by decide) coeffpay10x153s33L231
private theorem coeffpay10x153s33L235 : Dual 33 153 10 4670 235 235 158 345530 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x153s33L235 : Against 33 153 10 4670 158 235 235 70 :=
  single_box (by decide) coeffpay10x153s33L235
private theorem pay10x153s33 : Done 33 39 10 153 158 70 :=
  through (d:=77) pay10x153s33Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x153s33L157 (glue_i pay10x153s33L194 pay10x153s33L212)) (glue_i (glue_i pay10x153s33L221 pay10x153s33L227) (glue_i pay10x153s33L231 pay10x153s33L235))) (by decide)
private theorem rawpay10x159s33Bill_33_159 : ∀ u : Fin 4, Calc.Quick.Verify 33 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (159+u.val)) 4640 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 159 4 4640 (by decide +kernel)
private theorem pay10x159s33Bill_33_159 : Window 33 33 10 159 162 4640 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x159s33Bill_33_159
private theorem rawpay10x159s33Bill_33_163 : ∀ u : Fin 2, Calc.Quick.Verify 33 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (163+u.val)) 4640 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 163 2 4640 (by decide +kernel)
private theorem pay10x159s33Bill_33_163 : Window 33 33 10 163 164 4640 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x159s33Bill_33_163
private theorem rawpay10x159s33Bill_34_159 : ∀ u : Fin 4, Calc.Quick.Verify 34 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (159+u.val)) 4640 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 159 4 4640 (by decide +kernel)
private theorem pay10x159s33Bill_34_159 : Window 34 34 10 159 162 4640 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x159s33Bill_34_159
private theorem rawpay10x159s33Bill_34_163 : ∀ u : Fin 2, Calc.Quick.Verify 34 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (163+u.val)) 4640 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 163 2 4640 (by decide +kernel)
private theorem pay10x159s33Bill_34_163 : Window 34 34 10 163 164 4640 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x159s33Bill_34_163
private theorem rawpay10x159s33Bill_35_159 : ∀ u : Fin 4, Calc.Quick.Verify 35 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (159+u.val)) 4640 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 159 4 4640 (by decide +kernel)
private theorem pay10x159s33Bill_35_159 : Window 35 35 10 159 162 4640 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x159s33Bill_35_159
private theorem rawpay10x159s33Bill_35_163 : ∀ u : Fin 2, Calc.Quick.Verify 35 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (163+u.val)) 4640 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 163 2 4640 (by decide +kernel)
private theorem pay10x159s33Bill_35_163 : Window 35 35 10 163 164 4640 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x159s33Bill_35_163
private theorem rawpay10x159s33Bill_36_159 : ∀ u : Fin 4, Calc.Quick.Verify 36 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (159+u.val)) 4640 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 159 4 4640 (by decide +kernel)
private theorem pay10x159s33Bill_36_159 : Window 36 36 10 159 162 4640 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x159s33Bill_36_159
private theorem rawpay10x159s33Bill_36_163 : ∀ u : Fin 2, Calc.Quick.Verify 36 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (163+u.val)) 4640 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 163 2 4640 (by decide +kernel)
private theorem pay10x159s33Bill_36_163 : Window 36 36 10 163 164 4640 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x159s33Bill_36_163
private theorem rawpay10x159s33Bill_37_159 : ∀ u : Fin 4, Calc.Quick.Verify 37 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (159+u.val)) 4640 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 159 4 4640 (by decide +kernel)
private theorem pay10x159s33Bill_37_159 : Window 37 37 10 159 162 4640 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x159s33Bill_37_159
private theorem rawpay10x159s33Bill_37_163 : ∀ u : Fin 2, Calc.Quick.Verify 37 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (163+u.val)) 4640 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 163 2 4640 (by decide +kernel)
private theorem pay10x159s33Bill_37_163 : Window 37 37 10 163 164 4640 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x159s33Bill_37_163
private theorem rawpay10x159s33Bill_38_159 : ∀ u : Fin 4, Calc.Quick.Verify 38 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (159+u.val)) 4640 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 159 4 4640 (by decide +kernel)
private theorem pay10x159s33Bill_38_159 : Window 38 38 10 159 162 4640 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x159s33Bill_38_159
private theorem rawpay10x159s33Bill_38_163 : ∀ u : Fin 2, Calc.Quick.Verify 38 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (163+u.val)) 4640 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 163 2 4640 (by decide +kernel)
private theorem pay10x159s33Bill_38_163 : Window 38 38 10 163 164 4640 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x159s33Bill_38_163
private theorem rawpay10x159s33Bill_39_159 : ∀ u : Fin 4, Calc.Quick.Verify 39 10 (159+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (159+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (159+u.val)) 4640 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 159 4 4640 (by decide +kernel)
private theorem pay10x159s33Bill_39_159 : Window 39 39 10 159 162 4640 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x159s33Bill_39_159
private theorem rawpay10x159s33Bill_39_163 : ∀ u : Fin 2, Calc.Quick.Verify 39 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (163+u.val)) 4640 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 163 2 4640 (by decide +kernel)
private theorem pay10x159s33Bill_39_163 : Window 39 39 10 163 164 4640 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x159s33Bill_39_163
private theorem pay10x159s33Bill : Window 33 39 10 159 164 4640 :=
  (windowS (windowS (windowJ pay10x159s33Bill_33_159 pay10x159s33Bill_33_163) (windowS (windowJ pay10x159s33Bill_34_159 pay10x159s33Bill_34_163) (windowJ pay10x159s33Bill_35_159 pay10x159s33Bill_35_163))) (windowS (windowS (windowJ pay10x159s33Bill_36_159 pay10x159s33Bill_36_163) (windowJ pay10x159s33Bill_37_159 pay10x159s33Bill_37_163)) (windowS (windowJ pay10x159s33Bill_38_159 pay10x159s33Bill_38_163) (windowJ pay10x159s33Bill_39_159 pay10x159s33Bill_39_163))))
private theorem coeffpay10x159s33L163 : Dual 33 159 10 4640 163 197 164 397251 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x159s33L163 : Against 33 159 10 4640 164 163 197 70 :=
  single_box (by decide) coeffpay10x159s33L163
private theorem coeffpay10x159s33L198 : Dual 33 159 10 4640 198 214 164 397251 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x159s33L198 : Against 33 159 10 4640 164 198 214 70 :=
  single_box (by decide) coeffpay10x159s33L198
private theorem coeffpay10x159s33L215 : Dual 33 159 10 4640 215 222 164 397251 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x159s33L215 : Against 33 159 10 4640 164 215 222 70 :=
  single_box (by decide) coeffpay10x159s33L215
private theorem coeffpay10x159s33L223 : Dual 33 159 10 4640 223 227 164 397251 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x159s33L223 : Against 33 159 10 4640 164 223 227 70 :=
  single_box (by decide) coeffpay10x159s33L223
private theorem coeffpay10x159s33L228 : Dual 33 159 10 4640 228 231 164 397251 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x159s33L228 : Against 33 159 10 4640 164 228 231 70 :=
  single_box (by decide) coeffpay10x159s33L228
private theorem coeffpay10x159s33L232 : Dual 33 159 10 4640 232 234 164 397251 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x159s33L232 : Against 33 159 10 4640 164 232 234 70 :=
  single_box (by decide) coeffpay10x159s33L232
private theorem coeffpay10x159s33L235 : Dual 33 159 10 4640 235 237 164 397251 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x159s33L235 : Against 33 159 10 4640 164 235 237 70 :=
  single_box (by decide) coeffpay10x159s33L235
private theorem coeffpay10x159s33L238 : Dual 33 159 10 4640 238 241 164 397251 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x159s33L238 : Against 33 159 10 4640 164 238 241 70 :=
  single_box (by decide) coeffpay10x159s33L238
private theorem coeffpay10x159s33L242 : Dual 33 159 10 4640 242 244 164 397251 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x159s33L242 : Against 33 159 10 4640 164 242 244 70 :=
  single_box (by decide) coeffpay10x159s33L242
private theorem pay10x159s33 : Done 33 39 10 159 164 70 :=
  through (d:=80) pay10x159s33Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay10x159s33L163 pay10x159s33L198) (glue_i pay10x159s33L215 pay10x159s33L223)) (glue_i (glue_i pay10x159s33L228 pay10x159s33L232) (glue_i pay10x159s33L235 (glue_i pay10x159s33L238 pay10x159s33L242)))) (by decide)
private theorem rawpay10x165s33Bill_33_165 : ∀ u : Fin 4, Calc.Quick.Verify 33 10 (165+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (165+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (165+u.val)) 4551 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 165 4 4551 (by decide +kernel)
private theorem pay10x165s33Bill_33_165 : Window 33 33 10 165 168 4551 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s33Bill_33_165
private theorem rawpay10x165s33Bill_33_169 : ∀ u : Fin 4, Calc.Quick.Verify 33 10 (169+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (169+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (169+u.val)) 4551 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 169 4 4551 (by decide +kernel)
private theorem pay10x165s33Bill_33_169 : Window 33 33 10 169 172 4551 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s33Bill_33_169
private theorem rawpay10x165s33Bill_33_173 : ∀ u : Fin 1, Calc.Quick.Verify 33 10 (173+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 33 (173+u.val)) ((fun s j => 175+(15*s+7*j)/10) 33 (173+u.val)) 4551 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 33 10 173 1 4551 (by decide +kernel)
private theorem pay10x165s33Bill_33_173 : Window 33 33 10 173 173 4551 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s33Bill_33_173
private theorem rawpay10x165s33Bill_34_165 : ∀ u : Fin 4, Calc.Quick.Verify 34 10 (165+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (165+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (165+u.val)) 4551 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 165 4 4551 (by decide +kernel)
private theorem pay10x165s33Bill_34_165 : Window 34 34 10 165 168 4551 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s33Bill_34_165
private theorem rawpay10x165s33Bill_34_169 : ∀ u : Fin 4, Calc.Quick.Verify 34 10 (169+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (169+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (169+u.val)) 4551 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 169 4 4551 (by decide +kernel)
private theorem pay10x165s33Bill_34_169 : Window 34 34 10 169 172 4551 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s33Bill_34_169
private theorem rawpay10x165s33Bill_34_173 : ∀ u : Fin 1, Calc.Quick.Verify 34 10 (173+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 34 (173+u.val)) ((fun s j => 175+(15*s+7*j)/10) 34 (173+u.val)) 4551 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 34 10 173 1 4551 (by decide +kernel)
private theorem pay10x165s33Bill_34_173 : Window 34 34 10 173 173 4551 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s33Bill_34_173
private theorem rawpay10x165s33Bill_35_165 : ∀ u : Fin 4, Calc.Quick.Verify 35 10 (165+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (165+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (165+u.val)) 4551 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 165 4 4551 (by decide +kernel)
private theorem pay10x165s33Bill_35_165 : Window 35 35 10 165 168 4551 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s33Bill_35_165
private theorem rawpay10x165s33Bill_35_169 : ∀ u : Fin 4, Calc.Quick.Verify 35 10 (169+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (169+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (169+u.val)) 4551 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 169 4 4551 (by decide +kernel)
private theorem pay10x165s33Bill_35_169 : Window 35 35 10 169 172 4551 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s33Bill_35_169
private theorem rawpay10x165s33Bill_35_173 : ∀ u : Fin 1, Calc.Quick.Verify 35 10 (173+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 35 (173+u.val)) ((fun s j => 175+(15*s+7*j)/10) 35 (173+u.val)) 4551 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 35 10 173 1 4551 (by decide +kernel)
private theorem pay10x165s33Bill_35_173 : Window 35 35 10 173 173 4551 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s33Bill_35_173
private theorem rawpay10x165s33Bill_36_165 : ∀ u : Fin 4, Calc.Quick.Verify 36 10 (165+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (165+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (165+u.val)) 4551 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 165 4 4551 (by decide +kernel)
private theorem pay10x165s33Bill_36_165 : Window 36 36 10 165 168 4551 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s33Bill_36_165
private theorem rawpay10x165s33Bill_36_169 : ∀ u : Fin 4, Calc.Quick.Verify 36 10 (169+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (169+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (169+u.val)) 4551 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 169 4 4551 (by decide +kernel)
private theorem pay10x165s33Bill_36_169 : Window 36 36 10 169 172 4551 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s33Bill_36_169
private theorem rawpay10x165s33Bill_36_173 : ∀ u : Fin 1, Calc.Quick.Verify 36 10 (173+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 36 (173+u.val)) ((fun s j => 175+(15*s+7*j)/10) 36 (173+u.val)) 4551 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 36 10 173 1 4551 (by decide +kernel)
private theorem pay10x165s33Bill_36_173 : Window 36 36 10 173 173 4551 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s33Bill_36_173
private theorem rawpay10x165s33Bill_37_165 : ∀ u : Fin 4, Calc.Quick.Verify 37 10 (165+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (165+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (165+u.val)) 4551 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 165 4 4551 (by decide +kernel)
private theorem pay10x165s33Bill_37_165 : Window 37 37 10 165 168 4551 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s33Bill_37_165
private theorem rawpay10x165s33Bill_37_169 : ∀ u : Fin 4, Calc.Quick.Verify 37 10 (169+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (169+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (169+u.val)) 4551 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 169 4 4551 (by decide +kernel)
private theorem pay10x165s33Bill_37_169 : Window 37 37 10 169 172 4551 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s33Bill_37_169
private theorem rawpay10x165s33Bill_37_173 : ∀ u : Fin 1, Calc.Quick.Verify 37 10 (173+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 37 (173+u.val)) ((fun s j => 175+(15*s+7*j)/10) 37 (173+u.val)) 4551 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 37 10 173 1 4551 (by decide +kernel)
private theorem pay10x165s33Bill_37_173 : Window 37 37 10 173 173 4551 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s33Bill_37_173
private theorem rawpay10x165s33Bill_38_165 : ∀ u : Fin 4, Calc.Quick.Verify 38 10 (165+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (165+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (165+u.val)) 4551 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 165 4 4551 (by decide +kernel)
private theorem pay10x165s33Bill_38_165 : Window 38 38 10 165 168 4551 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s33Bill_38_165
private theorem rawpay10x165s33Bill_38_169 : ∀ u : Fin 4, Calc.Quick.Verify 38 10 (169+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (169+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (169+u.val)) 4551 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 169 4 4551 (by decide +kernel)
private theorem pay10x165s33Bill_38_169 : Window 38 38 10 169 172 4551 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s33Bill_38_169
private theorem rawpay10x165s33Bill_38_173 : ∀ u : Fin 1, Calc.Quick.Verify 38 10 (173+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 38 (173+u.val)) ((fun s j => 175+(15*s+7*j)/10) 38 (173+u.val)) 4551 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 38 10 173 1 4551 (by decide +kernel)
private theorem pay10x165s33Bill_38_173 : Window 38 38 10 173 173 4551 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s33Bill_38_173
private theorem rawpay10x165s33Bill_39_165 : ∀ u : Fin 4, Calc.Quick.Verify 39 10 (165+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (165+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (165+u.val)) 4551 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 165 4 4551 (by decide +kernel)
private theorem pay10x165s33Bill_39_165 : Window 39 39 10 165 168 4551 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s33Bill_39_165
private theorem rawpay10x165s33Bill_39_169 : ∀ u : Fin 4, Calc.Quick.Verify 39 10 (169+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (169+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (169+u.val)) 4551 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 169 4 4551 (by decide +kernel)
private theorem pay10x165s33Bill_39_169 : Window 39 39 10 169 172 4551 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s33Bill_39_169
private theorem rawpay10x165s33Bill_39_173 : ∀ u : Fin 1, Calc.Quick.Verify 39 10 (173+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 39 (173+u.val)) ((fun s j => 175+(15*s+7*j)/10) 39 (173+u.val)) 4551 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 39 10 173 1 4551 (by decide +kernel)
private theorem pay10x165s33Bill_39_173 : Window 39 39 10 173 173 4551 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s33Bill_39_173
private theorem pay10x165s33Bill : Window 33 39 10 165 173 4551 :=
  (windowS (windowS (windowJ pay10x165s33Bill_33_165 (windowJ pay10x165s33Bill_33_169 pay10x165s33Bill_33_173)) (windowS (windowJ pay10x165s33Bill_34_165 (windowJ pay10x165s33Bill_34_169 pay10x165s33Bill_34_173)) (windowJ pay10x165s33Bill_35_165 (windowJ pay10x165s33Bill_35_169 pay10x165s33Bill_35_173)))) (windowS (windowS (windowJ pay10x165s33Bill_36_165 (windowJ pay10x165s33Bill_36_169 pay10x165s33Bill_36_173)) (windowJ pay10x165s33Bill_37_165 (windowJ pay10x165s33Bill_37_169 pay10x165s33Bill_37_173))) (windowS (windowJ pay10x165s33Bill_38_165 (windowJ pay10x165s33Bill_38_169 pay10x165s33Bill_38_173)) (windowJ pay10x165s33Bill_39_165 (windowJ pay10x165s33Bill_39_169 pay10x165s33Bill_39_173)))))
private theorem coeffpay10x165s33L169 : Dual 33 165 10 4551 169 203 173 457087 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x165s33L169 : Against 33 165 10 4551 173 169 203 70 :=
  single_box (by decide) coeffpay10x165s33L169
private theorem coeffpay10x165s33L204 : Dual 33 165 10 4551 204 219 173 457087 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x165s33L204 : Against 33 165 10 4551 173 204 219 70 :=
  single_box (by decide) coeffpay10x165s33L204
private theorem coeffpay10x165s33L220 : Dual 33 165 10 4551 220 227 173 457087 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x165s33L220 : Against 33 165 10 4551 173 220 227 70 :=
  single_box (by decide) coeffpay10x165s33L220
private theorem coeffpay10x165s33L228 : Dual 33 165 10 4551 228 232 173 457087 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x165s33L228 : Against 33 165 10 4551 173 228 232 70 :=
  single_box (by decide) coeffpay10x165s33L228
private theorem coeffpay10x165s33L233 : Dual 33 165 10 4551 233 237 173 457087 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x165s33L233 : Against 33 165 10 4551 173 233 237 70 :=
  single_box (by decide) coeffpay10x165s33L233
private theorem coeffpay10x165s33L238 : Dual 33 165 10 4551 238 242 173 457087 24 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x165s33L238 : Against 33 165 10 4551 173 238 242 70 :=
  single_box (by decide) coeffpay10x165s33L238
private theorem coeffpay10x165s33L243 : Dual 33 165 10 4551 243 244 173 457087 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x165s33L243 : Against 33 165 10 4551 173 243 244 70 :=
  single_box (by decide) coeffpay10x165s33L243
private theorem pay10x165s33 : Done 33 39 10 165 173 70 :=
  through (d:=71) pay10x165s33Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x165s33L169 (glue_i pay10x165s33L204 pay10x165s33L220)) (glue_i (glue_i pay10x165s33L228 pay10x165s33L233) (glue_i pay10x165s33L238 pay10x165s33L243))) (by decide)
private theorem coeffpay10x174s33L178 : Dual 33 174 10 4457 178 211 181 565029 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x174s33L178 : Against 33 174 10 4457 181 178 211 70 :=
  single_box (by decide) coeffpay10x174s33L178
private theorem coeffpay10x174s33L212 : Dual 33 174 10 4457 212 226 181 565029 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x174s33L212 : Against 33 174 10 4457 181 212 226 70 :=
  single_box (by decide) coeffpay10x174s33L212
private theorem coeffpay10x174s33L227 : Dual 33 174 10 4457 227 236 181 565029 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x174s33L227 : Against 33 174 10 4457 181 227 236 70 :=
  single_box (by decide) coeffpay10x174s33L227
private theorem coeffpay10x174s33L237 : Dual 33 174 10 4457 237 242 181 565029 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x174s33L237 : Against 33 174 10 4457 181 237 242 70 :=
  single_box (by decide) coeffpay10x174s33L237
private theorem pay10x174s33 : Done 33 39 10 174 181 70 :=
  through (d:=61) wBackIIIb2 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x174s33L178 pay10x174s33L212) (glue_i pay10x174s33L227 pay10x174s33L237)) (by decide)
theorem paid10from33 : Done 33 39 10 138 181 70 :=
  (glue_j (glue_j pay10x138s33 (glue_j pay10x147s33 pay10x153s33)) (glue_j pay10x159s33 (glue_j pay10x165s33 pay10x174s33)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
