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
private theorem coeffpay7x138s12L142 : Dual 12 138 7 4789 142 161 143 38323 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s12L142 : Against 12 138 7 4789 143 142 161 70 :=
  single_box (by decide) coeffpay7x138s12L142
private theorem coeffpay7x138s12L162 : Dual 12 138 7 4789 162 174 143 38323 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s12L162 : Against 12 138 7 4789 143 162 174 70 :=
  single_box (by decide) coeffpay7x138s12L162
private theorem coeffpay7x138s12L175 : Dual 12 138 7 4789 175 181 143 38323 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s12L175 : Against 12 138 7 4789 143 175 181 70 :=
  single_box (by decide) coeffpay7x138s12L175
private theorem coeffpay7x138s12L182 : Dual 12 138 7 4789 182 182 143 38323 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s12L182 : Against 12 138 7 4789 143 182 182 70 :=
  single_box (by decide) coeffpay7x138s12L182
private theorem pay7x138s12 : Done 12 15 7 138 143 70 :=
  through (d:=39) wBackIIb3 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x138s12L142 pay7x138s12L162) (glue_i pay7x138s12L175 pay7x138s12L182)) (by decide)
private theorem rawpay7x144s12Bill_12_144 : ∀ u : Fin 4, Calc.Quick.Verify 12 7 (144+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 12 (144+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (144+u.val)) 4543 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 7 144 4 4543 (by decide +kernel)
private theorem pay7x144s12Bill_12_144 : Window 12 12 7 144 147 4543 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x144s12Bill_12_144
private theorem rawpay7x144s12Bill_12_148 : ∀ u : Fin 2, Calc.Quick.Verify 12 7 (148+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 12 (148+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (148+u.val)) 4543 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 7 148 2 4543 (by decide +kernel)
private theorem pay7x144s12Bill_12_148 : Window 12 12 7 148 149 4543 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x144s12Bill_12_148
private theorem rawpay7x144s12Bill_13_144 : ∀ u : Fin 4, Calc.Quick.Verify 13 7 (144+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 13 (144+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (144+u.val)) 4543 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 7 144 4 4543 (by decide +kernel)
private theorem pay7x144s12Bill_13_144 : Window 13 13 7 144 147 4543 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x144s12Bill_13_144
private theorem rawpay7x144s12Bill_13_148 : ∀ u : Fin 2, Calc.Quick.Verify 13 7 (148+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 13 (148+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (148+u.val)) 4543 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 7 148 2 4543 (by decide +kernel)
private theorem pay7x144s12Bill_13_148 : Window 13 13 7 148 149 4543 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x144s12Bill_13_148
private theorem rawpay7x144s12Bill_14_144 : ∀ u : Fin 4, Calc.Quick.Verify 14 7 (144+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 14 (144+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (144+u.val)) 4543 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 7 144 4 4543 (by decide +kernel)
private theorem pay7x144s12Bill_14_144 : Window 14 14 7 144 147 4543 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x144s12Bill_14_144
private theorem rawpay7x144s12Bill_14_148 : ∀ u : Fin 2, Calc.Quick.Verify 14 7 (148+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 14 (148+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (148+u.val)) 4543 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 7 148 2 4543 (by decide +kernel)
private theorem pay7x144s12Bill_14_148 : Window 14 14 7 148 149 4543 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x144s12Bill_14_148
private theorem rawpay7x144s12Bill_15_144 : ∀ u : Fin 4, Calc.Quick.Verify 15 7 (144+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 15 (144+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (144+u.val)) 4543 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 7 144 4 4543 (by decide +kernel)
private theorem pay7x144s12Bill_15_144 : Window 15 15 7 144 147 4543 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x144s12Bill_15_144
private theorem rawpay7x144s12Bill_15_148 : ∀ u : Fin 2, Calc.Quick.Verify 15 7 (148+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 15 (148+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (148+u.val)) 4543 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 7 148 2 4543 (by decide +kernel)
private theorem pay7x144s12Bill_15_148 : Window 15 15 7 148 149 4543 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x144s12Bill_15_148
private theorem pay7x144s12Bill : Window 12 15 7 144 149 4543 :=
  (windowS (windowS (windowJ pay7x144s12Bill_12_144 pay7x144s12Bill_12_148) (windowJ pay7x144s12Bill_13_144 pay7x144s12Bill_13_148)) (windowS (windowJ pay7x144s12Bill_14_144 pay7x144s12Bill_14_148) (windowJ pay7x144s12Bill_15_144 pay7x144s12Bill_15_148)))
private theorem coeffpay7x144s12L148 : Dual 12 144 7 4543 148 172 149 42766 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s12L148 : Against 12 144 7 4543 149 148 172 70 :=
  single_box (by decide) coeffpay7x144s12L148
private theorem coeffpay7x144s12L173 : Dual 12 144 7 4543 173 187 149 42766 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s12L173 : Against 12 144 7 4543 149 173 187 70 :=
  single_box (by decide) coeffpay7x144s12L173
private theorem coeffpay7x144s12L188 : Dual 12 144 7 4543 188 196 149 42766 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s12L188 : Against 12 144 7 4543 149 188 196 70 :=
  single_box (by decide) coeffpay7x144s12L188
private theorem coeffpay7x144s12L197 : Dual 12 144 7 4543 197 202 149 42766 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s12L197 : Against 12 144 7 4543 149 197 202 70 :=
  single_box (by decide) coeffpay7x144s12L197
private theorem coeffpay7x144s12L203 : Dual 12 144 7 4543 203 206 149 42766 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s12L203 : Against 12 144 7 4543 149 203 206 70 :=
  single_box (by decide) coeffpay7x144s12L203
private theorem pay7x144s12 : Done 12 15 7 144 149 70 :=
  through (d:=57) pay7x144s12Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x144s12L148 pay7x144s12L173) (glue_i pay7x144s12L188 (glue_i pay7x144s12L197 pay7x144s12L203))) (by decide)
private theorem rawpay7x150s12Bill_12_150 : ∀ u : Fin 4, Calc.Quick.Verify 12 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 12 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 12 (150+u.val)) 4523 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 12 7 150 4 4523 (by decide +kernel)
private theorem pay7x150s12Bill_12_150 : Window 12 12 7 150 153 4523 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s12Bill_12_150
private theorem rawpay7x150s12Bill_12_154 : ∀ u : Fin 2, Calc.Quick.Verify 12 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 12 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 12 (154+u.val)) 4523 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 12 7 154 2 4523 (by decide +kernel)
private theorem pay7x150s12Bill_12_154 : Window 12 12 7 154 155 4523 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s12Bill_12_154
private theorem rawpay7x150s12Bill_13_150 : ∀ u : Fin 4, Calc.Quick.Verify 13 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 13 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 13 (150+u.val)) 4523 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 13 7 150 4 4523 (by decide +kernel)
private theorem pay7x150s12Bill_13_150 : Window 13 13 7 150 153 4523 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s12Bill_13_150
private theorem rawpay7x150s12Bill_13_154 : ∀ u : Fin 2, Calc.Quick.Verify 13 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 13 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 13 (154+u.val)) 4523 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 13 7 154 2 4523 (by decide +kernel)
private theorem pay7x150s12Bill_13_154 : Window 13 13 7 154 155 4523 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s12Bill_13_154
private theorem rawpay7x150s12Bill_14_150 : ∀ u : Fin 4, Calc.Quick.Verify 14 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 14 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 14 (150+u.val)) 4523 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 14 7 150 4 4523 (by decide +kernel)
private theorem pay7x150s12Bill_14_150 : Window 14 14 7 150 153 4523 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s12Bill_14_150
private theorem rawpay7x150s12Bill_14_154 : ∀ u : Fin 2, Calc.Quick.Verify 14 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 14 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 14 (154+u.val)) 4523 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 14 7 154 2 4523 (by decide +kernel)
private theorem pay7x150s12Bill_14_154 : Window 14 14 7 154 155 4523 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s12Bill_14_154
private theorem rawpay7x150s12Bill_15_150 : ∀ u : Fin 4, Calc.Quick.Verify 15 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 15 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 15 (150+u.val)) 4523 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 15 7 150 4 4523 (by decide +kernel)
private theorem pay7x150s12Bill_15_150 : Window 15 15 7 150 153 4523 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s12Bill_15_150
private theorem rawpay7x150s12Bill_15_154 : ∀ u : Fin 2, Calc.Quick.Verify 15 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 15 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 15 (154+u.val)) 4523 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 15 7 154 2 4523 (by decide +kernel)
private theorem pay7x150s12Bill_15_154 : Window 15 15 7 154 155 4523 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s12Bill_15_154
private theorem pay7x150s12Bill : Window 12 15 7 150 155 4523 :=
  (windowS (windowS (windowJ pay7x150s12Bill_12_150 pay7x150s12Bill_12_154) (windowJ pay7x150s12Bill_13_150 pay7x150s12Bill_13_154)) (windowS (windowJ pay7x150s12Bill_14_150 pay7x150s12Bill_14_154) (windowJ pay7x150s12Bill_15_150 pay7x150s12Bill_15_154)))
private theorem coeffpay7x150s12L154 : Dual 12 150 7 4523 154 177 155 47752 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s12L154 : Against 12 150 7 4523 155 154 177 70 :=
  single_box (by decide) coeffpay7x150s12L154
private theorem coeffpay7x150s12L178 : Dual 12 150 7 4523 178 191 155 47752 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s12L178 : Against 12 150 7 4523 155 178 191 70 :=
  single_box (by decide) coeffpay7x150s12L178
private theorem coeffpay7x150s12L192 : Dual 12 150 7 4523 192 199 155 47752 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s12L192 : Against 12 150 7 4523 155 192 199 70 :=
  single_box (by decide) coeffpay7x150s12L192
private theorem coeffpay7x150s12L200 : Dual 12 150 7 4523 200 204 155 47752 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s12L200 : Against 12 150 7 4523 155 200 204 70 :=
  single_box (by decide) coeffpay7x150s12L200
private theorem coeffpay7x150s12L205 : Dual 12 150 7 4523 205 208 155 47752 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s12L205 : Against 12 150 7 4523 155 205 208 70 :=
  single_box (by decide) coeffpay7x150s12L205
private theorem coeffpay7x150s12L209 : Dual 12 150 7 4523 209 211 155 47752 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s12L209 : Against 12 150 7 4523 155 209 211 70 :=
  single_box (by decide) coeffpay7x150s12L209
private theorem coeffpay7x150s12L212 : Dual 12 150 7 4523 212 214 155 47752 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s12L212 : Against 12 150 7 4523 155 212 214 70 :=
  single_box (by decide) coeffpay7x150s12L212
private theorem coeffpay7x150s12L215 : Dual 12 150 7 4523 215 218 155 47752 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s12L215 : Against 12 150 7 4523 155 215 218 70 :=
  single_box (by decide) coeffpay7x150s12L215
private theorem coeffpay7x150s12L219 : Dual 12 150 7 4523 219 223 155 47752 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s12L219 : Against 12 150 7 4523 155 219 223 70 :=
  single_box (by decide) coeffpay7x150s12L219
private theorem pay7x150s12 : Done 12 15 7 150 155 70 :=
  through (d:=68) pay7x150s12Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay7x150s12L154 pay7x150s12L178) (glue_i pay7x150s12L192 pay7x150s12L200)) (glue_i (glue_i pay7x150s12L205 pay7x150s12L209) (glue_i pay7x150s12L212 (glue_i pay7x150s12L215 pay7x150s12L219)))) (by decide)
private theorem rawpay7x156s12Bill_12_156 : ∀ u : Fin 4, Calc.Quick.Verify 12 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 12 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 12 (156+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 12 7 156 4 4437 (by decide +kernel)
private theorem pay7x156s12Bill_12_156 : Window 12 12 7 156 159 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_12_156
private theorem rawpay7x156s12Bill_12_160 : ∀ u : Fin 4, Calc.Quick.Verify 12 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 12 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 12 (160+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 12 7 160 4 4437 (by decide +kernel)
private theorem pay7x156s12Bill_12_160 : Window 12 12 7 160 163 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_12_160
private theorem rawpay7x156s12Bill_12_164 : ∀ u : Fin 1, Calc.Quick.Verify 12 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 12 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 12 (164+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 12 7 164 1 4437 (by decide +kernel)
private theorem pay7x156s12Bill_12_164 : Window 12 12 7 164 164 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_12_164
private theorem rawpay7x156s12Bill_13_156 : ∀ u : Fin 4, Calc.Quick.Verify 13 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 13 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 13 (156+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 13 7 156 4 4437 (by decide +kernel)
private theorem pay7x156s12Bill_13_156 : Window 13 13 7 156 159 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_13_156
private theorem rawpay7x156s12Bill_13_160 : ∀ u : Fin 4, Calc.Quick.Verify 13 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 13 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 13 (160+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 13 7 160 4 4437 (by decide +kernel)
private theorem pay7x156s12Bill_13_160 : Window 13 13 7 160 163 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_13_160
private theorem rawpay7x156s12Bill_13_164 : ∀ u : Fin 1, Calc.Quick.Verify 13 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 13 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 13 (164+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 13 7 164 1 4437 (by decide +kernel)
private theorem pay7x156s12Bill_13_164 : Window 13 13 7 164 164 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_13_164
private theorem rawpay7x156s12Bill_14_156 : ∀ u : Fin 4, Calc.Quick.Verify 14 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 14 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 14 (156+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 14 7 156 4 4437 (by decide +kernel)
private theorem pay7x156s12Bill_14_156 : Window 14 14 7 156 159 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_14_156
private theorem rawpay7x156s12Bill_14_160 : ∀ u : Fin 4, Calc.Quick.Verify 14 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 14 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 14 (160+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 14 7 160 4 4437 (by decide +kernel)
private theorem pay7x156s12Bill_14_160 : Window 14 14 7 160 163 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_14_160
private theorem rawpay7x156s12Bill_14_164 : ∀ u : Fin 1, Calc.Quick.Verify 14 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 14 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 14 (164+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 14 7 164 1 4437 (by decide +kernel)
private theorem pay7x156s12Bill_14_164 : Window 14 14 7 164 164 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_14_164
private theorem rawpay7x156s12Bill_15_156 : ∀ u : Fin 4, Calc.Quick.Verify 15 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 15 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 15 (156+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 15 7 156 4 4437 (by decide +kernel)
private theorem pay7x156s12Bill_15_156 : Window 15 15 7 156 159 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_15_156
private theorem rawpay7x156s12Bill_15_160 : ∀ u : Fin 4, Calc.Quick.Verify 15 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 15 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 15 (160+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 15 7 160 4 4437 (by decide +kernel)
private theorem pay7x156s12Bill_15_160 : Window 15 15 7 160 163 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_15_160
private theorem rawpay7x156s12Bill_15_164 : ∀ u : Fin 1, Calc.Quick.Verify 15 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 15 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 15 (164+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 15 7 164 1 4437 (by decide +kernel)
private theorem pay7x156s12Bill_15_164 : Window 15 15 7 164 164 4437 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s12Bill_15_164
private theorem pay7x156s12Bill : Window 12 15 7 156 164 4437 :=
  (windowS (windowS (windowJ pay7x156s12Bill_12_156 (windowJ pay7x156s12Bill_12_160 pay7x156s12Bill_12_164)) (windowJ pay7x156s12Bill_13_156 (windowJ pay7x156s12Bill_13_160 pay7x156s12Bill_13_164))) (windowS (windowJ pay7x156s12Bill_14_156 (windowJ pay7x156s12Bill_14_160 pay7x156s12Bill_14_164)) (windowJ pay7x156s12Bill_15_156 (windowJ pay7x156s12Bill_15_160 pay7x156s12Bill_15_164))))
private theorem coeffpay7x156s12L160 : Dual 12 156 7 4437 160 184 164 53352 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s12L160 : Against 12 156 7 4437 164 160 184 70 :=
  single_box (by decide) coeffpay7x156s12L160
private theorem coeffpay7x156s12L185 : Dual 12 156 7 4437 185 197 164 53352 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s12L185 : Against 12 156 7 4437 164 185 197 70 :=
  single_box (by decide) coeffpay7x156s12L185
private theorem coeffpay7x156s12L198 : Dual 12 156 7 4437 198 205 164 53352 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s12L198 : Against 12 156 7 4437 164 198 205 70 :=
  single_box (by decide) coeffpay7x156s12L198
private theorem coeffpay7x156s12L206 : Dual 12 156 7 4437 206 211 164 53352 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s12L206 : Against 12 156 7 4437 164 206 211 70 :=
  single_box (by decide) coeffpay7x156s12L206
private theorem coeffpay7x156s12L212 : Dual 12 156 7 4437 212 217 164 53352 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s12L212 : Against 12 156 7 4437 164 212 217 70 :=
  single_box (by decide) coeffpay7x156s12L212
private theorem coeffpay7x156s12L218 : Dual 12 156 7 4437 218 223 164 53352 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s12L218 : Against 12 156 7 4437 164 218 223 70 :=
  single_box (by decide) coeffpay7x156s12L218
private theorem pay7x156s12 : Done 12 15 7 156 164 70 :=
  through (d:=59) pay7x156s12Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x156s12L160 (glue_i pay7x156s12L185 pay7x156s12L198)) (glue_i pay7x156s12L206 (glue_i pay7x156s12L212 pay7x156s12L218))) (by decide)
private theorem rawpay7x165s12Bill_12_165 : ∀ u : Fin 4, Calc.Quick.Verify 12 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (165+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 165 4 4400 (by decide +kernel)
private theorem pay7x165s12Bill_12_165 : Window 12 12 7 165 168 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_12_165
private theorem rawpay7x165s12Bill_12_169 : ∀ u : Fin 4, Calc.Quick.Verify 12 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (169+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 169 4 4400 (by decide +kernel)
private theorem pay7x165s12Bill_12_169 : Window 12 12 7 169 172 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_12_169
private theorem rawpay7x165s12Bill_12_173 : ∀ u : Fin 1, Calc.Quick.Verify 12 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (173+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 173 1 4400 (by decide +kernel)
private theorem pay7x165s12Bill_12_173 : Window 12 12 7 173 173 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_12_173
private theorem rawpay7x165s12Bill_13_165 : ∀ u : Fin 4, Calc.Quick.Verify 13 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (165+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 165 4 4400 (by decide +kernel)
private theorem pay7x165s12Bill_13_165 : Window 13 13 7 165 168 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_13_165
private theorem rawpay7x165s12Bill_13_169 : ∀ u : Fin 4, Calc.Quick.Verify 13 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (169+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 169 4 4400 (by decide +kernel)
private theorem pay7x165s12Bill_13_169 : Window 13 13 7 169 172 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_13_169
private theorem rawpay7x165s12Bill_13_173 : ∀ u : Fin 1, Calc.Quick.Verify 13 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (173+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 173 1 4400 (by decide +kernel)
private theorem pay7x165s12Bill_13_173 : Window 13 13 7 173 173 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_13_173
private theorem rawpay7x165s12Bill_14_165 : ∀ u : Fin 4, Calc.Quick.Verify 14 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (165+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 165 4 4400 (by decide +kernel)
private theorem pay7x165s12Bill_14_165 : Window 14 14 7 165 168 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_14_165
private theorem rawpay7x165s12Bill_14_169 : ∀ u : Fin 4, Calc.Quick.Verify 14 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (169+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 169 4 4400 (by decide +kernel)
private theorem pay7x165s12Bill_14_169 : Window 14 14 7 169 172 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_14_169
private theorem rawpay7x165s12Bill_14_173 : ∀ u : Fin 1, Calc.Quick.Verify 14 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (173+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 173 1 4400 (by decide +kernel)
private theorem pay7x165s12Bill_14_173 : Window 14 14 7 173 173 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_14_173
private theorem rawpay7x165s12Bill_15_165 : ∀ u : Fin 4, Calc.Quick.Verify 15 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (165+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 165 4 4400 (by decide +kernel)
private theorem pay7x165s12Bill_15_165 : Window 15 15 7 165 168 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_15_165
private theorem rawpay7x165s12Bill_15_169 : ∀ u : Fin 4, Calc.Quick.Verify 15 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (169+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 169 4 4400 (by decide +kernel)
private theorem pay7x165s12Bill_15_169 : Window 15 15 7 169 172 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_15_169
private theorem rawpay7x165s12Bill_15_173 : ∀ u : Fin 1, Calc.Quick.Verify 15 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (173+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 173 1 4400 (by decide +kernel)
private theorem pay7x165s12Bill_15_173 : Window 15 15 7 173 173 4400 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s12Bill_15_173
private theorem pay7x165s12Bill : Window 12 15 7 165 173 4400 :=
  (windowS (windowS (windowJ pay7x165s12Bill_12_165 (windowJ pay7x165s12Bill_12_169 pay7x165s12Bill_12_173)) (windowJ pay7x165s12Bill_13_165 (windowJ pay7x165s12Bill_13_169 pay7x165s12Bill_13_173))) (windowS (windowJ pay7x165s12Bill_14_165 (windowJ pay7x165s12Bill_14_169 pay7x165s12Bill_14_173)) (windowJ pay7x165s12Bill_15_165 (windowJ pay7x165s12Bill_15_169 pay7x165s12Bill_15_173))))
private theorem coeffpay7x165s12L169 : Dual 12 165 7 4400 169 191 173 63082 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s12L169 : Against 12 165 7 4400 173 169 191 70 :=
  single_box (by decide) coeffpay7x165s12L169
private theorem coeffpay7x165s12L192 : Dual 12 165 7 4400 192 203 173 63082 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s12L192 : Against 12 165 7 4400 173 192 203 70 :=
  single_box (by decide) coeffpay7x165s12L192
private theorem coeffpay7x165s12L204 : Dual 12 165 7 4400 204 210 173 63082 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s12L204 : Against 12 165 7 4400 173 204 210 70 :=
  single_box (by decide) coeffpay7x165s12L204
private theorem coeffpay7x165s12L211 : Dual 12 165 7 4400 211 215 173 63082 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s12L211 : Against 12 165 7 4400 173 211 215 70 :=
  single_box (by decide) coeffpay7x165s12L211
private theorem coeffpay7x165s12L216 : Dual 12 165 7 4400 216 219 173 63082 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s12L216 : Against 12 165 7 4400 173 216 219 70 :=
  single_box (by decide) coeffpay7x165s12L216
private theorem coeffpay7x165s12L220 : Dual 12 165 7 4400 220 224 173 63082 24 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s12L220 : Against 12 165 7 4400 173 220 224 70 :=
  single_box (by decide) coeffpay7x165s12L220
private theorem coeffpay7x165s12L225 : Dual 12 165 7 4400 225 227 173 63082 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s12L225 : Against 12 165 7 4400 173 225 227 70 :=
  single_box (by decide) coeffpay7x165s12L225
private theorem pay7x165s12 : Done 12 15 7 165 173 70 :=
  through (d:=54) pay7x165s12Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x165s12L169 (glue_i pay7x165s12L192 pay7x165s12L204)) (glue_i (glue_i pay7x165s12L211 pay7x165s12L216) (glue_i pay7x165s12L220 pay7x165s12L225))) (by decide)
private theorem rawpay7x174s12Bill_12_174 : ∀ u : Fin 4, Calc.Quick.Verify 12 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (174+u.val)) 4283 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 174 4 4283 (by decide +kernel)
private theorem pay7x174s12Bill_12_174 : Window 12 12 7 174 177 4283 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s12Bill_12_174
private theorem rawpay7x174s12Bill_12_178 : ∀ u : Fin 4, Calc.Quick.Verify 12 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 12 (178+u.val)) 4283 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 12 7 178 4 4283 (by decide +kernel)
private theorem pay7x174s12Bill_12_178 : Window 12 12 7 178 181 4283 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s12Bill_12_178
private theorem rawpay7x174s12Bill_13_174 : ∀ u : Fin 4, Calc.Quick.Verify 13 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (174+u.val)) 4283 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 174 4 4283 (by decide +kernel)
private theorem pay7x174s12Bill_13_174 : Window 13 13 7 174 177 4283 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s12Bill_13_174
private theorem rawpay7x174s12Bill_13_178 : ∀ u : Fin 4, Calc.Quick.Verify 13 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 13 (178+u.val)) 4283 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 13 7 178 4 4283 (by decide +kernel)
private theorem pay7x174s12Bill_13_178 : Window 13 13 7 178 181 4283 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s12Bill_13_178
private theorem rawpay7x174s12Bill_14_174 : ∀ u : Fin 4, Calc.Quick.Verify 14 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (174+u.val)) 4283 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 174 4 4283 (by decide +kernel)
private theorem pay7x174s12Bill_14_174 : Window 14 14 7 174 177 4283 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s12Bill_14_174
private theorem rawpay7x174s12Bill_14_178 : ∀ u : Fin 4, Calc.Quick.Verify 14 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 14 (178+u.val)) 4283 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 14 7 178 4 4283 (by decide +kernel)
private theorem pay7x174s12Bill_14_178 : Window 14 14 7 178 181 4283 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s12Bill_14_178
private theorem rawpay7x174s12Bill_15_174 : ∀ u : Fin 4, Calc.Quick.Verify 15 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (174+u.val)) 4283 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 174 4 4283 (by decide +kernel)
private theorem pay7x174s12Bill_15_174 : Window 15 15 7 174 177 4283 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s12Bill_15_174
private theorem rawpay7x174s12Bill_15_178 : ∀ u : Fin 4, Calc.Quick.Verify 15 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 15 (178+u.val)) 4283 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 15 7 178 4 4283 (by decide +kernel)
private theorem pay7x174s12Bill_15_178 : Window 15 15 7 178 181 4283 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s12Bill_15_178
private theorem pay7x174s12Bill : Window 12 15 7 174 181 4283 :=
  (windowS (windowS (windowJ pay7x174s12Bill_12_174 pay7x174s12Bill_12_178) (windowJ pay7x174s12Bill_13_174 pay7x174s12Bill_13_178)) (windowS (windowJ pay7x174s12Bill_14_174 pay7x174s12Bill_14_178) (windowJ pay7x174s12Bill_15_174 pay7x174s12Bill_15_178)))
private theorem coeffpay7x174s12L178 : Dual 12 174 7 4283 178 205 181 74698 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x174s12L178 : Against 12 174 7 4283 181 178 205 70 :=
  single_box (by decide) coeffpay7x174s12L178
private theorem coeffpay7x174s12L206 : Dual 12 174 7 4283 206 217 181 74698 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x174s12L206 : Against 12 174 7 4283 181 206 217 70 :=
  single_box (by decide) coeffpay7x174s12L206
private theorem pay7x174s12 : Done 12 15 7 174 181 70 :=
  through (d:=36) pay7x174s12Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i pay7x174s12L178 pay7x174s12L206) (by decide)
theorem paid7from12 : Done 12 15 7 138 181 70 :=
  (glue_j (glue_j pay7x138s12 (glue_j pay7x144s12 pay7x150s12)) (glue_j pay7x156s12 (glue_j pay7x165s12 pay7x174s12)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
