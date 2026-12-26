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
private theorem coeffpay7x138s7L142 : Dual 7 138 7 4789 142 157 143 28712 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s7L142 : Against 7 138 7 4789 143 142 157 70 :=
  single_box (by decide) coeffpay7x138s7L142
private theorem coeffpay7x138s7L158 : Dual 7 138 7 4789 158 168 143 28712 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s7L158 : Against 7 138 7 4789 143 158 168 70 :=
  single_box (by decide) coeffpay7x138s7L158
private theorem coeffpay7x138s7L169 : Dual 7 138 7 4789 169 175 143 28712 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s7L169 : Against 7 138 7 4789 143 169 175 70 :=
  single_box (by decide) coeffpay7x138s7L169
private theorem coeffpay7x138s7L176 : Dual 7 138 7 4789 176 178 143 28712 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s7L176 : Against 7 138 7 4789 143 176 178 70 :=
  single_box (by decide) coeffpay7x138s7L176
private theorem coeffpay7x138s7L179 : Dual 7 138 7 4789 179 180 143 28712 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s7L179 : Against 7 138 7 4789 143 179 180 70 :=
  single_box (by decide) coeffpay7x138s7L179
private theorem coeffpay7x138s7L181 : Dual 7 138 7 4789 181 181 143 28712 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s7L181 : Against 7 138 7 4789 143 181 181 70 :=
  single_box (by decide) coeffpay7x138s7L181
private theorem coeffpay7x138s7L182 : Dual 7 138 7 4789 182 182 143 28712 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s7L182 : Against 7 138 7 4789 143 182 182 70 :=
  single_box (by decide) coeffpay7x138s7L182
private theorem pay7x138s7 : Done 7 11 7 138 143 70 :=
  through (d:=39) wBackIIb3 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x138s7L142 (glue_i pay7x138s7L158 pay7x138s7L169)) (glue_i (glue_i pay7x138s7L176 pay7x138s7L179) (glue_i pay7x138s7L181 pay7x138s7L182))) (by decide)
private theorem rawpay7x144s7Bill_7_144 : ∀ u : Fin 4, Calc.Quick.Verify 7 7 (144+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 7 (144+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (144+u.val)) 4559 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 7 144 4 4559 (by decide +kernel)
private theorem pay7x144s7Bill_7_144 : Window 7 7 7 144 147 4559 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x144s7Bill_7_144
private theorem rawpay7x144s7Bill_8_144 : ∀ u : Fin 4, Calc.Quick.Verify 8 7 (144+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 8 (144+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (144+u.val)) 4559 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 7 144 4 4559 (by decide +kernel)
private theorem pay7x144s7Bill_8_144 : Window 8 8 7 144 147 4559 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x144s7Bill_8_144
private theorem rawpay7x144s7Bill_9_144 : ∀ u : Fin 4, Calc.Quick.Verify 9 7 (144+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 9 (144+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (144+u.val)) 4559 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 7 144 4 4559 (by decide +kernel)
private theorem pay7x144s7Bill_9_144 : Window 9 9 7 144 147 4559 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x144s7Bill_9_144
private theorem rawpay7x144s7Bill_10_144 : ∀ u : Fin 4, Calc.Quick.Verify 10 7 (144+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 10 (144+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (144+u.val)) 4559 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 7 144 4 4559 (by decide +kernel)
private theorem pay7x144s7Bill_10_144 : Window 10 10 7 144 147 4559 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x144s7Bill_10_144
private theorem rawpay7x144s7Bill_11_144 : ∀ u : Fin 4, Calc.Quick.Verify 11 7 (144+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 11 (144+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (144+u.val)) 4559 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 7 144 4 4559 (by decide +kernel)
private theorem pay7x144s7Bill_11_144 : Window 11 11 7 144 147 4559 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x144s7Bill_11_144
private theorem pay7x144s7Bill : Window 7 11 7 144 147 4559 :=
  (windowS (windowS pay7x144s7Bill_7_144 pay7x144s7Bill_8_144) (windowS pay7x144s7Bill_9_144 (windowS pay7x144s7Bill_10_144 pay7x144s7Bill_11_144)))
private theorem coeffpay7x144s7L148 : Dual 7 144 7 4559 148 168 147 31838 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s7L148 : Against 7 144 7 4559 147 148 168 70 :=
  single_box (by decide) coeffpay7x144s7L148
private theorem coeffpay7x144s7L169 : Dual 7 144 7 4559 169 181 147 31838 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s7L169 : Against 7 144 7 4559 147 169 181 70 :=
  single_box (by decide) coeffpay7x144s7L169
private theorem coeffpay7x144s7L182 : Dual 7 144 7 4559 182 189 147 31838 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s7L182 : Against 7 144 7 4559 147 182 189 70 :=
  single_box (by decide) coeffpay7x144s7L182
private theorem coeffpay7x144s7L190 : Dual 7 144 7 4559 190 194 147 31838 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s7L190 : Against 7 144 7 4559 147 190 194 70 :=
  single_box (by decide) coeffpay7x144s7L190
private theorem coeffpay7x144s7L195 : Dual 7 144 7 4559 195 198 147 31838 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s7L195 : Against 7 144 7 4559 147 195 198 70 :=
  single_box (by decide) coeffpay7x144s7L195
private theorem pay7x144s7 : Done 7 11 7 144 147 70 :=
  through (d:=51) pay7x144s7Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x144s7L148 pay7x144s7L169) (glue_i pay7x144s7L182 (glue_i pay7x144s7L190 pay7x144s7L195))) (by decide)
private theorem rawpay7x148s7Bill_7_148 : ∀ u : Fin 4, Calc.Quick.Verify 7 7 (148+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 7 (148+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (148+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 7 148 4 4502 (by decide +kernel)
private theorem pay7x148s7Bill_7_148 : Window 7 7 7 148 151 4502 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x148s7Bill_7_148
private theorem rawpay7x148s7Bill_7_152 : ∀ u : Fin 2, Calc.Quick.Verify 7 7 (152+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 7 (152+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (152+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 7 152 2 4502 (by decide +kernel)
private theorem pay7x148s7Bill_7_152 : Window 7 7 7 152 153 4502 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x148s7Bill_7_152
private theorem rawpay7x148s7Bill_8_148 : ∀ u : Fin 4, Calc.Quick.Verify 8 7 (148+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 8 (148+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (148+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 7 148 4 4502 (by decide +kernel)
private theorem pay7x148s7Bill_8_148 : Window 8 8 7 148 151 4502 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x148s7Bill_8_148
private theorem rawpay7x148s7Bill_8_152 : ∀ u : Fin 2, Calc.Quick.Verify 8 7 (152+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 8 (152+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (152+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 7 152 2 4502 (by decide +kernel)
private theorem pay7x148s7Bill_8_152 : Window 8 8 7 152 153 4502 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x148s7Bill_8_152
private theorem rawpay7x148s7Bill_9_148 : ∀ u : Fin 4, Calc.Quick.Verify 9 7 (148+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 9 (148+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (148+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 7 148 4 4502 (by decide +kernel)
private theorem pay7x148s7Bill_9_148 : Window 9 9 7 148 151 4502 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x148s7Bill_9_148
private theorem rawpay7x148s7Bill_9_152 : ∀ u : Fin 2, Calc.Quick.Verify 9 7 (152+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 9 (152+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (152+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 7 152 2 4502 (by decide +kernel)
private theorem pay7x148s7Bill_9_152 : Window 9 9 7 152 153 4502 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x148s7Bill_9_152
private theorem rawpay7x148s7Bill_10_148 : ∀ u : Fin 4, Calc.Quick.Verify 10 7 (148+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 10 (148+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (148+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 7 148 4 4502 (by decide +kernel)
private theorem pay7x148s7Bill_10_148 : Window 10 10 7 148 151 4502 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x148s7Bill_10_148
private theorem rawpay7x148s7Bill_10_152 : ∀ u : Fin 2, Calc.Quick.Verify 10 7 (152+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 10 (152+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (152+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 7 152 2 4502 (by decide +kernel)
private theorem pay7x148s7Bill_10_152 : Window 10 10 7 152 153 4502 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x148s7Bill_10_152
private theorem rawpay7x148s7Bill_11_148 : ∀ u : Fin 4, Calc.Quick.Verify 11 7 (148+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 11 (148+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (148+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 7 148 4 4502 (by decide +kernel)
private theorem pay7x148s7Bill_11_148 : Window 11 11 7 148 151 4502 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x148s7Bill_11_148
private theorem rawpay7x148s7Bill_11_152 : ∀ u : Fin 2, Calc.Quick.Verify 11 7 (152+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 11 (152+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (152+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 7 152 2 4502 (by decide +kernel)
private theorem pay7x148s7Bill_11_152 : Window 11 11 7 152 153 4502 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x148s7Bill_11_152
private theorem pay7x148s7Bill : Window 7 11 7 148 153 4502 :=
  (windowS (windowS (windowJ pay7x148s7Bill_7_148 pay7x148s7Bill_7_152) (windowJ pay7x148s7Bill_8_148 pay7x148s7Bill_8_152)) (windowS (windowJ pay7x148s7Bill_9_148 pay7x148s7Bill_9_152) (windowS (windowJ pay7x148s7Bill_10_148 pay7x148s7Bill_10_152) (windowJ pay7x148s7Bill_11_148 pay7x148s7Bill_11_152))))
private theorem coeffpay7x148s7L152 : Dual 7 148 7 4502 152 173 153 34119 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x148s7L152 : Against 7 148 7 4502 153 152 173 70 :=
  single_box (by decide) coeffpay7x148s7L152
private theorem coeffpay7x148s7L174 : Dual 7 148 7 4502 174 186 153 34119 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x148s7L174 : Against 7 148 7 4502 153 174 186 70 :=
  single_box (by decide) coeffpay7x148s7L174
private theorem coeffpay7x148s7L187 : Dual 7 148 7 4502 187 194 153 34119 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x148s7L187 : Against 7 148 7 4502 153 187 194 70 :=
  single_box (by decide) coeffpay7x148s7L187
private theorem coeffpay7x148s7L195 : Dual 7 148 7 4502 195 199 153 34119 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x148s7L195 : Against 7 148 7 4502 153 195 199 70 :=
  single_box (by decide) coeffpay7x148s7L195
private theorem coeffpay7x148s7L200 : Dual 7 148 7 4502 200 203 153 34119 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x148s7L200 : Against 7 148 7 4502 153 200 203 70 :=
  single_box (by decide) coeffpay7x148s7L200
private theorem coeffpay7x148s7L204 : Dual 7 148 7 4502 204 206 153 34119 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x148s7L204 : Against 7 148 7 4502 153 204 206 70 :=
  single_box (by decide) coeffpay7x148s7L204
private theorem coeffpay7x148s7L207 : Dual 7 148 7 4502 207 209 153 34119 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x148s7L207 : Against 7 148 7 4502 153 207 209 70 :=
  single_box (by decide) coeffpay7x148s7L207
private theorem coeffpay7x148s7L210 : Dual 7 148 7 4502 210 212 153 34119 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x148s7L210 : Against 7 148 7 4502 153 210 212 70 :=
  single_box (by decide) coeffpay7x148s7L210
private theorem coeffpay7x148s7L213 : Dual 7 148 7 4502 213 217 153 34119 24 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x148s7L213 : Against 7 148 7 4502 153 213 217 70 :=
  single_box (by decide) coeffpay7x148s7L213
private theorem coeffpay7x148s7L218 : Dual 7 148 7 4502 218 219 153 34119 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x148s7L218 : Against 7 148 7 4502 153 218 219 70 :=
  single_box (by decide) coeffpay7x148s7L218
private theorem pay7x148s7 : Done 7 11 7 148 153 70 :=
  through (d:=66) pay7x148s7Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay7x148s7L152 pay7x148s7L174) (glue_i pay7x148s7L187 (glue_i pay7x148s7L195 pay7x148s7L200))) (glue_i (glue_i pay7x148s7L204 pay7x148s7L207) (glue_i pay7x148s7L210 (glue_i pay7x148s7L213 pay7x148s7L218)))) (by decide)
private theorem rawpay7x154s7Bill_7_154 : ∀ u : Fin 4, Calc.Quick.Verify 7 7 (154+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 7 (154+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (154+u.val)) 4418 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 7 154 4 4418 (by decide +kernel)
private theorem pay7x154s7Bill_7_154 : Window 7 7 7 154 157 4418 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x154s7Bill_7_154
private theorem rawpay7x154s7Bill_7_158 : ∀ u : Fin 4, Calc.Quick.Verify 7 7 (158+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 7 (158+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (158+u.val)) 4418 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 7 158 4 4418 (by decide +kernel)
private theorem pay7x154s7Bill_7_158 : Window 7 7 7 158 161 4418 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x154s7Bill_7_158
private theorem rawpay7x154s7Bill_7_162 : ∀ u : Fin 1, Calc.Quick.Verify 7 7 (162+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 7 (162+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (162+u.val)) 4418 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 7 162 1 4418 (by decide +kernel)
private theorem pay7x154s7Bill_7_162 : Window 7 7 7 162 162 4418 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x154s7Bill_7_162
private theorem rawpay7x154s7Bill_8_154 : ∀ u : Fin 4, Calc.Quick.Verify 8 7 (154+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 8 (154+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (154+u.val)) 4418 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 7 154 4 4418 (by decide +kernel)
private theorem pay7x154s7Bill_8_154 : Window 8 8 7 154 157 4418 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x154s7Bill_8_154
private theorem rawpay7x154s7Bill_8_158 : ∀ u : Fin 4, Calc.Quick.Verify 8 7 (158+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 8 (158+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (158+u.val)) 4418 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 7 158 4 4418 (by decide +kernel)
private theorem pay7x154s7Bill_8_158 : Window 8 8 7 158 161 4418 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x154s7Bill_8_158
private theorem rawpay7x154s7Bill_8_162 : ∀ u : Fin 1, Calc.Quick.Verify 8 7 (162+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 8 (162+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (162+u.val)) 4418 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 7 162 1 4418 (by decide +kernel)
private theorem pay7x154s7Bill_8_162 : Window 8 8 7 162 162 4418 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x154s7Bill_8_162
private theorem rawpay7x154s7Bill_9_154 : ∀ u : Fin 4, Calc.Quick.Verify 9 7 (154+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 9 (154+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (154+u.val)) 4418 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 7 154 4 4418 (by decide +kernel)
private theorem pay7x154s7Bill_9_154 : Window 9 9 7 154 157 4418 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x154s7Bill_9_154
private theorem rawpay7x154s7Bill_9_158 : ∀ u : Fin 4, Calc.Quick.Verify 9 7 (158+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 9 (158+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (158+u.val)) 4418 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 7 158 4 4418 (by decide +kernel)
private theorem pay7x154s7Bill_9_158 : Window 9 9 7 158 161 4418 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x154s7Bill_9_158
private theorem rawpay7x154s7Bill_9_162 : ∀ u : Fin 1, Calc.Quick.Verify 9 7 (162+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 9 (162+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (162+u.val)) 4418 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 7 162 1 4418 (by decide +kernel)
private theorem pay7x154s7Bill_9_162 : Window 9 9 7 162 162 4418 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x154s7Bill_9_162
private theorem rawpay7x154s7Bill_10_154 : ∀ u : Fin 4, Calc.Quick.Verify 10 7 (154+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 10 (154+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (154+u.val)) 4418 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 7 154 4 4418 (by decide +kernel)
private theorem pay7x154s7Bill_10_154 : Window 10 10 7 154 157 4418 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x154s7Bill_10_154
private theorem rawpay7x154s7Bill_10_158 : ∀ u : Fin 4, Calc.Quick.Verify 10 7 (158+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 10 (158+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (158+u.val)) 4418 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 7 158 4 4418 (by decide +kernel)
private theorem pay7x154s7Bill_10_158 : Window 10 10 7 158 161 4418 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x154s7Bill_10_158
private theorem rawpay7x154s7Bill_10_162 : ∀ u : Fin 1, Calc.Quick.Verify 10 7 (162+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 10 (162+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (162+u.val)) 4418 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 7 162 1 4418 (by decide +kernel)
private theorem pay7x154s7Bill_10_162 : Window 10 10 7 162 162 4418 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x154s7Bill_10_162
private theorem rawpay7x154s7Bill_11_154 : ∀ u : Fin 4, Calc.Quick.Verify 11 7 (154+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 11 (154+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (154+u.val)) 4418 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 7 154 4 4418 (by decide +kernel)
private theorem pay7x154s7Bill_11_154 : Window 11 11 7 154 157 4418 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x154s7Bill_11_154
private theorem rawpay7x154s7Bill_11_158 : ∀ u : Fin 4, Calc.Quick.Verify 11 7 (158+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 11 (158+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (158+u.val)) 4418 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 7 158 4 4418 (by decide +kernel)
private theorem pay7x154s7Bill_11_158 : Window 11 11 7 158 161 4418 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x154s7Bill_11_158
private theorem rawpay7x154s7Bill_11_162 : ∀ u : Fin 1, Calc.Quick.Verify 11 7 (162+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 11 (162+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (162+u.val)) 4418 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 7 162 1 4418 (by decide +kernel)
private theorem pay7x154s7Bill_11_162 : Window 11 11 7 162 162 4418 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x154s7Bill_11_162
private theorem pay7x154s7Bill : Window 7 11 7 154 162 4418 :=
  (windowS (windowS (windowJ pay7x154s7Bill_7_154 (windowJ pay7x154s7Bill_7_158 pay7x154s7Bill_7_162)) (windowJ pay7x154s7Bill_8_154 (windowJ pay7x154s7Bill_8_158 pay7x154s7Bill_8_162))) (windowS (windowJ pay7x154s7Bill_9_154 (windowJ pay7x154s7Bill_9_158 pay7x154s7Bill_9_162)) (windowS (windowJ pay7x154s7Bill_10_154 (windowJ pay7x154s7Bill_10_158 pay7x154s7Bill_10_162)) (windowJ pay7x154s7Bill_11_154 (windowJ pay7x154s7Bill_11_158 pay7x154s7Bill_11_162)))))
private theorem coeffpay7x154s7L158 : Dual 7 154 7 4418 158 180 162 37868 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x154s7L158 : Against 7 154 7 4418 162 158 180 70 :=
  single_box (by decide) coeffpay7x154s7L158
private theorem coeffpay7x154s7L181 : Dual 7 154 7 4418 181 193 162 37868 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x154s7L181 : Against 7 154 7 4418 162 181 193 70 :=
  single_box (by decide) coeffpay7x154s7L181
private theorem coeffpay7x154s7L194 : Dual 7 154 7 4418 194 201 162 37868 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x154s7L194 : Against 7 154 7 4418 162 194 201 70 :=
  single_box (by decide) coeffpay7x154s7L194
private theorem coeffpay7x154s7L202 : Dual 7 154 7 4418 202 207 162 37868 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x154s7L202 : Against 7 154 7 4418 162 202 207 70 :=
  single_box (by decide) coeffpay7x154s7L202
private theorem coeffpay7x154s7L208 : Dual 7 154 7 4418 208 213 162 37868 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x154s7L208 : Against 7 154 7 4418 162 208 213 70 :=
  single_box (by decide) coeffpay7x154s7L208
private theorem coeffpay7x154s7L214 : Dual 7 154 7 4418 214 218 162 37868 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x154s7L214 : Against 7 154 7 4418 162 214 218 70 :=
  single_box (by decide) coeffpay7x154s7L214
private theorem pay7x154s7 : Done 7 11 7 154 162 70 :=
  through (d:=56) pay7x154s7Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x154s7L158 (glue_i pay7x154s7L181 pay7x154s7L194)) (glue_i pay7x154s7L202 (glue_i pay7x154s7L208 pay7x154s7L214))) (by decide)
private theorem rawpay7x163s7Bill_7_163 : ∀ u : Fin 4, Calc.Quick.Verify 7 7 (163+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 7 (163+u.val)) ((fun s j => 170+(15*s+7*j)/10) 7 (163+u.val)) 4365 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 7 7 163 4 4365 (by decide +kernel)
private theorem pay7x163s7Bill_7_163 : Window 7 7 7 163 166 4365 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x163s7Bill_7_163
private theorem rawpay7x163s7Bill_7_167 : ∀ u : Fin 4, Calc.Quick.Verify 7 7 (167+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 7 (167+u.val)) ((fun s j => 170+(15*s+7*j)/10) 7 (167+u.val)) 4365 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 7 7 167 4 4365 (by decide +kernel)
private theorem pay7x163s7Bill_7_167 : Window 7 7 7 167 170 4365 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x163s7Bill_7_167
private theorem rawpay7x163s7Bill_7_171 : ∀ u : Fin 1, Calc.Quick.Verify 7 7 (171+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 7 (171+u.val)) ((fun s j => 170+(15*s+7*j)/10) 7 (171+u.val)) 4365 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 7 7 171 1 4365 (by decide +kernel)
private theorem pay7x163s7Bill_7_171 : Window 7 7 7 171 171 4365 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x163s7Bill_7_171
private theorem rawpay7x163s7Bill_8_163 : ∀ u : Fin 4, Calc.Quick.Verify 8 7 (163+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 8 (163+u.val)) ((fun s j => 170+(15*s+7*j)/10) 8 (163+u.val)) 4365 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 8 7 163 4 4365 (by decide +kernel)
private theorem pay7x163s7Bill_8_163 : Window 8 8 7 163 166 4365 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x163s7Bill_8_163
private theorem rawpay7x163s7Bill_8_167 : ∀ u : Fin 4, Calc.Quick.Verify 8 7 (167+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 8 (167+u.val)) ((fun s j => 170+(15*s+7*j)/10) 8 (167+u.val)) 4365 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 8 7 167 4 4365 (by decide +kernel)
private theorem pay7x163s7Bill_8_167 : Window 8 8 7 167 170 4365 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x163s7Bill_8_167
private theorem rawpay7x163s7Bill_8_171 : ∀ u : Fin 1, Calc.Quick.Verify 8 7 (171+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 8 (171+u.val)) ((fun s j => 170+(15*s+7*j)/10) 8 (171+u.val)) 4365 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 8 7 171 1 4365 (by decide +kernel)
private theorem pay7x163s7Bill_8_171 : Window 8 8 7 171 171 4365 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x163s7Bill_8_171
private theorem rawpay7x163s7Bill_9_163 : ∀ u : Fin 4, Calc.Quick.Verify 9 7 (163+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 9 (163+u.val)) ((fun s j => 170+(15*s+7*j)/10) 9 (163+u.val)) 4365 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 9 7 163 4 4365 (by decide +kernel)
private theorem pay7x163s7Bill_9_163 : Window 9 9 7 163 166 4365 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x163s7Bill_9_163
private theorem rawpay7x163s7Bill_9_167 : ∀ u : Fin 4, Calc.Quick.Verify 9 7 (167+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 9 (167+u.val)) ((fun s j => 170+(15*s+7*j)/10) 9 (167+u.val)) 4365 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 9 7 167 4 4365 (by decide +kernel)
private theorem pay7x163s7Bill_9_167 : Window 9 9 7 167 170 4365 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x163s7Bill_9_167
private theorem rawpay7x163s7Bill_9_171 : ∀ u : Fin 1, Calc.Quick.Verify 9 7 (171+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 9 (171+u.val)) ((fun s j => 170+(15*s+7*j)/10) 9 (171+u.val)) 4365 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 9 7 171 1 4365 (by decide +kernel)
private theorem pay7x163s7Bill_9_171 : Window 9 9 7 171 171 4365 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x163s7Bill_9_171
private theorem rawpay7x163s7Bill_10_163 : ∀ u : Fin 4, Calc.Quick.Verify 10 7 (163+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 10 (163+u.val)) ((fun s j => 170+(15*s+7*j)/10) 10 (163+u.val)) 4365 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 10 7 163 4 4365 (by decide +kernel)
private theorem pay7x163s7Bill_10_163 : Window 10 10 7 163 166 4365 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x163s7Bill_10_163
private theorem rawpay7x163s7Bill_10_167 : ∀ u : Fin 4, Calc.Quick.Verify 10 7 (167+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 10 (167+u.val)) ((fun s j => 170+(15*s+7*j)/10) 10 (167+u.val)) 4365 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 10 7 167 4 4365 (by decide +kernel)
private theorem pay7x163s7Bill_10_167 : Window 10 10 7 167 170 4365 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x163s7Bill_10_167
private theorem rawpay7x163s7Bill_10_171 : ∀ u : Fin 1, Calc.Quick.Verify 10 7 (171+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 10 (171+u.val)) ((fun s j => 170+(15*s+7*j)/10) 10 (171+u.val)) 4365 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 10 7 171 1 4365 (by decide +kernel)
private theorem pay7x163s7Bill_10_171 : Window 10 10 7 171 171 4365 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x163s7Bill_10_171
private theorem rawpay7x163s7Bill_11_163 : ∀ u : Fin 4, Calc.Quick.Verify 11 7 (163+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 11 (163+u.val)) ((fun s j => 170+(15*s+7*j)/10) 11 (163+u.val)) 4365 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 11 7 163 4 4365 (by decide +kernel)
private theorem pay7x163s7Bill_11_163 : Window 11 11 7 163 166 4365 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x163s7Bill_11_163
private theorem rawpay7x163s7Bill_11_167 : ∀ u : Fin 4, Calc.Quick.Verify 11 7 (167+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 11 (167+u.val)) ((fun s j => 170+(15*s+7*j)/10) 11 (167+u.val)) 4365 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 11 7 167 4 4365 (by decide +kernel)
private theorem pay7x163s7Bill_11_167 : Window 11 11 7 167 170 4365 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x163s7Bill_11_167
private theorem rawpay7x163s7Bill_11_171 : ∀ u : Fin 1, Calc.Quick.Verify 11 7 (171+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 11 (171+u.val)) ((fun s j => 170+(15*s+7*j)/10) 11 (171+u.val)) 4365 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 11 7 171 1 4365 (by decide +kernel)
private theorem pay7x163s7Bill_11_171 : Window 11 11 7 171 171 4365 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x163s7Bill_11_171
private theorem pay7x163s7Bill : Window 7 11 7 163 171 4365 :=
  (windowS (windowS (windowJ pay7x163s7Bill_7_163 (windowJ pay7x163s7Bill_7_167 pay7x163s7Bill_7_171)) (windowJ pay7x163s7Bill_8_163 (windowJ pay7x163s7Bill_8_167 pay7x163s7Bill_8_171))) (windowS (windowJ pay7x163s7Bill_9_163 (windowJ pay7x163s7Bill_9_167 pay7x163s7Bill_9_171)) (windowS (windowJ pay7x163s7Bill_10_163 (windowJ pay7x163s7Bill_10_167 pay7x163s7Bill_10_171)) (windowJ pay7x163s7Bill_11_163 (windowJ pay7x163s7Bill_11_167 pay7x163s7Bill_11_171)))))
private theorem coeffpay7x163s7L167 : Dual 7 163 7 4365 167 189 171 44326 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x163s7L167 : Against 7 163 7 4365 171 167 189 70 :=
  single_box (by decide) coeffpay7x163s7L167
private theorem coeffpay7x163s7L190 : Dual 7 163 7 4365 190 201 171 44326 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x163s7L190 : Against 7 163 7 4365 171 190 201 70 :=
  single_box (by decide) coeffpay7x163s7L190
private theorem coeffpay7x163s7L202 : Dual 7 163 7 4365 202 208 171 44326 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x163s7L202 : Against 7 163 7 4365 171 202 208 70 :=
  single_box (by decide) coeffpay7x163s7L202
private theorem coeffpay7x163s7L209 : Dual 7 163 7 4365 209 215 171 44326 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x163s7L209 : Against 7 163 7 4365 171 209 215 70 :=
  single_box (by decide) coeffpay7x163s7L209
private theorem coeffpay7x163s7L216 : Dual 7 163 7 4365 216 220 171 44326 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x163s7L216 : Against 7 163 7 4365 171 216 220 70 :=
  single_box (by decide) coeffpay7x163s7L216
private theorem pay7x163s7 : Done 7 11 7 163 171 70 :=
  through (d:=49) pay7x163s7Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x163s7L167 pay7x163s7L190) (glue_i pay7x163s7L202 (glue_i pay7x163s7L209 pay7x163s7L216))) (by decide)
private theorem rawpay7x172s7Bill_7_172 : ∀ u : Fin 4, Calc.Quick.Verify 7 7 (172+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (172+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (172+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 172 4 4341 (by decide +kernel)
private theorem pay7x172s7Bill_7_172 : Window 7 7 7 172 175 4341 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x172s7Bill_7_172
private theorem rawpay7x172s7Bill_7_176 : ∀ u : Fin 4, Calc.Quick.Verify 7 7 (176+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (176+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (176+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 176 4 4341 (by decide +kernel)
private theorem pay7x172s7Bill_7_176 : Window 7 7 7 176 179 4341 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x172s7Bill_7_176
private theorem rawpay7x172s7Bill_7_180 : ∀ u : Fin 1, Calc.Quick.Verify 7 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (180+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 180 1 4341 (by decide +kernel)
private theorem pay7x172s7Bill_7_180 : Window 7 7 7 180 180 4341 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x172s7Bill_7_180
private theorem rawpay7x172s7Bill_8_172 : ∀ u : Fin 4, Calc.Quick.Verify 8 7 (172+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (172+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (172+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 172 4 4341 (by decide +kernel)
private theorem pay7x172s7Bill_8_172 : Window 8 8 7 172 175 4341 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x172s7Bill_8_172
private theorem rawpay7x172s7Bill_8_176 : ∀ u : Fin 4, Calc.Quick.Verify 8 7 (176+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (176+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (176+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 176 4 4341 (by decide +kernel)
private theorem pay7x172s7Bill_8_176 : Window 8 8 7 176 179 4341 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x172s7Bill_8_176
private theorem rawpay7x172s7Bill_8_180 : ∀ u : Fin 1, Calc.Quick.Verify 8 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (180+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 180 1 4341 (by decide +kernel)
private theorem pay7x172s7Bill_8_180 : Window 8 8 7 180 180 4341 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x172s7Bill_8_180
private theorem rawpay7x172s7Bill_9_172 : ∀ u : Fin 4, Calc.Quick.Verify 9 7 (172+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (172+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (172+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 172 4 4341 (by decide +kernel)
private theorem pay7x172s7Bill_9_172 : Window 9 9 7 172 175 4341 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x172s7Bill_9_172
private theorem rawpay7x172s7Bill_9_176 : ∀ u : Fin 4, Calc.Quick.Verify 9 7 (176+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (176+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (176+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 176 4 4341 (by decide +kernel)
private theorem pay7x172s7Bill_9_176 : Window 9 9 7 176 179 4341 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x172s7Bill_9_176
private theorem rawpay7x172s7Bill_9_180 : ∀ u : Fin 1, Calc.Quick.Verify 9 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (180+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 180 1 4341 (by decide +kernel)
private theorem pay7x172s7Bill_9_180 : Window 9 9 7 180 180 4341 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x172s7Bill_9_180
private theorem rawpay7x172s7Bill_10_172 : ∀ u : Fin 4, Calc.Quick.Verify 10 7 (172+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (172+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (172+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 172 4 4341 (by decide +kernel)
private theorem pay7x172s7Bill_10_172 : Window 10 10 7 172 175 4341 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x172s7Bill_10_172
private theorem rawpay7x172s7Bill_10_176 : ∀ u : Fin 4, Calc.Quick.Verify 10 7 (176+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (176+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (176+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 176 4 4341 (by decide +kernel)
private theorem pay7x172s7Bill_10_176 : Window 10 10 7 176 179 4341 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x172s7Bill_10_176
private theorem rawpay7x172s7Bill_10_180 : ∀ u : Fin 1, Calc.Quick.Verify 10 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (180+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 180 1 4341 (by decide +kernel)
private theorem pay7x172s7Bill_10_180 : Window 10 10 7 180 180 4341 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x172s7Bill_10_180
private theorem rawpay7x172s7Bill_11_172 : ∀ u : Fin 4, Calc.Quick.Verify 11 7 (172+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (172+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (172+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 172 4 4341 (by decide +kernel)
private theorem pay7x172s7Bill_11_172 : Window 11 11 7 172 175 4341 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x172s7Bill_11_172
private theorem rawpay7x172s7Bill_11_176 : ∀ u : Fin 4, Calc.Quick.Verify 11 7 (176+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (176+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (176+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 176 4 4341 (by decide +kernel)
private theorem pay7x172s7Bill_11_176 : Window 11 11 7 176 179 4341 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x172s7Bill_11_176
private theorem rawpay7x172s7Bill_11_180 : ∀ u : Fin 1, Calc.Quick.Verify 11 7 (180+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (180+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (180+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 180 1 4341 (by decide +kernel)
private theorem pay7x172s7Bill_11_180 : Window 11 11 7 180 180 4341 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x172s7Bill_11_180
private theorem pay7x172s7Bill : Window 7 11 7 172 180 4341 :=
  (windowS (windowS (windowJ pay7x172s7Bill_7_172 (windowJ pay7x172s7Bill_7_176 pay7x172s7Bill_7_180)) (windowJ pay7x172s7Bill_8_172 (windowJ pay7x172s7Bill_8_176 pay7x172s7Bill_8_180))) (windowS (windowJ pay7x172s7Bill_9_172 (windowJ pay7x172s7Bill_9_176 pay7x172s7Bill_9_180)) (windowS (windowJ pay7x172s7Bill_10_172 (windowJ pay7x172s7Bill_10_176 pay7x172s7Bill_10_180)) (windowJ pay7x172s7Bill_11_172 (windowJ pay7x172s7Bill_11_176 pay7x172s7Bill_11_180)))))
private theorem coeffpay7x172s7L176 : Dual 7 172 7 4341 176 196 180 51958 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x172s7L176 : Against 7 172 7 4341 180 176 196 70 :=
  single_box (by decide) coeffpay7x172s7L176
private theorem coeffpay7x172s7L197 : Dual 7 172 7 4341 197 206 180 51958 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x172s7L197 : Against 7 172 7 4341 180 197 206 70 :=
  single_box (by decide) coeffpay7x172s7L197
private theorem coeffpay7x172s7L207 : Dual 7 172 7 4341 207 212 180 51958 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x172s7L207 : Against 7 172 7 4341 180 207 212 70 :=
  single_box (by decide) coeffpay7x172s7L207
private theorem coeffpay7x172s7L213 : Dual 7 172 7 4341 213 217 180 51958 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x172s7L213 : Against 7 172 7 4341 180 213 217 70 :=
  single_box (by decide) coeffpay7x172s7L213
private theorem coeffpay7x172s7L218 : Dual 7 172 7 4341 218 222 180 51958 32 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x172s7L218 : Against 7 172 7 4341 180 218 222 70 :=
  single_box (by decide) coeffpay7x172s7L218
private theorem coeffpay7x172s7L223 : Dual 7 172 7 4341 223 226 180 51958 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x172s7L223 : Against 7 172 7 4341 180 223 226 70 :=
  single_box (by decide) coeffpay7x172s7L223
private theorem pay7x172s7 : Done 7 11 7 172 180 70 :=
  through (d:=46) pay7x172s7Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x172s7L176 (glue_i pay7x172s7L197 pay7x172s7L207)) (glue_i pay7x172s7L213 (glue_i pay7x172s7L218 pay7x172s7L223))) (by decide)
private theorem rawpay7x181s7Bill_7_181 : ∀ u : Fin 1, Calc.Quick.Verify 7 7 (181+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (181+u.val)) ((fun s j => 165+(15*s+7*j)/10) 7 (181+u.val)) 4238 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 7 7 181 1 4238 (by decide +kernel)
private theorem pay7x181s7Bill_7_181 : Window 7 7 7 181 181 4238 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x181s7Bill_7_181
private theorem rawpay7x181s7Bill_8_181 : ∀ u : Fin 1, Calc.Quick.Verify 8 7 (181+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (181+u.val)) ((fun s j => 165+(15*s+7*j)/10) 8 (181+u.val)) 4238 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 8 7 181 1 4238 (by decide +kernel)
private theorem pay7x181s7Bill_8_181 : Window 8 8 7 181 181 4238 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x181s7Bill_8_181
private theorem rawpay7x181s7Bill_9_181 : ∀ u : Fin 1, Calc.Quick.Verify 9 7 (181+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (181+u.val)) ((fun s j => 165+(15*s+7*j)/10) 9 (181+u.val)) 4238 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 9 7 181 1 4238 (by decide +kernel)
private theorem pay7x181s7Bill_9_181 : Window 9 9 7 181 181 4238 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x181s7Bill_9_181
private theorem rawpay7x181s7Bill_10_181 : ∀ u : Fin 1, Calc.Quick.Verify 10 7 (181+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (181+u.val)) ((fun s j => 165+(15*s+7*j)/10) 10 (181+u.val)) 4238 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 10 7 181 1 4238 (by decide +kernel)
private theorem pay7x181s7Bill_10_181 : Window 10 10 7 181 181 4238 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x181s7Bill_10_181
private theorem rawpay7x181s7Bill_11_181 : ∀ u : Fin 1, Calc.Quick.Verify 11 7 (181+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (181+u.val)) ((fun s j => 165+(15*s+7*j)/10) 11 (181+u.val)) 4238 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 11 7 181 1 4238 (by decide +kernel)
private theorem pay7x181s7Bill_11_181 : Window 11 11 7 181 181 4238 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x181s7Bill_11_181
private theorem pay7x181s7Bill : Window 7 11 7 181 181 4238 :=
  (windowS (windowS pay7x181s7Bill_7_181 pay7x181s7Bill_8_181) (windowS pay7x181s7Bill_9_181 (windowS pay7x181s7Bill_10_181 pay7x181s7Bill_11_181)))
private theorem coeffpay7x181s7L185 : Dual 7 181 7 4238 185 208 181 60992 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x181s7L185 : Against 7 181 7 4238 181 185 208 70 :=
  single_box (by decide) coeffpay7x181s7L185
private theorem pay7x181s7 : Done 7 11 7 181 181 70 :=
  through (d:=27) pay7x181s7Bill (by decide) (by decide) (by decide) (by decide)
    pay7x181s7L185 (by decide)
theorem paid7from7 : Done 7 11 7 138 181 70 :=
  (glue_j (glue_j pay7x138s7 (glue_j pay7x144s7 pay7x148s7)) (glue_j (glue_j pay7x154s7 pay7x163s7) (glue_j pay7x172s7 pay7x181s7)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
