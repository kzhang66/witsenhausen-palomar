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
private theorem coeffpay7x138s5L142 : Dual 5 138 7 4613 142 160 146 25587 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s5L142 : Against 5 138 7 4613 146 142 160 70 :=
  single_box (by decide) coeffpay7x138s5L142
private theorem coeffpay7x138s5L161 : Dual 5 138 7 4613 161 166 146 25587 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s5L161 : Against 5 138 7 4613 146 161 166 70 :=
  single_box (by decide) coeffpay7x138s5L161
private theorem pay7x138s5 : Done 5 6 7 138 146 70 :=
  through (d:=20) wBackII3 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay7x138s5L142 pay7x138s5L161) (by decide)
private theorem rawpay7x147s5Bill_5_147 : ∀ u : Fin 4, Calc.Quick.Verify 5 7 (147+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 5 (147+u.val)) ((fun s j => 181+(15*s+7*j)/10) 5 (147+u.val)) 4467 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 5 7 147 4 4467 (by decide +kernel)
private theorem pay7x147s5Bill_5_147 : Window 5 5 7 147 150 4467 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x147s5Bill_5_147
private theorem rawpay7x147s5Bill_5_151 : ∀ u : Fin 4, Calc.Quick.Verify 5 7 (151+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 5 (151+u.val)) ((fun s j => 181+(15*s+7*j)/10) 5 (151+u.val)) 4467 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 5 7 151 4 4467 (by decide +kernel)
private theorem pay7x147s5Bill_5_151 : Window 5 5 7 151 154 4467 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x147s5Bill_5_151
private theorem rawpay7x147s5Bill_5_155 : ∀ u : Fin 1, Calc.Quick.Verify 5 7 (155+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 5 (155+u.val)) ((fun s j => 181+(15*s+7*j)/10) 5 (155+u.val)) 4467 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 5 7 155 1 4467 (by decide +kernel)
private theorem pay7x147s5Bill_5_155 : Window 5 5 7 155 155 4467 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x147s5Bill_5_155
private theorem rawpay7x147s5Bill_6_147 : ∀ u : Fin 4, Calc.Quick.Verify 6 7 (147+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 6 (147+u.val)) ((fun s j => 181+(15*s+7*j)/10) 6 (147+u.val)) 4467 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 6 7 147 4 4467 (by decide +kernel)
private theorem pay7x147s5Bill_6_147 : Window 6 6 7 147 150 4467 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x147s5Bill_6_147
private theorem rawpay7x147s5Bill_6_151 : ∀ u : Fin 4, Calc.Quick.Verify 6 7 (151+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 6 (151+u.val)) ((fun s j => 181+(15*s+7*j)/10) 6 (151+u.val)) 4467 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 6 7 151 4 4467 (by decide +kernel)
private theorem pay7x147s5Bill_6_151 : Window 6 6 7 151 154 4467 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x147s5Bill_6_151
private theorem rawpay7x147s5Bill_6_155 : ∀ u : Fin 1, Calc.Quick.Verify 6 7 (155+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 6 (155+u.val)) ((fun s j => 181+(15*s+7*j)/10) 6 (155+u.val)) 4467 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 6 7 155 1 4467 (by decide +kernel)
private theorem pay7x147s5Bill_6_155 : Window 6 6 7 155 155 4467 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x147s5Bill_6_155
private theorem pay7x147s5Bill : Window 5 6 7 147 155 4467 :=
  (windowS (windowJ pay7x147s5Bill_5_147 (windowJ pay7x147s5Bill_5_151 pay7x147s5Bill_5_155)) (windowJ pay7x147s5Bill_6_147 (windowJ pay7x147s5Bill_6_151 pay7x147s5Bill_6_155)))
private theorem coeffpay7x147s5L151 : Dual 5 147 7 4467 151 172 155 29772 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s5L151 : Against 5 147 7 4467 155 151 172 70 :=
  single_box (by decide) coeffpay7x147s5L151
private theorem coeffpay7x147s5L173 : Dual 5 147 7 4467 173 185 155 29772 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s5L173 : Against 5 147 7 4467 155 173 185 70 :=
  single_box (by decide) coeffpay7x147s5L173
private theorem coeffpay7x147s5L186 : Dual 5 147 7 4467 186 193 155 29772 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s5L186 : Against 5 147 7 4467 155 186 193 70 :=
  single_box (by decide) coeffpay7x147s5L186
private theorem coeffpay7x147s5L194 : Dual 5 147 7 4467 194 198 155 29772 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s5L194 : Against 5 147 7 4467 155 194 198 70 :=
  single_box (by decide) coeffpay7x147s5L194
private theorem coeffpay7x147s5L199 : Dual 5 147 7 4467 199 202 155 29772 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s5L199 : Against 5 147 7 4467 155 199 202 70 :=
  single_box (by decide) coeffpay7x147s5L199
private theorem coeffpay7x147s5L203 : Dual 5 147 7 4467 203 205 155 29772 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s5L203 : Against 5 147 7 4467 155 203 205 70 :=
  single_box (by decide) coeffpay7x147s5L203
private theorem coeffpay7x147s5L206 : Dual 5 147 7 4467 206 208 155 29772 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s5L206 : Against 5 147 7 4467 155 206 208 70 :=
  single_box (by decide) coeffpay7x147s5L206
private theorem coeffpay7x147s5L209 : Dual 5 147 7 4467 209 210 155 29772 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s5L209 : Against 5 147 7 4467 155 209 210 70 :=
  single_box (by decide) coeffpay7x147s5L209
private theorem pay7x147s5 : Done 5 6 7 147 155 70 :=
  through (d:=55) pay7x147s5Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay7x147s5L151 pay7x147s5L173) (glue_i pay7x147s5L186 pay7x147s5L194)) (glue_i (glue_i pay7x147s5L199 pay7x147s5L203) (glue_i pay7x147s5L206 pay7x147s5L209))) (by decide)
private theorem rawpay7x156s5Bill_5_156 : ∀ u : Fin 4, Calc.Quick.Verify 5 7 (156+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 5 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (156+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 7 156 4 4403 (by decide +kernel)
private theorem pay7x156s5Bill_5_156 : Window 5 5 7 156 159 4403 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x156s5Bill_5_156
private theorem rawpay7x156s5Bill_5_160 : ∀ u : Fin 4, Calc.Quick.Verify 5 7 (160+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 5 (160+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (160+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 7 160 4 4403 (by decide +kernel)
private theorem pay7x156s5Bill_5_160 : Window 5 5 7 160 163 4403 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x156s5Bill_5_160
private theorem rawpay7x156s5Bill_5_164 : ∀ u : Fin 1, Calc.Quick.Verify 5 7 (164+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 5 (164+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (164+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 7 164 1 4403 (by decide +kernel)
private theorem pay7x156s5Bill_5_164 : Window 5 5 7 164 164 4403 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x156s5Bill_5_164
private theorem rawpay7x156s5Bill_6_156 : ∀ u : Fin 4, Calc.Quick.Verify 6 7 (156+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 6 (156+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (156+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 7 156 4 4403 (by decide +kernel)
private theorem pay7x156s5Bill_6_156 : Window 6 6 7 156 159 4403 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x156s5Bill_6_156
private theorem rawpay7x156s5Bill_6_160 : ∀ u : Fin 4, Calc.Quick.Verify 6 7 (160+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 6 (160+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (160+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 7 160 4 4403 (by decide +kernel)
private theorem pay7x156s5Bill_6_160 : Window 6 6 7 160 163 4403 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x156s5Bill_6_160
private theorem rawpay7x156s5Bill_6_164 : ∀ u : Fin 1, Calc.Quick.Verify 6 7 (164+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 6 (164+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (164+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 7 164 1 4403 (by decide +kernel)
private theorem pay7x156s5Bill_6_164 : Window 6 6 7 164 164 4403 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x156s5Bill_6_164
private theorem pay7x156s5Bill : Window 5 6 7 156 164 4403 :=
  (windowS (windowJ pay7x156s5Bill_5_156 (windowJ pay7x156s5Bill_5_160 pay7x156s5Bill_5_164)) (windowJ pay7x156s5Bill_6_156 (windowJ pay7x156s5Bill_6_160 pay7x156s5Bill_6_164)))
private theorem coeffpay7x156s5L160 : Dual 5 156 7 4403 160 181 164 34682 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s5L160 : Against 5 156 7 4403 164 160 181 70 :=
  single_box (by decide) coeffpay7x156s5L160
private theorem coeffpay7x156s5L182 : Dual 5 156 7 4403 182 193 164 34682 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s5L182 : Against 5 156 7 4403 164 182 193 70 :=
  single_box (by decide) coeffpay7x156s5L182
private theorem coeffpay7x156s5L194 : Dual 5 156 7 4403 194 200 164 34682 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s5L194 : Against 5 156 7 4403 164 194 200 70 :=
  single_box (by decide) coeffpay7x156s5L194
private theorem coeffpay7x156s5L201 : Dual 5 156 7 4403 201 205 164 34682 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s5L201 : Against 5 156 7 4403 164 201 205 70 :=
  single_box (by decide) coeffpay7x156s5L201
private theorem coeffpay7x156s5L206 : Dual 5 156 7 4403 206 210 164 34682 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s5L206 : Against 5 156 7 4403 164 206 210 70 :=
  single_box (by decide) coeffpay7x156s5L206
private theorem coeffpay7x156s5L211 : Dual 5 156 7 4403 211 216 164 34682 24 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s5L211 : Against 5 156 7 4403 164 211 216 70 :=
  single_box (by decide) coeffpay7x156s5L211
private theorem coeffpay7x156s5L217 : Dual 5 156 7 4403 217 218 164 34682 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s5L217 : Against 5 156 7 4403 164 217 218 70 :=
  single_box (by decide) coeffpay7x156s5L217
private theorem pay7x156s5 : Done 5 6 7 156 164 70 :=
  through (d:=54) pay7x156s5Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x156s5L160 (glue_i pay7x156s5L182 pay7x156s5L194)) (glue_i (glue_i pay7x156s5L201 pay7x156s5L206) (glue_i pay7x156s5L211 pay7x156s5L217))) (by decide)
private theorem rawpay7x165s5Bill_5_165 : ∀ u : Fin 4, Calc.Quick.Verify 5 7 (165+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 5 (165+u.val)) ((fun s j => 170+(15*s+7*j)/10) 5 (165+u.val)) 4356 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 5 7 165 4 4356 (by decide +kernel)
private theorem pay7x165s5Bill_5_165 : Window 5 5 7 165 168 4356 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x165s5Bill_5_165
private theorem rawpay7x165s5Bill_5_169 : ∀ u : Fin 4, Calc.Quick.Verify 5 7 (169+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 5 (169+u.val)) ((fun s j => 170+(15*s+7*j)/10) 5 (169+u.val)) 4356 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 5 7 169 4 4356 (by decide +kernel)
private theorem pay7x165s5Bill_5_169 : Window 5 5 7 169 172 4356 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x165s5Bill_5_169
private theorem rawpay7x165s5Bill_5_173 : ∀ u : Fin 1, Calc.Quick.Verify 5 7 (173+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 5 (173+u.val)) ((fun s j => 170+(15*s+7*j)/10) 5 (173+u.val)) 4356 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 5 7 173 1 4356 (by decide +kernel)
private theorem pay7x165s5Bill_5_173 : Window 5 5 7 173 173 4356 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x165s5Bill_5_173
private theorem rawpay7x165s5Bill_6_165 : ∀ u : Fin 4, Calc.Quick.Verify 6 7 (165+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 6 (165+u.val)) ((fun s j => 170+(15*s+7*j)/10) 6 (165+u.val)) 4356 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 6 7 165 4 4356 (by decide +kernel)
private theorem pay7x165s5Bill_6_165 : Window 6 6 7 165 168 4356 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x165s5Bill_6_165
private theorem rawpay7x165s5Bill_6_169 : ∀ u : Fin 4, Calc.Quick.Verify 6 7 (169+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 6 (169+u.val)) ((fun s j => 170+(15*s+7*j)/10) 6 (169+u.val)) 4356 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 6 7 169 4 4356 (by decide +kernel)
private theorem pay7x165s5Bill_6_169 : Window 6 6 7 169 172 4356 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x165s5Bill_6_169
private theorem rawpay7x165s5Bill_6_173 : ∀ u : Fin 1, Calc.Quick.Verify 6 7 (173+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 6 (173+u.val)) ((fun s j => 170+(15*s+7*j)/10) 6 (173+u.val)) 4356 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 6 7 173 1 4356 (by decide +kernel)
private theorem pay7x165s5Bill_6_173 : Window 6 6 7 173 173 4356 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x165s5Bill_6_173
private theorem pay7x165s5Bill : Window 5 6 7 165 173 4356 :=
  (windowS (windowJ pay7x165s5Bill_5_165 (windowJ pay7x165s5Bill_5_169 pay7x165s5Bill_5_173)) (windowJ pay7x165s5Bill_6_165 (windowJ pay7x165s5Bill_6_169 pay7x165s5Bill_6_173)))
private theorem coeffpay7x165s5L169 : Dual 5 165 7 4356 169 189 173 40454 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s5L169 : Against 5 165 7 4356 173 169 189 70 :=
  single_box (by decide) coeffpay7x165s5L169
private theorem coeffpay7x165s5L190 : Dual 5 165 7 4356 190 200 173 40454 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s5L190 : Against 5 165 7 4356 173 190 200 70 :=
  single_box (by decide) coeffpay7x165s5L190
private theorem coeffpay7x165s5L201 : Dual 5 165 7 4356 201 207 173 40454 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s5L201 : Against 5 165 7 4356 173 201 207 70 :=
  single_box (by decide) coeffpay7x165s5L201
private theorem coeffpay7x165s5L208 : Dual 5 165 7 4356 208 213 173 40454 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s5L208 : Against 5 165 7 4356 173 208 213 70 :=
  single_box (by decide) coeffpay7x165s5L208
private theorem coeffpay7x165s5L214 : Dual 5 165 7 4356 214 219 173 40454 32 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s5L214 : Against 5 165 7 4356 173 214 219 70 :=
  single_box (by decide) coeffpay7x165s5L214
private theorem coeffpay7x165s5L220 : Dual 5 165 7 4356 220 221 173 40454 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s5L220 : Against 5 165 7 4356 173 220 221 70 :=
  single_box (by decide) coeffpay7x165s5L220
private theorem pay7x165s5 : Done 5 6 7 165 173 70 :=
  through (d:=48) pay7x165s5Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x165s5L169 (glue_i pay7x165s5L190 pay7x165s5L201)) (glue_i pay7x165s5L208 (glue_i pay7x165s5L214 pay7x165s5L220))) (by decide)
private theorem rawpay7x174s5Bill_5_174 : ∀ u : Fin 4, Calc.Quick.Verify 5 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (174+u.val)) 4338 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 174 4 4338 (by decide +kernel)
private theorem pay7x174s5Bill_5_174 : Window 5 5 7 174 177 4338 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s5Bill_5_174
private theorem rawpay7x174s5Bill_5_178 : ∀ u : Fin 4, Calc.Quick.Verify 5 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 5 (178+u.val)) 4338 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 5 7 178 4 4338 (by decide +kernel)
private theorem pay7x174s5Bill_5_178 : Window 5 5 7 178 181 4338 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s5Bill_5_178
private theorem rawpay7x174s5Bill_6_174 : ∀ u : Fin 4, Calc.Quick.Verify 6 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (174+u.val)) 4338 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 174 4 4338 (by decide +kernel)
private theorem pay7x174s5Bill_6_174 : Window 6 6 7 174 177 4338 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s5Bill_6_174
private theorem rawpay7x174s5Bill_6_178 : ∀ u : Fin 4, Calc.Quick.Verify 6 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 6 (178+u.val)) 4338 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 6 7 178 4 4338 (by decide +kernel)
private theorem pay7x174s5Bill_6_178 : Window 6 6 7 178 181 4338 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s5Bill_6_178
private theorem pay7x174s5Bill : Window 5 6 7 174 181 4338 :=
  (windowS (windowJ pay7x174s5Bill_5_174 pay7x174s5Bill_5_178) (windowJ pay7x174s5Bill_6_174 pay7x174s5Bill_6_178))
private theorem coeffpay7x174s5L178 : Dual 5 174 7 4338 178 196 181 47251 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x174s5L178 : Against 5 174 7 4338 181 178 196 70 :=
  single_box (by decide) coeffpay7x174s5L178
private theorem coeffpay7x174s5L197 : Dual 5 174 7 4338 197 205 181 47251 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x174s5L197 : Against 5 174 7 4338 181 197 205 70 :=
  single_box (by decide) coeffpay7x174s5L197
private theorem coeffpay7x174s5L206 : Dual 5 174 7 4338 206 210 181 47251 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x174s5L206 : Against 5 174 7 4338 181 206 210 70 :=
  single_box (by decide) coeffpay7x174s5L206
private theorem coeffpay7x174s5L211 : Dual 5 174 7 4338 211 214 181 47251 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x174s5L211 : Against 5 174 7 4338 181 211 214 70 :=
  single_box (by decide) coeffpay7x174s5L211
private theorem coeffpay7x174s5L215 : Dual 5 174 7 4338 215 218 181 47251 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x174s5L215 : Against 5 174 7 4338 181 215 218 70 :=
  single_box (by decide) coeffpay7x174s5L215
private theorem coeffpay7x174s5L219 : Dual 5 174 7 4338 219 222 181 47251 32 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x174s5L219 : Against 5 174 7 4338 181 219 222 70 :=
  single_box (by decide) coeffpay7x174s5L219
private theorem coeffpay7x174s5L223 : Dual 5 174 7 4338 223 226 181 47251 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x174s5L223 : Against 5 174 7 4338 181 223 226 70 :=
  single_box (by decide) coeffpay7x174s5L223
private theorem pay7x174s5 : Done 5 6 7 174 181 70 :=
  through (d:=45) pay7x174s5Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x174s5L178 (glue_i pay7x174s5L197 pay7x174s5L206)) (glue_i (glue_i pay7x174s5L211 pay7x174s5L215) (glue_i pay7x174s5L219 pay7x174s5L223))) (by decide)
theorem paid7from5 : Done 5 6 7 138 181 70 :=
  (glue_j (glue_j pay7x138s5 pay7x147s5) (glue_j pay7x156s5 (glue_j pay7x165s5 pay7x174s5)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
