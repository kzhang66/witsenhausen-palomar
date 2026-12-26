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
private theorem rawpay10x138s5Bill_5_138 : ∀ u : Fin 4, Calc.Quick.Verify 5 10 (138+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (138+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (138+u.val)) 4766 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 138 4 4766 (by decide +kernel)
private theorem pay10x138s5Bill_5_138 : Window 5 5 10 138 141 4766 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x138s5Bill_5_138
private theorem rawpay10x138s5Bill_5_142 : ∀ u : Fin 4, Calc.Quick.Verify 5 10 (142+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (142+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (142+u.val)) 4766 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 142 4 4766 (by decide +kernel)
private theorem pay10x138s5Bill_5_142 : Window 5 5 10 142 145 4766 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x138s5Bill_5_142
private theorem rawpay10x138s5Bill_5_146 : ∀ u : Fin 1, Calc.Quick.Verify 5 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (146+u.val)) 4766 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 146 1 4766 (by decide +kernel)
private theorem pay10x138s5Bill_5_146 : Window 5 5 10 146 146 4766 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x138s5Bill_5_146
private theorem rawpay10x138s5Bill_6_138 : ∀ u : Fin 4, Calc.Quick.Verify 6 10 (138+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (138+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (138+u.val)) 4766 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 138 4 4766 (by decide +kernel)
private theorem pay10x138s5Bill_6_138 : Window 6 6 10 138 141 4766 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x138s5Bill_6_138
private theorem rawpay10x138s5Bill_6_142 : ∀ u : Fin 4, Calc.Quick.Verify 6 10 (142+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (142+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (142+u.val)) 4766 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 142 4 4766 (by decide +kernel)
private theorem pay10x138s5Bill_6_142 : Window 6 6 10 142 145 4766 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x138s5Bill_6_142
private theorem rawpay10x138s5Bill_6_146 : ∀ u : Fin 1, Calc.Quick.Verify 6 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (146+u.val)) 4766 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 146 1 4766 (by decide +kernel)
private theorem pay10x138s5Bill_6_146 : Window 6 6 10 146 146 4766 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x138s5Bill_6_146
private theorem pay10x138s5Bill : Window 5 6 10 138 146 4766 :=
  (windowS (windowJ pay10x138s5Bill_5_138 (windowJ pay10x138s5Bill_5_142 pay10x138s5Bill_5_146)) (windowJ pay10x138s5Bill_6_138 (windowJ pay10x138s5Bill_6_142 pay10x138s5Bill_6_146)))
private theorem coeffpay10x138s5L142 : Dual 5 138 10 4766 142 158 146 38153 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x138s5L142 : Against 5 138 10 4766 146 142 158 70 :=
  single_box (by decide) coeffpay10x138s5L142
private theorem coeffpay10x138s5L159 : Dual 5 138 10 4766 159 166 146 38153 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x138s5L159 : Against 5 138 10 4766 146 159 166 70 :=
  single_box (by decide) coeffpay10x138s5L159
private theorem pay10x138s5 : Done 5 6 10 138 146 70 :=
  through (d:=20) pay10x138s5Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i pay10x138s5L142 pay10x138s5L159) (by decide)
private theorem coeffpay10x147s5L151 : Dual 5 147 10 4588 151 170 150 44316 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s5L151 : Against 5 147 10 4588 150 151 170 70 :=
  single_box (by decide) coeffpay10x147s5L151
private theorem coeffpay10x147s5L171 : Dual 5 147 10 4588 171 182 150 44316 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s5L171 : Against 5 147 10 4588 150 171 182 70 :=
  single_box (by decide) coeffpay10x147s5L171
private theorem coeffpay10x147s5L183 : Dual 5 147 10 4588 183 188 150 44316 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s5L183 : Against 5 147 10 4588 150 183 188 70 :=
  single_box (by decide) coeffpay10x147s5L183
private theorem coeffpay10x147s5L189 : Dual 5 147 10 4588 189 190 150 44316 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s5L189 : Against 5 147 10 4588 150 189 190 70 :=
  single_box (by decide) coeffpay10x147s5L189
private theorem pay10x147s5 : Done 5 6 10 147 150 70 :=
  through (d:=40) wBackIII2 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x147s5L151 pay10x147s5L171) (glue_i pay10x147s5L183 pay10x147s5L189)) (by decide)
private theorem rawpay10x151s5Bill_5_151 : ∀ u : Fin 4, Calc.Quick.Verify 5 10 (151+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (151+u.val)) ((fun s j => 185+(15*s+7*j)/10) 5 (151+u.val)) 4434 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 5 10 151 4 4434 (by decide +kernel)
private theorem pay10x151s5Bill_5_151 : Window 5 5 10 151 154 4434 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x151s5Bill_5_151
private theorem rawpay10x151s5Bill_5_155 : ∀ u : Fin 4, Calc.Quick.Verify 5 10 (155+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (155+u.val)) ((fun s j => 185+(15*s+7*j)/10) 5 (155+u.val)) 4434 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 5 10 155 4 4434 (by decide +kernel)
private theorem pay10x151s5Bill_5_155 : Window 5 5 10 155 158 4434 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x151s5Bill_5_155
private theorem rawpay10x151s5Bill_5_159 : ∀ u : Fin 1, Calc.Quick.Verify 5 10 (159+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 5 (159+u.val)) ((fun s j => 185+(15*s+7*j)/10) 5 (159+u.val)) 4434 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 5 10 159 1 4434 (by decide +kernel)
private theorem pay10x151s5Bill_5_159 : Window 5 5 10 159 159 4434 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x151s5Bill_5_159
private theorem rawpay10x151s5Bill_6_151 : ∀ u : Fin 4, Calc.Quick.Verify 6 10 (151+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (151+u.val)) ((fun s j => 185+(15*s+7*j)/10) 6 (151+u.val)) 4434 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 6 10 151 4 4434 (by decide +kernel)
private theorem pay10x151s5Bill_6_151 : Window 6 6 10 151 154 4434 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x151s5Bill_6_151
private theorem rawpay10x151s5Bill_6_155 : ∀ u : Fin 4, Calc.Quick.Verify 6 10 (155+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (155+u.val)) ((fun s j => 185+(15*s+7*j)/10) 6 (155+u.val)) 4434 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 6 10 155 4 4434 (by decide +kernel)
private theorem pay10x151s5Bill_6_155 : Window 6 6 10 155 158 4434 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x151s5Bill_6_155
private theorem rawpay10x151s5Bill_6_159 : ∀ u : Fin 1, Calc.Quick.Verify 6 10 (159+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 6 (159+u.val)) ((fun s j => 185+(15*s+7*j)/10) 6 (159+u.val)) 4434 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 6 10 159 1 4434 (by decide +kernel)
private theorem pay10x151s5Bill_6_159 : Window 6 6 10 159 159 4434 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x151s5Bill_6_159
private theorem pay10x151s5Bill : Window 5 6 10 151 159 4434 :=
  (windowS (windowJ pay10x151s5Bill_5_151 (windowJ pay10x151s5Bill_5_155 pay10x151s5Bill_5_159)) (windowJ pay10x151s5Bill_6_151 (windowJ pay10x151s5Bill_6_155 pay10x151s5Bill_6_159)))
private theorem coeffpay10x151s5L155 : Dual 5 151 10 4434 155 178 159 47387 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x151s5L155 : Against 5 151 10 4434 159 155 178 70 :=
  single_box (by decide) coeffpay10x151s5L155
private theorem coeffpay10x151s5L179 : Dual 5 151 10 4434 179 191 159 47387 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x151s5L179 : Against 5 151 10 4434 159 179 191 70 :=
  single_box (by decide) coeffpay10x151s5L179
private theorem coeffpay10x151s5L192 : Dual 5 151 10 4434 192 199 159 47387 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x151s5L192 : Against 5 151 10 4434 159 192 199 70 :=
  single_box (by decide) coeffpay10x151s5L192
private theorem coeffpay10x151s5L200 : Dual 5 151 10 4434 200 205 159 47387 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x151s5L200 : Against 5 151 10 4434 159 200 205 70 :=
  single_box (by decide) coeffpay10x151s5L200
private theorem coeffpay10x151s5L206 : Dual 5 151 10 4434 206 210 159 47387 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x151s5L206 : Against 5 151 10 4434 159 206 210 70 :=
  single_box (by decide) coeffpay10x151s5L206
private theorem coeffpay10x151s5L211 : Dual 5 151 10 4434 211 217 159 47387 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x151s5L211 : Against 5 151 10 4434 159 211 217 70 :=
  single_box (by decide) coeffpay10x151s5L211
private theorem pay10x151s5 : Done 5 6 10 151 159 70 :=
  through (d:=58) pay10x151s5Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x151s5L155 (glue_i pay10x151s5L179 pay10x151s5L192)) (glue_i pay10x151s5L200 (glue_i pay10x151s5L206 pay10x151s5L211))) (by decide)
private theorem rawpay10x160s5Bill_5_160 : ∀ u : Fin 4, Calc.Quick.Verify 5 10 (160+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 5 (160+u.val)) ((fun s j => 180+(15*s+7*j)/10) 5 (160+u.val)) 4364 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 5 10 160 4 4364 (by decide +kernel)
private theorem pay10x160s5Bill_5_160 : Window 5 5 10 160 163 4364 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x160s5Bill_5_160
private theorem rawpay10x160s5Bill_5_164 : ∀ u : Fin 4, Calc.Quick.Verify 5 10 (164+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 5 (164+u.val)) ((fun s j => 180+(15*s+7*j)/10) 5 (164+u.val)) 4364 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 5 10 164 4 4364 (by decide +kernel)
private theorem pay10x160s5Bill_5_164 : Window 5 5 10 164 167 4364 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x160s5Bill_5_164
private theorem rawpay10x160s5Bill_5_168 : ∀ u : Fin 1, Calc.Quick.Verify 5 10 (168+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 5 (168+u.val)) ((fun s j => 180+(15*s+7*j)/10) 5 (168+u.val)) 4364 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 5 10 168 1 4364 (by decide +kernel)
private theorem pay10x160s5Bill_5_168 : Window 5 5 10 168 168 4364 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x160s5Bill_5_168
private theorem rawpay10x160s5Bill_6_160 : ∀ u : Fin 4, Calc.Quick.Verify 6 10 (160+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 6 (160+u.val)) ((fun s j => 180+(15*s+7*j)/10) 6 (160+u.val)) 4364 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 6 10 160 4 4364 (by decide +kernel)
private theorem pay10x160s5Bill_6_160 : Window 6 6 10 160 163 4364 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x160s5Bill_6_160
private theorem rawpay10x160s5Bill_6_164 : ∀ u : Fin 4, Calc.Quick.Verify 6 10 (164+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 6 (164+u.val)) ((fun s j => 180+(15*s+7*j)/10) 6 (164+u.val)) 4364 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 6 10 164 4 4364 (by decide +kernel)
private theorem pay10x160s5Bill_6_164 : Window 6 6 10 164 167 4364 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x160s5Bill_6_164
private theorem rawpay10x160s5Bill_6_168 : ∀ u : Fin 1, Calc.Quick.Verify 6 10 (168+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 6 (168+u.val)) ((fun s j => 180+(15*s+7*j)/10) 6 (168+u.val)) 4364 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 6 10 168 1 4364 (by decide +kernel)
private theorem pay10x160s5Bill_6_168 : Window 6 6 10 168 168 4364 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x160s5Bill_6_168
private theorem pay10x160s5Bill : Window 5 6 10 160 168 4364 :=
  (windowS (windowJ pay10x160s5Bill_5_160 (windowJ pay10x160s5Bill_5_164 pay10x160s5Bill_5_168)) (windowJ pay10x160s5Bill_6_160 (windowJ pay10x160s5Bill_6_164 pay10x160s5Bill_6_168)))
private theorem coeffpay10x160s5L164 : Dual 5 160 10 4364 164 187 168 55156 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x160s5L164 : Against 5 160 10 4364 168 164 187 70 :=
  single_box (by decide) coeffpay10x160s5L164
private theorem coeffpay10x160s5L188 : Dual 5 160 10 4364 188 200 168 55156 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x160s5L188 : Against 5 160 10 4364 168 188 200 70 :=
  single_box (by decide) coeffpay10x160s5L188
private theorem coeffpay10x160s5L201 : Dual 5 160 10 4364 201 209 168 55156 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x160s5L201 : Against 5 160 10 4364 168 201 209 70 :=
  single_box (by decide) coeffpay10x160s5L201
private theorem coeffpay10x160s5L210 : Dual 5 160 10 4364 210 217 168 55156 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x160s5L210 : Against 5 160 10 4364 168 210 217 70 :=
  single_box (by decide) coeffpay10x160s5L210
private theorem pay10x160s5 : Done 5 6 10 160 168 70 :=
  through (d:=49) pay10x160s5Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x160s5L164 pay10x160s5L188) (glue_i pay10x160s5L201 pay10x160s5L210)) (by decide)
private theorem rawpay10x169s5Bill_5_169 : ∀ u : Fin 4, Calc.Quick.Verify 5 10 (169+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (169+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (169+u.val)) 4319 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 169 4 4319 (by decide +kernel)
private theorem pay10x169s5Bill_5_169 : Window 5 5 10 169 172 4319 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x169s5Bill_5_169
private theorem rawpay10x169s5Bill_5_173 : ∀ u : Fin 4, Calc.Quick.Verify 5 10 (173+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (173+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (173+u.val)) 4319 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 173 4 4319 (by decide +kernel)
private theorem pay10x169s5Bill_5_173 : Window 5 5 10 173 176 4319 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x169s5Bill_5_173
private theorem rawpay10x169s5Bill_5_177 : ∀ u : Fin 1, Calc.Quick.Verify 5 10 (177+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (177+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (177+u.val)) 4319 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 177 1 4319 (by decide +kernel)
private theorem pay10x169s5Bill_5_177 : Window 5 5 10 177 177 4319 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x169s5Bill_5_177
private theorem rawpay10x169s5Bill_6_169 : ∀ u : Fin 4, Calc.Quick.Verify 6 10 (169+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (169+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (169+u.val)) 4319 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 169 4 4319 (by decide +kernel)
private theorem pay10x169s5Bill_6_169 : Window 6 6 10 169 172 4319 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x169s5Bill_6_169
private theorem rawpay10x169s5Bill_6_173 : ∀ u : Fin 4, Calc.Quick.Verify 6 10 (173+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (173+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (173+u.val)) 4319 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 173 4 4319 (by decide +kernel)
private theorem pay10x169s5Bill_6_173 : Window 6 6 10 173 176 4319 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x169s5Bill_6_173
private theorem rawpay10x169s5Bill_6_177 : ∀ u : Fin 1, Calc.Quick.Verify 6 10 (177+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (177+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (177+u.val)) 4319 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 177 1 4319 (by decide +kernel)
private theorem pay10x169s5Bill_6_177 : Window 6 6 10 177 177 4319 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x169s5Bill_6_177
private theorem pay10x169s5Bill : Window 5 6 10 169 177 4319 :=
  (windowS (windowJ pay10x169s5Bill_5_169 (windowJ pay10x169s5Bill_5_173 pay10x169s5Bill_5_177)) (windowJ pay10x169s5Bill_6_169 (windowJ pay10x169s5Bill_6_173 pay10x169s5Bill_6_177)))
private theorem coeffpay10x169s5L173 : Dual 5 169 10 4319 173 195 177 64295 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x169s5L173 : Against 5 169 10 4319 177 173 195 70 :=
  single_box (by decide) coeffpay10x169s5L173
private theorem coeffpay10x169s5L196 : Dual 5 169 10 4319 196 207 177 64295 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x169s5L196 : Against 5 169 10 4319 177 196 207 70 :=
  single_box (by decide) coeffpay10x169s5L196
private theorem coeffpay10x169s5L208 : Dual 5 169 10 4319 208 216 177 64295 24 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x169s5L208 : Against 5 169 10 4319 177 208 216 70 :=
  single_box (by decide) coeffpay10x169s5L208
private theorem coeffpay10x169s5L217 : Dual 5 169 10 4319 217 219 177 64295 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x169s5L217 : Against 5 169 10 4319 177 217 219 70 :=
  single_box (by decide) coeffpay10x169s5L217
private theorem pay10x169s5 : Done 5 6 10 169 177 70 :=
  through (d:=42) pay10x169s5Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x169s5L173 pay10x169s5L196) (glue_i pay10x169s5L208 pay10x169s5L217)) (by decide)
private theorem rawpay10x178s5Bill_5_178 : ∀ u : Fin 4, Calc.Quick.Verify 5 10 (178+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 5 (178+u.val)) ((fun s j => 175+(15*s+7*j)/10) 5 (178+u.val)) 4205 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 5 10 178 4 4205 (by decide +kernel)
private theorem pay10x178s5Bill_5_178 : Window 5 5 10 178 181 4205 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x178s5Bill_5_178
private theorem rawpay10x178s5Bill_6_178 : ∀ u : Fin 4, Calc.Quick.Verify 6 10 (178+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 6 (178+u.val)) ((fun s j => 175+(15*s+7*j)/10) 6 (178+u.val)) 4205 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 6 10 178 4 4205 (by decide +kernel)
private theorem pay10x178s5Bill_6_178 : Window 6 6 10 178 181 4205 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x178s5Bill_6_178
private theorem pay10x178s5Bill : Window 5 6 10 178 181 4205 :=
  (windowS pay10x178s5Bill_5_178 pay10x178s5Bill_6_178)
private theorem coeffpay10x178s5L182 : Dual 5 178 10 4205 182 198 181 75064 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x178s5L182 : Against 5 178 10 4205 181 182 198 70 :=
  single_box (by decide) coeffpay10x178s5L182
private theorem pay10x178s5 : Done 5 6 10 178 181 70 :=
  through (d:=17) pay10x178s5Bill (by decide) (by decide) (by decide) (by decide)
    pay10x178s5L182 (by decide)
theorem paid10from5 : Done 5 6 10 138 181 70 :=
  (glue_j (glue_j pay10x138s5 (glue_j pay10x147s5 pay10x151s5)) (glue_j pay10x160s5 (glue_j pay10x169s5 pay10x178s5)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
