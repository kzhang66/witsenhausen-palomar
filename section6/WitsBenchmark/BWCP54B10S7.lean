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
private theorem coeffpay10x138s7L142 : Dual 7 138 10 4750 142 161 140 43479 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x138s7L142 : Against 7 138 10 4750 140 142 161 70 :=
  single_box (by decide) coeffpay10x138s7L142
private theorem coeffpay10x138s7L162 : Dual 7 138 10 4750 162 166 140 43479 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x138s7L162 : Against 7 138 10 4750 140 162 166 70 :=
  single_box (by decide) coeffpay10x138s7L162
private theorem pay10x138s7 : Done 7 11 10 138 140 70 :=
  through (d:=26) wBackIII1 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay10x138s7L142 pay10x138s7L162) (by decide)
private theorem coeffpay10x141s7L145 : Dual 7 141 10 4588 145 167 146 45756 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x141s7L145 : Against 7 141 10 4588 146 145 167 70 :=
  single_box (by decide) coeffpay10x141s7L145
private theorem coeffpay10x141s7L168 : Dual 7 141 10 4588 168 181 146 45756 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x141s7L168 : Against 7 141 10 4588 146 168 181 70 :=
  single_box (by decide) coeffpay10x141s7L168
private theorem coeffpay10x141s7L182 : Dual 7 141 10 4588 182 189 146 45756 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x141s7L182 : Against 7 141 10 4588 146 182 189 70 :=
  single_box (by decide) coeffpay10x141s7L182
private theorem coeffpay10x141s7L190 : Dual 7 141 10 4588 190 194 146 45756 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x141s7L190 : Against 7 141 10 4588 146 190 194 70 :=
  single_box (by decide) coeffpay10x141s7L190
private theorem coeffpay10x141s7L195 : Dual 7 141 10 4588 195 195 146 45756 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x141s7L195 : Against 7 141 10 4588 146 195 195 70 :=
  single_box (by decide) coeffpay10x141s7L195
private theorem pay10x141s7 : Done 7 11 10 141 146 70 :=
  through (d:=49) wBackIII2 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x141s7L145 pay10x141s7L168) (glue_i pay10x141s7L182 (glue_i pay10x141s7L190 pay10x141s7L195))) (by decide)
private theorem rawpay10x147s7Bill_7_147 : ∀ u : Fin 4, Calc.Quick.Verify 7 10 (147+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (147+u.val)) ((fun s j => 185+(15*s+7*j)/10) 7 (147+u.val)) 4494 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 7 10 147 4 4494 (by decide +kernel)
private theorem pay10x147s7Bill_7_147 : Window 7 7 10 147 150 4494 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x147s7Bill_7_147
private theorem rawpay10x147s7Bill_7_151 : ∀ u : Fin 4, Calc.Quick.Verify 7 10 (151+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (151+u.val)) ((fun s j => 185+(15*s+7*j)/10) 7 (151+u.val)) 4494 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 7 10 151 4 4494 (by decide +kernel)
private theorem pay10x147s7Bill_7_151 : Window 7 7 10 151 154 4494 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x147s7Bill_7_151
private theorem rawpay10x147s7Bill_7_155 : ∀ u : Fin 1, Calc.Quick.Verify 7 10 (155+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 7 (155+u.val)) ((fun s j => 185+(15*s+7*j)/10) 7 (155+u.val)) 4494 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 7 10 155 1 4494 (by decide +kernel)
private theorem pay10x147s7Bill_7_155 : Window 7 7 10 155 155 4494 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x147s7Bill_7_155
private theorem rawpay10x147s7Bill_8_147 : ∀ u : Fin 4, Calc.Quick.Verify 8 10 (147+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (147+u.val)) ((fun s j => 185+(15*s+7*j)/10) 8 (147+u.val)) 4494 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 8 10 147 4 4494 (by decide +kernel)
private theorem pay10x147s7Bill_8_147 : Window 8 8 10 147 150 4494 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x147s7Bill_8_147
private theorem rawpay10x147s7Bill_8_151 : ∀ u : Fin 4, Calc.Quick.Verify 8 10 (151+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (151+u.val)) ((fun s j => 185+(15*s+7*j)/10) 8 (151+u.val)) 4494 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 8 10 151 4 4494 (by decide +kernel)
private theorem pay10x147s7Bill_8_151 : Window 8 8 10 151 154 4494 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x147s7Bill_8_151
private theorem rawpay10x147s7Bill_8_155 : ∀ u : Fin 1, Calc.Quick.Verify 8 10 (155+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 8 (155+u.val)) ((fun s j => 185+(15*s+7*j)/10) 8 (155+u.val)) 4494 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 8 10 155 1 4494 (by decide +kernel)
private theorem pay10x147s7Bill_8_155 : Window 8 8 10 155 155 4494 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x147s7Bill_8_155
private theorem rawpay10x147s7Bill_9_147 : ∀ u : Fin 4, Calc.Quick.Verify 9 10 (147+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (147+u.val)) ((fun s j => 185+(15*s+7*j)/10) 9 (147+u.val)) 4494 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 9 10 147 4 4494 (by decide +kernel)
private theorem pay10x147s7Bill_9_147 : Window 9 9 10 147 150 4494 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x147s7Bill_9_147
private theorem rawpay10x147s7Bill_9_151 : ∀ u : Fin 4, Calc.Quick.Verify 9 10 (151+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (151+u.val)) ((fun s j => 185+(15*s+7*j)/10) 9 (151+u.val)) 4494 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 9 10 151 4 4494 (by decide +kernel)
private theorem pay10x147s7Bill_9_151 : Window 9 9 10 151 154 4494 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x147s7Bill_9_151
private theorem rawpay10x147s7Bill_9_155 : ∀ u : Fin 1, Calc.Quick.Verify 9 10 (155+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 9 (155+u.val)) ((fun s j => 185+(15*s+7*j)/10) 9 (155+u.val)) 4494 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 9 10 155 1 4494 (by decide +kernel)
private theorem pay10x147s7Bill_9_155 : Window 9 9 10 155 155 4494 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x147s7Bill_9_155
private theorem rawpay10x147s7Bill_10_147 : ∀ u : Fin 4, Calc.Quick.Verify 10 10 (147+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (147+u.val)) ((fun s j => 185+(15*s+7*j)/10) 10 (147+u.val)) 4494 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 10 10 147 4 4494 (by decide +kernel)
private theorem pay10x147s7Bill_10_147 : Window 10 10 10 147 150 4494 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x147s7Bill_10_147
private theorem rawpay10x147s7Bill_10_151 : ∀ u : Fin 4, Calc.Quick.Verify 10 10 (151+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (151+u.val)) ((fun s j => 185+(15*s+7*j)/10) 10 (151+u.val)) 4494 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 10 10 151 4 4494 (by decide +kernel)
private theorem pay10x147s7Bill_10_151 : Window 10 10 10 151 154 4494 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x147s7Bill_10_151
private theorem rawpay10x147s7Bill_10_155 : ∀ u : Fin 1, Calc.Quick.Verify 10 10 (155+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 10 (155+u.val)) ((fun s j => 185+(15*s+7*j)/10) 10 (155+u.val)) 4494 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 10 10 155 1 4494 (by decide +kernel)
private theorem pay10x147s7Bill_10_155 : Window 10 10 10 155 155 4494 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x147s7Bill_10_155
private theorem rawpay10x147s7Bill_11_147 : ∀ u : Fin 4, Calc.Quick.Verify 11 10 (147+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (147+u.val)) ((fun s j => 185+(15*s+7*j)/10) 11 (147+u.val)) 4494 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 11 10 147 4 4494 (by decide +kernel)
private theorem pay10x147s7Bill_11_147 : Window 11 11 10 147 150 4494 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x147s7Bill_11_147
private theorem rawpay10x147s7Bill_11_151 : ∀ u : Fin 4, Calc.Quick.Verify 11 10 (151+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (151+u.val)) ((fun s j => 185+(15*s+7*j)/10) 11 (151+u.val)) 4494 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 11 10 151 4 4494 (by decide +kernel)
private theorem pay10x147s7Bill_11_151 : Window 11 11 10 151 154 4494 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x147s7Bill_11_151
private theorem rawpay10x147s7Bill_11_155 : ∀ u : Fin 1, Calc.Quick.Verify 11 10 (155+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 11 (155+u.val)) ((fun s j => 185+(15*s+7*j)/10) 11 (155+u.val)) 4494 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 11 10 155 1 4494 (by decide +kernel)
private theorem pay10x147s7Bill_11_155 : Window 11 11 10 155 155 4494 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x147s7Bill_11_155
private theorem pay10x147s7Bill : Window 7 11 10 147 155 4494 :=
  (windowS (windowS (windowJ pay10x147s7Bill_7_147 (windowJ pay10x147s7Bill_7_151 pay10x147s7Bill_7_155)) (windowJ pay10x147s7Bill_8_147 (windowJ pay10x147s7Bill_8_151 pay10x147s7Bill_8_155))) (windowS (windowJ pay10x147s7Bill_9_147 (windowJ pay10x147s7Bill_9_151 pay10x147s7Bill_9_155)) (windowS (windowJ pay10x147s7Bill_10_147 (windowJ pay10x147s7Bill_10_151 pay10x147s7Bill_10_155)) (windowJ pay10x147s7Bill_11_147 (windowJ pay10x147s7Bill_11_151 pay10x147s7Bill_11_155)))))
private theorem coeffpay10x147s7L151 : Dual 7 147 10 4494 151 174 155 50696 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s7L151 : Against 7 147 10 4494 155 151 174 70 :=
  single_box (by decide) coeffpay10x147s7L151
private theorem coeffpay10x147s7L175 : Dual 7 147 10 4494 175 188 155 50696 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s7L175 : Against 7 147 10 4494 155 175 188 70 :=
  single_box (by decide) coeffpay10x147s7L175
private theorem coeffpay10x147s7L189 : Dual 7 147 10 4494 189 196 155 50696 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s7L189 : Against 7 147 10 4494 155 189 196 70 :=
  single_box (by decide) coeffpay10x147s7L189
private theorem coeffpay10x147s7L197 : Dual 7 147 10 4494 197 201 155 50696 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s7L197 : Against 7 147 10 4494 155 197 201 70 :=
  single_box (by decide) coeffpay10x147s7L197
private theorem coeffpay10x147s7L202 : Dual 7 147 10 4494 202 205 155 50696 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s7L202 : Against 7 147 10 4494 155 202 205 70 :=
  single_box (by decide) coeffpay10x147s7L202
private theorem coeffpay10x147s7L206 : Dual 7 147 10 4494 206 208 155 50696 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s7L206 : Against 7 147 10 4494 155 206 208 70 :=
  single_box (by decide) coeffpay10x147s7L206
private theorem coeffpay10x147s7L209 : Dual 7 147 10 4494 209 211 155 50696 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s7L209 : Against 7 147 10 4494 155 209 211 70 :=
  single_box (by decide) coeffpay10x147s7L209
private theorem coeffpay10x147s7L212 : Dual 7 147 10 4494 212 215 155 50696 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s7L212 : Against 7 147 10 4494 155 212 215 70 :=
  single_box (by decide) coeffpay10x147s7L212
private theorem coeffpay10x147s7L216 : Dual 7 147 10 4494 216 220 155 50696 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s7L216 : Against 7 147 10 4494 155 216 220 70 :=
  single_box (by decide) coeffpay10x147s7L216
private theorem pay10x147s7 : Done 7 11 10 147 155 70 :=
  through (d:=65) pay10x147s7Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay10x147s7L151 pay10x147s7L175) (glue_i pay10x147s7L189 pay10x147s7L197)) (glue_i (glue_i pay10x147s7L202 pay10x147s7L206) (glue_i pay10x147s7L209 (glue_i pay10x147s7L212 pay10x147s7L216)))) (by decide)
private theorem rawpay10x156s7Bill_7_156 : ∀ u : Fin 4, Calc.Quick.Verify 7 10 (156+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 7 (156+u.val)) ((fun s j => 180+(15*s+7*j)/10) 7 (156+u.val)) 4416 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 7 10 156 4 4416 (by decide +kernel)
private theorem pay10x156s7Bill_7_156 : Window 7 7 10 156 159 4416 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s7Bill_7_156
private theorem rawpay10x156s7Bill_7_160 : ∀ u : Fin 4, Calc.Quick.Verify 7 10 (160+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 7 (160+u.val)) ((fun s j => 180+(15*s+7*j)/10) 7 (160+u.val)) 4416 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 7 10 160 4 4416 (by decide +kernel)
private theorem pay10x156s7Bill_7_160 : Window 7 7 10 160 163 4416 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s7Bill_7_160
private theorem rawpay10x156s7Bill_7_164 : ∀ u : Fin 1, Calc.Quick.Verify 7 10 (164+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 7 (164+u.val)) ((fun s j => 180+(15*s+7*j)/10) 7 (164+u.val)) 4416 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 7 10 164 1 4416 (by decide +kernel)
private theorem pay10x156s7Bill_7_164 : Window 7 7 10 164 164 4416 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s7Bill_7_164
private theorem rawpay10x156s7Bill_8_156 : ∀ u : Fin 4, Calc.Quick.Verify 8 10 (156+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 8 (156+u.val)) ((fun s j => 180+(15*s+7*j)/10) 8 (156+u.val)) 4416 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 8 10 156 4 4416 (by decide +kernel)
private theorem pay10x156s7Bill_8_156 : Window 8 8 10 156 159 4416 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s7Bill_8_156
private theorem rawpay10x156s7Bill_8_160 : ∀ u : Fin 4, Calc.Quick.Verify 8 10 (160+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 8 (160+u.val)) ((fun s j => 180+(15*s+7*j)/10) 8 (160+u.val)) 4416 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 8 10 160 4 4416 (by decide +kernel)
private theorem pay10x156s7Bill_8_160 : Window 8 8 10 160 163 4416 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s7Bill_8_160
private theorem rawpay10x156s7Bill_8_164 : ∀ u : Fin 1, Calc.Quick.Verify 8 10 (164+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 8 (164+u.val)) ((fun s j => 180+(15*s+7*j)/10) 8 (164+u.val)) 4416 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 8 10 164 1 4416 (by decide +kernel)
private theorem pay10x156s7Bill_8_164 : Window 8 8 10 164 164 4416 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s7Bill_8_164
private theorem rawpay10x156s7Bill_9_156 : ∀ u : Fin 4, Calc.Quick.Verify 9 10 (156+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 9 (156+u.val)) ((fun s j => 180+(15*s+7*j)/10) 9 (156+u.val)) 4416 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 9 10 156 4 4416 (by decide +kernel)
private theorem pay10x156s7Bill_9_156 : Window 9 9 10 156 159 4416 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s7Bill_9_156
private theorem rawpay10x156s7Bill_9_160 : ∀ u : Fin 4, Calc.Quick.Verify 9 10 (160+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 9 (160+u.val)) ((fun s j => 180+(15*s+7*j)/10) 9 (160+u.val)) 4416 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 9 10 160 4 4416 (by decide +kernel)
private theorem pay10x156s7Bill_9_160 : Window 9 9 10 160 163 4416 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s7Bill_9_160
private theorem rawpay10x156s7Bill_9_164 : ∀ u : Fin 1, Calc.Quick.Verify 9 10 (164+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 9 (164+u.val)) ((fun s j => 180+(15*s+7*j)/10) 9 (164+u.val)) 4416 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 9 10 164 1 4416 (by decide +kernel)
private theorem pay10x156s7Bill_9_164 : Window 9 9 10 164 164 4416 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s7Bill_9_164
private theorem rawpay10x156s7Bill_10_156 : ∀ u : Fin 4, Calc.Quick.Verify 10 10 (156+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 10 (156+u.val)) ((fun s j => 180+(15*s+7*j)/10) 10 (156+u.val)) 4416 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 10 10 156 4 4416 (by decide +kernel)
private theorem pay10x156s7Bill_10_156 : Window 10 10 10 156 159 4416 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s7Bill_10_156
private theorem rawpay10x156s7Bill_10_160 : ∀ u : Fin 4, Calc.Quick.Verify 10 10 (160+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 10 (160+u.val)) ((fun s j => 180+(15*s+7*j)/10) 10 (160+u.val)) 4416 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 10 10 160 4 4416 (by decide +kernel)
private theorem pay10x156s7Bill_10_160 : Window 10 10 10 160 163 4416 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s7Bill_10_160
private theorem rawpay10x156s7Bill_10_164 : ∀ u : Fin 1, Calc.Quick.Verify 10 10 (164+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 10 (164+u.val)) ((fun s j => 180+(15*s+7*j)/10) 10 (164+u.val)) 4416 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 10 10 164 1 4416 (by decide +kernel)
private theorem pay10x156s7Bill_10_164 : Window 10 10 10 164 164 4416 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s7Bill_10_164
private theorem rawpay10x156s7Bill_11_156 : ∀ u : Fin 4, Calc.Quick.Verify 11 10 (156+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 11 (156+u.val)) ((fun s j => 180+(15*s+7*j)/10) 11 (156+u.val)) 4416 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 11 10 156 4 4416 (by decide +kernel)
private theorem pay10x156s7Bill_11_156 : Window 11 11 10 156 159 4416 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s7Bill_11_156
private theorem rawpay10x156s7Bill_11_160 : ∀ u : Fin 4, Calc.Quick.Verify 11 10 (160+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 11 (160+u.val)) ((fun s j => 180+(15*s+7*j)/10) 11 (160+u.val)) 4416 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 11 10 160 4 4416 (by decide +kernel)
private theorem pay10x156s7Bill_11_160 : Window 11 11 10 160 163 4416 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s7Bill_11_160
private theorem rawpay10x156s7Bill_11_164 : ∀ u : Fin 1, Calc.Quick.Verify 11 10 (164+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 11 (164+u.val)) ((fun s j => 180+(15*s+7*j)/10) 11 (164+u.val)) 4416 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 11 10 164 1 4416 (by decide +kernel)
private theorem pay10x156s7Bill_11_164 : Window 11 11 10 164 164 4416 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s7Bill_11_164
private theorem pay10x156s7Bill : Window 7 11 10 156 164 4416 :=
  (windowS (windowS (windowJ pay10x156s7Bill_7_156 (windowJ pay10x156s7Bill_7_160 pay10x156s7Bill_7_164)) (windowJ pay10x156s7Bill_8_156 (windowJ pay10x156s7Bill_8_160 pay10x156s7Bill_8_164))) (windowS (windowJ pay10x156s7Bill_9_156 (windowJ pay10x156s7Bill_9_160 pay10x156s7Bill_9_164)) (windowS (windowJ pay10x156s7Bill_10_156 (windowJ pay10x156s7Bill_10_160 pay10x156s7Bill_10_164)) (windowJ pay10x156s7Bill_11_156 (windowJ pay10x156s7Bill_11_160 pay10x156s7Bill_11_164)))))
private theorem coeffpay10x156s7L160 : Dual 7 156 10 4416 160 183 164 59198 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x156s7L160 : Against 7 156 10 4416 164 160 183 70 :=
  single_box (by decide) coeffpay10x156s7L160
private theorem coeffpay10x156s7L184 : Dual 7 156 10 4416 184 196 164 59198 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x156s7L184 : Against 7 156 10 4416 164 184 196 70 :=
  single_box (by decide) coeffpay10x156s7L184
private theorem coeffpay10x156s7L197 : Dual 7 156 10 4416 197 204 164 59198 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x156s7L197 : Against 7 156 10 4416 164 197 204 70 :=
  single_box (by decide) coeffpay10x156s7L197
private theorem coeffpay10x156s7L205 : Dual 7 156 10 4416 205 210 164 59198 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x156s7L205 : Against 7 156 10 4416 164 205 210 70 :=
  single_box (by decide) coeffpay10x156s7L205
private theorem coeffpay10x156s7L211 : Dual 7 156 10 4416 211 216 164 59198 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x156s7L211 : Against 7 156 10 4416 164 211 216 70 :=
  single_box (by decide) coeffpay10x156s7L211
private theorem coeffpay10x156s7L217 : Dual 7 156 10 4416 217 220 164 59198 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x156s7L217 : Against 7 156 10 4416 164 217 220 70 :=
  single_box (by decide) coeffpay10x156s7L217
private theorem pay10x156s7 : Done 7 11 10 156 164 70 :=
  through (d:=56) pay10x156s7Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x156s7L160 (glue_i pay10x156s7L184 pay10x156s7L197)) (glue_i pay10x156s7L205 (glue_i pay10x156s7L211 pay10x156s7L217))) (by decide)
private theorem rawpay10x165s7Bill_7_165 : ∀ u : Fin 4, Calc.Quick.Verify 7 10 (165+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 7 (165+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (165+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 10 165 4 4368 (by decide +kernel)
private theorem pay10x165s7Bill_7_165 : Window 7 7 10 165 168 4368 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s7Bill_7_165
private theorem rawpay10x165s7Bill_7_169 : ∀ u : Fin 4, Calc.Quick.Verify 7 10 (169+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 7 (169+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (169+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 10 169 4 4368 (by decide +kernel)
private theorem pay10x165s7Bill_7_169 : Window 7 7 10 169 172 4368 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s7Bill_7_169
private theorem rawpay10x165s7Bill_7_173 : ∀ u : Fin 1, Calc.Quick.Verify 7 10 (173+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 7 (173+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (173+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 10 173 1 4368 (by decide +kernel)
private theorem pay10x165s7Bill_7_173 : Window 7 7 10 173 173 4368 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s7Bill_7_173
private theorem rawpay10x165s7Bill_8_165 : ∀ u : Fin 4, Calc.Quick.Verify 8 10 (165+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 8 (165+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (165+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 10 165 4 4368 (by decide +kernel)
private theorem pay10x165s7Bill_8_165 : Window 8 8 10 165 168 4368 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s7Bill_8_165
private theorem rawpay10x165s7Bill_8_169 : ∀ u : Fin 4, Calc.Quick.Verify 8 10 (169+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 8 (169+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (169+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 10 169 4 4368 (by decide +kernel)
private theorem pay10x165s7Bill_8_169 : Window 8 8 10 169 172 4368 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s7Bill_8_169
private theorem rawpay10x165s7Bill_8_173 : ∀ u : Fin 1, Calc.Quick.Verify 8 10 (173+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 8 (173+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (173+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 10 173 1 4368 (by decide +kernel)
private theorem pay10x165s7Bill_8_173 : Window 8 8 10 173 173 4368 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s7Bill_8_173
private theorem rawpay10x165s7Bill_9_165 : ∀ u : Fin 4, Calc.Quick.Verify 9 10 (165+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 9 (165+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (165+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 10 165 4 4368 (by decide +kernel)
private theorem pay10x165s7Bill_9_165 : Window 9 9 10 165 168 4368 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s7Bill_9_165
private theorem rawpay10x165s7Bill_9_169 : ∀ u : Fin 4, Calc.Quick.Verify 9 10 (169+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 9 (169+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (169+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 10 169 4 4368 (by decide +kernel)
private theorem pay10x165s7Bill_9_169 : Window 9 9 10 169 172 4368 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s7Bill_9_169
private theorem rawpay10x165s7Bill_9_173 : ∀ u : Fin 1, Calc.Quick.Verify 9 10 (173+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 9 (173+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (173+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 10 173 1 4368 (by decide +kernel)
private theorem pay10x165s7Bill_9_173 : Window 9 9 10 173 173 4368 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s7Bill_9_173
private theorem rawpay10x165s7Bill_10_165 : ∀ u : Fin 4, Calc.Quick.Verify 10 10 (165+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 10 (165+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (165+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 10 165 4 4368 (by decide +kernel)
private theorem pay10x165s7Bill_10_165 : Window 10 10 10 165 168 4368 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s7Bill_10_165
private theorem rawpay10x165s7Bill_10_169 : ∀ u : Fin 4, Calc.Quick.Verify 10 10 (169+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 10 (169+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (169+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 10 169 4 4368 (by decide +kernel)
private theorem pay10x165s7Bill_10_169 : Window 10 10 10 169 172 4368 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s7Bill_10_169
private theorem rawpay10x165s7Bill_10_173 : ∀ u : Fin 1, Calc.Quick.Verify 10 10 (173+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 10 (173+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (173+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 10 173 1 4368 (by decide +kernel)
private theorem pay10x165s7Bill_10_173 : Window 10 10 10 173 173 4368 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s7Bill_10_173
private theorem rawpay10x165s7Bill_11_165 : ∀ u : Fin 4, Calc.Quick.Verify 11 10 (165+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 11 (165+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (165+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 10 165 4 4368 (by decide +kernel)
private theorem pay10x165s7Bill_11_165 : Window 11 11 10 165 168 4368 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s7Bill_11_165
private theorem rawpay10x165s7Bill_11_169 : ∀ u : Fin 4, Calc.Quick.Verify 11 10 (169+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 11 (169+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (169+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 10 169 4 4368 (by decide +kernel)
private theorem pay10x165s7Bill_11_169 : Window 11 11 10 169 172 4368 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s7Bill_11_169
private theorem rawpay10x165s7Bill_11_173 : ∀ u : Fin 1, Calc.Quick.Verify 11 10 (173+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 11 (173+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (173+u.val)) 4368 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 10 173 1 4368 (by decide +kernel)
private theorem pay10x165s7Bill_11_173 : Window 11 11 10 173 173 4368 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s7Bill_11_173
private theorem pay10x165s7Bill : Window 7 11 10 165 173 4368 :=
  (windowS (windowS (windowJ pay10x165s7Bill_7_165 (windowJ pay10x165s7Bill_7_169 pay10x165s7Bill_7_173)) (windowJ pay10x165s7Bill_8_165 (windowJ pay10x165s7Bill_8_169 pay10x165s7Bill_8_173))) (windowS (windowJ pay10x165s7Bill_9_165 (windowJ pay10x165s7Bill_9_169 pay10x165s7Bill_9_173)) (windowS (windowJ pay10x165s7Bill_10_165 (windowJ pay10x165s7Bill_10_169 pay10x165s7Bill_10_173)) (windowJ pay10x165s7Bill_11_165 (windowJ pay10x165s7Bill_11_169 pay10x165s7Bill_11_173)))))
private theorem coeffpay10x165s7L169 : Dual 7 165 10 4368 169 191 173 69230 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x165s7L169 : Against 7 165 10 4368 173 169 191 70 :=
  single_box (by decide) coeffpay10x165s7L169
private theorem coeffpay10x165s7L192 : Dual 7 165 10 4368 192 203 173 69230 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x165s7L192 : Against 7 165 10 4368 173 192 203 70 :=
  single_box (by decide) coeffpay10x165s7L192
private theorem coeffpay10x165s7L204 : Dual 7 165 10 4368 204 210 173 69230 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x165s7L204 : Against 7 165 10 4368 173 204 210 70 :=
  single_box (by decide) coeffpay10x165s7L204
private theorem coeffpay10x165s7L211 : Dual 7 165 10 4368 211 216 173 69230 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x165s7L211 : Against 7 165 10 4368 173 211 216 70 :=
  single_box (by decide) coeffpay10x165s7L211
private theorem coeffpay10x165s7L217 : Dual 7 165 10 4368 217 223 173 69230 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x165s7L217 : Against 7 165 10 4368 173 217 223 70 :=
  single_box (by decide) coeffpay10x165s7L217
private theorem pay10x165s7 : Done 7 11 10 165 173 70 :=
  through (d:=50) pay10x165s7Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x165s7L169 pay10x165s7L192) (glue_i pay10x165s7L204 (glue_i pay10x165s7L211 pay10x165s7L217))) (by decide)
private theorem rawpay10x174s7Bill_7_174 : ∀ u : Fin 4, Calc.Quick.Verify 7 10 (174+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 7 (174+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (174+u.val)) 4246 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 10 174 4 4246 (by decide +kernel)
private theorem pay10x174s7Bill_7_174 : Window 7 7 10 174 177 4246 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s7Bill_7_174
private theorem rawpay10x174s7Bill_7_178 : ∀ u : Fin 4, Calc.Quick.Verify 7 10 (178+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 7 (178+u.val)) ((fun s j => 175+(15*s+7*j)/10) 7 (178+u.val)) 4246 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 7 10 178 4 4246 (by decide +kernel)
private theorem pay10x174s7Bill_7_178 : Window 7 7 10 178 181 4246 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s7Bill_7_178
private theorem rawpay10x174s7Bill_8_174 : ∀ u : Fin 4, Calc.Quick.Verify 8 10 (174+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 8 (174+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (174+u.val)) 4246 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 10 174 4 4246 (by decide +kernel)
private theorem pay10x174s7Bill_8_174 : Window 8 8 10 174 177 4246 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s7Bill_8_174
private theorem rawpay10x174s7Bill_8_178 : ∀ u : Fin 4, Calc.Quick.Verify 8 10 (178+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 8 (178+u.val)) ((fun s j => 175+(15*s+7*j)/10) 8 (178+u.val)) 4246 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 8 10 178 4 4246 (by decide +kernel)
private theorem pay10x174s7Bill_8_178 : Window 8 8 10 178 181 4246 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s7Bill_8_178
private theorem rawpay10x174s7Bill_9_174 : ∀ u : Fin 4, Calc.Quick.Verify 9 10 (174+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 9 (174+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (174+u.val)) 4246 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 10 174 4 4246 (by decide +kernel)
private theorem pay10x174s7Bill_9_174 : Window 9 9 10 174 177 4246 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s7Bill_9_174
private theorem rawpay10x174s7Bill_9_178 : ∀ u : Fin 4, Calc.Quick.Verify 9 10 (178+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 9 (178+u.val)) ((fun s j => 175+(15*s+7*j)/10) 9 (178+u.val)) 4246 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 9 10 178 4 4246 (by decide +kernel)
private theorem pay10x174s7Bill_9_178 : Window 9 9 10 178 181 4246 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s7Bill_9_178
private theorem rawpay10x174s7Bill_10_174 : ∀ u : Fin 4, Calc.Quick.Verify 10 10 (174+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 10 (174+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (174+u.val)) 4246 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 10 174 4 4246 (by decide +kernel)
private theorem pay10x174s7Bill_10_174 : Window 10 10 10 174 177 4246 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s7Bill_10_174
private theorem rawpay10x174s7Bill_10_178 : ∀ u : Fin 4, Calc.Quick.Verify 10 10 (178+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 10 (178+u.val)) ((fun s j => 175+(15*s+7*j)/10) 10 (178+u.val)) 4246 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 10 10 178 4 4246 (by decide +kernel)
private theorem pay10x174s7Bill_10_178 : Window 10 10 10 178 181 4246 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s7Bill_10_178
private theorem rawpay10x174s7Bill_11_174 : ∀ u : Fin 4, Calc.Quick.Verify 11 10 (174+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 11 (174+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (174+u.val)) 4246 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 10 174 4 4246 (by decide +kernel)
private theorem pay10x174s7Bill_11_174 : Window 11 11 10 174 177 4246 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s7Bill_11_174
private theorem rawpay10x174s7Bill_11_178 : ∀ u : Fin 4, Calc.Quick.Verify 11 10 (178+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 11 (178+u.val)) ((fun s j => 175+(15*s+7*j)/10) 11 (178+u.val)) 4246 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 11 10 178 4 4246 (by decide +kernel)
private theorem pay10x174s7Bill_11_178 : Window 11 11 10 178 181 4246 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s7Bill_11_178
private theorem pay10x174s7Bill : Window 7 11 10 174 181 4246 :=
  (windowS (windowS (windowJ pay10x174s7Bill_7_174 pay10x174s7Bill_7_178) (windowJ pay10x174s7Bill_8_174 pay10x174s7Bill_8_178)) (windowS (windowJ pay10x174s7Bill_9_174 pay10x174s7Bill_9_178) (windowS (windowJ pay10x174s7Bill_10_174 pay10x174s7Bill_10_178) (windowJ pay10x174s7Bill_11_174 pay10x174s7Bill_11_178))))
private theorem coeffpay10x174s7L178 : Dual 7 174 10 4246 178 207 181 81089 24 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x174s7L178 : Against 7 174 10 4246 181 178 207 70 :=
  single_box (by decide) coeffpay10x174s7L178
private theorem coeffpay10x174s7L208 : Dual 7 174 10 4246 208 210 181 81089 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x174s7L208 : Against 7 174 10 4246 181 208 210 70 :=
  single_box (by decide) coeffpay10x174s7L208
private theorem pay10x174s7 : Done 7 11 10 174 181 70 :=
  through (d:=29) pay10x174s7Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i pay10x174s7L178 pay10x174s7L208) (by decide)
theorem paid10from7 : Done 7 11 10 138 181 70 :=
  (glue_j (glue_j pay10x138s7 (glue_j pay10x141s7 pay10x147s7)) (glue_j pay10x156s7 (glue_j pay10x165s7 pay10x174s7)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
