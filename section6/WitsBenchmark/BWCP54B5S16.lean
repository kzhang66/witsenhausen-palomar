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
private theorem coeffpay5x138s16L142 : Dual 16 138 5 4883 142 158 140 31131 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x138s16L142 : Against 16 138 5 4883 140 142 158 70 :=
  single_box (by decide) coeffpay5x138s16L142
private theorem coeffpay5x138s16L159 : Dual 16 138 5 4883 159 166 140 31131 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x138s16L159 : Against 16 138 5 4883 140 159 166 70 :=
  single_box (by decide) coeffpay5x138s16L159
private theorem pay5x138s16 : Done 16 18 5 138 140 70 :=
  through (d:=26) wBackBandB1 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay5x138s16L142 pay5x138s16L159) (by decide)
private theorem coeffpay5x141s16L145 : Dual 16 141 5 4683 145 165 146 32989 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s16L145 : Against 16 141 5 4683 146 145 165 70 :=
  single_box (by decide) coeffpay5x141s16L145
private theorem coeffpay5x141s16L166 : Dual 16 141 5 4683 166 178 146 32989 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s16L166 : Against 16 141 5 4683 146 166 178 70 :=
  single_box (by decide) coeffpay5x141s16L166
private theorem coeffpay5x141s16L179 : Dual 16 141 5 4683 179 186 146 32989 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s16L179 : Against 16 141 5 4683 146 179 186 70 :=
  single_box (by decide) coeffpay5x141s16L179
private theorem coeffpay5x141s16L187 : Dual 16 141 5 4683 187 190 146 32989 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s16L187 : Against 16 141 5 4683 146 187 190 70 :=
  single_box (by decide) coeffpay5x141s16L187
private theorem coeffpay5x141s16L191 : Dual 16 141 5 4683 191 193 146 32989 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s16L191 : Against 16 141 5 4683 146 191 193 70 :=
  single_box (by decide) coeffpay5x141s16L191
private theorem coeffpay5x141s16L194 : Dual 16 141 5 4683 194 194 146 32989 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s16L194 : Against 16 141 5 4683 146 194 194 70 :=
  single_box (by decide) coeffpay5x141s16L194
private theorem coeffpay5x141s16L195 : Dual 16 141 5 4683 195 195 146 32989 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x141s16L195 : Against 16 141 5 4683 146 195 195 70 :=
  single_box (by decide) coeffpay5x141s16L195
private theorem pay5x141s16 : Done 16 18 5 141 146 70 :=
  through (d:=49) wBackBandB2 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x141s16L145 (glue_i pay5x141s16L166 pay5x141s16L179)) (glue_i (glue_i pay5x141s16L187 pay5x141s16L191) (glue_i pay5x141s16L194 pay5x141s16L195))) (by decide)
private theorem rawpay5x147s16Bill_16_147 : ∀ u : Fin 4, Calc.Quick.Verify 16 5 (147+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 16 (147+u.val)) ((fun s j => 163+(15*s+7*j)/10) 16 (147+u.val)) 4492 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 16 5 147 4 4492 (by decide +kernel)
private theorem pay5x147s16Bill_16_147 : Window 16 16 5 147 150 4492 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x147s16Bill_16_147
private theorem rawpay5x147s16Bill_16_151 : ∀ u : Fin 4, Calc.Quick.Verify 16 5 (151+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 16 (151+u.val)) ((fun s j => 163+(15*s+7*j)/10) 16 (151+u.val)) 4492 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 16 5 151 4 4492 (by decide +kernel)
private theorem pay5x147s16Bill_16_151 : Window 16 16 5 151 154 4492 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x147s16Bill_16_151
private theorem rawpay5x147s16Bill_16_155 : ∀ u : Fin 1, Calc.Quick.Verify 16 5 (155+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 16 (155+u.val)) ((fun s j => 163+(15*s+7*j)/10) 16 (155+u.val)) 4492 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 16 5 155 1 4492 (by decide +kernel)
private theorem pay5x147s16Bill_16_155 : Window 16 16 5 155 155 4492 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x147s16Bill_16_155
private theorem rawpay5x147s16Bill_17_147 : ∀ u : Fin 4, Calc.Quick.Verify 17 5 (147+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 17 (147+u.val)) ((fun s j => 163+(15*s+7*j)/10) 17 (147+u.val)) 4492 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 17 5 147 4 4492 (by decide +kernel)
private theorem pay5x147s16Bill_17_147 : Window 17 17 5 147 150 4492 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x147s16Bill_17_147
private theorem rawpay5x147s16Bill_17_151 : ∀ u : Fin 4, Calc.Quick.Verify 17 5 (151+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 17 (151+u.val)) ((fun s j => 163+(15*s+7*j)/10) 17 (151+u.val)) 4492 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 17 5 151 4 4492 (by decide +kernel)
private theorem pay5x147s16Bill_17_151 : Window 17 17 5 151 154 4492 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x147s16Bill_17_151
private theorem rawpay5x147s16Bill_17_155 : ∀ u : Fin 1, Calc.Quick.Verify 17 5 (155+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 17 (155+u.val)) ((fun s j => 163+(15*s+7*j)/10) 17 (155+u.val)) 4492 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 17 5 155 1 4492 (by decide +kernel)
private theorem pay5x147s16Bill_17_155 : Window 17 17 5 155 155 4492 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x147s16Bill_17_155
private theorem rawpay5x147s16Bill_18_147 : ∀ u : Fin 4, Calc.Quick.Verify 18 5 (147+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 18 (147+u.val)) ((fun s j => 163+(15*s+7*j)/10) 18 (147+u.val)) 4492 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 18 5 147 4 4492 (by decide +kernel)
private theorem pay5x147s16Bill_18_147 : Window 18 18 5 147 150 4492 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x147s16Bill_18_147
private theorem rawpay5x147s16Bill_18_151 : ∀ u : Fin 4, Calc.Quick.Verify 18 5 (151+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 18 (151+u.val)) ((fun s j => 163+(15*s+7*j)/10) 18 (151+u.val)) 4492 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 18 5 151 4 4492 (by decide +kernel)
private theorem pay5x147s16Bill_18_151 : Window 18 18 5 151 154 4492 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x147s16Bill_18_151
private theorem rawpay5x147s16Bill_18_155 : ∀ u : Fin 1, Calc.Quick.Verify 18 5 (155+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 18 (155+u.val)) ((fun s j => 163+(15*s+7*j)/10) 18 (155+u.val)) 4492 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 18 5 155 1 4492 (by decide +kernel)
private theorem pay5x147s16Bill_18_155 : Window 18 18 5 155 155 4492 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x147s16Bill_18_155
private theorem pay5x147s16Bill : Window 16 18 5 147 155 4492 :=
  (windowS (windowJ pay5x147s16Bill_16_147 (windowJ pay5x147s16Bill_16_151 pay5x147s16Bill_16_155)) (windowS (windowJ pay5x147s16Bill_17_147 (windowJ pay5x147s16Bill_17_151 pay5x147s16Bill_17_155)) (windowJ pay5x147s16Bill_18_147 (windowJ pay5x147s16Bill_18_151 pay5x147s16Bill_18_155))))
private theorem coeffpay5x147s16L151 : Dual 16 147 5 4492 151 175 155 37060 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s16L151 : Against 16 147 5 4492 155 151 175 70 :=
  single_box (by decide) coeffpay5x147s16L151
private theorem coeffpay5x147s16L176 : Dual 16 147 5 4492 176 190 155 37060 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s16L176 : Against 16 147 5 4492 155 176 190 70 :=
  single_box (by decide) coeffpay5x147s16L176
private theorem coeffpay5x147s16L191 : Dual 16 147 5 4492 191 199 155 37060 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s16L191 : Against 16 147 5 4492 155 191 199 70 :=
  single_box (by decide) coeffpay5x147s16L191
private theorem coeffpay5x147s16L200 : Dual 16 147 5 4492 200 205 155 37060 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s16L200 : Against 16 147 5 4492 155 200 205 70 :=
  single_box (by decide) coeffpay5x147s16L200
private theorem coeffpay5x147s16L206 : Dual 16 147 5 4492 206 210 155 37060 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s16L206 : Against 16 147 5 4492 155 206 210 70 :=
  single_box (by decide) coeffpay5x147s16L206
private theorem coeffpay5x147s16L211 : Dual 16 147 5 4492 211 216 155 37060 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s16L211 : Against 16 147 5 4492 155 211 216 70 :=
  single_box (by decide) coeffpay5x147s16L211
private theorem coeffpay5x147s16L217 : Dual 16 147 5 4492 217 220 155 37060 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s16L217 : Against 16 147 5 4492 155 217 220 70 :=
  single_box (by decide) coeffpay5x147s16L217
private theorem pay5x147s16 : Done 16 18 5 147 155 70 :=
  through (d:=65) pay5x147s16Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x147s16L151 (glue_i pay5x147s16L176 pay5x147s16L191)) (glue_i (glue_i pay5x147s16L200 pay5x147s16L206) (glue_i pay5x147s16L211 pay5x147s16L217))) (by decide)
private theorem rawpay5x156s16Bill_16_156 : ∀ u : Fin 4, Calc.Quick.Verify 16 5 (156+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 16 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 16 (156+u.val)) 4434 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 16 5 156 4 4434 (by decide +kernel)
private theorem pay5x156s16Bill_16_156 : Window 16 16 5 156 159 4434 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x156s16Bill_16_156
private theorem rawpay5x156s16Bill_16_160 : ∀ u : Fin 4, Calc.Quick.Verify 16 5 (160+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 16 (160+u.val)) ((fun s j => 158+(15*s+7*j)/10) 16 (160+u.val)) 4434 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 16 5 160 4 4434 (by decide +kernel)
private theorem pay5x156s16Bill_16_160 : Window 16 16 5 160 163 4434 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x156s16Bill_16_160
private theorem rawpay5x156s16Bill_16_164 : ∀ u : Fin 1, Calc.Quick.Verify 16 5 (164+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 16 (164+u.val)) ((fun s j => 158+(15*s+7*j)/10) 16 (164+u.val)) 4434 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 16 5 164 1 4434 (by decide +kernel)
private theorem pay5x156s16Bill_16_164 : Window 16 16 5 164 164 4434 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x156s16Bill_16_164
private theorem rawpay5x156s16Bill_17_156 : ∀ u : Fin 4, Calc.Quick.Verify 17 5 (156+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 17 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 17 (156+u.val)) 4434 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 17 5 156 4 4434 (by decide +kernel)
private theorem pay5x156s16Bill_17_156 : Window 17 17 5 156 159 4434 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x156s16Bill_17_156
private theorem rawpay5x156s16Bill_17_160 : ∀ u : Fin 4, Calc.Quick.Verify 17 5 (160+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 17 (160+u.val)) ((fun s j => 158+(15*s+7*j)/10) 17 (160+u.val)) 4434 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 17 5 160 4 4434 (by decide +kernel)
private theorem pay5x156s16Bill_17_160 : Window 17 17 5 160 163 4434 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x156s16Bill_17_160
private theorem rawpay5x156s16Bill_17_164 : ∀ u : Fin 1, Calc.Quick.Verify 17 5 (164+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 17 (164+u.val)) ((fun s j => 158+(15*s+7*j)/10) 17 (164+u.val)) 4434 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 17 5 164 1 4434 (by decide +kernel)
private theorem pay5x156s16Bill_17_164 : Window 17 17 5 164 164 4434 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x156s16Bill_17_164
private theorem rawpay5x156s16Bill_18_156 : ∀ u : Fin 4, Calc.Quick.Verify 18 5 (156+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 18 (156+u.val)) ((fun s j => 158+(15*s+7*j)/10) 18 (156+u.val)) 4434 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 18 5 156 4 4434 (by decide +kernel)
private theorem pay5x156s16Bill_18_156 : Window 18 18 5 156 159 4434 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x156s16Bill_18_156
private theorem rawpay5x156s16Bill_18_160 : ∀ u : Fin 4, Calc.Quick.Verify 18 5 (160+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 18 (160+u.val)) ((fun s j => 158+(15*s+7*j)/10) 18 (160+u.val)) 4434 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 18 5 160 4 4434 (by decide +kernel)
private theorem pay5x156s16Bill_18_160 : Window 18 18 5 160 163 4434 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x156s16Bill_18_160
private theorem rawpay5x156s16Bill_18_164 : ∀ u : Fin 1, Calc.Quick.Verify 18 5 (164+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 18 (164+u.val)) ((fun s j => 158+(15*s+7*j)/10) 18 (164+u.val)) 4434 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 18 5 164 1 4434 (by decide +kernel)
private theorem pay5x156s16Bill_18_164 : Window 18 18 5 164 164 4434 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x156s16Bill_18_164
private theorem pay5x156s16Bill : Window 16 18 5 156 164 4434 :=
  (windowS (windowJ pay5x156s16Bill_16_156 (windowJ pay5x156s16Bill_16_160 pay5x156s16Bill_16_164)) (windowS (windowJ pay5x156s16Bill_17_156 (windowJ pay5x156s16Bill_17_160 pay5x156s16Bill_17_164)) (windowJ pay5x156s16Bill_18_156 (windowJ pay5x156s16Bill_18_160 pay5x156s16Bill_18_164))))
private theorem coeffpay5x156s16L160 : Dual 16 156 5 4434 160 184 164 44170 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x156s16L160 : Against 16 156 5 4434 164 160 184 70 :=
  single_box (by decide) coeffpay5x156s16L160
private theorem coeffpay5x156s16L185 : Dual 16 156 5 4434 185 197 164 44170 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x156s16L185 : Against 16 156 5 4434 164 185 197 70 :=
  single_box (by decide) coeffpay5x156s16L185
private theorem coeffpay5x156s16L198 : Dual 16 156 5 4434 198 205 164 44170 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x156s16L198 : Against 16 156 5 4434 164 198 205 70 :=
  single_box (by decide) coeffpay5x156s16L198
private theorem coeffpay5x156s16L206 : Dual 16 156 5 4434 206 211 164 44170 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x156s16L206 : Against 16 156 5 4434 164 206 211 70 :=
  single_box (by decide) coeffpay5x156s16L206
private theorem coeffpay5x156s16L212 : Dual 16 156 5 4434 212 217 164 44170 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x156s16L212 : Against 16 156 5 4434 164 212 217 70 :=
  single_box (by decide) coeffpay5x156s16L212
private theorem coeffpay5x156s16L218 : Dual 16 156 5 4434 218 222 164 44170 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x156s16L218 : Against 16 156 5 4434 164 218 222 70 :=
  single_box (by decide) coeffpay5x156s16L218
private theorem pay5x156s16 : Done 16 18 5 156 164 70 :=
  through (d:=58) pay5x156s16Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x156s16L160 (glue_i pay5x156s16L185 pay5x156s16L198)) (glue_i pay5x156s16L206 (glue_i pay5x156s16L212 pay5x156s16L218))) (by decide)
private theorem rawpay5x165s16Bill_16_165 : ∀ u : Fin 4, Calc.Quick.Verify 16 5 (165+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 16 (165+u.val)) ((fun s j => 153+(15*s+7*j)/10) 16 (165+u.val)) 4406 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 16 5 165 4 4406 (by decide +kernel)
private theorem pay5x165s16Bill_16_165 : Window 16 16 5 165 168 4406 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x165s16Bill_16_165
private theorem rawpay5x165s16Bill_16_169 : ∀ u : Fin 4, Calc.Quick.Verify 16 5 (169+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 16 (169+u.val)) ((fun s j => 153+(15*s+7*j)/10) 16 (169+u.val)) 4406 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 16 5 169 4 4406 (by decide +kernel)
private theorem pay5x165s16Bill_16_169 : Window 16 16 5 169 172 4406 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x165s16Bill_16_169
private theorem rawpay5x165s16Bill_16_173 : ∀ u : Fin 1, Calc.Quick.Verify 16 5 (173+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 16 (173+u.val)) ((fun s j => 153+(15*s+7*j)/10) 16 (173+u.val)) 4406 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 16 5 173 1 4406 (by decide +kernel)
private theorem pay5x165s16Bill_16_173 : Window 16 16 5 173 173 4406 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x165s16Bill_16_173
private theorem rawpay5x165s16Bill_17_165 : ∀ u : Fin 4, Calc.Quick.Verify 17 5 (165+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 17 (165+u.val)) ((fun s j => 153+(15*s+7*j)/10) 17 (165+u.val)) 4406 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 17 5 165 4 4406 (by decide +kernel)
private theorem pay5x165s16Bill_17_165 : Window 17 17 5 165 168 4406 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x165s16Bill_17_165
private theorem rawpay5x165s16Bill_17_169 : ∀ u : Fin 4, Calc.Quick.Verify 17 5 (169+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 17 (169+u.val)) ((fun s j => 153+(15*s+7*j)/10) 17 (169+u.val)) 4406 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 17 5 169 4 4406 (by decide +kernel)
private theorem pay5x165s16Bill_17_169 : Window 17 17 5 169 172 4406 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x165s16Bill_17_169
private theorem rawpay5x165s16Bill_17_173 : ∀ u : Fin 1, Calc.Quick.Verify 17 5 (173+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 17 (173+u.val)) ((fun s j => 153+(15*s+7*j)/10) 17 (173+u.val)) 4406 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 17 5 173 1 4406 (by decide +kernel)
private theorem pay5x165s16Bill_17_173 : Window 17 17 5 173 173 4406 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x165s16Bill_17_173
private theorem rawpay5x165s16Bill_18_165 : ∀ u : Fin 4, Calc.Quick.Verify 18 5 (165+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 18 (165+u.val)) ((fun s j => 153+(15*s+7*j)/10) 18 (165+u.val)) 4406 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 18 5 165 4 4406 (by decide +kernel)
private theorem pay5x165s16Bill_18_165 : Window 18 18 5 165 168 4406 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x165s16Bill_18_165
private theorem rawpay5x165s16Bill_18_169 : ∀ u : Fin 4, Calc.Quick.Verify 18 5 (169+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 18 (169+u.val)) ((fun s j => 153+(15*s+7*j)/10) 18 (169+u.val)) 4406 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 18 5 169 4 4406 (by decide +kernel)
private theorem pay5x165s16Bill_18_169 : Window 18 18 5 169 172 4406 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x165s16Bill_18_169
private theorem rawpay5x165s16Bill_18_173 : ∀ u : Fin 1, Calc.Quick.Verify 18 5 (173+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 18 (173+u.val)) ((fun s j => 153+(15*s+7*j)/10) 18 (173+u.val)) 4406 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 18 5 173 1 4406 (by decide +kernel)
private theorem pay5x165s16Bill_18_173 : Window 18 18 5 173 173 4406 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x165s16Bill_18_173
private theorem pay5x165s16Bill : Window 16 18 5 165 173 4406 :=
  (windowS (windowJ pay5x165s16Bill_16_165 (windowJ pay5x165s16Bill_16_169 pay5x165s16Bill_16_173)) (windowS (windowJ pay5x165s16Bill_17_165 (windowJ pay5x165s16Bill_17_169 pay5x165s16Bill_17_173)) (windowJ pay5x165s16Bill_18_165 (windowJ pay5x165s16Bill_18_169 pay5x165s16Bill_18_173))))
private theorem coeffpay5x165s16L169 : Dual 16 165 5 4406 169 191 173 52710 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x165s16L169 : Against 16 165 5 4406 173 169 191 70 :=
  single_box (by decide) coeffpay5x165s16L169
private theorem coeffpay5x165s16L192 : Dual 16 165 5 4406 192 203 173 52710 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x165s16L192 : Against 16 165 5 4406 173 192 203 70 :=
  single_box (by decide) coeffpay5x165s16L192
private theorem coeffpay5x165s16L204 : Dual 16 165 5 4406 204 210 173 52710 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x165s16L204 : Against 16 165 5 4406 173 204 210 70 :=
  single_box (by decide) coeffpay5x165s16L204
private theorem coeffpay5x165s16L211 : Dual 16 165 5 4406 211 215 173 52710 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x165s16L211 : Against 16 165 5 4406 173 211 215 70 :=
  single_box (by decide) coeffpay5x165s16L211
private theorem coeffpay5x165s16L216 : Dual 16 165 5 4406 216 219 173 52710 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x165s16L216 : Against 16 165 5 4406 173 216 219 70 :=
  single_box (by decide) coeffpay5x165s16L216
private theorem coeffpay5x165s16L220 : Dual 16 165 5 4406 220 224 173 52710 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x165s16L220 : Against 16 165 5 4406 173 220 224 70 :=
  single_box (by decide) coeffpay5x165s16L220
private theorem coeffpay5x165s16L225 : Dual 16 165 5 4406 225 228 173 52710 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x165s16L225 : Against 16 165 5 4406 173 225 228 70 :=
  single_box (by decide) coeffpay5x165s16L225
private theorem pay5x165s16 : Done 16 18 5 165 173 70 :=
  through (d:=55) pay5x165s16Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x165s16L169 (glue_i pay5x165s16L192 pay5x165s16L204)) (glue_i (glue_i pay5x165s16L211 pay5x165s16L216) (glue_i pay5x165s16L220 pay5x165s16L225))) (by decide)
private theorem rawpay5x174s16Bill_16_174 : ∀ u : Fin 4, Calc.Quick.Verify 16 5 (174+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 16 (174+u.val)) ((fun s j => 153+(15*s+7*j)/10) 16 (174+u.val)) 4295 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 16 5 174 4 4295 (by decide +kernel)
private theorem pay5x174s16Bill_16_174 : Window 16 16 5 174 177 4295 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x174s16Bill_16_174
private theorem rawpay5x174s16Bill_16_178 : ∀ u : Fin 4, Calc.Quick.Verify 16 5 (178+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 16 (178+u.val)) ((fun s j => 153+(15*s+7*j)/10) 16 (178+u.val)) 4295 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 16 5 178 4 4295 (by decide +kernel)
private theorem pay5x174s16Bill_16_178 : Window 16 16 5 178 181 4295 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x174s16Bill_16_178
private theorem rawpay5x174s16Bill_17_174 : ∀ u : Fin 4, Calc.Quick.Verify 17 5 (174+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 17 (174+u.val)) ((fun s j => 153+(15*s+7*j)/10) 17 (174+u.val)) 4295 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 17 5 174 4 4295 (by decide +kernel)
private theorem pay5x174s16Bill_17_174 : Window 17 17 5 174 177 4295 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x174s16Bill_17_174
private theorem rawpay5x174s16Bill_17_178 : ∀ u : Fin 4, Calc.Quick.Verify 17 5 (178+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 17 (178+u.val)) ((fun s j => 153+(15*s+7*j)/10) 17 (178+u.val)) 4295 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 17 5 178 4 4295 (by decide +kernel)
private theorem pay5x174s16Bill_17_178 : Window 17 17 5 178 181 4295 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x174s16Bill_17_178
private theorem rawpay5x174s16Bill_18_174 : ∀ u : Fin 4, Calc.Quick.Verify 18 5 (174+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 18 (174+u.val)) ((fun s j => 153+(15*s+7*j)/10) 18 (174+u.val)) 4295 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 18 5 174 4 4295 (by decide +kernel)
private theorem pay5x174s16Bill_18_174 : Window 18 18 5 174 177 4295 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x174s16Bill_18_174
private theorem rawpay5x174s16Bill_18_178 : ∀ u : Fin 4, Calc.Quick.Verify 18 5 (178+u.val)
    ((fun s j => 153+(15*s+7*j)/10) 18 (178+u.val)) ((fun s j => 153+(15*s+7*j)/10) 18 (178+u.val)) 4295 := 
  @BW.Verify.strip_ok (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) 18 5 178 4 4295 (by decide +kernel)
private theorem pay5x174s16Bill_18_178 : Window 18 18 5 178 181 4295 :=
  Calc.BackProof.stripe (fun s j => 153+(15*s+7*j)/10) (fun s j => 153+(15*s+7*j)/10) rawpay5x174s16Bill_18_178
private theorem pay5x174s16Bill : Window 16 18 5 174 181 4295 :=
  (windowS (windowJ pay5x174s16Bill_16_174 pay5x174s16Bill_16_178) (windowS (windowJ pay5x174s16Bill_17_174 pay5x174s16Bill_17_178) (windowJ pay5x174s16Bill_18_174 pay5x174s16Bill_18_178)))
private theorem coeffpay5x174s16L178 : Dual 16 174 5 4295 178 204 181 62987 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x174s16L178 : Against 16 174 5 4295 181 178 204 70 :=
  single_box (by decide) coeffpay5x174s16L178
private theorem coeffpay5x174s16L205 : Dual 16 174 5 4295 205 219 181 62987 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x174s16L205 : Against 16 174 5 4295 181 205 219 70 :=
  single_box (by decide) coeffpay5x174s16L205
private theorem pay5x174s16 : Done 16 18 5 174 181 70 :=
  through (d:=38) pay5x174s16Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i pay5x174s16L178 pay5x174s16L205) (by decide)
theorem paid5from16 : Done 16 18 5 138 181 70 :=
  (glue_j (glue_j pay5x138s16 (glue_j pay5x141s16 pay5x147s16)) (glue_j pay5x156s16 (glue_j pay5x165s16 pay5x174s16)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
