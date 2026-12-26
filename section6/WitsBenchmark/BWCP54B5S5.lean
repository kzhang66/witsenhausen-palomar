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
private theorem coeffpay5x138s5L142 : Dual 5 138 5 4636 142 156 146 17731 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x138s5L142 : Against 5 138 5 4636 146 142 156 70 :=
  single_box (by decide) coeffpay5x138s5L142
private theorem coeffpay5x138s5L157 : Dual 5 138 5 4636 157 166 146 17731 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x138s5L157 : Against 5 138 5 4636 146 157 166 70 :=
  single_box (by decide) coeffpay5x138s5L157
private theorem pay5x138s5 : Done 5 6 5 138 146 70 :=
  through (d:=20) wBackNext5 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay5x138s5L142 pay5x138s5L157) (by decide)
private theorem rawpay5x147s5Bill_5_147 : ∀ u : Fin 4, Calc.Quick.Verify 5 5 (147+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 5 (147+u.val)) ((fun s j => 177+(15*s+7*j)/10) 5 (147+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 5 5 147 4 4437 (by decide +kernel)
private theorem pay5x147s5Bill_5_147 : Window 5 5 5 147 150 4437 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x147s5Bill_5_147
private theorem rawpay5x147s5Bill_5_151 : ∀ u : Fin 4, Calc.Quick.Verify 5 5 (151+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 5 (151+u.val)) ((fun s j => 177+(15*s+7*j)/10) 5 (151+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 5 5 151 4 4437 (by decide +kernel)
private theorem pay5x147s5Bill_5_151 : Window 5 5 5 151 154 4437 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x147s5Bill_5_151
private theorem rawpay5x147s5Bill_5_155 : ∀ u : Fin 1, Calc.Quick.Verify 5 5 (155+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 5 (155+u.val)) ((fun s j => 177+(15*s+7*j)/10) 5 (155+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 5 5 155 1 4437 (by decide +kernel)
private theorem pay5x147s5Bill_5_155 : Window 5 5 5 155 155 4437 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x147s5Bill_5_155
private theorem rawpay5x147s5Bill_6_147 : ∀ u : Fin 4, Calc.Quick.Verify 6 5 (147+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 6 (147+u.val)) ((fun s j => 177+(15*s+7*j)/10) 6 (147+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 6 5 147 4 4437 (by decide +kernel)
private theorem pay5x147s5Bill_6_147 : Window 6 6 5 147 150 4437 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x147s5Bill_6_147
private theorem rawpay5x147s5Bill_6_151 : ∀ u : Fin 4, Calc.Quick.Verify 6 5 (151+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 6 (151+u.val)) ((fun s j => 177+(15*s+7*j)/10) 6 (151+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 6 5 151 4 4437 (by decide +kernel)
private theorem pay5x147s5Bill_6_151 : Window 6 6 5 151 154 4437 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x147s5Bill_6_151
private theorem rawpay5x147s5Bill_6_155 : ∀ u : Fin 1, Calc.Quick.Verify 6 5 (155+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 6 (155+u.val)) ((fun s j => 177+(15*s+7*j)/10) 6 (155+u.val)) 4437 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 6 5 155 1 4437 (by decide +kernel)
private theorem pay5x147s5Bill_6_155 : Window 6 6 5 155 155 4437 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x147s5Bill_6_155
private theorem pay5x147s5Bill : Window 5 6 5 147 155 4437 :=
  (windowS (windowJ pay5x147s5Bill_5_147 (windowJ pay5x147s5Bill_5_151 pay5x147s5Bill_5_155)) (windowJ pay5x147s5Bill_6_147 (windowJ pay5x147s5Bill_6_151 pay5x147s5Bill_6_155)))
private theorem coeffpay5x147s5L151 : Dual 5 147 5 4437 151 171 155 20680 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s5L151 : Against 5 147 5 4437 155 151 171 70 :=
  single_box (by decide) coeffpay5x147s5L151
private theorem coeffpay5x147s5L172 : Dual 5 147 5 4437 172 183 155 20680 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s5L172 : Against 5 147 5 4437 155 172 183 70 :=
  single_box (by decide) coeffpay5x147s5L172
private theorem coeffpay5x147s5L184 : Dual 5 147 5 4437 184 191 155 20680 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s5L184 : Against 5 147 5 4437 155 184 191 70 :=
  single_box (by decide) coeffpay5x147s5L184
private theorem coeffpay5x147s5L192 : Dual 5 147 5 4437 192 197 155 20680 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s5L192 : Against 5 147 5 4437 155 192 197 70 :=
  single_box (by decide) coeffpay5x147s5L192
private theorem coeffpay5x147s5L198 : Dual 5 147 5 4437 198 202 155 20680 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s5L198 : Against 5 147 5 4437 155 198 202 70 :=
  single_box (by decide) coeffpay5x147s5L198
private theorem coeffpay5x147s5L203 : Dual 5 147 5 4437 203 207 155 20680 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s5L203 : Against 5 147 5 4437 155 203 207 70 :=
  single_box (by decide) coeffpay5x147s5L203
private theorem coeffpay5x147s5L208 : Dual 5 147 5 4437 208 210 155 20680 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x147s5L208 : Against 5 147 5 4437 155 208 210 70 :=
  single_box (by decide) coeffpay5x147s5L208
private theorem pay5x147s5 : Done 5 6 5 147 155 70 :=
  through (d:=55) pay5x147s5Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x147s5L151 (glue_i pay5x147s5L172 pay5x147s5L184)) (glue_i (glue_i pay5x147s5L192 pay5x147s5L198) (glue_i pay5x147s5L203 pay5x147s5L208))) (by decide)
private theorem rawpay5x156s5Bill_5_156 : ∀ u : Fin 4, Calc.Quick.Verify 5 5 (156+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 5 (156+u.val)) ((fun s j => 169+(15*s+7*j)/10) 5 (156+u.val)) 4383 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 5 5 156 4 4383 (by decide +kernel)
private theorem pay5x156s5Bill_5_156 : Window 5 5 5 156 159 4383 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x156s5Bill_5_156
private theorem rawpay5x156s5Bill_5_160 : ∀ u : Fin 4, Calc.Quick.Verify 5 5 (160+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 5 (160+u.val)) ((fun s j => 169+(15*s+7*j)/10) 5 (160+u.val)) 4383 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 5 5 160 4 4383 (by decide +kernel)
private theorem pay5x156s5Bill_5_160 : Window 5 5 5 160 163 4383 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x156s5Bill_5_160
private theorem rawpay5x156s5Bill_5_164 : ∀ u : Fin 1, Calc.Quick.Verify 5 5 (164+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 5 (164+u.val)) ((fun s j => 169+(15*s+7*j)/10) 5 (164+u.val)) 4383 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 5 5 164 1 4383 (by decide +kernel)
private theorem pay5x156s5Bill_5_164 : Window 5 5 5 164 164 4383 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x156s5Bill_5_164
private theorem rawpay5x156s5Bill_6_156 : ∀ u : Fin 4, Calc.Quick.Verify 6 5 (156+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 6 (156+u.val)) ((fun s j => 169+(15*s+7*j)/10) 6 (156+u.val)) 4383 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 6 5 156 4 4383 (by decide +kernel)
private theorem pay5x156s5Bill_6_156 : Window 6 6 5 156 159 4383 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x156s5Bill_6_156
private theorem rawpay5x156s5Bill_6_160 : ∀ u : Fin 4, Calc.Quick.Verify 6 5 (160+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 6 (160+u.val)) ((fun s j => 169+(15*s+7*j)/10) 6 (160+u.val)) 4383 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 6 5 160 4 4383 (by decide +kernel)
private theorem pay5x156s5Bill_6_160 : Window 6 6 5 160 163 4383 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x156s5Bill_6_160
private theorem rawpay5x156s5Bill_6_164 : ∀ u : Fin 1, Calc.Quick.Verify 6 5 (164+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 6 (164+u.val)) ((fun s j => 169+(15*s+7*j)/10) 6 (164+u.val)) 4383 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 6 5 164 1 4383 (by decide +kernel)
private theorem pay5x156s5Bill_6_164 : Window 6 6 5 164 164 4383 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x156s5Bill_6_164
private theorem pay5x156s5Bill : Window 5 6 5 156 164 4383 :=
  (windowS (windowJ pay5x156s5Bill_5_156 (windowJ pay5x156s5Bill_5_160 pay5x156s5Bill_5_164)) (windowJ pay5x156s5Bill_6_156 (windowJ pay5x156s5Bill_6_160 pay5x156s5Bill_6_164)))
private theorem coeffpay5x156s5L160 : Dual 5 156 5 4383 160 180 164 24140 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x156s5L160 : Against 5 156 5 4383 164 160 180 70 :=
  single_box (by decide) coeffpay5x156s5L160
private theorem coeffpay5x156s5L181 : Dual 5 156 5 4383 181 192 164 24140 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x156s5L181 : Against 5 156 5 4383 164 181 192 70 :=
  single_box (by decide) coeffpay5x156s5L181
private theorem coeffpay5x156s5L193 : Dual 5 156 5 4383 193 199 164 24140 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x156s5L193 : Against 5 156 5 4383 164 193 199 70 :=
  single_box (by decide) coeffpay5x156s5L193
private theorem coeffpay5x156s5L200 : Dual 5 156 5 4383 200 205 164 24140 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x156s5L200 : Against 5 156 5 4383 164 200 205 70 :=
  single_box (by decide) coeffpay5x156s5L200
private theorem coeffpay5x156s5L206 : Dual 5 156 5 4383 206 211 164 24140 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x156s5L206 : Against 5 156 5 4383 164 206 211 70 :=
  single_box (by decide) coeffpay5x156s5L206
private theorem coeffpay5x156s5L212 : Dual 5 156 5 4383 212 216 164 24140 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x156s5L212 : Against 5 156 5 4383 164 212 216 70 :=
  single_box (by decide) coeffpay5x156s5L212
private theorem pay5x156s5 : Done 5 6 5 156 164 70 :=
  through (d:=52) pay5x156s5Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x156s5L160 (glue_i pay5x156s5L181 pay5x156s5L193)) (glue_i pay5x156s5L200 (glue_i pay5x156s5L206 pay5x156s5L212))) (by decide)
private theorem rawpay5x165s5Bill_5_165 : ∀ u : Fin 4, Calc.Quick.Verify 5 5 (165+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 5 (165+u.val)) ((fun s j => 163+(15*s+7*j)/10) 5 (165+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 5 5 165 4 4341 (by decide +kernel)
private theorem pay5x165s5Bill_5_165 : Window 5 5 5 165 168 4341 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x165s5Bill_5_165
private theorem rawpay5x165s5Bill_5_169 : ∀ u : Fin 4, Calc.Quick.Verify 5 5 (169+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 5 (169+u.val)) ((fun s j => 163+(15*s+7*j)/10) 5 (169+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 5 5 169 4 4341 (by decide +kernel)
private theorem pay5x165s5Bill_5_169 : Window 5 5 5 169 172 4341 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x165s5Bill_5_169
private theorem rawpay5x165s5Bill_5_173 : ∀ u : Fin 1, Calc.Quick.Verify 5 5 (173+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 5 (173+u.val)) ((fun s j => 163+(15*s+7*j)/10) 5 (173+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 5 5 173 1 4341 (by decide +kernel)
private theorem pay5x165s5Bill_5_173 : Window 5 5 5 173 173 4341 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x165s5Bill_5_173
private theorem rawpay5x165s5Bill_6_165 : ∀ u : Fin 4, Calc.Quick.Verify 6 5 (165+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 6 (165+u.val)) ((fun s j => 163+(15*s+7*j)/10) 6 (165+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 6 5 165 4 4341 (by decide +kernel)
private theorem pay5x165s5Bill_6_165 : Window 6 6 5 165 168 4341 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x165s5Bill_6_165
private theorem rawpay5x165s5Bill_6_169 : ∀ u : Fin 4, Calc.Quick.Verify 6 5 (169+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 6 (169+u.val)) ((fun s j => 163+(15*s+7*j)/10) 6 (169+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 6 5 169 4 4341 (by decide +kernel)
private theorem pay5x165s5Bill_6_169 : Window 6 6 5 169 172 4341 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x165s5Bill_6_169
private theorem rawpay5x165s5Bill_6_173 : ∀ u : Fin 1, Calc.Quick.Verify 6 5 (173+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 6 (173+u.val)) ((fun s j => 163+(15*s+7*j)/10) 6 (173+u.val)) 4341 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 6 5 173 1 4341 (by decide +kernel)
private theorem pay5x165s5Bill_6_173 : Window 6 6 5 173 173 4341 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x165s5Bill_6_173
private theorem pay5x165s5Bill : Window 5 6 5 165 173 4341 :=
  (windowS (windowJ pay5x165s5Bill_5_165 (windowJ pay5x165s5Bill_5_169 pay5x165s5Bill_5_173)) (windowJ pay5x165s5Bill_6_165 (windowJ pay5x165s5Bill_6_169 pay5x165s5Bill_6_173)))
private theorem coeffpay5x165s5L169 : Dual 5 165 5 4341 169 188 173 28207 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x165s5L169 : Against 5 165 5 4341 173 169 188 70 :=
  single_box (by decide) coeffpay5x165s5L169
private theorem coeffpay5x165s5L189 : Dual 5 165 5 4341 189 199 173 28207 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x165s5L189 : Against 5 165 5 4341 173 189 199 70 :=
  single_box (by decide) coeffpay5x165s5L189
private theorem coeffpay5x165s5L200 : Dual 5 165 5 4341 200 206 173 28207 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x165s5L200 : Against 5 165 5 4341 173 200 206 70 :=
  single_box (by decide) coeffpay5x165s5L200
private theorem coeffpay5x165s5L207 : Dual 5 165 5 4341 207 212 173 28207 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x165s5L207 : Against 5 165 5 4341 173 207 212 70 :=
  single_box (by decide) coeffpay5x165s5L207
private theorem coeffpay5x165s5L213 : Dual 5 165 5 4341 213 219 173 28207 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x165s5L213 : Against 5 165 5 4341 173 213 219 70 :=
  single_box (by decide) coeffpay5x165s5L213
private theorem pay5x165s5 : Done 5 6 5 165 173 70 :=
  through (d:=46) pay5x165s5Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x165s5L169 pay5x165s5L189) (glue_i pay5x165s5L200 (glue_i pay5x165s5L207 pay5x165s5L213))) (by decide)
private theorem rawpay5x174s5Bill_5_174 : ∀ u : Fin 4, Calc.Quick.Verify 5 5 (174+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 5 (174+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (174+u.val)) 4320 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 174 4 4320 (by decide +kernel)
private theorem pay5x174s5Bill_5_174 : Window 5 5 5 174 177 4320 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x174s5Bill_5_174
private theorem rawpay5x174s5Bill_5_178 : ∀ u : Fin 2, Calc.Quick.Verify 5 5 (178+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 5 (178+u.val)) ((fun s j => 158+(15*s+7*j)/10) 5 (178+u.val)) 4320 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 5 5 178 2 4320 (by decide +kernel)
private theorem pay5x174s5Bill_5_178 : Window 5 5 5 178 179 4320 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x174s5Bill_5_178
private theorem rawpay5x174s5Bill_6_174 : ∀ u : Fin 4, Calc.Quick.Verify 6 5 (174+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 6 (174+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (174+u.val)) 4320 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 174 4 4320 (by decide +kernel)
private theorem pay5x174s5Bill_6_174 : Window 6 6 5 174 177 4320 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x174s5Bill_6_174
private theorem rawpay5x174s5Bill_6_178 : ∀ u : Fin 2, Calc.Quick.Verify 6 5 (178+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 6 (178+u.val)) ((fun s j => 158+(15*s+7*j)/10) 6 (178+u.val)) 4320 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 6 5 178 2 4320 (by decide +kernel)
private theorem pay5x174s5Bill_6_178 : Window 6 6 5 178 179 4320 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x174s5Bill_6_178
private theorem pay5x174s5Bill : Window 5 6 5 174 179 4320 :=
  (windowS (windowJ pay5x174s5Bill_5_174 pay5x174s5Bill_5_178) (windowJ pay5x174s5Bill_6_174 pay5x174s5Bill_6_178))
private theorem coeffpay5x174s5L178 : Dual 5 174 5 4320 178 195 179 32995 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x174s5L178 : Against 5 174 5 4320 179 178 195 70 :=
  single_box (by decide) coeffpay5x174s5L178
private theorem coeffpay5x174s5L196 : Dual 5 174 5 4320 196 204 179 32995 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x174s5L196 : Against 5 174 5 4320 179 196 204 70 :=
  single_box (by decide) coeffpay5x174s5L196
private theorem coeffpay5x174s5L205 : Dual 5 174 5 4320 205 211 179 32995 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x174s5L205 : Against 5 174 5 4320 179 205 211 70 :=
  single_box (by decide) coeffpay5x174s5L205
private theorem coeffpay5x174s5L212 : Dual 5 174 5 4320 212 217 179 32995 24 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x174s5L212 : Against 5 174 5 4320 179 212 217 70 :=
  single_box (by decide) coeffpay5x174s5L212
private theorem coeffpay5x174s5L218 : Dual 5 174 5 4320 218 222 179 32995 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x174s5L218 : Against 5 174 5 4320 179 218 222 70 :=
  single_box (by decide) coeffpay5x174s5L218
private theorem pay5x174s5 : Done 5 6 5 174 179 70 :=
  through (d:=43) pay5x174s5Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x174s5L178 pay5x174s5L196) (glue_i pay5x174s5L205 (glue_i pay5x174s5L212 pay5x174s5L218))) (by decide)
theorem paid5from5 : Done 5 6 5 138 179 70 :=
  (glue_j (glue_j pay5x138s5 pay5x147s5) (glue_j pay5x156s5 (glue_j pay5x165s5 pay5x174s5)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
