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
private theorem pay7x138s0 : Done 0 4 7 138 146 70 :=
  under wBackII3 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem coeffpay7x147s0L151 : Dual 0 147 7 4613 151 164 149 22129 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s0L151 : Against 0 147 7 4613 149 151 164 70 :=
  single_box (by decide) coeffpay7x147s0L151
private theorem coeffpay7x147s0L165 : Dual 0 147 7 4613 165 173 149 22129 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s0L165 : Against 0 147 7 4613 149 165 173 70 :=
  single_box (by decide) coeffpay7x147s0L165
private theorem coeffpay7x147s0L174 : Dual 0 147 7 4613 174 178 149 22129 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s0L174 : Against 0 147 7 4613 149 174 178 70 :=
  single_box (by decide) coeffpay7x147s0L174
private theorem pay7x147s0 : Done 0 4 7 147 149 70 :=
  through (d:=29) wBackII3 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay7x147s0L151 (glue_i pay7x147s0L165 pay7x147s0L174)) (by decide)
private theorem rawpay7x150s0Bill_0_150 : ∀ u : Fin 4, Calc.Quick.Verify 0 7 (150+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 0 (150+u.val)) ((fun s j => 189+(15*s+7*j)/10) 0 (150+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 0 7 150 4 4410 (by decide +kernel)
private theorem pay7x150s0Bill_0_150 : Window 0 0 7 150 153 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_0_150
private theorem rawpay7x150s0Bill_0_154 : ∀ u : Fin 4, Calc.Quick.Verify 0 7 (154+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 0 (154+u.val)) ((fun s j => 189+(15*s+7*j)/10) 0 (154+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 0 7 154 4 4410 (by decide +kernel)
private theorem pay7x150s0Bill_0_154 : Window 0 0 7 154 157 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_0_154
private theorem rawpay7x150s0Bill_0_158 : ∀ u : Fin 1, Calc.Quick.Verify 0 7 (158+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 0 (158+u.val)) ((fun s j => 189+(15*s+7*j)/10) 0 (158+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 0 7 158 1 4410 (by decide +kernel)
private theorem pay7x150s0Bill_0_158 : Window 0 0 7 158 158 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_0_158
private theorem rawpay7x150s0Bill_1_150 : ∀ u : Fin 4, Calc.Quick.Verify 1 7 (150+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 1 (150+u.val)) ((fun s j => 189+(15*s+7*j)/10) 1 (150+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 1 7 150 4 4410 (by decide +kernel)
private theorem pay7x150s0Bill_1_150 : Window 1 1 7 150 153 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_1_150
private theorem rawpay7x150s0Bill_1_154 : ∀ u : Fin 4, Calc.Quick.Verify 1 7 (154+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 1 (154+u.val)) ((fun s j => 189+(15*s+7*j)/10) 1 (154+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 1 7 154 4 4410 (by decide +kernel)
private theorem pay7x150s0Bill_1_154 : Window 1 1 7 154 157 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_1_154
private theorem rawpay7x150s0Bill_1_158 : ∀ u : Fin 1, Calc.Quick.Verify 1 7 (158+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 1 (158+u.val)) ((fun s j => 189+(15*s+7*j)/10) 1 (158+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 1 7 158 1 4410 (by decide +kernel)
private theorem pay7x150s0Bill_1_158 : Window 1 1 7 158 158 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_1_158
private theorem rawpay7x150s0Bill_2_150 : ∀ u : Fin 4, Calc.Quick.Verify 2 7 (150+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 2 (150+u.val)) ((fun s j => 189+(15*s+7*j)/10) 2 (150+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 2 7 150 4 4410 (by decide +kernel)
private theorem pay7x150s0Bill_2_150 : Window 2 2 7 150 153 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_2_150
private theorem rawpay7x150s0Bill_2_154 : ∀ u : Fin 4, Calc.Quick.Verify 2 7 (154+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 2 (154+u.val)) ((fun s j => 189+(15*s+7*j)/10) 2 (154+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 2 7 154 4 4410 (by decide +kernel)
private theorem pay7x150s0Bill_2_154 : Window 2 2 7 154 157 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_2_154
private theorem rawpay7x150s0Bill_2_158 : ∀ u : Fin 1, Calc.Quick.Verify 2 7 (158+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 2 (158+u.val)) ((fun s j => 189+(15*s+7*j)/10) 2 (158+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 2 7 158 1 4410 (by decide +kernel)
private theorem pay7x150s0Bill_2_158 : Window 2 2 7 158 158 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_2_158
private theorem rawpay7x150s0Bill_3_150 : ∀ u : Fin 4, Calc.Quick.Verify 3 7 (150+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 3 (150+u.val)) ((fun s j => 189+(15*s+7*j)/10) 3 (150+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 3 7 150 4 4410 (by decide +kernel)
private theorem pay7x150s0Bill_3_150 : Window 3 3 7 150 153 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_3_150
private theorem rawpay7x150s0Bill_3_154 : ∀ u : Fin 4, Calc.Quick.Verify 3 7 (154+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 3 (154+u.val)) ((fun s j => 189+(15*s+7*j)/10) 3 (154+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 3 7 154 4 4410 (by decide +kernel)
private theorem pay7x150s0Bill_3_154 : Window 3 3 7 154 157 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_3_154
private theorem rawpay7x150s0Bill_3_158 : ∀ u : Fin 1, Calc.Quick.Verify 3 7 (158+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 3 (158+u.val)) ((fun s j => 189+(15*s+7*j)/10) 3 (158+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 3 7 158 1 4410 (by decide +kernel)
private theorem pay7x150s0Bill_3_158 : Window 3 3 7 158 158 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_3_158
private theorem rawpay7x150s0Bill_4_150 : ∀ u : Fin 4, Calc.Quick.Verify 4 7 (150+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 4 (150+u.val)) ((fun s j => 189+(15*s+7*j)/10) 4 (150+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 4 7 150 4 4410 (by decide +kernel)
private theorem pay7x150s0Bill_4_150 : Window 4 4 7 150 153 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_4_150
private theorem rawpay7x150s0Bill_4_154 : ∀ u : Fin 4, Calc.Quick.Verify 4 7 (154+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 4 (154+u.val)) ((fun s j => 189+(15*s+7*j)/10) 4 (154+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 4 7 154 4 4410 (by decide +kernel)
private theorem pay7x150s0Bill_4_154 : Window 4 4 7 154 157 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_4_154
private theorem rawpay7x150s0Bill_4_158 : ∀ u : Fin 1, Calc.Quick.Verify 4 7 (158+u.val)
    ((fun s j => 141+(15*s+7*j)/10) 4 (158+u.val)) ((fun s j => 189+(15*s+7*j)/10) 4 (158+u.val)) 4410 := 
  @BW.Verify.strip_ok (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) 4 7 158 1 4410 (by decide +kernel)
private theorem pay7x150s0Bill_4_158 : Window 4 4 7 158 158 4410 :=
  Calc.BackProof.stripe (fun s j => 141+(15*s+7*j)/10) (fun s j => 189+(15*s+7*j)/10) rawpay7x150s0Bill_4_158
private theorem pay7x150s0Bill : Window 0 4 7 150 158 4410 :=
  (windowS (windowS (windowJ pay7x150s0Bill_0_150 (windowJ pay7x150s0Bill_0_154 pay7x150s0Bill_0_158)) (windowJ pay7x150s0Bill_1_150 (windowJ pay7x150s0Bill_1_154 pay7x150s0Bill_1_158))) (windowS (windowJ pay7x150s0Bill_2_150 (windowJ pay7x150s0Bill_2_154 pay7x150s0Bill_2_158)) (windowS (windowJ pay7x150s0Bill_3_150 (windowJ pay7x150s0Bill_3_154 pay7x150s0Bill_3_158)) (windowJ pay7x150s0Bill_4_150 (windowJ pay7x150s0Bill_4_154 pay7x150s0Bill_4_158)))))
private theorem coeffpay7x150s0L154 : Dual 0 150 7 4410 154 173 158 23210 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s0L154 : Against 0 150 7 4410 158 154 173 70 :=
  single_box (by decide) coeffpay7x150s0L154
private theorem coeffpay7x150s0L174 : Dual 0 150 7 4410 174 185 158 23210 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s0L174 : Against 0 150 7 4410 158 174 185 70 :=
  single_box (by decide) coeffpay7x150s0L174
private theorem coeffpay7x150s0L186 : Dual 0 150 7 4410 186 192 158 23210 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s0L186 : Against 0 150 7 4410 158 186 192 70 :=
  single_box (by decide) coeffpay7x150s0L186
private theorem coeffpay7x150s0L193 : Dual 0 150 7 4410 193 197 158 23210 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s0L193 : Against 0 150 7 4410 158 193 197 70 :=
  single_box (by decide) coeffpay7x150s0L193
private theorem coeffpay7x150s0L198 : Dual 0 150 7 4410 198 201 158 23210 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s0L198 : Against 0 150 7 4410 158 198 201 70 :=
  single_box (by decide) coeffpay7x150s0L198
private theorem coeffpay7x150s0L202 : Dual 0 150 7 4410 202 206 158 23210 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s0L202 : Against 0 150 7 4410 158 202 206 70 :=
  single_box (by decide) coeffpay7x150s0L202
private theorem coeffpay7x150s0L207 : Dual 0 150 7 4410 207 212 158 23210 32 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s0L207 : Against 0 150 7 4410 158 207 212 70 :=
  single_box (by decide) coeffpay7x150s0L207
private theorem coeffpay7x150s0L213 : Dual 0 150 7 4410 213 213 158 23210 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s0L213 : Against 0 150 7 4410 158 213 213 70 :=
  single_box (by decide) coeffpay7x150s0L213
private theorem pay7x150s0 : Done 0 4 7 150 158 70 :=
  through (d:=55) pay7x150s0Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay7x150s0L154 pay7x150s0L174) (glue_i pay7x150s0L186 pay7x150s0L193)) (glue_i (glue_i pay7x150s0L198 pay7x150s0L202) (glue_i pay7x150s0L207 pay7x150s0L213))) (by decide)
private theorem rawpay7x159s0Bill_0_159 : ∀ u : Fin 4, Calc.Quick.Verify 0 7 (159+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 0 (159+u.val)) ((fun s j => 181+(15*s+7*j)/10) 0 (159+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 0 7 159 4 4351 (by decide +kernel)
private theorem pay7x159s0Bill_0_159 : Window 0 0 7 159 162 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_0_159
private theorem rawpay7x159s0Bill_0_163 : ∀ u : Fin 4, Calc.Quick.Verify 0 7 (163+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 0 (163+u.val)) ((fun s j => 181+(15*s+7*j)/10) 0 (163+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 0 7 163 4 4351 (by decide +kernel)
private theorem pay7x159s0Bill_0_163 : Window 0 0 7 163 166 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_0_163
private theorem rawpay7x159s0Bill_0_167 : ∀ u : Fin 1, Calc.Quick.Verify 0 7 (167+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 0 (167+u.val)) ((fun s j => 181+(15*s+7*j)/10) 0 (167+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 0 7 167 1 4351 (by decide +kernel)
private theorem pay7x159s0Bill_0_167 : Window 0 0 7 167 167 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_0_167
private theorem rawpay7x159s0Bill_1_159 : ∀ u : Fin 4, Calc.Quick.Verify 1 7 (159+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 1 (159+u.val)) ((fun s j => 181+(15*s+7*j)/10) 1 (159+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 1 7 159 4 4351 (by decide +kernel)
private theorem pay7x159s0Bill_1_159 : Window 1 1 7 159 162 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_1_159
private theorem rawpay7x159s0Bill_1_163 : ∀ u : Fin 4, Calc.Quick.Verify 1 7 (163+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 1 (163+u.val)) ((fun s j => 181+(15*s+7*j)/10) 1 (163+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 1 7 163 4 4351 (by decide +kernel)
private theorem pay7x159s0Bill_1_163 : Window 1 1 7 163 166 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_1_163
private theorem rawpay7x159s0Bill_1_167 : ∀ u : Fin 1, Calc.Quick.Verify 1 7 (167+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 1 (167+u.val)) ((fun s j => 181+(15*s+7*j)/10) 1 (167+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 1 7 167 1 4351 (by decide +kernel)
private theorem pay7x159s0Bill_1_167 : Window 1 1 7 167 167 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_1_167
private theorem rawpay7x159s0Bill_2_159 : ∀ u : Fin 4, Calc.Quick.Verify 2 7 (159+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 2 (159+u.val)) ((fun s j => 181+(15*s+7*j)/10) 2 (159+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 2 7 159 4 4351 (by decide +kernel)
private theorem pay7x159s0Bill_2_159 : Window 2 2 7 159 162 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_2_159
private theorem rawpay7x159s0Bill_2_163 : ∀ u : Fin 4, Calc.Quick.Verify 2 7 (163+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 2 (163+u.val)) ((fun s j => 181+(15*s+7*j)/10) 2 (163+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 2 7 163 4 4351 (by decide +kernel)
private theorem pay7x159s0Bill_2_163 : Window 2 2 7 163 166 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_2_163
private theorem rawpay7x159s0Bill_2_167 : ∀ u : Fin 1, Calc.Quick.Verify 2 7 (167+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 2 (167+u.val)) ((fun s j => 181+(15*s+7*j)/10) 2 (167+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 2 7 167 1 4351 (by decide +kernel)
private theorem pay7x159s0Bill_2_167 : Window 2 2 7 167 167 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_2_167
private theorem rawpay7x159s0Bill_3_159 : ∀ u : Fin 4, Calc.Quick.Verify 3 7 (159+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 3 (159+u.val)) ((fun s j => 181+(15*s+7*j)/10) 3 (159+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 3 7 159 4 4351 (by decide +kernel)
private theorem pay7x159s0Bill_3_159 : Window 3 3 7 159 162 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_3_159
private theorem rawpay7x159s0Bill_3_163 : ∀ u : Fin 4, Calc.Quick.Verify 3 7 (163+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 3 (163+u.val)) ((fun s j => 181+(15*s+7*j)/10) 3 (163+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 3 7 163 4 4351 (by decide +kernel)
private theorem pay7x159s0Bill_3_163 : Window 3 3 7 163 166 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_3_163
private theorem rawpay7x159s0Bill_3_167 : ∀ u : Fin 1, Calc.Quick.Verify 3 7 (167+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 3 (167+u.val)) ((fun s j => 181+(15*s+7*j)/10) 3 (167+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 3 7 167 1 4351 (by decide +kernel)
private theorem pay7x159s0Bill_3_167 : Window 3 3 7 167 167 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_3_167
private theorem rawpay7x159s0Bill_4_159 : ∀ u : Fin 4, Calc.Quick.Verify 4 7 (159+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 4 (159+u.val)) ((fun s j => 181+(15*s+7*j)/10) 4 (159+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 4 7 159 4 4351 (by decide +kernel)
private theorem pay7x159s0Bill_4_159 : Window 4 4 7 159 162 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_4_159
private theorem rawpay7x159s0Bill_4_163 : ∀ u : Fin 4, Calc.Quick.Verify 4 7 (163+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 4 (163+u.val)) ((fun s j => 181+(15*s+7*j)/10) 4 (163+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 4 7 163 4 4351 (by decide +kernel)
private theorem pay7x159s0Bill_4_163 : Window 4 4 7 163 166 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_4_163
private theorem rawpay7x159s0Bill_4_167 : ∀ u : Fin 1, Calc.Quick.Verify 4 7 (167+u.val)
    ((fun s j => 149+(15*s+7*j)/10) 4 (167+u.val)) ((fun s j => 181+(15*s+7*j)/10) 4 (167+u.val)) 4351 := 
  @BW.Verify.strip_ok (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) 4 7 167 1 4351 (by decide +kernel)
private theorem pay7x159s0Bill_4_167 : Window 4 4 7 167 167 4351 :=
  Calc.BackProof.stripe (fun s j => 149+(15*s+7*j)/10) (fun s j => 181+(15*s+7*j)/10) rawpay7x159s0Bill_4_167
private theorem pay7x159s0Bill : Window 0 4 7 159 167 4351 :=
  (windowS (windowS (windowJ pay7x159s0Bill_0_159 (windowJ pay7x159s0Bill_0_163 pay7x159s0Bill_0_167)) (windowJ pay7x159s0Bill_1_159 (windowJ pay7x159s0Bill_1_163 pay7x159s0Bill_1_167))) (windowS (windowJ pay7x159s0Bill_2_159 (windowJ pay7x159s0Bill_2_163 pay7x159s0Bill_2_167)) (windowS (windowJ pay7x159s0Bill_3_159 (windowJ pay7x159s0Bill_3_163 pay7x159s0Bill_3_167)) (windowJ pay7x159s0Bill_4_159 (windowJ pay7x159s0Bill_4_163 pay7x159s0Bill_4_167)))))
private theorem coeffpay7x159s0L163 : Dual 0 159 7 4351 163 183 167 26800 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s0L163 : Against 0 159 7 4351 167 163 183 70 :=
  single_box (by decide) coeffpay7x159s0L163
private theorem coeffpay7x159s0L184 : Dual 0 159 7 4351 184 194 167 26800 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s0L184 : Against 0 159 7 4351 167 184 194 70 :=
  single_box (by decide) coeffpay7x159s0L184
private theorem coeffpay7x159s0L195 : Dual 0 159 7 4351 195 201 167 26800 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s0L195 : Against 0 159 7 4351 167 195 201 70 :=
  single_box (by decide) coeffpay7x159s0L195
private theorem coeffpay7x159s0L202 : Dual 0 159 7 4351 202 207 167 26800 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s0L202 : Against 0 159 7 4351 167 202 207 70 :=
  single_box (by decide) coeffpay7x159s0L202
private theorem coeffpay7x159s0L208 : Dual 0 159 7 4351 208 214 167 26800 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s0L208 : Against 0 159 7 4351 167 208 214 70 :=
  single_box (by decide) coeffpay7x159s0L208
private theorem pay7x159s0 : Done 0 4 7 159 167 70 :=
  through (d:=47) pay7x159s0Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x159s0L163 pay7x159s0L184) (glue_i pay7x159s0L195 (glue_i pay7x159s0L202 pay7x159s0L208))) (by decide)
private theorem rawpay7x168s0Bill_0_168 : ∀ u : Fin 4, Calc.Quick.Verify 0 7 (168+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 0 (168+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (168+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 7 168 4 4305 (by decide +kernel)
private theorem pay7x168s0Bill_0_168 : Window 0 0 7 168 171 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_0_168
private theorem rawpay7x168s0Bill_0_172 : ∀ u : Fin 4, Calc.Quick.Verify 0 7 (172+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 0 (172+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (172+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 7 172 4 4305 (by decide +kernel)
private theorem pay7x168s0Bill_0_172 : Window 0 0 7 172 175 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_0_172
private theorem rawpay7x168s0Bill_0_176 : ∀ u : Fin 1, Calc.Quick.Verify 0 7 (176+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 0 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (176+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 7 176 1 4305 (by decide +kernel)
private theorem pay7x168s0Bill_0_176 : Window 0 0 7 176 176 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_0_176
private theorem rawpay7x168s0Bill_1_168 : ∀ u : Fin 4, Calc.Quick.Verify 1 7 (168+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 1 (168+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (168+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 7 168 4 4305 (by decide +kernel)
private theorem pay7x168s0Bill_1_168 : Window 1 1 7 168 171 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_1_168
private theorem rawpay7x168s0Bill_1_172 : ∀ u : Fin 4, Calc.Quick.Verify 1 7 (172+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 1 (172+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (172+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 7 172 4 4305 (by decide +kernel)
private theorem pay7x168s0Bill_1_172 : Window 1 1 7 172 175 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_1_172
private theorem rawpay7x168s0Bill_1_176 : ∀ u : Fin 1, Calc.Quick.Verify 1 7 (176+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 1 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (176+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 7 176 1 4305 (by decide +kernel)
private theorem pay7x168s0Bill_1_176 : Window 1 1 7 176 176 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_1_176
private theorem rawpay7x168s0Bill_2_168 : ∀ u : Fin 4, Calc.Quick.Verify 2 7 (168+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 2 (168+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (168+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 7 168 4 4305 (by decide +kernel)
private theorem pay7x168s0Bill_2_168 : Window 2 2 7 168 171 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_2_168
private theorem rawpay7x168s0Bill_2_172 : ∀ u : Fin 4, Calc.Quick.Verify 2 7 (172+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 2 (172+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (172+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 7 172 4 4305 (by decide +kernel)
private theorem pay7x168s0Bill_2_172 : Window 2 2 7 172 175 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_2_172
private theorem rawpay7x168s0Bill_2_176 : ∀ u : Fin 1, Calc.Quick.Verify 2 7 (176+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 2 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (176+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 7 176 1 4305 (by decide +kernel)
private theorem pay7x168s0Bill_2_176 : Window 2 2 7 176 176 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_2_176
private theorem rawpay7x168s0Bill_3_168 : ∀ u : Fin 4, Calc.Quick.Verify 3 7 (168+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 3 (168+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (168+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 7 168 4 4305 (by decide +kernel)
private theorem pay7x168s0Bill_3_168 : Window 3 3 7 168 171 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_3_168
private theorem rawpay7x168s0Bill_3_172 : ∀ u : Fin 4, Calc.Quick.Verify 3 7 (172+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 3 (172+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (172+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 7 172 4 4305 (by decide +kernel)
private theorem pay7x168s0Bill_3_172 : Window 3 3 7 172 175 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_3_172
private theorem rawpay7x168s0Bill_3_176 : ∀ u : Fin 1, Calc.Quick.Verify 3 7 (176+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 3 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (176+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 7 176 1 4305 (by decide +kernel)
private theorem pay7x168s0Bill_3_176 : Window 3 3 7 176 176 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_3_176
private theorem rawpay7x168s0Bill_4_168 : ∀ u : Fin 4, Calc.Quick.Verify 4 7 (168+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 4 (168+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (168+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 7 168 4 4305 (by decide +kernel)
private theorem pay7x168s0Bill_4_168 : Window 4 4 7 168 171 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_4_168
private theorem rawpay7x168s0Bill_4_172 : ∀ u : Fin 4, Calc.Quick.Verify 4 7 (172+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 4 (172+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (172+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 7 172 4 4305 (by decide +kernel)
private theorem pay7x168s0Bill_4_172 : Window 4 4 7 172 175 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_4_172
private theorem rawpay7x168s0Bill_4_176 : ∀ u : Fin 1, Calc.Quick.Verify 4 7 (176+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 4 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (176+u.val)) 4305 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 7 176 1 4305 (by decide +kernel)
private theorem pay7x168s0Bill_4_176 : Window 4 4 7 176 176 4305 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x168s0Bill_4_176
private theorem pay7x168s0Bill : Window 0 4 7 168 176 4305 :=
  (windowS (windowS (windowJ pay7x168s0Bill_0_168 (windowJ pay7x168s0Bill_0_172 pay7x168s0Bill_0_176)) (windowJ pay7x168s0Bill_1_168 (windowJ pay7x168s0Bill_1_172 pay7x168s0Bill_1_176))) (windowS (windowJ pay7x168s0Bill_2_168 (windowJ pay7x168s0Bill_2_172 pay7x168s0Bill_2_176)) (windowS (windowJ pay7x168s0Bill_3_168 (windowJ pay7x168s0Bill_3_172 pay7x168s0Bill_3_176)) (windowJ pay7x168s0Bill_4_168 (windowJ pay7x168s0Bill_4_172 pay7x168s0Bill_4_176)))))
private theorem coeffpay7x168s0L172 : Dual 0 168 7 4305 172 191 176 30982 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x168s0L172 : Against 0 168 7 4305 176 172 191 70 :=
  single_box (by decide) coeffpay7x168s0L172
private theorem coeffpay7x168s0L192 : Dual 0 168 7 4305 192 202 176 30982 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x168s0L192 : Against 0 168 7 4305 176 192 202 70 :=
  single_box (by decide) coeffpay7x168s0L192
private theorem coeffpay7x168s0L203 : Dual 0 168 7 4305 203 210 176 30982 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x168s0L203 : Against 0 168 7 4305 176 203 210 70 :=
  single_box (by decide) coeffpay7x168s0L203
private theorem coeffpay7x168s0L211 : Dual 0 168 7 4305 211 216 176 30982 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x168s0L211 : Against 0 168 7 4305 176 211 216 70 :=
  single_box (by decide) coeffpay7x168s0L211
private theorem pay7x168s0 : Done 0 4 7 168 176 70 :=
  through (d:=40) pay7x168s0Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x168s0L172 pay7x168s0L192) (glue_i pay7x168s0L203 pay7x168s0L211)) (by decide)
private theorem rawpay7x177s0Bill_0_177 : ∀ u : Fin 4, Calc.Quick.Verify 0 7 (177+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 0 (177+u.val)) ((fun s j => 170+(15*s+7*j)/10) 0 (177+u.val)) 4277 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 0 7 177 4 4277 (by decide +kernel)
private theorem pay7x177s0Bill_0_177 : Window 0 0 7 177 180 4277 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x177s0Bill_0_177
private theorem rawpay7x177s0Bill_0_181 : ∀ u : Fin 1, Calc.Quick.Verify 0 7 (181+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 0 (181+u.val)) ((fun s j => 170+(15*s+7*j)/10) 0 (181+u.val)) 4277 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 0 7 181 1 4277 (by decide +kernel)
private theorem pay7x177s0Bill_0_181 : Window 0 0 7 181 181 4277 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x177s0Bill_0_181
private theorem rawpay7x177s0Bill_1_177 : ∀ u : Fin 4, Calc.Quick.Verify 1 7 (177+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 1 (177+u.val)) ((fun s j => 170+(15*s+7*j)/10) 1 (177+u.val)) 4277 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 1 7 177 4 4277 (by decide +kernel)
private theorem pay7x177s0Bill_1_177 : Window 1 1 7 177 180 4277 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x177s0Bill_1_177
private theorem rawpay7x177s0Bill_1_181 : ∀ u : Fin 1, Calc.Quick.Verify 1 7 (181+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 1 (181+u.val)) ((fun s j => 170+(15*s+7*j)/10) 1 (181+u.val)) 4277 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 1 7 181 1 4277 (by decide +kernel)
private theorem pay7x177s0Bill_1_181 : Window 1 1 7 181 181 4277 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x177s0Bill_1_181
private theorem rawpay7x177s0Bill_2_177 : ∀ u : Fin 4, Calc.Quick.Verify 2 7 (177+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 2 (177+u.val)) ((fun s j => 170+(15*s+7*j)/10) 2 (177+u.val)) 4277 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 2 7 177 4 4277 (by decide +kernel)
private theorem pay7x177s0Bill_2_177 : Window 2 2 7 177 180 4277 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x177s0Bill_2_177
private theorem rawpay7x177s0Bill_2_181 : ∀ u : Fin 1, Calc.Quick.Verify 2 7 (181+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 2 (181+u.val)) ((fun s j => 170+(15*s+7*j)/10) 2 (181+u.val)) 4277 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 2 7 181 1 4277 (by decide +kernel)
private theorem pay7x177s0Bill_2_181 : Window 2 2 7 181 181 4277 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x177s0Bill_2_181
private theorem rawpay7x177s0Bill_3_177 : ∀ u : Fin 4, Calc.Quick.Verify 3 7 (177+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 3 (177+u.val)) ((fun s j => 170+(15*s+7*j)/10) 3 (177+u.val)) 4277 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 3 7 177 4 4277 (by decide +kernel)
private theorem pay7x177s0Bill_3_177 : Window 3 3 7 177 180 4277 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x177s0Bill_3_177
private theorem rawpay7x177s0Bill_3_181 : ∀ u : Fin 1, Calc.Quick.Verify 3 7 (181+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 3 (181+u.val)) ((fun s j => 170+(15*s+7*j)/10) 3 (181+u.val)) 4277 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 3 7 181 1 4277 (by decide +kernel)
private theorem pay7x177s0Bill_3_181 : Window 3 3 7 181 181 4277 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x177s0Bill_3_181
private theorem rawpay7x177s0Bill_4_177 : ∀ u : Fin 4, Calc.Quick.Verify 4 7 (177+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 4 (177+u.val)) ((fun s j => 170+(15*s+7*j)/10) 4 (177+u.val)) 4277 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 4 7 177 4 4277 (by decide +kernel)
private theorem pay7x177s0Bill_4_177 : Window 4 4 7 177 180 4277 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x177s0Bill_4_177
private theorem rawpay7x177s0Bill_4_181 : ∀ u : Fin 1, Calc.Quick.Verify 4 7 (181+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 4 (181+u.val)) ((fun s j => 170+(15*s+7*j)/10) 4 (181+u.val)) 4277 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 4 7 181 1 4277 (by decide +kernel)
private theorem pay7x177s0Bill_4_181 : Window 4 4 7 181 181 4277 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x177s0Bill_4_181
private theorem pay7x177s0Bill : Window 0 4 7 177 181 4277 :=
  (windowS (windowS (windowJ pay7x177s0Bill_0_177 pay7x177s0Bill_0_181) (windowJ pay7x177s0Bill_1_177 pay7x177s0Bill_1_181)) (windowS (windowJ pay7x177s0Bill_2_177 pay7x177s0Bill_2_181) (windowS (windowJ pay7x177s0Bill_3_177 pay7x177s0Bill_3_181) (windowJ pay7x177s0Bill_4_177 pay7x177s0Bill_4_181))))
private theorem coeffpay7x177s0L181 : Dual 0 177 7 4277 181 199 181 35862 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x177s0L181 : Against 0 177 7 4277 181 181 199 70 :=
  single_box (by decide) coeffpay7x177s0L181
private theorem coeffpay7x177s0L200 : Dual 0 177 7 4277 200 210 181 35862 24 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x177s0L200 : Against 0 177 7 4277 181 200 210 70 :=
  single_box (by decide) coeffpay7x177s0L200
private theorem coeffpay7x177s0L211 : Dual 0 177 7 4277 211 216 181 35862 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x177s0L211 : Against 0 177 7 4277 181 211 216 70 :=
  single_box (by decide) coeffpay7x177s0L211
private theorem pay7x177s0 : Done 0 4 7 177 181 70 :=
  through (d:=35) pay7x177s0Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i pay7x177s0L181 (glue_i pay7x177s0L200 pay7x177s0L211)) (by decide)
theorem paid7from0 : Done 0 4 7 138 181 70 :=
  (glue_j (glue_j pay7x138s0 (glue_j pay7x147s0 pay7x150s0)) (glue_j pay7x159s0 (glue_j pay7x168s0 pay7x177s0)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
