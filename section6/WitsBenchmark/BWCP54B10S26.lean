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
private theorem coeffpay10x138s26L142 : Dual 26 138 10 4880 142 172 146 152916 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x138s26L142 : Against 26 138 10 4880 146 142 172 70 :=
  single_box (by decide) coeffpay10x138s26L142
private theorem coeffpay10x138s26L173 : Dual 26 138 10 4880 173 190 146 152916 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x138s26L173 : Against 26 138 10 4880 146 173 190 70 :=
  single_box (by decide) coeffpay10x138s26L173
private theorem coeffpay10x138s26L191 : Dual 26 138 10 4880 191 195 146 152916 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x138s26L191 : Against 26 138 10 4880 146 191 195 70 :=
  single_box (by decide) coeffpay10x138s26L191
private theorem pay10x138s26 : Done 26 32 10 138 146 70 :=
  through (d:=49) wBackIIIb1 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay10x138s26L142 (glue_i pay10x138s26L173 pay10x138s26L191)) (by decide)
private theorem coeffpay10x147s26L151 : Dual 26 147 10 4880 151 179 149 185252 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s26L151 : Against 26 147 10 4880 149 151 179 70 :=
  single_box (by decide) coeffpay10x147s26L151
private theorem coeffpay10x147s26L180 : Dual 26 147 10 4880 180 195 149 185252 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s26L180 : Against 26 147 10 4880 149 180 195 70 :=
  single_box (by decide) coeffpay10x147s26L180
private theorem coeffpay10x147s26L196 : Dual 26 147 10 4880 196 203 149 185252 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s26L196 : Against 26 147 10 4880 149 196 203 70 :=
  single_box (by decide) coeffpay10x147s26L196
private theorem coeffpay10x147s26L204 : Dual 26 147 10 4880 204 206 149 185252 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s26L204 : Against 26 147 10 4880 149 204 206 70 :=
  single_box (by decide) coeffpay10x147s26L204
private theorem pay10x147s26 : Done 26 32 10 147 149 70 :=
  through (d:=57) wBackIIIb1 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x147s26L151 pay10x147s26L180) (glue_i pay10x147s26L196 pay10x147s26L204)) (by decide)
private theorem rawpay10x150s26Bill_26_150 : ∀ u : Fin 4, Calc.Quick.Verify 26 10 (150+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (150+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (150+u.val)) 4713 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 150 4 4713 (by decide +kernel)
private theorem pay10x150s26Bill_26_150 : Window 26 26 10 150 153 4713 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x150s26Bill_26_150
private theorem rawpay10x150s26Bill_27_150 : ∀ u : Fin 4, Calc.Quick.Verify 27 10 (150+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (150+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (150+u.val)) 4713 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 150 4 4713 (by decide +kernel)
private theorem pay10x150s26Bill_27_150 : Window 27 27 10 150 153 4713 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x150s26Bill_27_150
private theorem rawpay10x150s26Bill_28_150 : ∀ u : Fin 4, Calc.Quick.Verify 28 10 (150+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (150+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (150+u.val)) 4713 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 150 4 4713 (by decide +kernel)
private theorem pay10x150s26Bill_28_150 : Window 28 28 10 150 153 4713 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x150s26Bill_28_150
private theorem rawpay10x150s26Bill_29_150 : ∀ u : Fin 4, Calc.Quick.Verify 29 10 (150+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (150+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (150+u.val)) 4713 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 150 4 4713 (by decide +kernel)
private theorem pay10x150s26Bill_29_150 : Window 29 29 10 150 153 4713 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x150s26Bill_29_150
private theorem rawpay10x150s26Bill_30_150 : ∀ u : Fin 4, Calc.Quick.Verify 30 10 (150+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (150+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (150+u.val)) 4713 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 150 4 4713 (by decide +kernel)
private theorem pay10x150s26Bill_30_150 : Window 30 30 10 150 153 4713 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x150s26Bill_30_150
private theorem rawpay10x150s26Bill_31_150 : ∀ u : Fin 4, Calc.Quick.Verify 31 10 (150+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (150+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (150+u.val)) 4713 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 150 4 4713 (by decide +kernel)
private theorem pay10x150s26Bill_31_150 : Window 31 31 10 150 153 4713 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x150s26Bill_31_150
private theorem rawpay10x150s26Bill_32_150 : ∀ u : Fin 4, Calc.Quick.Verify 32 10 (150+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (150+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (150+u.val)) 4713 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 150 4 4713 (by decide +kernel)
private theorem pay10x150s26Bill_32_150 : Window 32 32 10 150 153 4713 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x150s26Bill_32_150
private theorem pay10x150s26Bill : Window 26 32 10 150 153 4713 :=
  (windowS (windowS pay10x150s26Bill_26_150 (windowS pay10x150s26Bill_27_150 pay10x150s26Bill_28_150)) (windowS (windowS pay10x150s26Bill_29_150 pay10x150s26Bill_30_150) (windowS pay10x150s26Bill_31_150 pay10x150s26Bill_32_150)))
private theorem coeffpay10x150s26L154 : Dual 26 150 10 4713 154 185 153 197560 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x150s26L154 : Against 26 150 10 4713 153 154 185 70 :=
  single_box (by decide) coeffpay10x150s26L154
private theorem coeffpay10x150s26L186 : Dual 26 150 10 4713 186 202 153 197560 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x150s26L186 : Against 26 150 10 4713 153 186 202 70 :=
  single_box (by decide) coeffpay10x150s26L186
private theorem coeffpay10x150s26L203 : Dual 26 150 10 4713 203 210 153 197560 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x150s26L203 : Against 26 150 10 4713 153 203 210 70 :=
  single_box (by decide) coeffpay10x150s26L203
private theorem coeffpay10x150s26L211 : Dual 26 150 10 4713 211 215 153 197560 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x150s26L211 : Against 26 150 10 4713 153 211 215 70 :=
  single_box (by decide) coeffpay10x150s26L211
private theorem coeffpay10x150s26L216 : Dual 26 150 10 4713 216 218 153 197560 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x150s26L216 : Against 26 150 10 4713 153 216 218 70 :=
  single_box (by decide) coeffpay10x150s26L216
private theorem coeffpay10x150s26L219 : Dual 26 150 10 4713 219 220 153 197560 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x150s26L219 : Against 26 150 10 4713 153 219 220 70 :=
  single_box (by decide) coeffpay10x150s26L219
private theorem pay10x150s26 : Done 26 32 10 150 153 70 :=
  through (d:=67) pay10x150s26Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x150s26L154 (glue_i pay10x150s26L186 pay10x150s26L203)) (glue_i pay10x150s26L211 (glue_i pay10x150s26L216 pay10x150s26L219))) (by decide)
private theorem rawpay10x154s26Bill_26_154 : ∀ u : Fin 4, Calc.Quick.Verify 26 10 (154+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 26 (154+u.val)) ((fun s j => 180+(15*s+7*j)/10) 26 (154+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 26 10 154 4 4579 (by decide +kernel)
private theorem pay10x154s26Bill_26_154 : Window 26 26 10 154 157 4579 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x154s26Bill_26_154
private theorem rawpay10x154s26Bill_26_158 : ∀ u : Fin 4, Calc.Quick.Verify 26 10 (158+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 26 (158+u.val)) ((fun s j => 180+(15*s+7*j)/10) 26 (158+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 26 10 158 4 4579 (by decide +kernel)
private theorem pay10x154s26Bill_26_158 : Window 26 26 10 158 161 4579 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x154s26Bill_26_158
private theorem rawpay10x154s26Bill_26_162 : ∀ u : Fin 1, Calc.Quick.Verify 26 10 (162+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 26 (162+u.val)) ((fun s j => 180+(15*s+7*j)/10) 26 (162+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 26 10 162 1 4579 (by decide +kernel)
private theorem pay10x154s26Bill_26_162 : Window 26 26 10 162 162 4579 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x154s26Bill_26_162
private theorem rawpay10x154s26Bill_27_154 : ∀ u : Fin 4, Calc.Quick.Verify 27 10 (154+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 27 (154+u.val)) ((fun s j => 180+(15*s+7*j)/10) 27 (154+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 27 10 154 4 4579 (by decide +kernel)
private theorem pay10x154s26Bill_27_154 : Window 27 27 10 154 157 4579 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x154s26Bill_27_154
private theorem rawpay10x154s26Bill_27_158 : ∀ u : Fin 4, Calc.Quick.Verify 27 10 (158+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 27 (158+u.val)) ((fun s j => 180+(15*s+7*j)/10) 27 (158+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 27 10 158 4 4579 (by decide +kernel)
private theorem pay10x154s26Bill_27_158 : Window 27 27 10 158 161 4579 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x154s26Bill_27_158
private theorem rawpay10x154s26Bill_27_162 : ∀ u : Fin 1, Calc.Quick.Verify 27 10 (162+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 27 (162+u.val)) ((fun s j => 180+(15*s+7*j)/10) 27 (162+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 27 10 162 1 4579 (by decide +kernel)
private theorem pay10x154s26Bill_27_162 : Window 27 27 10 162 162 4579 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x154s26Bill_27_162
private theorem rawpay10x154s26Bill_28_154 : ∀ u : Fin 4, Calc.Quick.Verify 28 10 (154+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 28 (154+u.val)) ((fun s j => 180+(15*s+7*j)/10) 28 (154+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 28 10 154 4 4579 (by decide +kernel)
private theorem pay10x154s26Bill_28_154 : Window 28 28 10 154 157 4579 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x154s26Bill_28_154
private theorem rawpay10x154s26Bill_28_158 : ∀ u : Fin 4, Calc.Quick.Verify 28 10 (158+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 28 (158+u.val)) ((fun s j => 180+(15*s+7*j)/10) 28 (158+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 28 10 158 4 4579 (by decide +kernel)
private theorem pay10x154s26Bill_28_158 : Window 28 28 10 158 161 4579 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x154s26Bill_28_158
private theorem rawpay10x154s26Bill_28_162 : ∀ u : Fin 1, Calc.Quick.Verify 28 10 (162+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 28 (162+u.val)) ((fun s j => 180+(15*s+7*j)/10) 28 (162+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 28 10 162 1 4579 (by decide +kernel)
private theorem pay10x154s26Bill_28_162 : Window 28 28 10 162 162 4579 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x154s26Bill_28_162
private theorem rawpay10x154s26Bill_29_154 : ∀ u : Fin 4, Calc.Quick.Verify 29 10 (154+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 29 (154+u.val)) ((fun s j => 180+(15*s+7*j)/10) 29 (154+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 29 10 154 4 4579 (by decide +kernel)
private theorem pay10x154s26Bill_29_154 : Window 29 29 10 154 157 4579 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x154s26Bill_29_154
private theorem rawpay10x154s26Bill_29_158 : ∀ u : Fin 4, Calc.Quick.Verify 29 10 (158+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 29 (158+u.val)) ((fun s j => 180+(15*s+7*j)/10) 29 (158+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 29 10 158 4 4579 (by decide +kernel)
private theorem pay10x154s26Bill_29_158 : Window 29 29 10 158 161 4579 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x154s26Bill_29_158
private theorem rawpay10x154s26Bill_29_162 : ∀ u : Fin 1, Calc.Quick.Verify 29 10 (162+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 29 (162+u.val)) ((fun s j => 180+(15*s+7*j)/10) 29 (162+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 29 10 162 1 4579 (by decide +kernel)
private theorem pay10x154s26Bill_29_162 : Window 29 29 10 162 162 4579 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x154s26Bill_29_162
private theorem rawpay10x154s26Bill_30_154 : ∀ u : Fin 4, Calc.Quick.Verify 30 10 (154+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 30 (154+u.val)) ((fun s j => 180+(15*s+7*j)/10) 30 (154+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 30 10 154 4 4579 (by decide +kernel)
private theorem pay10x154s26Bill_30_154 : Window 30 30 10 154 157 4579 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x154s26Bill_30_154
private theorem rawpay10x154s26Bill_30_158 : ∀ u : Fin 4, Calc.Quick.Verify 30 10 (158+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 30 (158+u.val)) ((fun s j => 180+(15*s+7*j)/10) 30 (158+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 30 10 158 4 4579 (by decide +kernel)
private theorem pay10x154s26Bill_30_158 : Window 30 30 10 158 161 4579 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x154s26Bill_30_158
private theorem rawpay10x154s26Bill_30_162 : ∀ u : Fin 1, Calc.Quick.Verify 30 10 (162+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 30 (162+u.val)) ((fun s j => 180+(15*s+7*j)/10) 30 (162+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 30 10 162 1 4579 (by decide +kernel)
private theorem pay10x154s26Bill_30_162 : Window 30 30 10 162 162 4579 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x154s26Bill_30_162
private theorem rawpay10x154s26Bill_31_154 : ∀ u : Fin 4, Calc.Quick.Verify 31 10 (154+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 31 (154+u.val)) ((fun s j => 180+(15*s+7*j)/10) 31 (154+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 31 10 154 4 4579 (by decide +kernel)
private theorem pay10x154s26Bill_31_154 : Window 31 31 10 154 157 4579 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x154s26Bill_31_154
private theorem rawpay10x154s26Bill_31_158 : ∀ u : Fin 4, Calc.Quick.Verify 31 10 (158+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 31 (158+u.val)) ((fun s j => 180+(15*s+7*j)/10) 31 (158+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 31 10 158 4 4579 (by decide +kernel)
private theorem pay10x154s26Bill_31_158 : Window 31 31 10 158 161 4579 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x154s26Bill_31_158
private theorem rawpay10x154s26Bill_31_162 : ∀ u : Fin 1, Calc.Quick.Verify 31 10 (162+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 31 (162+u.val)) ((fun s j => 180+(15*s+7*j)/10) 31 (162+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 31 10 162 1 4579 (by decide +kernel)
private theorem pay10x154s26Bill_31_162 : Window 31 31 10 162 162 4579 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x154s26Bill_31_162
private theorem rawpay10x154s26Bill_32_154 : ∀ u : Fin 4, Calc.Quick.Verify 32 10 (154+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 32 (154+u.val)) ((fun s j => 180+(15*s+7*j)/10) 32 (154+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 32 10 154 4 4579 (by decide +kernel)
private theorem pay10x154s26Bill_32_154 : Window 32 32 10 154 157 4579 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x154s26Bill_32_154
private theorem rawpay10x154s26Bill_32_158 : ∀ u : Fin 4, Calc.Quick.Verify 32 10 (158+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 32 (158+u.val)) ((fun s j => 180+(15*s+7*j)/10) 32 (158+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 32 10 158 4 4579 (by decide +kernel)
private theorem pay10x154s26Bill_32_158 : Window 32 32 10 158 161 4579 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x154s26Bill_32_158
private theorem rawpay10x154s26Bill_32_162 : ∀ u : Fin 1, Calc.Quick.Verify 32 10 (162+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 32 (162+u.val)) ((fun s j => 180+(15*s+7*j)/10) 32 (162+u.val)) 4579 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 32 10 162 1 4579 (by decide +kernel)
private theorem pay10x154s26Bill_32_162 : Window 32 32 10 162 162 4579 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x154s26Bill_32_162
private theorem pay10x154s26Bill : Window 26 32 10 154 162 4579 :=
  (windowS (windowS (windowJ pay10x154s26Bill_26_154 (windowJ pay10x154s26Bill_26_158 pay10x154s26Bill_26_162)) (windowS (windowJ pay10x154s26Bill_27_154 (windowJ pay10x154s26Bill_27_158 pay10x154s26Bill_27_162)) (windowJ pay10x154s26Bill_28_154 (windowJ pay10x154s26Bill_28_158 pay10x154s26Bill_28_162)))) (windowS (windowS (windowJ pay10x154s26Bill_29_154 (windowJ pay10x154s26Bill_29_158 pay10x154s26Bill_29_162)) (windowJ pay10x154s26Bill_30_154 (windowJ pay10x154s26Bill_30_158 pay10x154s26Bill_30_162))) (windowS (windowJ pay10x154s26Bill_31_154 (windowJ pay10x154s26Bill_31_158 pay10x154s26Bill_31_162)) (windowJ pay10x154s26Bill_32_154 (windowJ pay10x154s26Bill_32_158 pay10x154s26Bill_32_162)))))
private theorem coeffpay10x154s26L158 : Dual 26 154 10 4579 158 190 162 215318 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x154s26L158 : Against 26 154 10 4579 162 158 190 70 :=
  single_box (by decide) coeffpay10x154s26L158
private theorem coeffpay10x154s26L191 : Dual 26 154 10 4579 191 207 162 215318 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x154s26L191 : Against 26 154 10 4579 162 191 207 70 :=
  single_box (by decide) coeffpay10x154s26L191
private theorem coeffpay10x154s26L208 : Dual 26 154 10 4579 208 216 162 215318 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x154s26L208 : Against 26 154 10 4579 162 208 216 70 :=
  single_box (by decide) coeffpay10x154s26L208
private theorem coeffpay10x154s26L217 : Dual 26 154 10 4579 217 221 162 215318 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x154s26L217 : Against 26 154 10 4579 162 217 221 70 :=
  single_box (by decide) coeffpay10x154s26L217
private theorem coeffpay10x154s26L222 : Dual 26 154 10 4579 222 225 162 215318 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x154s26L222 : Against 26 154 10 4579 162 222 225 70 :=
  single_box (by decide) coeffpay10x154s26L222
private theorem coeffpay10x154s26L226 : Dual 26 154 10 4579 226 229 162 215318 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x154s26L226 : Against 26 154 10 4579 162 226 229 70 :=
  single_box (by decide) coeffpay10x154s26L226
private theorem coeffpay10x154s26L230 : Dual 26 154 10 4579 230 234 162 215318 24 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x154s26L230 : Against 26 154 10 4579 162 230 234 70 :=
  single_box (by decide) coeffpay10x154s26L230
private theorem coeffpay10x154s26L235 : Dual 26 154 10 4579 235 236 162 215318 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x154s26L235 : Against 26 154 10 4579 162 235 236 70 :=
  single_box (by decide) coeffpay10x154s26L235
private theorem pay10x154s26 : Done 26 32 10 154 162 70 :=
  through (d:=74) pay10x154s26Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay10x154s26L158 pay10x154s26L191) (glue_i pay10x154s26L208 pay10x154s26L217)) (glue_i (glue_i pay10x154s26L222 pay10x154s26L226) (glue_i pay10x154s26L230 pay10x154s26L235))) (by decide)
private theorem rawpay10x163s26Bill_26_163 : ∀ u : Fin 4, Calc.Quick.Verify 26 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (163+u.val)) 4511 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 163 4 4511 (by decide +kernel)
private theorem pay10x163s26Bill_26_163 : Window 26 26 10 163 166 4511 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s26Bill_26_163
private theorem rawpay10x163s26Bill_26_167 : ∀ u : Fin 4, Calc.Quick.Verify 26 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (167+u.val)) 4511 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 167 4 4511 (by decide +kernel)
private theorem pay10x163s26Bill_26_167 : Window 26 26 10 167 170 4511 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s26Bill_26_167
private theorem rawpay10x163s26Bill_26_171 : ∀ u : Fin 1, Calc.Quick.Verify 26 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 26 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 26 (171+u.val)) 4511 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 26 10 171 1 4511 (by decide +kernel)
private theorem pay10x163s26Bill_26_171 : Window 26 26 10 171 171 4511 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s26Bill_26_171
private theorem rawpay10x163s26Bill_27_163 : ∀ u : Fin 4, Calc.Quick.Verify 27 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (163+u.val)) 4511 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 163 4 4511 (by decide +kernel)
private theorem pay10x163s26Bill_27_163 : Window 27 27 10 163 166 4511 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s26Bill_27_163
private theorem rawpay10x163s26Bill_27_167 : ∀ u : Fin 4, Calc.Quick.Verify 27 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (167+u.val)) 4511 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 167 4 4511 (by decide +kernel)
private theorem pay10x163s26Bill_27_167 : Window 27 27 10 167 170 4511 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s26Bill_27_167
private theorem rawpay10x163s26Bill_27_171 : ∀ u : Fin 1, Calc.Quick.Verify 27 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 27 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 27 (171+u.val)) 4511 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 27 10 171 1 4511 (by decide +kernel)
private theorem pay10x163s26Bill_27_171 : Window 27 27 10 171 171 4511 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s26Bill_27_171
private theorem rawpay10x163s26Bill_28_163 : ∀ u : Fin 4, Calc.Quick.Verify 28 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (163+u.val)) 4511 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 163 4 4511 (by decide +kernel)
private theorem pay10x163s26Bill_28_163 : Window 28 28 10 163 166 4511 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s26Bill_28_163
private theorem rawpay10x163s26Bill_28_167 : ∀ u : Fin 4, Calc.Quick.Verify 28 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (167+u.val)) 4511 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 167 4 4511 (by decide +kernel)
private theorem pay10x163s26Bill_28_167 : Window 28 28 10 167 170 4511 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s26Bill_28_167
private theorem rawpay10x163s26Bill_28_171 : ∀ u : Fin 1, Calc.Quick.Verify 28 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 28 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 28 (171+u.val)) 4511 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 28 10 171 1 4511 (by decide +kernel)
private theorem pay10x163s26Bill_28_171 : Window 28 28 10 171 171 4511 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s26Bill_28_171
private theorem rawpay10x163s26Bill_29_163 : ∀ u : Fin 4, Calc.Quick.Verify 29 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (163+u.val)) 4511 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 163 4 4511 (by decide +kernel)
private theorem pay10x163s26Bill_29_163 : Window 29 29 10 163 166 4511 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s26Bill_29_163
private theorem rawpay10x163s26Bill_29_167 : ∀ u : Fin 4, Calc.Quick.Verify 29 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (167+u.val)) 4511 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 167 4 4511 (by decide +kernel)
private theorem pay10x163s26Bill_29_167 : Window 29 29 10 167 170 4511 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s26Bill_29_167
private theorem rawpay10x163s26Bill_29_171 : ∀ u : Fin 1, Calc.Quick.Verify 29 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 29 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 29 (171+u.val)) 4511 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 29 10 171 1 4511 (by decide +kernel)
private theorem pay10x163s26Bill_29_171 : Window 29 29 10 171 171 4511 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s26Bill_29_171
private theorem rawpay10x163s26Bill_30_163 : ∀ u : Fin 4, Calc.Quick.Verify 30 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (163+u.val)) 4511 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 163 4 4511 (by decide +kernel)
private theorem pay10x163s26Bill_30_163 : Window 30 30 10 163 166 4511 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s26Bill_30_163
private theorem rawpay10x163s26Bill_30_167 : ∀ u : Fin 4, Calc.Quick.Verify 30 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (167+u.val)) 4511 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 167 4 4511 (by decide +kernel)
private theorem pay10x163s26Bill_30_167 : Window 30 30 10 167 170 4511 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s26Bill_30_167
private theorem rawpay10x163s26Bill_30_171 : ∀ u : Fin 1, Calc.Quick.Verify 30 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 30 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 30 (171+u.val)) 4511 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 30 10 171 1 4511 (by decide +kernel)
private theorem pay10x163s26Bill_30_171 : Window 30 30 10 171 171 4511 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s26Bill_30_171
private theorem rawpay10x163s26Bill_31_163 : ∀ u : Fin 4, Calc.Quick.Verify 31 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (163+u.val)) 4511 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 163 4 4511 (by decide +kernel)
private theorem pay10x163s26Bill_31_163 : Window 31 31 10 163 166 4511 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s26Bill_31_163
private theorem rawpay10x163s26Bill_31_167 : ∀ u : Fin 4, Calc.Quick.Verify 31 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (167+u.val)) 4511 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 167 4 4511 (by decide +kernel)
private theorem pay10x163s26Bill_31_167 : Window 31 31 10 167 170 4511 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s26Bill_31_167
private theorem rawpay10x163s26Bill_31_171 : ∀ u : Fin 1, Calc.Quick.Verify 31 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 31 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 31 (171+u.val)) 4511 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 31 10 171 1 4511 (by decide +kernel)
private theorem pay10x163s26Bill_31_171 : Window 31 31 10 171 171 4511 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s26Bill_31_171
private theorem rawpay10x163s26Bill_32_163 : ∀ u : Fin 4, Calc.Quick.Verify 32 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (163+u.val)) 4511 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 163 4 4511 (by decide +kernel)
private theorem pay10x163s26Bill_32_163 : Window 32 32 10 163 166 4511 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s26Bill_32_163
private theorem rawpay10x163s26Bill_32_167 : ∀ u : Fin 4, Calc.Quick.Verify 32 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (167+u.val)) 4511 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 167 4 4511 (by decide +kernel)
private theorem pay10x163s26Bill_32_167 : Window 32 32 10 167 170 4511 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s26Bill_32_167
private theorem rawpay10x163s26Bill_32_171 : ∀ u : Fin 1, Calc.Quick.Verify 32 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 32 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 32 (171+u.val)) 4511 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 32 10 171 1 4511 (by decide +kernel)
private theorem pay10x163s26Bill_32_171 : Window 32 32 10 171 171 4511 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s26Bill_32_171
private theorem pay10x163s26Bill : Window 26 32 10 163 171 4511 :=
  (windowS (windowS (windowJ pay10x163s26Bill_26_163 (windowJ pay10x163s26Bill_26_167 pay10x163s26Bill_26_171)) (windowS (windowJ pay10x163s26Bill_27_163 (windowJ pay10x163s26Bill_27_167 pay10x163s26Bill_27_171)) (windowJ pay10x163s26Bill_28_163 (windowJ pay10x163s26Bill_28_167 pay10x163s26Bill_28_171)))) (windowS (windowS (windowJ pay10x163s26Bill_29_163 (windowJ pay10x163s26Bill_29_167 pay10x163s26Bill_29_171)) (windowJ pay10x163s26Bill_30_163 (windowJ pay10x163s26Bill_30_167 pay10x163s26Bill_30_171))) (windowS (windowJ pay10x163s26Bill_31_163 (windowJ pay10x163s26Bill_31_167 pay10x163s26Bill_31_171)) (windowJ pay10x163s26Bill_32_163 (windowJ pay10x163s26Bill_32_167 pay10x163s26Bill_32_171)))))
private theorem coeffpay10x163s26L167 : Dual 26 163 10 4511 167 198 171 261664 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x163s26L167 : Against 26 163 10 4511 171 167 198 70 :=
  single_box (by decide) coeffpay10x163s26L167
private theorem coeffpay10x163s26L199 : Dual 26 163 10 4511 199 213 171 261664 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x163s26L199 : Against 26 163 10 4511 171 199 213 70 :=
  single_box (by decide) coeffpay10x163s26L199
private theorem coeffpay10x163s26L214 : Dual 26 163 10 4511 214 221 171 261664 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x163s26L214 : Against 26 163 10 4511 171 214 221 70 :=
  single_box (by decide) coeffpay10x163s26L214
private theorem coeffpay10x163s26L222 : Dual 26 163 10 4511 222 227 171 261664 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x163s26L222 : Against 26 163 10 4511 171 222 227 70 :=
  single_box (by decide) coeffpay10x163s26L222
private theorem coeffpay10x163s26L228 : Dual 26 163 10 4511 228 232 171 261664 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x163s26L228 : Against 26 163 10 4511 171 228 232 70 :=
  single_box (by decide) coeffpay10x163s26L228
private theorem coeffpay10x163s26L233 : Dual 26 163 10 4511 233 238 171 261664 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x163s26L233 : Against 26 163 10 4511 171 233 238 70 :=
  single_box (by decide) coeffpay10x163s26L233
private theorem pay10x163s26 : Done 26 32 10 163 171 70 :=
  through (d:=67) pay10x163s26Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x163s26L167 (glue_i pay10x163s26L199 pay10x163s26L214)) (glue_i pay10x163s26L222 (glue_i pay10x163s26L228 pay10x163s26L233))) (by decide)
private theorem coeffpay10x172s26L176 : Dual 26 172 10 4457 176 205 180 318556 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x172s26L176 : Against 26 172 10 4457 180 176 205 70 :=
  single_box (by decide) coeffpay10x172s26L176
private theorem coeffpay10x172s26L206 : Dual 26 172 10 4457 206 218 180 318556 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x172s26L206 : Against 26 172 10 4457 180 206 218 70 :=
  single_box (by decide) coeffpay10x172s26L206
private theorem coeffpay10x172s26L219 : Dual 26 172 10 4457 219 226 180 318556 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x172s26L219 : Against 26 172 10 4457 180 219 226 70 :=
  single_box (by decide) coeffpay10x172s26L219
private theorem coeffpay10x172s26L227 : Dual 26 172 10 4457 227 231 180 318556 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x172s26L227 : Against 26 172 10 4457 180 227 231 70 :=
  single_box (by decide) coeffpay10x172s26L227
private theorem coeffpay10x172s26L232 : Dual 26 172 10 4457 232 236 180 318556 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x172s26L232 : Against 26 172 10 4457 180 232 236 70 :=
  single_box (by decide) coeffpay10x172s26L232
private theorem coeffpay10x172s26L237 : Dual 26 172 10 4457 237 241 180 318556 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x172s26L237 : Against 26 172 10 4457 180 237 241 70 :=
  single_box (by decide) coeffpay10x172s26L237
private theorem pay10x172s26 : Done 26 32 10 172 180 70 :=
  through (d:=61) wBackIIIb2 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x172s26L176 (glue_i pay10x172s26L206 pay10x172s26L219)) (glue_i pay10x172s26L227 (glue_i pay10x172s26L232 pay10x172s26L237))) (by decide)
private theorem coeffpay10x181s26L185 : Dual 26 181 10 4457 185 211 181 388525 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x181s26L185 : Against 26 181 10 4457 181 185 211 70 :=
  single_box (by decide) coeffpay10x181s26L185
private theorem coeffpay10x181s26L212 : Dual 26 181 10 4457 212 223 181 388525 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x181s26L212 : Against 26 181 10 4457 181 212 223 70 :=
  single_box (by decide) coeffpay10x181s26L212
private theorem coeffpay10x181s26L224 : Dual 26 181 10 4457 224 230 181 388525 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x181s26L224 : Against 26 181 10 4457 181 224 230 70 :=
  single_box (by decide) coeffpay10x181s26L224
private theorem coeffpay10x181s26L231 : Dual 26 181 10 4457 231 236 181 388525 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x181s26L231 : Against 26 181 10 4457 181 231 236 70 :=
  single_box (by decide) coeffpay10x181s26L231
private theorem coeffpay10x181s26L237 : Dual 26 181 10 4457 237 242 181 388525 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x181s26L237 : Against 26 181 10 4457 181 237 242 70 :=
  single_box (by decide) coeffpay10x181s26L237
private theorem pay10x181s26 : Done 26 32 10 181 181 70 :=
  through (d:=61) wBackIIIb2 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x181s26L185 pay10x181s26L212) (glue_i pay10x181s26L224 (glue_i pay10x181s26L231 pay10x181s26L237))) (by decide)
theorem paid10from26 : Done 26 32 10 138 181 70 :=
  (glue_j (glue_j pay10x138s26 (glue_j pay10x147s26 pay10x150s26)) (glue_j (glue_j pay10x154s26 pay10x163s26) (glue_j pay10x172s26 pay10x181s26)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
