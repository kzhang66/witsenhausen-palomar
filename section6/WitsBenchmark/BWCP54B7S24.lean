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
private theorem coeffpay7x138s24L142 : Dual 24 138 7 4789 142 169 146 76949 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s24L142 : Against 24 138 7 4789 146 142 169 70 :=
  single_box (by decide) coeffpay7x138s24L142
private theorem coeffpay7x138s24L170 : Dual 24 138 7 4789 170 186 146 76949 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s24L170 : Against 24 138 7 4789 146 170 186 70 :=
  single_box (by decide) coeffpay7x138s24L170
private theorem coeffpay7x138s24L187 : Dual 24 138 7 4789 187 195 146 76949 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s24L187 : Against 24 138 7 4789 146 187 195 70 :=
  single_box (by decide) coeffpay7x138s24L187
private theorem pay7x138s24 : Done 24 31 7 138 146 70 :=
  through (d:=49) wBackIIb3 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay7x138s24L142 (glue_i pay7x138s24L170 pay7x138s24L187)) (by decide)
private theorem coeffpay7x147s24L151 : Dual 24 147 7 4789 151 177 149 92921 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s24L151 : Against 24 147 7 4789 149 151 177 70 :=
  single_box (by decide) coeffpay7x147s24L151
private theorem coeffpay7x147s24L178 : Dual 24 147 7 4789 178 192 149 92921 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s24L178 : Against 24 147 7 4789 149 178 192 70 :=
  single_box (by decide) coeffpay7x147s24L178
private theorem coeffpay7x147s24L193 : Dual 24 147 7 4789 193 199 149 92921 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s24L193 : Against 24 147 7 4789 149 193 199 70 :=
  single_box (by decide) coeffpay7x147s24L193
private theorem coeffpay7x147s24L200 : Dual 24 147 7 4789 200 203 149 92921 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s24L200 : Against 24 147 7 4789 149 200 203 70 :=
  single_box (by decide) coeffpay7x147s24L200
private theorem coeffpay7x147s24L204 : Dual 24 147 7 4789 204 205 149 92921 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s24L204 : Against 24 147 7 4789 149 204 205 70 :=
  single_box (by decide) coeffpay7x147s24L204
private theorem coeffpay7x147s24L206 : Dual 24 147 7 4789 206 206 149 92921 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s24L206 : Against 24 147 7 4789 149 206 206 70 :=
  single_box (by decide) coeffpay7x147s24L206
private theorem pay7x147s24 : Done 24 31 7 147 149 70 :=
  through (d:=57) wBackIIb3 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x147s24L151 (glue_i pay7x147s24L178 pay7x147s24L193)) (glue_i pay7x147s24L200 (glue_i pay7x147s24L204 pay7x147s24L206))) (by decide)
private theorem rawpay7x150s24Bill_24_150 : ∀ u : Fin 4, Calc.Quick.Verify 24 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 24 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 24 (150+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 24 7 150 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_24_150 : Window 24 24 7 150 153 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_24_150
private theorem rawpay7x150s24Bill_24_154 : ∀ u : Fin 4, Calc.Quick.Verify 24 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 24 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 24 (154+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 24 7 154 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_24_154 : Window 24 24 7 154 157 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_24_154
private theorem rawpay7x150s24Bill_24_158 : ∀ u : Fin 1, Calc.Quick.Verify 24 7 (158+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 24 (158+u.val)) ((fun s j => 170+(15*s+7*j)/10) 24 (158+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 24 7 158 1 4576 (by decide +kernel)
private theorem pay7x150s24Bill_24_158 : Window 24 24 7 158 158 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_24_158
private theorem rawpay7x150s24Bill_25_150 : ∀ u : Fin 4, Calc.Quick.Verify 25 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 25 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 25 (150+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 25 7 150 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_25_150 : Window 25 25 7 150 153 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_25_150
private theorem rawpay7x150s24Bill_25_154 : ∀ u : Fin 4, Calc.Quick.Verify 25 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 25 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 25 (154+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 25 7 154 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_25_154 : Window 25 25 7 154 157 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_25_154
private theorem rawpay7x150s24Bill_25_158 : ∀ u : Fin 1, Calc.Quick.Verify 25 7 (158+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 25 (158+u.val)) ((fun s j => 170+(15*s+7*j)/10) 25 (158+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 25 7 158 1 4576 (by decide +kernel)
private theorem pay7x150s24Bill_25_158 : Window 25 25 7 158 158 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_25_158
private theorem rawpay7x150s24Bill_26_150 : ∀ u : Fin 4, Calc.Quick.Verify 26 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 26 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 26 (150+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 26 7 150 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_26_150 : Window 26 26 7 150 153 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_26_150
private theorem rawpay7x150s24Bill_26_154 : ∀ u : Fin 4, Calc.Quick.Verify 26 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 26 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 26 (154+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 26 7 154 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_26_154 : Window 26 26 7 154 157 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_26_154
private theorem rawpay7x150s24Bill_26_158 : ∀ u : Fin 1, Calc.Quick.Verify 26 7 (158+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 26 (158+u.val)) ((fun s j => 170+(15*s+7*j)/10) 26 (158+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 26 7 158 1 4576 (by decide +kernel)
private theorem pay7x150s24Bill_26_158 : Window 26 26 7 158 158 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_26_158
private theorem rawpay7x150s24Bill_27_150 : ∀ u : Fin 4, Calc.Quick.Verify 27 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 27 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 27 (150+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 27 7 150 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_27_150 : Window 27 27 7 150 153 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_27_150
private theorem rawpay7x150s24Bill_27_154 : ∀ u : Fin 4, Calc.Quick.Verify 27 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 27 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 27 (154+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 27 7 154 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_27_154 : Window 27 27 7 154 157 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_27_154
private theorem rawpay7x150s24Bill_27_158 : ∀ u : Fin 1, Calc.Quick.Verify 27 7 (158+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 27 (158+u.val)) ((fun s j => 170+(15*s+7*j)/10) 27 (158+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 27 7 158 1 4576 (by decide +kernel)
private theorem pay7x150s24Bill_27_158 : Window 27 27 7 158 158 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_27_158
private theorem rawpay7x150s24Bill_28_150 : ∀ u : Fin 4, Calc.Quick.Verify 28 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 28 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 28 (150+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 28 7 150 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_28_150 : Window 28 28 7 150 153 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_28_150
private theorem rawpay7x150s24Bill_28_154 : ∀ u : Fin 4, Calc.Quick.Verify 28 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 28 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 28 (154+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 28 7 154 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_28_154 : Window 28 28 7 154 157 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_28_154
private theorem rawpay7x150s24Bill_28_158 : ∀ u : Fin 1, Calc.Quick.Verify 28 7 (158+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 28 (158+u.val)) ((fun s j => 170+(15*s+7*j)/10) 28 (158+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 28 7 158 1 4576 (by decide +kernel)
private theorem pay7x150s24Bill_28_158 : Window 28 28 7 158 158 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_28_158
private theorem rawpay7x150s24Bill_29_150 : ∀ u : Fin 4, Calc.Quick.Verify 29 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 29 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 29 (150+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 29 7 150 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_29_150 : Window 29 29 7 150 153 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_29_150
private theorem rawpay7x150s24Bill_29_154 : ∀ u : Fin 4, Calc.Quick.Verify 29 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 29 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 29 (154+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 29 7 154 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_29_154 : Window 29 29 7 154 157 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_29_154
private theorem rawpay7x150s24Bill_29_158 : ∀ u : Fin 1, Calc.Quick.Verify 29 7 (158+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 29 (158+u.val)) ((fun s j => 170+(15*s+7*j)/10) 29 (158+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 29 7 158 1 4576 (by decide +kernel)
private theorem pay7x150s24Bill_29_158 : Window 29 29 7 158 158 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_29_158
private theorem rawpay7x150s24Bill_30_150 : ∀ u : Fin 4, Calc.Quick.Verify 30 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 30 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 30 (150+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 30 7 150 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_30_150 : Window 30 30 7 150 153 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_30_150
private theorem rawpay7x150s24Bill_30_154 : ∀ u : Fin 4, Calc.Quick.Verify 30 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 30 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 30 (154+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 30 7 154 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_30_154 : Window 30 30 7 154 157 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_30_154
private theorem rawpay7x150s24Bill_30_158 : ∀ u : Fin 1, Calc.Quick.Verify 30 7 (158+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 30 (158+u.val)) ((fun s j => 170+(15*s+7*j)/10) 30 (158+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 30 7 158 1 4576 (by decide +kernel)
private theorem pay7x150s24Bill_30_158 : Window 30 30 7 158 158 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_30_158
private theorem rawpay7x150s24Bill_31_150 : ∀ u : Fin 4, Calc.Quick.Verify 31 7 (150+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 31 (150+u.val)) ((fun s j => 170+(15*s+7*j)/10) 31 (150+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 31 7 150 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_31_150 : Window 31 31 7 150 153 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_31_150
private theorem rawpay7x150s24Bill_31_154 : ∀ u : Fin 4, Calc.Quick.Verify 31 7 (154+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 31 (154+u.val)) ((fun s j => 170+(15*s+7*j)/10) 31 (154+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 31 7 154 4 4576 (by decide +kernel)
private theorem pay7x150s24Bill_31_154 : Window 31 31 7 154 157 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_31_154
private theorem rawpay7x150s24Bill_31_158 : ∀ u : Fin 1, Calc.Quick.Verify 31 7 (158+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 31 (158+u.val)) ((fun s j => 170+(15*s+7*j)/10) 31 (158+u.val)) 4576 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 31 7 158 1 4576 (by decide +kernel)
private theorem pay7x150s24Bill_31_158 : Window 31 31 7 158 158 4576 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x150s24Bill_31_158
private theorem pay7x150s24Bill : Window 24 31 7 150 158 4576 :=
  (windowS (windowS (windowS (windowJ pay7x150s24Bill_24_150 (windowJ pay7x150s24Bill_24_154 pay7x150s24Bill_24_158)) (windowJ pay7x150s24Bill_25_150 (windowJ pay7x150s24Bill_25_154 pay7x150s24Bill_25_158))) (windowS (windowJ pay7x150s24Bill_26_150 (windowJ pay7x150s24Bill_26_154 pay7x150s24Bill_26_158)) (windowJ pay7x150s24Bill_27_150 (windowJ pay7x150s24Bill_27_154 pay7x150s24Bill_27_158)))) (windowS (windowS (windowJ pay7x150s24Bill_28_150 (windowJ pay7x150s24Bill_28_154 pay7x150s24Bill_28_158)) (windowJ pay7x150s24Bill_29_150 (windowJ pay7x150s24Bill_29_154 pay7x150s24Bill_29_158))) (windowS (windowJ pay7x150s24Bill_30_150 (windowJ pay7x150s24Bill_30_154 pay7x150s24Bill_30_158)) (windowJ pay7x150s24Bill_31_150 (windowJ pay7x150s24Bill_31_154 pay7x150s24Bill_31_158)))))
private theorem coeffpay7x150s24L154 : Dual 24 150 7 4576 154 183 158 98985 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s24L154 : Against 24 150 7 4576 158 154 183 70 :=
  single_box (by decide) coeffpay7x150s24L154
private theorem coeffpay7x150s24L184 : Dual 24 150 7 4576 184 199 158 98985 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s24L184 : Against 24 150 7 4576 158 184 199 70 :=
  single_box (by decide) coeffpay7x150s24L184
private theorem coeffpay7x150s24L200 : Dual 24 150 7 4576 200 208 158 98985 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s24L200 : Against 24 150 7 4576 158 200 208 70 :=
  single_box (by decide) coeffpay7x150s24L200
private theorem coeffpay7x150s24L209 : Dual 24 150 7 4576 209 213 158 98985 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s24L209 : Against 24 150 7 4576 158 209 213 70 :=
  single_box (by decide) coeffpay7x150s24L209
private theorem coeffpay7x150s24L214 : Dual 24 150 7 4576 214 217 158 98985 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s24L214 : Against 24 150 7 4576 158 214 217 70 :=
  single_box (by decide) coeffpay7x150s24L214
private theorem coeffpay7x150s24L218 : Dual 24 150 7 4576 218 220 158 98985 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s24L218 : Against 24 150 7 4576 158 218 220 70 :=
  single_box (by decide) coeffpay7x150s24L218
private theorem coeffpay7x150s24L221 : Dual 24 150 7 4576 221 223 158 98985 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s24L221 : Against 24 150 7 4576 158 221 223 70 :=
  single_box (by decide) coeffpay7x150s24L221
private theorem coeffpay7x150s24L224 : Dual 24 150 7 4576 224 227 158 98985 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s24L224 : Against 24 150 7 4576 158 224 227 70 :=
  single_box (by decide) coeffpay7x150s24L224
private theorem coeffpay7x150s24L228 : Dual 24 150 7 4576 228 232 158 98985 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x150s24L228 : Against 24 150 7 4576 158 228 232 70 :=
  single_box (by decide) coeffpay7x150s24L228
private theorem pay7x150s24 : Done 24 31 7 150 158 70 :=
  through (d:=74) pay7x150s24Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay7x150s24L154 pay7x150s24L184) (glue_i pay7x150s24L200 pay7x150s24L209)) (glue_i (glue_i pay7x150s24L214 pay7x150s24L218) (glue_i pay7x150s24L221 (glue_i pay7x150s24L224 pay7x150s24L228)))) (by decide)
private theorem rawpay7x159s24Bill_24_159 : ∀ u : Fin 4, Calc.Quick.Verify 24 7 (159+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (159+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (159+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 159 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_24_159 : Window 24 24 7 159 162 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_24_159
private theorem rawpay7x159s24Bill_24_163 : ∀ u : Fin 4, Calc.Quick.Verify 24 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (163+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 163 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_24_163 : Window 24 24 7 163 166 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_24_163
private theorem rawpay7x159s24Bill_24_167 : ∀ u : Fin 1, Calc.Quick.Verify 24 7 (167+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (167+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (167+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 167 1 4516 (by decide +kernel)
private theorem pay7x159s24Bill_24_167 : Window 24 24 7 167 167 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_24_167
private theorem rawpay7x159s24Bill_25_159 : ∀ u : Fin 4, Calc.Quick.Verify 25 7 (159+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (159+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (159+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 159 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_25_159 : Window 25 25 7 159 162 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_25_159
private theorem rawpay7x159s24Bill_25_163 : ∀ u : Fin 4, Calc.Quick.Verify 25 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (163+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 163 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_25_163 : Window 25 25 7 163 166 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_25_163
private theorem rawpay7x159s24Bill_25_167 : ∀ u : Fin 1, Calc.Quick.Verify 25 7 (167+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (167+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (167+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 167 1 4516 (by decide +kernel)
private theorem pay7x159s24Bill_25_167 : Window 25 25 7 167 167 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_25_167
private theorem rawpay7x159s24Bill_26_159 : ∀ u : Fin 4, Calc.Quick.Verify 26 7 (159+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (159+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (159+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 159 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_26_159 : Window 26 26 7 159 162 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_26_159
private theorem rawpay7x159s24Bill_26_163 : ∀ u : Fin 4, Calc.Quick.Verify 26 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (163+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 163 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_26_163 : Window 26 26 7 163 166 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_26_163
private theorem rawpay7x159s24Bill_26_167 : ∀ u : Fin 1, Calc.Quick.Verify 26 7 (167+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (167+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (167+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 167 1 4516 (by decide +kernel)
private theorem pay7x159s24Bill_26_167 : Window 26 26 7 167 167 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_26_167
private theorem rawpay7x159s24Bill_27_159 : ∀ u : Fin 4, Calc.Quick.Verify 27 7 (159+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (159+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (159+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 159 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_27_159 : Window 27 27 7 159 162 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_27_159
private theorem rawpay7x159s24Bill_27_163 : ∀ u : Fin 4, Calc.Quick.Verify 27 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (163+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 163 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_27_163 : Window 27 27 7 163 166 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_27_163
private theorem rawpay7x159s24Bill_27_167 : ∀ u : Fin 1, Calc.Quick.Verify 27 7 (167+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (167+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (167+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 167 1 4516 (by decide +kernel)
private theorem pay7x159s24Bill_27_167 : Window 27 27 7 167 167 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_27_167
private theorem rawpay7x159s24Bill_28_159 : ∀ u : Fin 4, Calc.Quick.Verify 28 7 (159+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (159+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (159+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 159 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_28_159 : Window 28 28 7 159 162 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_28_159
private theorem rawpay7x159s24Bill_28_163 : ∀ u : Fin 4, Calc.Quick.Verify 28 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (163+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 163 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_28_163 : Window 28 28 7 163 166 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_28_163
private theorem rawpay7x159s24Bill_28_167 : ∀ u : Fin 1, Calc.Quick.Verify 28 7 (167+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (167+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (167+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 167 1 4516 (by decide +kernel)
private theorem pay7x159s24Bill_28_167 : Window 28 28 7 167 167 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_28_167
private theorem rawpay7x159s24Bill_29_159 : ∀ u : Fin 4, Calc.Quick.Verify 29 7 (159+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (159+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (159+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 159 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_29_159 : Window 29 29 7 159 162 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_29_159
private theorem rawpay7x159s24Bill_29_163 : ∀ u : Fin 4, Calc.Quick.Verify 29 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (163+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 163 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_29_163 : Window 29 29 7 163 166 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_29_163
private theorem rawpay7x159s24Bill_29_167 : ∀ u : Fin 1, Calc.Quick.Verify 29 7 (167+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (167+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (167+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 167 1 4516 (by decide +kernel)
private theorem pay7x159s24Bill_29_167 : Window 29 29 7 167 167 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_29_167
private theorem rawpay7x159s24Bill_30_159 : ∀ u : Fin 4, Calc.Quick.Verify 30 7 (159+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (159+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (159+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 159 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_30_159 : Window 30 30 7 159 162 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_30_159
private theorem rawpay7x159s24Bill_30_163 : ∀ u : Fin 4, Calc.Quick.Verify 30 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (163+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 163 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_30_163 : Window 30 30 7 163 166 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_30_163
private theorem rawpay7x159s24Bill_30_167 : ∀ u : Fin 1, Calc.Quick.Verify 30 7 (167+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (167+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (167+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 167 1 4516 (by decide +kernel)
private theorem pay7x159s24Bill_30_167 : Window 30 30 7 167 167 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_30_167
private theorem rawpay7x159s24Bill_31_159 : ∀ u : Fin 4, Calc.Quick.Verify 31 7 (159+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (159+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (159+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 159 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_31_159 : Window 31 31 7 159 162 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_31_159
private theorem rawpay7x159s24Bill_31_163 : ∀ u : Fin 4, Calc.Quick.Verify 31 7 (163+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (163+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (163+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 163 4 4516 (by decide +kernel)
private theorem pay7x159s24Bill_31_163 : Window 31 31 7 163 166 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_31_163
private theorem rawpay7x159s24Bill_31_167 : ∀ u : Fin 1, Calc.Quick.Verify 31 7 (167+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (167+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (167+u.val)) 4516 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 167 1 4516 (by decide +kernel)
private theorem pay7x159s24Bill_31_167 : Window 31 31 7 167 167 4516 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x159s24Bill_31_167
private theorem pay7x159s24Bill : Window 24 31 7 159 167 4516 :=
  (windowS (windowS (windowS (windowJ pay7x159s24Bill_24_159 (windowJ pay7x159s24Bill_24_163 pay7x159s24Bill_24_167)) (windowJ pay7x159s24Bill_25_159 (windowJ pay7x159s24Bill_25_163 pay7x159s24Bill_25_167))) (windowS (windowJ pay7x159s24Bill_26_159 (windowJ pay7x159s24Bill_26_163 pay7x159s24Bill_26_167)) (windowJ pay7x159s24Bill_27_159 (windowJ pay7x159s24Bill_27_163 pay7x159s24Bill_27_167)))) (windowS (windowS (windowJ pay7x159s24Bill_28_159 (windowJ pay7x159s24Bill_28_163 pay7x159s24Bill_28_167)) (windowJ pay7x159s24Bill_29_159 (windowJ pay7x159s24Bill_29_163 pay7x159s24Bill_29_167))) (windowS (windowJ pay7x159s24Bill_30_159 (windowJ pay7x159s24Bill_30_163 pay7x159s24Bill_30_167)) (windowJ pay7x159s24Bill_31_159 (windowJ pay7x159s24Bill_31_163 pay7x159s24Bill_31_167)))))
private theorem coeffpay7x159s24L163 : Dual 24 159 7 4516 163 191 167 119783 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s24L163 : Against 24 159 7 4516 167 163 191 70 :=
  single_box (by decide) coeffpay7x159s24L163
private theorem coeffpay7x159s24L192 : Dual 24 159 7 4516 192 206 167 119783 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s24L192 : Against 24 159 7 4516 167 192 206 70 :=
  single_box (by decide) coeffpay7x159s24L192
private theorem coeffpay7x159s24L207 : Dual 24 159 7 4516 207 213 167 119783 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s24L207 : Against 24 159 7 4516 167 207 213 70 :=
  single_box (by decide) coeffpay7x159s24L207
private theorem coeffpay7x159s24L214 : Dual 24 159 7 4516 214 218 167 119783 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s24L214 : Against 24 159 7 4516 167 214 218 70 :=
  single_box (by decide) coeffpay7x159s24L214
private theorem coeffpay7x159s24L219 : Dual 24 159 7 4516 219 222 167 119783 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s24L219 : Against 24 159 7 4516 167 219 222 70 :=
  single_box (by decide) coeffpay7x159s24L219
private theorem coeffpay7x159s24L223 : Dual 24 159 7 4516 223 225 167 119783 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s24L223 : Against 24 159 7 4516 167 223 225 70 :=
  single_box (by decide) coeffpay7x159s24L223
private theorem coeffpay7x159s24L226 : Dual 24 159 7 4516 226 229 167 119783 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s24L226 : Against 24 159 7 4516 167 226 229 70 :=
  single_box (by decide) coeffpay7x159s24L226
private theorem coeffpay7x159s24L230 : Dual 24 159 7 4516 230 235 167 119783 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x159s24L230 : Against 24 159 7 4516 167 230 235 70 :=
  single_box (by decide) coeffpay7x159s24L230
private theorem pay7x159s24 : Done 24 31 7 159 167 70 :=
  through (d:=68) pay7x159s24Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay7x159s24L163 pay7x159s24L192) (glue_i pay7x159s24L207 pay7x159s24L214)) (glue_i (glue_i pay7x159s24L219 pay7x159s24L223) (glue_i pay7x159s24L226 pay7x159s24L230))) (by decide)
private theorem rawpay7x168s24Bill_24_168 : ∀ u : Fin 4, Calc.Quick.Verify 24 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (168+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 168 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_24_168 : Window 24 24 7 168 171 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_24_168
private theorem rawpay7x168s24Bill_24_172 : ∀ u : Fin 4, Calc.Quick.Verify 24 7 (172+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (172+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (172+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 172 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_24_172 : Window 24 24 7 172 175 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_24_172
private theorem rawpay7x168s24Bill_24_176 : ∀ u : Fin 1, Calc.Quick.Verify 24 7 (176+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (176+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (176+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 176 1 4392 (by decide +kernel)
private theorem pay7x168s24Bill_24_176 : Window 24 24 7 176 176 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_24_176
private theorem rawpay7x168s24Bill_25_168 : ∀ u : Fin 4, Calc.Quick.Verify 25 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (168+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 168 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_25_168 : Window 25 25 7 168 171 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_25_168
private theorem rawpay7x168s24Bill_25_172 : ∀ u : Fin 4, Calc.Quick.Verify 25 7 (172+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (172+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (172+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 172 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_25_172 : Window 25 25 7 172 175 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_25_172
private theorem rawpay7x168s24Bill_25_176 : ∀ u : Fin 1, Calc.Quick.Verify 25 7 (176+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (176+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (176+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 176 1 4392 (by decide +kernel)
private theorem pay7x168s24Bill_25_176 : Window 25 25 7 176 176 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_25_176
private theorem rawpay7x168s24Bill_26_168 : ∀ u : Fin 4, Calc.Quick.Verify 26 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (168+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 168 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_26_168 : Window 26 26 7 168 171 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_26_168
private theorem rawpay7x168s24Bill_26_172 : ∀ u : Fin 4, Calc.Quick.Verify 26 7 (172+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (172+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (172+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 172 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_26_172 : Window 26 26 7 172 175 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_26_172
private theorem rawpay7x168s24Bill_26_176 : ∀ u : Fin 1, Calc.Quick.Verify 26 7 (176+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (176+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (176+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 176 1 4392 (by decide +kernel)
private theorem pay7x168s24Bill_26_176 : Window 26 26 7 176 176 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_26_176
private theorem rawpay7x168s24Bill_27_168 : ∀ u : Fin 4, Calc.Quick.Verify 27 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (168+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 168 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_27_168 : Window 27 27 7 168 171 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_27_168
private theorem rawpay7x168s24Bill_27_172 : ∀ u : Fin 4, Calc.Quick.Verify 27 7 (172+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (172+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (172+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 172 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_27_172 : Window 27 27 7 172 175 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_27_172
private theorem rawpay7x168s24Bill_27_176 : ∀ u : Fin 1, Calc.Quick.Verify 27 7 (176+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (176+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (176+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 176 1 4392 (by decide +kernel)
private theorem pay7x168s24Bill_27_176 : Window 27 27 7 176 176 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_27_176
private theorem rawpay7x168s24Bill_28_168 : ∀ u : Fin 4, Calc.Quick.Verify 28 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (168+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 168 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_28_168 : Window 28 28 7 168 171 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_28_168
private theorem rawpay7x168s24Bill_28_172 : ∀ u : Fin 4, Calc.Quick.Verify 28 7 (172+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (172+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (172+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 172 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_28_172 : Window 28 28 7 172 175 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_28_172
private theorem rawpay7x168s24Bill_28_176 : ∀ u : Fin 1, Calc.Quick.Verify 28 7 (176+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (176+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (176+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 176 1 4392 (by decide +kernel)
private theorem pay7x168s24Bill_28_176 : Window 28 28 7 176 176 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_28_176
private theorem rawpay7x168s24Bill_29_168 : ∀ u : Fin 4, Calc.Quick.Verify 29 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (168+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 168 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_29_168 : Window 29 29 7 168 171 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_29_168
private theorem rawpay7x168s24Bill_29_172 : ∀ u : Fin 4, Calc.Quick.Verify 29 7 (172+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (172+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (172+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 172 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_29_172 : Window 29 29 7 172 175 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_29_172
private theorem rawpay7x168s24Bill_29_176 : ∀ u : Fin 1, Calc.Quick.Verify 29 7 (176+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (176+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (176+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 176 1 4392 (by decide +kernel)
private theorem pay7x168s24Bill_29_176 : Window 29 29 7 176 176 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_29_176
private theorem rawpay7x168s24Bill_30_168 : ∀ u : Fin 4, Calc.Quick.Verify 30 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (168+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 168 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_30_168 : Window 30 30 7 168 171 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_30_168
private theorem rawpay7x168s24Bill_30_172 : ∀ u : Fin 4, Calc.Quick.Verify 30 7 (172+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (172+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (172+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 172 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_30_172 : Window 30 30 7 172 175 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_30_172
private theorem rawpay7x168s24Bill_30_176 : ∀ u : Fin 1, Calc.Quick.Verify 30 7 (176+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (176+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (176+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 176 1 4392 (by decide +kernel)
private theorem pay7x168s24Bill_30_176 : Window 30 30 7 176 176 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_30_176
private theorem rawpay7x168s24Bill_31_168 : ∀ u : Fin 4, Calc.Quick.Verify 31 7 (168+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (168+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (168+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 168 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_31_168 : Window 31 31 7 168 171 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_31_168
private theorem rawpay7x168s24Bill_31_172 : ∀ u : Fin 4, Calc.Quick.Verify 31 7 (172+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (172+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (172+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 172 4 4392 (by decide +kernel)
private theorem pay7x168s24Bill_31_172 : Window 31 31 7 172 175 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_31_172
private theorem rawpay7x168s24Bill_31_176 : ∀ u : Fin 1, Calc.Quick.Verify 31 7 (176+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (176+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (176+u.val)) 4392 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 176 1 4392 (by decide +kernel)
private theorem pay7x168s24Bill_31_176 : Window 31 31 7 176 176 4392 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x168s24Bill_31_176
private theorem pay7x168s24Bill : Window 24 31 7 168 176 4392 :=
  (windowS (windowS (windowS (windowJ pay7x168s24Bill_24_168 (windowJ pay7x168s24Bill_24_172 pay7x168s24Bill_24_176)) (windowJ pay7x168s24Bill_25_168 (windowJ pay7x168s24Bill_25_172 pay7x168s24Bill_25_176))) (windowS (windowJ pay7x168s24Bill_26_168 (windowJ pay7x168s24Bill_26_172 pay7x168s24Bill_26_176)) (windowJ pay7x168s24Bill_27_168 (windowJ pay7x168s24Bill_27_172 pay7x168s24Bill_27_176)))) (windowS (windowS (windowJ pay7x168s24Bill_28_168 (windowJ pay7x168s24Bill_28_172 pay7x168s24Bill_28_176)) (windowJ pay7x168s24Bill_29_168 (windowJ pay7x168s24Bill_29_172 pay7x168s24Bill_29_176))) (windowS (windowJ pay7x168s24Bill_30_168 (windowJ pay7x168s24Bill_30_172 pay7x168s24Bill_30_176)) (windowJ pay7x168s24Bill_31_168 (windowJ pay7x168s24Bill_31_172 pay7x168s24Bill_31_176)))))
private theorem coeffpay7x168s24L172 : Dual 24 168 7 4392 172 202 176 145189 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x168s24L172 : Against 24 168 7 4392 176 172 202 70 :=
  single_box (by decide) coeffpay7x168s24L172
private theorem coeffpay7x168s24L203 : Dual 24 168 7 4392 203 217 176 145189 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x168s24L203 : Against 24 168 7 4392 176 203 217 70 :=
  single_box (by decide) coeffpay7x168s24L203
private theorem coeffpay7x168s24L218 : Dual 24 168 7 4392 218 228 176 145189 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x168s24L218 : Against 24 168 7 4392 176 218 228 70 :=
  single_box (by decide) coeffpay7x168s24L218
private theorem coeffpay7x168s24L229 : Dual 24 168 7 4392 229 229 176 145189 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x168s24L229 : Against 24 168 7 4392 176 229 229 70 :=
  single_box (by decide) coeffpay7x168s24L229
private theorem pay7x168s24 : Done 24 31 7 168 176 70 :=
  through (d:=53) pay7x168s24Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x168s24L172 pay7x168s24L203) (glue_i pay7x168s24L218 pay7x168s24L229)) (by decide)
private theorem rawpay7x177s24Bill_24_177 : ∀ u : Fin 4, Calc.Quick.Verify 24 7 (177+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (177+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (177+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 177 4 4264 (by decide +kernel)
private theorem pay7x177s24Bill_24_177 : Window 24 24 7 177 180 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_24_177
private theorem rawpay7x177s24Bill_24_181 : ∀ u : Fin 1, Calc.Quick.Verify 24 7 (181+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 24 (181+u.val)) ((fun s j => 165+(15*s+7*j)/10) 24 (181+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 24 7 181 1 4264 (by decide +kernel)
private theorem pay7x177s24Bill_24_181 : Window 24 24 7 181 181 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_24_181
private theorem rawpay7x177s24Bill_25_177 : ∀ u : Fin 4, Calc.Quick.Verify 25 7 (177+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (177+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (177+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 177 4 4264 (by decide +kernel)
private theorem pay7x177s24Bill_25_177 : Window 25 25 7 177 180 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_25_177
private theorem rawpay7x177s24Bill_25_181 : ∀ u : Fin 1, Calc.Quick.Verify 25 7 (181+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 25 (181+u.val)) ((fun s j => 165+(15*s+7*j)/10) 25 (181+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 25 7 181 1 4264 (by decide +kernel)
private theorem pay7x177s24Bill_25_181 : Window 25 25 7 181 181 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_25_181
private theorem rawpay7x177s24Bill_26_177 : ∀ u : Fin 4, Calc.Quick.Verify 26 7 (177+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (177+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (177+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 177 4 4264 (by decide +kernel)
private theorem pay7x177s24Bill_26_177 : Window 26 26 7 177 180 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_26_177
private theorem rawpay7x177s24Bill_26_181 : ∀ u : Fin 1, Calc.Quick.Verify 26 7 (181+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 26 (181+u.val)) ((fun s j => 165+(15*s+7*j)/10) 26 (181+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 26 7 181 1 4264 (by decide +kernel)
private theorem pay7x177s24Bill_26_181 : Window 26 26 7 181 181 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_26_181
private theorem rawpay7x177s24Bill_27_177 : ∀ u : Fin 4, Calc.Quick.Verify 27 7 (177+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (177+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (177+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 177 4 4264 (by decide +kernel)
private theorem pay7x177s24Bill_27_177 : Window 27 27 7 177 180 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_27_177
private theorem rawpay7x177s24Bill_27_181 : ∀ u : Fin 1, Calc.Quick.Verify 27 7 (181+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 27 (181+u.val)) ((fun s j => 165+(15*s+7*j)/10) 27 (181+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 27 7 181 1 4264 (by decide +kernel)
private theorem pay7x177s24Bill_27_181 : Window 27 27 7 181 181 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_27_181
private theorem rawpay7x177s24Bill_28_177 : ∀ u : Fin 4, Calc.Quick.Verify 28 7 (177+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (177+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (177+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 177 4 4264 (by decide +kernel)
private theorem pay7x177s24Bill_28_177 : Window 28 28 7 177 180 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_28_177
private theorem rawpay7x177s24Bill_28_181 : ∀ u : Fin 1, Calc.Quick.Verify 28 7 (181+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 28 (181+u.val)) ((fun s j => 165+(15*s+7*j)/10) 28 (181+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 28 7 181 1 4264 (by decide +kernel)
private theorem pay7x177s24Bill_28_181 : Window 28 28 7 181 181 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_28_181
private theorem rawpay7x177s24Bill_29_177 : ∀ u : Fin 4, Calc.Quick.Verify 29 7 (177+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (177+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (177+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 177 4 4264 (by decide +kernel)
private theorem pay7x177s24Bill_29_177 : Window 29 29 7 177 180 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_29_177
private theorem rawpay7x177s24Bill_29_181 : ∀ u : Fin 1, Calc.Quick.Verify 29 7 (181+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 29 (181+u.val)) ((fun s j => 165+(15*s+7*j)/10) 29 (181+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 29 7 181 1 4264 (by decide +kernel)
private theorem pay7x177s24Bill_29_181 : Window 29 29 7 181 181 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_29_181
private theorem rawpay7x177s24Bill_30_177 : ∀ u : Fin 4, Calc.Quick.Verify 30 7 (177+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (177+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (177+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 177 4 4264 (by decide +kernel)
private theorem pay7x177s24Bill_30_177 : Window 30 30 7 177 180 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_30_177
private theorem rawpay7x177s24Bill_30_181 : ∀ u : Fin 1, Calc.Quick.Verify 30 7 (181+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 30 (181+u.val)) ((fun s j => 165+(15*s+7*j)/10) 30 (181+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 30 7 181 1 4264 (by decide +kernel)
private theorem pay7x177s24Bill_30_181 : Window 30 30 7 181 181 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_30_181
private theorem rawpay7x177s24Bill_31_177 : ∀ u : Fin 4, Calc.Quick.Verify 31 7 (177+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (177+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (177+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 177 4 4264 (by decide +kernel)
private theorem pay7x177s24Bill_31_177 : Window 31 31 7 177 180 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_31_177
private theorem rawpay7x177s24Bill_31_181 : ∀ u : Fin 1, Calc.Quick.Verify 31 7 (181+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 31 (181+u.val)) ((fun s j => 165+(15*s+7*j)/10) 31 (181+u.val)) 4264 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 31 7 181 1 4264 (by decide +kernel)
private theorem pay7x177s24Bill_31_181 : Window 31 31 7 181 181 4264 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x177s24Bill_31_181
private theorem pay7x177s24Bill : Window 24 31 7 177 181 4264 :=
  (windowS (windowS (windowS (windowJ pay7x177s24Bill_24_177 pay7x177s24Bill_24_181) (windowJ pay7x177s24Bill_25_177 pay7x177s24Bill_25_181)) (windowS (windowJ pay7x177s24Bill_26_177 pay7x177s24Bill_26_181) (windowJ pay7x177s24Bill_27_177 pay7x177s24Bill_27_181))) (windowS (windowS (windowJ pay7x177s24Bill_28_177 pay7x177s24Bill_28_181) (windowJ pay7x177s24Bill_29_177 pay7x177s24Bill_29_181)) (windowS (windowJ pay7x177s24Bill_30_177 pay7x177s24Bill_30_181) (windowJ pay7x177s24Bill_31_177 pay7x177s24Bill_31_181))))
private theorem coeffpay7x177s24L181 : Dual 24 177 7 4264 181 214 181 176281 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x177s24L181 : Against 24 177 7 4264 181 181 214 70 :=
  single_box (by decide) coeffpay7x177s24L181
private theorem pay7x177s24 : Done 24 31 7 177 181 70 :=
  through (d:=33) pay7x177s24Bill (by decide) (by decide) (by decide) (by decide)
    pay7x177s24L181 (by decide)
theorem paid7from24 : Done 24 31 7 138 181 70 :=
  (glue_j (glue_j pay7x138s24 (glue_j pay7x147s24 pay7x150s24)) (glue_j pay7x159s24 (glue_j pay7x168s24 pay7x177s24)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
