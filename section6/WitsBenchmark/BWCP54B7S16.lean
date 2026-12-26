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
private theorem coeffpay7x138s16L142 : Dual 16 138 7 4789 142 164 143 48316 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s16L142 : Against 16 138 7 4789 143 142 164 70 :=
  single_box (by decide) coeffpay7x138s16L142
private theorem coeffpay7x138s16L165 : Dual 16 138 7 4789 165 178 143 48316 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s16L165 : Against 16 138 7 4789 143 165 178 70 :=
  single_box (by decide) coeffpay7x138s16L165
private theorem coeffpay7x138s16L179 : Dual 16 138 7 4789 179 182 143 48316 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x138s16L179 : Against 16 138 7 4789 143 179 182 70 :=
  single_box (by decide) coeffpay7x138s16L179
private theorem pay7x138s16 : Done 16 23 7 138 143 70 :=
  through (d:=39) wBackIIb3 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay7x138s16L142 (glue_i pay7x138s16L165 pay7x138s16L179)) (by decide)
private theorem coeffpay7x144s16L148 : Dual 16 144 7 4789 148 169 146 54198 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s16L148 : Against 16 144 7 4789 146 148 169 70 :=
  single_box (by decide) coeffpay7x144s16L148
private theorem coeffpay7x144s16L170 : Dual 16 144 7 4789 170 182 146 54198 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s16L170 : Against 16 144 7 4789 146 170 182 70 :=
  single_box (by decide) coeffpay7x144s16L170
private theorem coeffpay7x144s16L183 : Dual 16 144 7 4789 183 189 146 54198 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s16L183 : Against 16 144 7 4789 146 183 189 70 :=
  single_box (by decide) coeffpay7x144s16L183
private theorem coeffpay7x144s16L190 : Dual 16 144 7 4789 190 192 146 54198 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s16L190 : Against 16 144 7 4789 146 190 192 70 :=
  single_box (by decide) coeffpay7x144s16L190
private theorem coeffpay7x144s16L193 : Dual 16 144 7 4789 193 194 146 54198 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s16L193 : Against 16 144 7 4789 146 193 194 70 :=
  single_box (by decide) coeffpay7x144s16L193
private theorem coeffpay7x144s16L195 : Dual 16 144 7 4789 195 195 146 54198 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x144s16L195 : Against 16 144 7 4789 146 195 195 70 :=
  single_box (by decide) coeffpay7x144s16L195
private theorem pay7x144s16 : Done 16 23 7 144 146 70 :=
  through (d:=49) wBackIIb3 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x144s16L148 (glue_i pay7x144s16L170 pay7x144s16L183)) (glue_i pay7x144s16L190 (glue_i pay7x144s16L193 pay7x144s16L195))) (by decide)
private theorem rawpay7x147s16Bill_16_147 : ∀ u : Fin 4, Calc.Quick.Verify 16 7 (147+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 16 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (147+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 7 147 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_16_147 : Window 16 16 7 147 150 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_16_147
private theorem rawpay7x147s16Bill_16_151 : ∀ u : Fin 4, Calc.Quick.Verify 16 7 (151+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 16 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (151+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 7 151 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_16_151 : Window 16 16 7 151 154 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_16_151
private theorem rawpay7x147s16Bill_16_155 : ∀ u : Fin 1, Calc.Quick.Verify 16 7 (155+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 16 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (155+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 7 155 1 4519 (by decide +kernel)
private theorem pay7x147s16Bill_16_155 : Window 16 16 7 155 155 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_16_155
private theorem rawpay7x147s16Bill_17_147 : ∀ u : Fin 4, Calc.Quick.Verify 17 7 (147+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 17 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (147+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 7 147 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_17_147 : Window 17 17 7 147 150 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_17_147
private theorem rawpay7x147s16Bill_17_151 : ∀ u : Fin 4, Calc.Quick.Verify 17 7 (151+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 17 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (151+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 7 151 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_17_151 : Window 17 17 7 151 154 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_17_151
private theorem rawpay7x147s16Bill_17_155 : ∀ u : Fin 1, Calc.Quick.Verify 17 7 (155+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 17 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (155+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 7 155 1 4519 (by decide +kernel)
private theorem pay7x147s16Bill_17_155 : Window 17 17 7 155 155 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_17_155
private theorem rawpay7x147s16Bill_18_147 : ∀ u : Fin 4, Calc.Quick.Verify 18 7 (147+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 18 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (147+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 7 147 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_18_147 : Window 18 18 7 147 150 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_18_147
private theorem rawpay7x147s16Bill_18_151 : ∀ u : Fin 4, Calc.Quick.Verify 18 7 (151+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 18 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (151+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 7 151 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_18_151 : Window 18 18 7 151 154 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_18_151
private theorem rawpay7x147s16Bill_18_155 : ∀ u : Fin 1, Calc.Quick.Verify 18 7 (155+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 18 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (155+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 7 155 1 4519 (by decide +kernel)
private theorem pay7x147s16Bill_18_155 : Window 18 18 7 155 155 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_18_155
private theorem rawpay7x147s16Bill_19_147 : ∀ u : Fin 4, Calc.Quick.Verify 19 7 (147+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 19 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (147+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 7 147 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_19_147 : Window 19 19 7 147 150 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_19_147
private theorem rawpay7x147s16Bill_19_151 : ∀ u : Fin 4, Calc.Quick.Verify 19 7 (151+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 19 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (151+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 7 151 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_19_151 : Window 19 19 7 151 154 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_19_151
private theorem rawpay7x147s16Bill_19_155 : ∀ u : Fin 1, Calc.Quick.Verify 19 7 (155+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 19 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (155+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 7 155 1 4519 (by decide +kernel)
private theorem pay7x147s16Bill_19_155 : Window 19 19 7 155 155 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_19_155
private theorem rawpay7x147s16Bill_20_147 : ∀ u : Fin 4, Calc.Quick.Verify 20 7 (147+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 20 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (147+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 7 147 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_20_147 : Window 20 20 7 147 150 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_20_147
private theorem rawpay7x147s16Bill_20_151 : ∀ u : Fin 4, Calc.Quick.Verify 20 7 (151+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 20 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (151+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 7 151 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_20_151 : Window 20 20 7 151 154 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_20_151
private theorem rawpay7x147s16Bill_20_155 : ∀ u : Fin 1, Calc.Quick.Verify 20 7 (155+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 20 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (155+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 7 155 1 4519 (by decide +kernel)
private theorem pay7x147s16Bill_20_155 : Window 20 20 7 155 155 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_20_155
private theorem rawpay7x147s16Bill_21_147 : ∀ u : Fin 4, Calc.Quick.Verify 21 7 (147+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 21 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (147+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 7 147 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_21_147 : Window 21 21 7 147 150 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_21_147
private theorem rawpay7x147s16Bill_21_151 : ∀ u : Fin 4, Calc.Quick.Verify 21 7 (151+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 21 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (151+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 7 151 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_21_151 : Window 21 21 7 151 154 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_21_151
private theorem rawpay7x147s16Bill_21_155 : ∀ u : Fin 1, Calc.Quick.Verify 21 7 (155+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 21 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (155+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 7 155 1 4519 (by decide +kernel)
private theorem pay7x147s16Bill_21_155 : Window 21 21 7 155 155 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_21_155
private theorem rawpay7x147s16Bill_22_147 : ∀ u : Fin 4, Calc.Quick.Verify 22 7 (147+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 22 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (147+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 7 147 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_22_147 : Window 22 22 7 147 150 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_22_147
private theorem rawpay7x147s16Bill_22_151 : ∀ u : Fin 4, Calc.Quick.Verify 22 7 (151+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 22 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (151+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 7 151 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_22_151 : Window 22 22 7 151 154 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_22_151
private theorem rawpay7x147s16Bill_22_155 : ∀ u : Fin 1, Calc.Quick.Verify 22 7 (155+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 22 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (155+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 7 155 1 4519 (by decide +kernel)
private theorem pay7x147s16Bill_22_155 : Window 22 22 7 155 155 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_22_155
private theorem rawpay7x147s16Bill_23_147 : ∀ u : Fin 4, Calc.Quick.Verify 23 7 (147+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 23 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (147+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 7 147 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_23_147 : Window 23 23 7 147 150 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_23_147
private theorem rawpay7x147s16Bill_23_151 : ∀ u : Fin 4, Calc.Quick.Verify 23 7 (151+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 23 (151+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (151+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 7 151 4 4519 (by decide +kernel)
private theorem pay7x147s16Bill_23_151 : Window 23 23 7 151 154 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_23_151
private theorem rawpay7x147s16Bill_23_155 : ∀ u : Fin 1, Calc.Quick.Verify 23 7 (155+u.val)
    ((fun s j => 155+(15*s+7*j)/10) 23 (155+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (155+u.val)) 4519 := 
  @BW.Verify.strip_ok (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 7 155 1 4519 (by decide +kernel)
private theorem pay7x147s16Bill_23_155 : Window 23 23 7 155 155 4519 :=
  Calc.BackProof.stripe (fun s j => 155+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay7x147s16Bill_23_155
private theorem pay7x147s16Bill : Window 16 23 7 147 155 4519 :=
  (windowS (windowS (windowS (windowJ pay7x147s16Bill_16_147 (windowJ pay7x147s16Bill_16_151 pay7x147s16Bill_16_155)) (windowJ pay7x147s16Bill_17_147 (windowJ pay7x147s16Bill_17_151 pay7x147s16Bill_17_155))) (windowS (windowJ pay7x147s16Bill_18_147 (windowJ pay7x147s16Bill_18_151 pay7x147s16Bill_18_155)) (windowJ pay7x147s16Bill_19_147 (windowJ pay7x147s16Bill_19_151 pay7x147s16Bill_19_155)))) (windowS (windowS (windowJ pay7x147s16Bill_20_147 (windowJ pay7x147s16Bill_20_151 pay7x147s16Bill_20_155)) (windowJ pay7x147s16Bill_21_147 (windowJ pay7x147s16Bill_21_151 pay7x147s16Bill_21_155))) (windowS (windowJ pay7x147s16Bill_22_147 (windowJ pay7x147s16Bill_22_151 pay7x147s16Bill_22_155)) (windowJ pay7x147s16Bill_23_147 (windowJ pay7x147s16Bill_23_151 pay7x147s16Bill_23_155)))))
private theorem coeffpay7x147s16L151 : Dual 16 147 7 4519 151 178 155 57416 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s16L151 : Against 16 147 7 4519 155 151 178 70 :=
  single_box (by decide) coeffpay7x147s16L151
private theorem coeffpay7x147s16L179 : Dual 16 147 7 4519 179 193 155 57416 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s16L179 : Against 16 147 7 4519 155 179 193 70 :=
  single_box (by decide) coeffpay7x147s16L179
private theorem coeffpay7x147s16L194 : Dual 16 147 7 4519 194 202 155 57416 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s16L194 : Against 16 147 7 4519 155 194 202 70 :=
  single_box (by decide) coeffpay7x147s16L194
private theorem coeffpay7x147s16L203 : Dual 16 147 7 4519 203 208 155 57416 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s16L203 : Against 16 147 7 4519 155 203 208 70 :=
  single_box (by decide) coeffpay7x147s16L203
private theorem coeffpay7x147s16L209 : Dual 16 147 7 4519 209 213 155 57416 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s16L209 : Against 16 147 7 4519 155 209 213 70 :=
  single_box (by decide) coeffpay7x147s16L209
private theorem coeffpay7x147s16L214 : Dual 16 147 7 4519 214 219 155 57416 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s16L214 : Against 16 147 7 4519 155 214 219 70 :=
  single_box (by decide) coeffpay7x147s16L214
private theorem coeffpay7x147s16L220 : Dual 16 147 7 4519 220 223 155 57416 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x147s16L220 : Against 16 147 7 4519 155 220 223 70 :=
  single_box (by decide) coeffpay7x147s16L220
private theorem pay7x147s16 : Done 16 23 7 147 155 70 :=
  through (d:=68) pay7x147s16Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x147s16L151 (glue_i pay7x147s16L179 pay7x147s16L194)) (glue_i (glue_i pay7x147s16L203 pay7x147s16L209) (glue_i pay7x147s16L214 pay7x147s16L220))) (by decide)
private theorem rawpay7x156s16Bill_16_156 : ∀ u : Fin 4, Calc.Quick.Verify 16 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 16 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 16 (156+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 16 7 156 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_16_156 : Window 16 16 7 156 159 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_16_156
private theorem rawpay7x156s16Bill_16_160 : ∀ u : Fin 4, Calc.Quick.Verify 16 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 16 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 16 (160+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 16 7 160 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_16_160 : Window 16 16 7 160 163 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_16_160
private theorem rawpay7x156s16Bill_16_164 : ∀ u : Fin 1, Calc.Quick.Verify 16 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 16 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 16 (164+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 16 7 164 1 4444 (by decide +kernel)
private theorem pay7x156s16Bill_16_164 : Window 16 16 7 164 164 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_16_164
private theorem rawpay7x156s16Bill_17_156 : ∀ u : Fin 4, Calc.Quick.Verify 17 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 17 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 17 (156+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 17 7 156 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_17_156 : Window 17 17 7 156 159 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_17_156
private theorem rawpay7x156s16Bill_17_160 : ∀ u : Fin 4, Calc.Quick.Verify 17 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 17 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 17 (160+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 17 7 160 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_17_160 : Window 17 17 7 160 163 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_17_160
private theorem rawpay7x156s16Bill_17_164 : ∀ u : Fin 1, Calc.Quick.Verify 17 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 17 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 17 (164+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 17 7 164 1 4444 (by decide +kernel)
private theorem pay7x156s16Bill_17_164 : Window 17 17 7 164 164 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_17_164
private theorem rawpay7x156s16Bill_18_156 : ∀ u : Fin 4, Calc.Quick.Verify 18 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 18 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 18 (156+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 18 7 156 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_18_156 : Window 18 18 7 156 159 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_18_156
private theorem rawpay7x156s16Bill_18_160 : ∀ u : Fin 4, Calc.Quick.Verify 18 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 18 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 18 (160+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 18 7 160 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_18_160 : Window 18 18 7 160 163 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_18_160
private theorem rawpay7x156s16Bill_18_164 : ∀ u : Fin 1, Calc.Quick.Verify 18 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 18 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 18 (164+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 18 7 164 1 4444 (by decide +kernel)
private theorem pay7x156s16Bill_18_164 : Window 18 18 7 164 164 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_18_164
private theorem rawpay7x156s16Bill_19_156 : ∀ u : Fin 4, Calc.Quick.Verify 19 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 19 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 19 (156+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 19 7 156 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_19_156 : Window 19 19 7 156 159 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_19_156
private theorem rawpay7x156s16Bill_19_160 : ∀ u : Fin 4, Calc.Quick.Verify 19 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 19 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 19 (160+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 19 7 160 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_19_160 : Window 19 19 7 160 163 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_19_160
private theorem rawpay7x156s16Bill_19_164 : ∀ u : Fin 1, Calc.Quick.Verify 19 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 19 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 19 (164+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 19 7 164 1 4444 (by decide +kernel)
private theorem pay7x156s16Bill_19_164 : Window 19 19 7 164 164 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_19_164
private theorem rawpay7x156s16Bill_20_156 : ∀ u : Fin 4, Calc.Quick.Verify 20 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 20 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 20 (156+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 20 7 156 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_20_156 : Window 20 20 7 156 159 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_20_156
private theorem rawpay7x156s16Bill_20_160 : ∀ u : Fin 4, Calc.Quick.Verify 20 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 20 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 20 (160+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 20 7 160 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_20_160 : Window 20 20 7 160 163 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_20_160
private theorem rawpay7x156s16Bill_20_164 : ∀ u : Fin 1, Calc.Quick.Verify 20 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 20 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 20 (164+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 20 7 164 1 4444 (by decide +kernel)
private theorem pay7x156s16Bill_20_164 : Window 20 20 7 164 164 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_20_164
private theorem rawpay7x156s16Bill_21_156 : ∀ u : Fin 4, Calc.Quick.Verify 21 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 21 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 21 (156+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 21 7 156 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_21_156 : Window 21 21 7 156 159 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_21_156
private theorem rawpay7x156s16Bill_21_160 : ∀ u : Fin 4, Calc.Quick.Verify 21 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 21 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 21 (160+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 21 7 160 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_21_160 : Window 21 21 7 160 163 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_21_160
private theorem rawpay7x156s16Bill_21_164 : ∀ u : Fin 1, Calc.Quick.Verify 21 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 21 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 21 (164+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 21 7 164 1 4444 (by decide +kernel)
private theorem pay7x156s16Bill_21_164 : Window 21 21 7 164 164 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_21_164
private theorem rawpay7x156s16Bill_22_156 : ∀ u : Fin 4, Calc.Quick.Verify 22 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 22 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 22 (156+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 22 7 156 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_22_156 : Window 22 22 7 156 159 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_22_156
private theorem rawpay7x156s16Bill_22_160 : ∀ u : Fin 4, Calc.Quick.Verify 22 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 22 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 22 (160+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 22 7 160 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_22_160 : Window 22 22 7 160 163 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_22_160
private theorem rawpay7x156s16Bill_22_164 : ∀ u : Fin 1, Calc.Quick.Verify 22 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 22 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 22 (164+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 22 7 164 1 4444 (by decide +kernel)
private theorem pay7x156s16Bill_22_164 : Window 22 22 7 164 164 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_22_164
private theorem rawpay7x156s16Bill_23_156 : ∀ u : Fin 4, Calc.Quick.Verify 23 7 (156+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 23 (156+u.val)) ((fun s j => 170+(15*s+7*j)/10) 23 (156+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 23 7 156 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_23_156 : Window 23 23 7 156 159 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_23_156
private theorem rawpay7x156s16Bill_23_160 : ∀ u : Fin 4, Calc.Quick.Verify 23 7 (160+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 23 (160+u.val)) ((fun s j => 170+(15*s+7*j)/10) 23 (160+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 23 7 160 4 4444 (by decide +kernel)
private theorem pay7x156s16Bill_23_160 : Window 23 23 7 160 163 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_23_160
private theorem rawpay7x156s16Bill_23_164 : ∀ u : Fin 1, Calc.Quick.Verify 23 7 (164+u.val)
    ((fun s j => 160+(15*s+7*j)/10) 23 (164+u.val)) ((fun s j => 170+(15*s+7*j)/10) 23 (164+u.val)) 4444 := 
  @BW.Verify.strip_ok (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) 23 7 164 1 4444 (by decide +kernel)
private theorem pay7x156s16Bill_23_164 : Window 23 23 7 164 164 4444 :=
  Calc.BackProof.stripe (fun s j => 160+(15*s+7*j)/10) (fun s j => 170+(15*s+7*j)/10) rawpay7x156s16Bill_23_164
private theorem pay7x156s16Bill : Window 16 23 7 156 164 4444 :=
  (windowS (windowS (windowS (windowJ pay7x156s16Bill_16_156 (windowJ pay7x156s16Bill_16_160 pay7x156s16Bill_16_164)) (windowJ pay7x156s16Bill_17_156 (windowJ pay7x156s16Bill_17_160 pay7x156s16Bill_17_164))) (windowS (windowJ pay7x156s16Bill_18_156 (windowJ pay7x156s16Bill_18_160 pay7x156s16Bill_18_164)) (windowJ pay7x156s16Bill_19_156 (windowJ pay7x156s16Bill_19_160 pay7x156s16Bill_19_164)))) (windowS (windowS (windowJ pay7x156s16Bill_20_156 (windowJ pay7x156s16Bill_20_160 pay7x156s16Bill_20_164)) (windowJ pay7x156s16Bill_21_156 (windowJ pay7x156s16Bill_21_160 pay7x156s16Bill_21_164))) (windowS (windowJ pay7x156s16Bill_22_156 (windowJ pay7x156s16Bill_22_160 pay7x156s16Bill_22_164)) (windowJ pay7x156s16Bill_23_156 (windowJ pay7x156s16Bill_23_160 pay7x156s16Bill_23_164)))))
private theorem coeffpay7x156s16L160 : Dual 16 156 7 4444 160 187 164 68328 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s16L160 : Against 16 156 7 4444 164 160 187 70 :=
  single_box (by decide) coeffpay7x156s16L160
private theorem coeffpay7x156s16L188 : Dual 16 156 7 4444 188 201 164 68328 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s16L188 : Against 16 156 7 4444 164 188 201 70 :=
  single_box (by decide) coeffpay7x156s16L188
private theorem coeffpay7x156s16L202 : Dual 16 156 7 4444 202 210 164 68328 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s16L202 : Against 16 156 7 4444 164 202 210 70 :=
  single_box (by decide) coeffpay7x156s16L202
private theorem coeffpay7x156s16L211 : Dual 16 156 7 4444 211 217 164 68328 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s16L211 : Against 16 156 7 4444 164 211 217 70 :=
  single_box (by decide) coeffpay7x156s16L211
private theorem coeffpay7x156s16L218 : Dual 16 156 7 4444 218 223 164 68328 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x156s16L218 : Against 16 156 7 4444 164 218 223 70 :=
  single_box (by decide) coeffpay7x156s16L218
private theorem pay7x156s16 : Done 16 23 7 156 164 70 :=
  through (d:=59) pay7x156s16Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x156s16L160 pay7x156s16L188) (glue_i pay7x156s16L202 (glue_i pay7x156s16L211 pay7x156s16L218))) (by decide)
private theorem rawpay7x165s16Bill_16_165 : ∀ u : Fin 4, Calc.Quick.Verify 16 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (165+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 165 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_16_165 : Window 16 16 7 165 168 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_16_165
private theorem rawpay7x165s16Bill_16_169 : ∀ u : Fin 4, Calc.Quick.Verify 16 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (169+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 169 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_16_169 : Window 16 16 7 169 172 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_16_169
private theorem rawpay7x165s16Bill_16_173 : ∀ u : Fin 1, Calc.Quick.Verify 16 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (173+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 173 1 4399 (by decide +kernel)
private theorem pay7x165s16Bill_16_173 : Window 16 16 7 173 173 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_16_173
private theorem rawpay7x165s16Bill_17_165 : ∀ u : Fin 4, Calc.Quick.Verify 17 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (165+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 165 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_17_165 : Window 17 17 7 165 168 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_17_165
private theorem rawpay7x165s16Bill_17_169 : ∀ u : Fin 4, Calc.Quick.Verify 17 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (169+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 169 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_17_169 : Window 17 17 7 169 172 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_17_169
private theorem rawpay7x165s16Bill_17_173 : ∀ u : Fin 1, Calc.Quick.Verify 17 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (173+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 173 1 4399 (by decide +kernel)
private theorem pay7x165s16Bill_17_173 : Window 17 17 7 173 173 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_17_173
private theorem rawpay7x165s16Bill_18_165 : ∀ u : Fin 4, Calc.Quick.Verify 18 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (165+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 165 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_18_165 : Window 18 18 7 165 168 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_18_165
private theorem rawpay7x165s16Bill_18_169 : ∀ u : Fin 4, Calc.Quick.Verify 18 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (169+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 169 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_18_169 : Window 18 18 7 169 172 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_18_169
private theorem rawpay7x165s16Bill_18_173 : ∀ u : Fin 1, Calc.Quick.Verify 18 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (173+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 173 1 4399 (by decide +kernel)
private theorem pay7x165s16Bill_18_173 : Window 18 18 7 173 173 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_18_173
private theorem rawpay7x165s16Bill_19_165 : ∀ u : Fin 4, Calc.Quick.Verify 19 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (165+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 165 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_19_165 : Window 19 19 7 165 168 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_19_165
private theorem rawpay7x165s16Bill_19_169 : ∀ u : Fin 4, Calc.Quick.Verify 19 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (169+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 169 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_19_169 : Window 19 19 7 169 172 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_19_169
private theorem rawpay7x165s16Bill_19_173 : ∀ u : Fin 1, Calc.Quick.Verify 19 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (173+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 173 1 4399 (by decide +kernel)
private theorem pay7x165s16Bill_19_173 : Window 19 19 7 173 173 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_19_173
private theorem rawpay7x165s16Bill_20_165 : ∀ u : Fin 4, Calc.Quick.Verify 20 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (165+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 165 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_20_165 : Window 20 20 7 165 168 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_20_165
private theorem rawpay7x165s16Bill_20_169 : ∀ u : Fin 4, Calc.Quick.Verify 20 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (169+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 169 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_20_169 : Window 20 20 7 169 172 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_20_169
private theorem rawpay7x165s16Bill_20_173 : ∀ u : Fin 1, Calc.Quick.Verify 20 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (173+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 173 1 4399 (by decide +kernel)
private theorem pay7x165s16Bill_20_173 : Window 20 20 7 173 173 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_20_173
private theorem rawpay7x165s16Bill_21_165 : ∀ u : Fin 4, Calc.Quick.Verify 21 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (165+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 165 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_21_165 : Window 21 21 7 165 168 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_21_165
private theorem rawpay7x165s16Bill_21_169 : ∀ u : Fin 4, Calc.Quick.Verify 21 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (169+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 169 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_21_169 : Window 21 21 7 169 172 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_21_169
private theorem rawpay7x165s16Bill_21_173 : ∀ u : Fin 1, Calc.Quick.Verify 21 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (173+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 173 1 4399 (by decide +kernel)
private theorem pay7x165s16Bill_21_173 : Window 21 21 7 173 173 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_21_173
private theorem rawpay7x165s16Bill_22_165 : ∀ u : Fin 4, Calc.Quick.Verify 22 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (165+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 165 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_22_165 : Window 22 22 7 165 168 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_22_165
private theorem rawpay7x165s16Bill_22_169 : ∀ u : Fin 4, Calc.Quick.Verify 22 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (169+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 169 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_22_169 : Window 22 22 7 169 172 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_22_169
private theorem rawpay7x165s16Bill_22_173 : ∀ u : Fin 1, Calc.Quick.Verify 22 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (173+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 173 1 4399 (by decide +kernel)
private theorem pay7x165s16Bill_22_173 : Window 22 22 7 173 173 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_22_173
private theorem rawpay7x165s16Bill_23_165 : ∀ u : Fin 4, Calc.Quick.Verify 23 7 (165+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (165+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (165+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 165 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_23_165 : Window 23 23 7 165 168 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_23_165
private theorem rawpay7x165s16Bill_23_169 : ∀ u : Fin 4, Calc.Quick.Verify 23 7 (169+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (169+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (169+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 169 4 4399 (by decide +kernel)
private theorem pay7x165s16Bill_23_169 : Window 23 23 7 169 172 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_23_169
private theorem rawpay7x165s16Bill_23_173 : ∀ u : Fin 1, Calc.Quick.Verify 23 7 (173+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (173+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (173+u.val)) 4399 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 173 1 4399 (by decide +kernel)
private theorem pay7x165s16Bill_23_173 : Window 23 23 7 173 173 4399 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x165s16Bill_23_173
private theorem pay7x165s16Bill : Window 16 23 7 165 173 4399 :=
  (windowS (windowS (windowS (windowJ pay7x165s16Bill_16_165 (windowJ pay7x165s16Bill_16_169 pay7x165s16Bill_16_173)) (windowJ pay7x165s16Bill_17_165 (windowJ pay7x165s16Bill_17_169 pay7x165s16Bill_17_173))) (windowS (windowJ pay7x165s16Bill_18_165 (windowJ pay7x165s16Bill_18_169 pay7x165s16Bill_18_173)) (windowJ pay7x165s16Bill_19_165 (windowJ pay7x165s16Bill_19_169 pay7x165s16Bill_19_173)))) (windowS (windowS (windowJ pay7x165s16Bill_20_165 (windowJ pay7x165s16Bill_20_169 pay7x165s16Bill_20_173)) (windowJ pay7x165s16Bill_21_165 (windowJ pay7x165s16Bill_21_169 pay7x165s16Bill_21_173))) (windowS (windowJ pay7x165s16Bill_22_165 (windowJ pay7x165s16Bill_22_169 pay7x165s16Bill_22_173)) (windowJ pay7x165s16Bill_23_165 (windowJ pay7x165s16Bill_23_169 pay7x165s16Bill_23_173)))))
private theorem coeffpay7x165s16L169 : Dual 16 165 7 4399 169 194 173 81436 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s16L169 : Against 16 165 7 4399 173 169 194 70 :=
  single_box (by decide) coeffpay7x165s16L169
private theorem coeffpay7x165s16L195 : Dual 16 165 7 4399 195 207 173 81436 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s16L195 : Against 16 165 7 4399 173 195 207 70 :=
  single_box (by decide) coeffpay7x165s16L195
private theorem coeffpay7x165s16L208 : Dual 16 165 7 4399 208 215 173 81436 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s16L208 : Against 16 165 7 4399 173 208 215 70 :=
  single_box (by decide) coeffpay7x165s16L208
private theorem coeffpay7x165s16L216 : Dual 16 165 7 4399 216 222 173 81436 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s16L216 : Against 16 165 7 4399 173 216 222 70 :=
  single_box (by decide) coeffpay7x165s16L216
private theorem coeffpay7x165s16L223 : Dual 16 165 7 4399 223 227 173 81436 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x165s16L223 : Against 16 165 7 4399 173 223 227 70 :=
  single_box (by decide) coeffpay7x165s16L223
private theorem pay7x165s16 : Done 16 23 7 165 173 70 :=
  through (d:=54) pay7x165s16Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x165s16L169 pay7x165s16L195) (glue_i pay7x165s16L208 (glue_i pay7x165s16L216 pay7x165s16L223))) (by decide)
private theorem rawpay7x174s16Bill_16_174 : ∀ u : Fin 4, Calc.Quick.Verify 16 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (174+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 174 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_16_174 : Window 16 16 7 174 177 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_16_174
private theorem rawpay7x174s16Bill_16_178 : ∀ u : Fin 4, Calc.Quick.Verify 16 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 16 (178+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 16 7 178 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_16_178 : Window 16 16 7 178 181 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_16_178
private theorem rawpay7x174s16Bill_17_174 : ∀ u : Fin 4, Calc.Quick.Verify 17 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (174+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 174 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_17_174 : Window 17 17 7 174 177 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_17_174
private theorem rawpay7x174s16Bill_17_178 : ∀ u : Fin 4, Calc.Quick.Verify 17 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 17 (178+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 17 7 178 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_17_178 : Window 17 17 7 178 181 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_17_178
private theorem rawpay7x174s16Bill_18_174 : ∀ u : Fin 4, Calc.Quick.Verify 18 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (174+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 174 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_18_174 : Window 18 18 7 174 177 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_18_174
private theorem rawpay7x174s16Bill_18_178 : ∀ u : Fin 4, Calc.Quick.Verify 18 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 18 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 18 (178+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 18 7 178 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_18_178 : Window 18 18 7 178 181 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_18_178
private theorem rawpay7x174s16Bill_19_174 : ∀ u : Fin 4, Calc.Quick.Verify 19 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (174+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 174 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_19_174 : Window 19 19 7 174 177 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_19_174
private theorem rawpay7x174s16Bill_19_178 : ∀ u : Fin 4, Calc.Quick.Verify 19 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 19 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 19 (178+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 19 7 178 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_19_178 : Window 19 19 7 178 181 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_19_178
private theorem rawpay7x174s16Bill_20_174 : ∀ u : Fin 4, Calc.Quick.Verify 20 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (174+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 174 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_20_174 : Window 20 20 7 174 177 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_20_174
private theorem rawpay7x174s16Bill_20_178 : ∀ u : Fin 4, Calc.Quick.Verify 20 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 20 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 20 (178+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 20 7 178 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_20_178 : Window 20 20 7 178 181 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_20_178
private theorem rawpay7x174s16Bill_21_174 : ∀ u : Fin 4, Calc.Quick.Verify 21 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (174+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 174 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_21_174 : Window 21 21 7 174 177 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_21_174
private theorem rawpay7x174s16Bill_21_178 : ∀ u : Fin 4, Calc.Quick.Verify 21 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 21 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 21 (178+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 21 7 178 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_21_178 : Window 21 21 7 178 181 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_21_178
private theorem rawpay7x174s16Bill_22_174 : ∀ u : Fin 4, Calc.Quick.Verify 22 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (174+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 174 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_22_174 : Window 22 22 7 174 177 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_22_174
private theorem rawpay7x174s16Bill_22_178 : ∀ u : Fin 4, Calc.Quick.Verify 22 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 22 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 22 (178+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 22 7 178 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_22_178 : Window 22 22 7 178 181 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_22_178
private theorem rawpay7x174s16Bill_23_174 : ∀ u : Fin 4, Calc.Quick.Verify 23 7 (174+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (174+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (174+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 174 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_23_174 : Window 23 23 7 174 177 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_23_174
private theorem rawpay7x174s16Bill_23_178 : ∀ u : Fin 4, Calc.Quick.Verify 23 7 (178+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 23 (178+u.val)) ((fun s j => 165+(15*s+7*j)/10) 23 (178+u.val)) 4275 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) 23 7 178 4 4275 (by decide +kernel)
private theorem pay7x174s16Bill_23_178 : Window 23 23 7 178 181 4275 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 165+(15*s+7*j)/10) rawpay7x174s16Bill_23_178
private theorem pay7x174s16Bill : Window 16 23 7 174 181 4275 :=
  (windowS (windowS (windowS (windowJ pay7x174s16Bill_16_174 pay7x174s16Bill_16_178) (windowJ pay7x174s16Bill_17_174 pay7x174s16Bill_17_178)) (windowS (windowJ pay7x174s16Bill_18_174 pay7x174s16Bill_18_178) (windowJ pay7x174s16Bill_19_174 pay7x174s16Bill_19_178))) (windowS (windowS (windowJ pay7x174s16Bill_20_174 pay7x174s16Bill_20_178) (windowJ pay7x174s16Bill_21_174 pay7x174s16Bill_21_178)) (windowS (windowJ pay7x174s16Bill_22_174 pay7x174s16Bill_22_178) (windowJ pay7x174s16Bill_23_174 pay7x174s16Bill_23_178))))
private theorem coeffpay7x174s16L178 : Dual 16 174 7 4275 178 208 181 97210 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x174s16L178 : Against 16 174 7 4275 181 178 208 70 :=
  single_box (by decide) coeffpay7x174s16L178
private theorem coeffpay7x174s16L209 : Dual 16 174 7 4275 209 216 181 97210 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x174s16L209 : Against 16 174 7 4275 181 209 216 70 :=
  single_box (by decide) coeffpay7x174s16L209
private theorem pay7x174s16 : Done 16 23 7 174 181 70 :=
  through (d:=35) pay7x174s16Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i pay7x174s16L178 pay7x174s16L209) (by decide)
theorem paid7from16 : Done 16 23 7 138 181 70 :=
  (glue_j (glue_j pay7x138s16 (glue_j pay7x144s16 pay7x147s16)) (glue_j pay7x156s16 (glue_j pay7x165s16 pay7x174s16)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
