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
private theorem coeffpay10x138s18L142 : Dual 18 138 10 4880 142 166 146 89742 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x138s18L142 : Against 18 138 10 4880 146 142 166 70 :=
  single_box (by decide) coeffpay10x138s18L142
private theorem coeffpay10x138s18L167 : Dual 18 138 10 4880 167 181 146 89742 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x138s18L167 : Against 18 138 10 4880 146 167 181 70 :=
  single_box (by decide) coeffpay10x138s18L167
private theorem coeffpay10x138s18L182 : Dual 18 138 10 4880 182 189 146 89742 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x138s18L182 : Against 18 138 10 4880 146 182 189 70 :=
  single_box (by decide) coeffpay10x138s18L182
private theorem coeffpay10x138s18L190 : Dual 18 138 10 4880 190 193 146 89742 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x138s18L190 : Against 18 138 10 4880 146 190 193 70 :=
  single_box (by decide) coeffpay10x138s18L190
private theorem coeffpay10x138s18L194 : Dual 18 138 10 4880 194 195 146 89742 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x138s18L194 : Against 18 138 10 4880 146 194 195 70 :=
  single_box (by decide) coeffpay10x138s18L194
private theorem pay10x138s18 : Done 18 25 10 138 146 70 :=
  through (d:=49) wBackIIIb1 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x138s18L142 pay10x138s18L167) (glue_i pay10x138s18L182 (glue_i pay10x138s18L190 pay10x138s18L194))) (by decide)
private theorem rawpay10x147s18Bill_18_147 : ∀ u : Fin 3, Calc.Quick.Verify 18 10 (147+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (147+u.val)) 4696 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 147 3 4696 (by decide +kernel)
private theorem pay10x147s18Bill_18_147 : Window 18 18 10 147 149 4696 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x147s18Bill_18_147
private theorem rawpay10x147s18Bill_19_147 : ∀ u : Fin 3, Calc.Quick.Verify 19 10 (147+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (147+u.val)) 4696 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 147 3 4696 (by decide +kernel)
private theorem pay10x147s18Bill_19_147 : Window 19 19 10 147 149 4696 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x147s18Bill_19_147
private theorem rawpay10x147s18Bill_20_147 : ∀ u : Fin 3, Calc.Quick.Verify 20 10 (147+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (147+u.val)) 4696 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 147 3 4696 (by decide +kernel)
private theorem pay10x147s18Bill_20_147 : Window 20 20 10 147 149 4696 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x147s18Bill_20_147
private theorem rawpay10x147s18Bill_21_147 : ∀ u : Fin 3, Calc.Quick.Verify 21 10 (147+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (147+u.val)) 4696 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 147 3 4696 (by decide +kernel)
private theorem pay10x147s18Bill_21_147 : Window 21 21 10 147 149 4696 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x147s18Bill_21_147
private theorem rawpay10x147s18Bill_22_147 : ∀ u : Fin 3, Calc.Quick.Verify 22 10 (147+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (147+u.val)) 4696 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 147 3 4696 (by decide +kernel)
private theorem pay10x147s18Bill_22_147 : Window 22 22 10 147 149 4696 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x147s18Bill_22_147
private theorem rawpay10x147s18Bill_23_147 : ∀ u : Fin 3, Calc.Quick.Verify 23 10 (147+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (147+u.val)) 4696 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 147 3 4696 (by decide +kernel)
private theorem pay10x147s18Bill_23_147 : Window 23 23 10 147 149 4696 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x147s18Bill_23_147
private theorem rawpay10x147s18Bill_24_147 : ∀ u : Fin 3, Calc.Quick.Verify 24 10 (147+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (147+u.val)) 4696 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 147 3 4696 (by decide +kernel)
private theorem pay10x147s18Bill_24_147 : Window 24 24 10 147 149 4696 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x147s18Bill_24_147
private theorem rawpay10x147s18Bill_25_147 : ∀ u : Fin 3, Calc.Quick.Verify 25 10 (147+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (147+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (147+u.val)) 4696 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 147 3 4696 (by decide +kernel)
private theorem pay10x147s18Bill_25_147 : Window 25 25 10 147 149 4696 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x147s18Bill_25_147
private theorem pay10x147s18Bill : Window 18 25 10 147 149 4696 :=
  (windowS (windowS (windowS pay10x147s18Bill_18_147 pay10x147s18Bill_19_147) (windowS pay10x147s18Bill_20_147 pay10x147s18Bill_21_147)) (windowS (windowS pay10x147s18Bill_22_147 pay10x147s18Bill_23_147) (windowS pay10x147s18Bill_24_147 pay10x147s18Bill_25_147)))
private theorem coeffpay10x147s18L151 : Dual 18 147 10 4696 151 177 149 106944 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s18L151 : Against 18 147 10 4696 149 151 177 70 :=
  single_box (by decide) coeffpay10x147s18L151
private theorem coeffpay10x147s18L178 : Dual 18 147 10 4696 178 192 149 106944 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s18L178 : Against 18 147 10 4696 149 178 192 70 :=
  single_box (by decide) coeffpay10x147s18L178
private theorem coeffpay10x147s18L193 : Dual 18 147 10 4696 193 200 149 106944 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s18L193 : Against 18 147 10 4696 149 193 200 70 :=
  single_box (by decide) coeffpay10x147s18L193
private theorem coeffpay10x147s18L201 : Dual 18 147 10 4696 201 205 149 106944 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s18L201 : Against 18 147 10 4696 149 201 205 70 :=
  single_box (by decide) coeffpay10x147s18L201
private theorem coeffpay10x147s18L206 : Dual 18 147 10 4696 206 206 149 106944 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s18L206 : Against 18 147 10 4696 149 206 206 70 :=
  single_box (by decide) coeffpay10x147s18L206
private theorem pay10x147s18 : Done 18 25 10 147 149 70 :=
  through (d:=57) pay10x147s18Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x147s18L151 pay10x147s18L178) (glue_i pay10x147s18L193 (glue_i pay10x147s18L201 pay10x147s18L206))) (by decide)
private theorem rawpay10x150s18Bill_18_150 : ∀ u : Fin 4, Calc.Quick.Verify 18 10 (150+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 18 (150+u.val)) ((fun s j => 180+(15*s+7*j)/10) 18 (150+u.val)) 4580 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 18 10 150 4 4580 (by decide +kernel)
private theorem pay10x150s18Bill_18_150 : Window 18 18 10 150 153 4580 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x150s18Bill_18_150
private theorem rawpay10x150s18Bill_18_154 : ∀ u : Fin 2, Calc.Quick.Verify 18 10 (154+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 18 (154+u.val)) ((fun s j => 180+(15*s+7*j)/10) 18 (154+u.val)) 4580 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 18 10 154 2 4580 (by decide +kernel)
private theorem pay10x150s18Bill_18_154 : Window 18 18 10 154 155 4580 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x150s18Bill_18_154
private theorem rawpay10x150s18Bill_19_150 : ∀ u : Fin 4, Calc.Quick.Verify 19 10 (150+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 19 (150+u.val)) ((fun s j => 180+(15*s+7*j)/10) 19 (150+u.val)) 4580 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 19 10 150 4 4580 (by decide +kernel)
private theorem pay10x150s18Bill_19_150 : Window 19 19 10 150 153 4580 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x150s18Bill_19_150
private theorem rawpay10x150s18Bill_19_154 : ∀ u : Fin 2, Calc.Quick.Verify 19 10 (154+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 19 (154+u.val)) ((fun s j => 180+(15*s+7*j)/10) 19 (154+u.val)) 4580 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 19 10 154 2 4580 (by decide +kernel)
private theorem pay10x150s18Bill_19_154 : Window 19 19 10 154 155 4580 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x150s18Bill_19_154
private theorem rawpay10x150s18Bill_20_150 : ∀ u : Fin 4, Calc.Quick.Verify 20 10 (150+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 20 (150+u.val)) ((fun s j => 180+(15*s+7*j)/10) 20 (150+u.val)) 4580 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 20 10 150 4 4580 (by decide +kernel)
private theorem pay10x150s18Bill_20_150 : Window 20 20 10 150 153 4580 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x150s18Bill_20_150
private theorem rawpay10x150s18Bill_20_154 : ∀ u : Fin 2, Calc.Quick.Verify 20 10 (154+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 20 (154+u.val)) ((fun s j => 180+(15*s+7*j)/10) 20 (154+u.val)) 4580 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 20 10 154 2 4580 (by decide +kernel)
private theorem pay10x150s18Bill_20_154 : Window 20 20 10 154 155 4580 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x150s18Bill_20_154
private theorem rawpay10x150s18Bill_21_150 : ∀ u : Fin 4, Calc.Quick.Verify 21 10 (150+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 21 (150+u.val)) ((fun s j => 180+(15*s+7*j)/10) 21 (150+u.val)) 4580 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 21 10 150 4 4580 (by decide +kernel)
private theorem pay10x150s18Bill_21_150 : Window 21 21 10 150 153 4580 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x150s18Bill_21_150
private theorem rawpay10x150s18Bill_21_154 : ∀ u : Fin 2, Calc.Quick.Verify 21 10 (154+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 21 (154+u.val)) ((fun s j => 180+(15*s+7*j)/10) 21 (154+u.val)) 4580 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 21 10 154 2 4580 (by decide +kernel)
private theorem pay10x150s18Bill_21_154 : Window 21 21 10 154 155 4580 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x150s18Bill_21_154
private theorem rawpay10x150s18Bill_22_150 : ∀ u : Fin 4, Calc.Quick.Verify 22 10 (150+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 22 (150+u.val)) ((fun s j => 180+(15*s+7*j)/10) 22 (150+u.val)) 4580 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 22 10 150 4 4580 (by decide +kernel)
private theorem pay10x150s18Bill_22_150 : Window 22 22 10 150 153 4580 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x150s18Bill_22_150
private theorem rawpay10x150s18Bill_22_154 : ∀ u : Fin 2, Calc.Quick.Verify 22 10 (154+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 22 (154+u.val)) ((fun s j => 180+(15*s+7*j)/10) 22 (154+u.val)) 4580 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 22 10 154 2 4580 (by decide +kernel)
private theorem pay10x150s18Bill_22_154 : Window 22 22 10 154 155 4580 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x150s18Bill_22_154
private theorem rawpay10x150s18Bill_23_150 : ∀ u : Fin 4, Calc.Quick.Verify 23 10 (150+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 23 (150+u.val)) ((fun s j => 180+(15*s+7*j)/10) 23 (150+u.val)) 4580 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 23 10 150 4 4580 (by decide +kernel)
private theorem pay10x150s18Bill_23_150 : Window 23 23 10 150 153 4580 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x150s18Bill_23_150
private theorem rawpay10x150s18Bill_23_154 : ∀ u : Fin 2, Calc.Quick.Verify 23 10 (154+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 23 (154+u.val)) ((fun s j => 180+(15*s+7*j)/10) 23 (154+u.val)) 4580 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 23 10 154 2 4580 (by decide +kernel)
private theorem pay10x150s18Bill_23_154 : Window 23 23 10 154 155 4580 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x150s18Bill_23_154
private theorem rawpay10x150s18Bill_24_150 : ∀ u : Fin 4, Calc.Quick.Verify 24 10 (150+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 24 (150+u.val)) ((fun s j => 180+(15*s+7*j)/10) 24 (150+u.val)) 4580 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 24 10 150 4 4580 (by decide +kernel)
private theorem pay10x150s18Bill_24_150 : Window 24 24 10 150 153 4580 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x150s18Bill_24_150
private theorem rawpay10x150s18Bill_24_154 : ∀ u : Fin 2, Calc.Quick.Verify 24 10 (154+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 24 (154+u.val)) ((fun s j => 180+(15*s+7*j)/10) 24 (154+u.val)) 4580 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 24 10 154 2 4580 (by decide +kernel)
private theorem pay10x150s18Bill_24_154 : Window 24 24 10 154 155 4580 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x150s18Bill_24_154
private theorem rawpay10x150s18Bill_25_150 : ∀ u : Fin 4, Calc.Quick.Verify 25 10 (150+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 25 (150+u.val)) ((fun s j => 180+(15*s+7*j)/10) 25 (150+u.val)) 4580 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 25 10 150 4 4580 (by decide +kernel)
private theorem pay10x150s18Bill_25_150 : Window 25 25 10 150 153 4580 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x150s18Bill_25_150
private theorem rawpay10x150s18Bill_25_154 : ∀ u : Fin 2, Calc.Quick.Verify 25 10 (154+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 25 (154+u.val)) ((fun s j => 180+(15*s+7*j)/10) 25 (154+u.val)) 4580 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 25 10 154 2 4580 (by decide +kernel)
private theorem pay10x150s18Bill_25_154 : Window 25 25 10 154 155 4580 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x150s18Bill_25_154
private theorem pay10x150s18Bill : Window 18 25 10 150 155 4580 :=
  (windowS (windowS (windowS (windowJ pay10x150s18Bill_18_150 pay10x150s18Bill_18_154) (windowJ pay10x150s18Bill_19_150 pay10x150s18Bill_19_154)) (windowS (windowJ pay10x150s18Bill_20_150 pay10x150s18Bill_20_154) (windowJ pay10x150s18Bill_21_150 pay10x150s18Bill_21_154))) (windowS (windowS (windowJ pay10x150s18Bill_22_150 pay10x150s18Bill_22_154) (windowJ pay10x150s18Bill_23_150 pay10x150s18Bill_23_154)) (windowS (windowJ pay10x150s18Bill_24_150 pay10x150s18Bill_24_154) (windowJ pay10x150s18Bill_25_150 pay10x150s18Bill_25_154))))
private theorem coeffpay10x150s18L154 : Dual 18 150 10 4580 154 182 155 113423 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x150s18L154 : Against 18 150 10 4580 155 154 182 70 :=
  single_box (by decide) coeffpay10x150s18L154
private theorem coeffpay10x150s18L183 : Dual 18 150 10 4580 183 198 155 113423 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x150s18L183 : Against 18 150 10 4580 155 183 198 70 :=
  single_box (by decide) coeffpay10x150s18L183
private theorem coeffpay10x150s18L199 : Dual 18 150 10 4580 199 206 155 113423 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x150s18L199 : Against 18 150 10 4580 155 199 206 70 :=
  single_box (by decide) coeffpay10x150s18L199
private theorem coeffpay10x150s18L207 : Dual 18 150 10 4580 207 211 155 113423 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x150s18L207 : Against 18 150 10 4580 155 207 211 70 :=
  single_box (by decide) coeffpay10x150s18L207
private theorem coeffpay10x150s18L212 : Dual 18 150 10 4580 212 215 155 113423 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x150s18L212 : Against 18 150 10 4580 155 212 215 70 :=
  single_box (by decide) coeffpay10x150s18L212
private theorem coeffpay10x150s18L216 : Dual 18 150 10 4580 216 219 155 113423 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x150s18L216 : Against 18 150 10 4580 155 216 219 70 :=
  single_box (by decide) coeffpay10x150s18L216
private theorem coeffpay10x150s18L220 : Dual 18 150 10 4580 220 223 155 113423 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x150s18L220 : Against 18 150 10 4580 155 220 223 70 :=
  single_box (by decide) coeffpay10x150s18L220
private theorem coeffpay10x150s18L224 : Dual 18 150 10 4580 224 226 155 113423 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x150s18L224 : Against 18 150 10 4580 155 224 226 70 :=
  single_box (by decide) coeffpay10x150s18L224
private theorem pay10x150s18 : Done 18 25 10 150 155 70 :=
  through (d:=71) pay10x150s18Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay10x150s18L154 pay10x150s18L183) (glue_i pay10x150s18L199 pay10x150s18L207)) (glue_i (glue_i pay10x150s18L212 pay10x150s18L216) (glue_i pay10x150s18L220 pay10x150s18L224))) (by decide)
private theorem rawpay10x156s18Bill_18_156 : ∀ u : Fin 4, Calc.Quick.Verify 18 10 (156+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 18 (156+u.val)) ((fun s j => 180+(15*s+7*j)/10) 18 (156+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 18 10 156 4 4486 (by decide +kernel)
private theorem pay10x156s18Bill_18_156 : Window 18 18 10 156 159 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_18_156
private theorem rawpay10x156s18Bill_18_160 : ∀ u : Fin 4, Calc.Quick.Verify 18 10 (160+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 18 (160+u.val)) ((fun s j => 180+(15*s+7*j)/10) 18 (160+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 18 10 160 4 4486 (by decide +kernel)
private theorem pay10x156s18Bill_18_160 : Window 18 18 10 160 163 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_18_160
private theorem rawpay10x156s18Bill_18_164 : ∀ u : Fin 1, Calc.Quick.Verify 18 10 (164+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 18 (164+u.val)) ((fun s j => 180+(15*s+7*j)/10) 18 (164+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 18 10 164 1 4486 (by decide +kernel)
private theorem pay10x156s18Bill_18_164 : Window 18 18 10 164 164 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_18_164
private theorem rawpay10x156s18Bill_19_156 : ∀ u : Fin 4, Calc.Quick.Verify 19 10 (156+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 19 (156+u.val)) ((fun s j => 180+(15*s+7*j)/10) 19 (156+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 19 10 156 4 4486 (by decide +kernel)
private theorem pay10x156s18Bill_19_156 : Window 19 19 10 156 159 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_19_156
private theorem rawpay10x156s18Bill_19_160 : ∀ u : Fin 4, Calc.Quick.Verify 19 10 (160+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 19 (160+u.val)) ((fun s j => 180+(15*s+7*j)/10) 19 (160+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 19 10 160 4 4486 (by decide +kernel)
private theorem pay10x156s18Bill_19_160 : Window 19 19 10 160 163 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_19_160
private theorem rawpay10x156s18Bill_19_164 : ∀ u : Fin 1, Calc.Quick.Verify 19 10 (164+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 19 (164+u.val)) ((fun s j => 180+(15*s+7*j)/10) 19 (164+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 19 10 164 1 4486 (by decide +kernel)
private theorem pay10x156s18Bill_19_164 : Window 19 19 10 164 164 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_19_164
private theorem rawpay10x156s18Bill_20_156 : ∀ u : Fin 4, Calc.Quick.Verify 20 10 (156+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 20 (156+u.val)) ((fun s j => 180+(15*s+7*j)/10) 20 (156+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 20 10 156 4 4486 (by decide +kernel)
private theorem pay10x156s18Bill_20_156 : Window 20 20 10 156 159 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_20_156
private theorem rawpay10x156s18Bill_20_160 : ∀ u : Fin 4, Calc.Quick.Verify 20 10 (160+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 20 (160+u.val)) ((fun s j => 180+(15*s+7*j)/10) 20 (160+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 20 10 160 4 4486 (by decide +kernel)
private theorem pay10x156s18Bill_20_160 : Window 20 20 10 160 163 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_20_160
private theorem rawpay10x156s18Bill_20_164 : ∀ u : Fin 1, Calc.Quick.Verify 20 10 (164+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 20 (164+u.val)) ((fun s j => 180+(15*s+7*j)/10) 20 (164+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 20 10 164 1 4486 (by decide +kernel)
private theorem pay10x156s18Bill_20_164 : Window 20 20 10 164 164 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_20_164
private theorem rawpay10x156s18Bill_21_156 : ∀ u : Fin 4, Calc.Quick.Verify 21 10 (156+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 21 (156+u.val)) ((fun s j => 180+(15*s+7*j)/10) 21 (156+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 21 10 156 4 4486 (by decide +kernel)
private theorem pay10x156s18Bill_21_156 : Window 21 21 10 156 159 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_21_156
private theorem rawpay10x156s18Bill_21_160 : ∀ u : Fin 4, Calc.Quick.Verify 21 10 (160+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 21 (160+u.val)) ((fun s j => 180+(15*s+7*j)/10) 21 (160+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 21 10 160 4 4486 (by decide +kernel)
private theorem pay10x156s18Bill_21_160 : Window 21 21 10 160 163 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_21_160
private theorem rawpay10x156s18Bill_21_164 : ∀ u : Fin 1, Calc.Quick.Verify 21 10 (164+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 21 (164+u.val)) ((fun s j => 180+(15*s+7*j)/10) 21 (164+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 21 10 164 1 4486 (by decide +kernel)
private theorem pay10x156s18Bill_21_164 : Window 21 21 10 164 164 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_21_164
private theorem rawpay10x156s18Bill_22_156 : ∀ u : Fin 4, Calc.Quick.Verify 22 10 (156+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 22 (156+u.val)) ((fun s j => 180+(15*s+7*j)/10) 22 (156+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 22 10 156 4 4486 (by decide +kernel)
private theorem pay10x156s18Bill_22_156 : Window 22 22 10 156 159 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_22_156
private theorem rawpay10x156s18Bill_22_160 : ∀ u : Fin 4, Calc.Quick.Verify 22 10 (160+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 22 (160+u.val)) ((fun s j => 180+(15*s+7*j)/10) 22 (160+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 22 10 160 4 4486 (by decide +kernel)
private theorem pay10x156s18Bill_22_160 : Window 22 22 10 160 163 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_22_160
private theorem rawpay10x156s18Bill_22_164 : ∀ u : Fin 1, Calc.Quick.Verify 22 10 (164+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 22 (164+u.val)) ((fun s j => 180+(15*s+7*j)/10) 22 (164+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 22 10 164 1 4486 (by decide +kernel)
private theorem pay10x156s18Bill_22_164 : Window 22 22 10 164 164 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_22_164
private theorem rawpay10x156s18Bill_23_156 : ∀ u : Fin 4, Calc.Quick.Verify 23 10 (156+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 23 (156+u.val)) ((fun s j => 180+(15*s+7*j)/10) 23 (156+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 23 10 156 4 4486 (by decide +kernel)
private theorem pay10x156s18Bill_23_156 : Window 23 23 10 156 159 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_23_156
private theorem rawpay10x156s18Bill_23_160 : ∀ u : Fin 4, Calc.Quick.Verify 23 10 (160+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 23 (160+u.val)) ((fun s j => 180+(15*s+7*j)/10) 23 (160+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 23 10 160 4 4486 (by decide +kernel)
private theorem pay10x156s18Bill_23_160 : Window 23 23 10 160 163 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_23_160
private theorem rawpay10x156s18Bill_23_164 : ∀ u : Fin 1, Calc.Quick.Verify 23 10 (164+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 23 (164+u.val)) ((fun s j => 180+(15*s+7*j)/10) 23 (164+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 23 10 164 1 4486 (by decide +kernel)
private theorem pay10x156s18Bill_23_164 : Window 23 23 10 164 164 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_23_164
private theorem rawpay10x156s18Bill_24_156 : ∀ u : Fin 4, Calc.Quick.Verify 24 10 (156+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 24 (156+u.val)) ((fun s j => 180+(15*s+7*j)/10) 24 (156+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 24 10 156 4 4486 (by decide +kernel)
private theorem pay10x156s18Bill_24_156 : Window 24 24 10 156 159 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_24_156
private theorem rawpay10x156s18Bill_24_160 : ∀ u : Fin 4, Calc.Quick.Verify 24 10 (160+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 24 (160+u.val)) ((fun s j => 180+(15*s+7*j)/10) 24 (160+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 24 10 160 4 4486 (by decide +kernel)
private theorem pay10x156s18Bill_24_160 : Window 24 24 10 160 163 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_24_160
private theorem rawpay10x156s18Bill_24_164 : ∀ u : Fin 1, Calc.Quick.Verify 24 10 (164+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 24 (164+u.val)) ((fun s j => 180+(15*s+7*j)/10) 24 (164+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 24 10 164 1 4486 (by decide +kernel)
private theorem pay10x156s18Bill_24_164 : Window 24 24 10 164 164 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_24_164
private theorem rawpay10x156s18Bill_25_156 : ∀ u : Fin 4, Calc.Quick.Verify 25 10 (156+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 25 (156+u.val)) ((fun s j => 180+(15*s+7*j)/10) 25 (156+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 25 10 156 4 4486 (by decide +kernel)
private theorem pay10x156s18Bill_25_156 : Window 25 25 10 156 159 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_25_156
private theorem rawpay10x156s18Bill_25_160 : ∀ u : Fin 4, Calc.Quick.Verify 25 10 (160+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 25 (160+u.val)) ((fun s j => 180+(15*s+7*j)/10) 25 (160+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 25 10 160 4 4486 (by decide +kernel)
private theorem pay10x156s18Bill_25_160 : Window 25 25 10 160 163 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_25_160
private theorem rawpay10x156s18Bill_25_164 : ∀ u : Fin 1, Calc.Quick.Verify 25 10 (164+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 25 (164+u.val)) ((fun s j => 180+(15*s+7*j)/10) 25 (164+u.val)) 4486 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 25 10 164 1 4486 (by decide +kernel)
private theorem pay10x156s18Bill_25_164 : Window 25 25 10 164 164 4486 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x156s18Bill_25_164
private theorem pay10x156s18Bill : Window 18 25 10 156 164 4486 :=
  (windowS (windowS (windowS (windowJ pay10x156s18Bill_18_156 (windowJ pay10x156s18Bill_18_160 pay10x156s18Bill_18_164)) (windowJ pay10x156s18Bill_19_156 (windowJ pay10x156s18Bill_19_160 pay10x156s18Bill_19_164))) (windowS (windowJ pay10x156s18Bill_20_156 (windowJ pay10x156s18Bill_20_160 pay10x156s18Bill_20_164)) (windowJ pay10x156s18Bill_21_156 (windowJ pay10x156s18Bill_21_160 pay10x156s18Bill_21_164)))) (windowS (windowS (windowJ pay10x156s18Bill_22_156 (windowJ pay10x156s18Bill_22_160 pay10x156s18Bill_22_164)) (windowJ pay10x156s18Bill_23_156 (windowJ pay10x156s18Bill_23_160 pay10x156s18Bill_23_164))) (windowS (windowJ pay10x156s18Bill_24_156 (windowJ pay10x156s18Bill_24_160 pay10x156s18Bill_24_164)) (windowJ pay10x156s18Bill_25_156 (windowJ pay10x156s18Bill_25_160 pay10x156s18Bill_25_164)))))
private theorem coeffpay10x156s18L160 : Dual 18 156 10 4486 160 189 164 127654 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x156s18L160 : Against 18 156 10 4486 164 160 189 70 :=
  single_box (by decide) coeffpay10x156s18L160
private theorem coeffpay10x156s18L190 : Dual 18 156 10 4486 190 204 164 127654 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x156s18L190 : Against 18 156 10 4486 164 190 204 70 :=
  single_box (by decide) coeffpay10x156s18L190
private theorem coeffpay10x156s18L205 : Dual 18 156 10 4486 205 213 164 127654 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x156s18L205 : Against 18 156 10 4486 164 205 213 70 :=
  single_box (by decide) coeffpay10x156s18L205
private theorem coeffpay10x156s18L214 : Dual 18 156 10 4486 214 219 164 127654 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x156s18L214 : Against 18 156 10 4486 164 214 219 70 :=
  single_box (by decide) coeffpay10x156s18L214
private theorem coeffpay10x156s18L220 : Dual 18 156 10 4486 220 225 164 127654 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x156s18L220 : Against 18 156 10 4486 164 220 225 70 :=
  single_box (by decide) coeffpay10x156s18L220
private theorem coeffpay10x156s18L226 : Dual 18 156 10 4486 226 228 164 127654 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x156s18L226 : Against 18 156 10 4486 164 226 228 70 :=
  single_box (by decide) coeffpay10x156s18L226
private theorem pay10x156s18 : Done 18 25 10 156 164 70 :=
  through (d:=64) pay10x156s18Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x156s18L160 (glue_i pay10x156s18L190 pay10x156s18L205)) (glue_i pay10x156s18L214 (glue_i pay10x156s18L220 pay10x156s18L226))) (by decide)
private theorem rawpay10x165s18Bill_18_165 : ∀ u : Fin 4, Calc.Quick.Verify 18 10 (165+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (165+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (165+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 165 4 4422 (by decide +kernel)
private theorem pay10x165s18Bill_18_165 : Window 18 18 10 165 168 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_18_165
private theorem rawpay10x165s18Bill_18_169 : ∀ u : Fin 4, Calc.Quick.Verify 18 10 (169+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (169+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (169+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 169 4 4422 (by decide +kernel)
private theorem pay10x165s18Bill_18_169 : Window 18 18 10 169 172 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_18_169
private theorem rawpay10x165s18Bill_18_173 : ∀ u : Fin 1, Calc.Quick.Verify 18 10 (173+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (173+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (173+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 173 1 4422 (by decide +kernel)
private theorem pay10x165s18Bill_18_173 : Window 18 18 10 173 173 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_18_173
private theorem rawpay10x165s18Bill_19_165 : ∀ u : Fin 4, Calc.Quick.Verify 19 10 (165+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (165+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (165+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 165 4 4422 (by decide +kernel)
private theorem pay10x165s18Bill_19_165 : Window 19 19 10 165 168 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_19_165
private theorem rawpay10x165s18Bill_19_169 : ∀ u : Fin 4, Calc.Quick.Verify 19 10 (169+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (169+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (169+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 169 4 4422 (by decide +kernel)
private theorem pay10x165s18Bill_19_169 : Window 19 19 10 169 172 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_19_169
private theorem rawpay10x165s18Bill_19_173 : ∀ u : Fin 1, Calc.Quick.Verify 19 10 (173+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (173+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (173+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 173 1 4422 (by decide +kernel)
private theorem pay10x165s18Bill_19_173 : Window 19 19 10 173 173 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_19_173
private theorem rawpay10x165s18Bill_20_165 : ∀ u : Fin 4, Calc.Quick.Verify 20 10 (165+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (165+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (165+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 165 4 4422 (by decide +kernel)
private theorem pay10x165s18Bill_20_165 : Window 20 20 10 165 168 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_20_165
private theorem rawpay10x165s18Bill_20_169 : ∀ u : Fin 4, Calc.Quick.Verify 20 10 (169+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (169+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (169+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 169 4 4422 (by decide +kernel)
private theorem pay10x165s18Bill_20_169 : Window 20 20 10 169 172 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_20_169
private theorem rawpay10x165s18Bill_20_173 : ∀ u : Fin 1, Calc.Quick.Verify 20 10 (173+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (173+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (173+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 173 1 4422 (by decide +kernel)
private theorem pay10x165s18Bill_20_173 : Window 20 20 10 173 173 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_20_173
private theorem rawpay10x165s18Bill_21_165 : ∀ u : Fin 4, Calc.Quick.Verify 21 10 (165+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (165+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (165+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 165 4 4422 (by decide +kernel)
private theorem pay10x165s18Bill_21_165 : Window 21 21 10 165 168 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_21_165
private theorem rawpay10x165s18Bill_21_169 : ∀ u : Fin 4, Calc.Quick.Verify 21 10 (169+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (169+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (169+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 169 4 4422 (by decide +kernel)
private theorem pay10x165s18Bill_21_169 : Window 21 21 10 169 172 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_21_169
private theorem rawpay10x165s18Bill_21_173 : ∀ u : Fin 1, Calc.Quick.Verify 21 10 (173+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (173+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (173+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 173 1 4422 (by decide +kernel)
private theorem pay10x165s18Bill_21_173 : Window 21 21 10 173 173 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_21_173
private theorem rawpay10x165s18Bill_22_165 : ∀ u : Fin 4, Calc.Quick.Verify 22 10 (165+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (165+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (165+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 165 4 4422 (by decide +kernel)
private theorem pay10x165s18Bill_22_165 : Window 22 22 10 165 168 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_22_165
private theorem rawpay10x165s18Bill_22_169 : ∀ u : Fin 4, Calc.Quick.Verify 22 10 (169+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (169+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (169+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 169 4 4422 (by decide +kernel)
private theorem pay10x165s18Bill_22_169 : Window 22 22 10 169 172 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_22_169
private theorem rawpay10x165s18Bill_22_173 : ∀ u : Fin 1, Calc.Quick.Verify 22 10 (173+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (173+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (173+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 173 1 4422 (by decide +kernel)
private theorem pay10x165s18Bill_22_173 : Window 22 22 10 173 173 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_22_173
private theorem rawpay10x165s18Bill_23_165 : ∀ u : Fin 4, Calc.Quick.Verify 23 10 (165+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (165+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (165+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 165 4 4422 (by decide +kernel)
private theorem pay10x165s18Bill_23_165 : Window 23 23 10 165 168 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_23_165
private theorem rawpay10x165s18Bill_23_169 : ∀ u : Fin 4, Calc.Quick.Verify 23 10 (169+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (169+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (169+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 169 4 4422 (by decide +kernel)
private theorem pay10x165s18Bill_23_169 : Window 23 23 10 169 172 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_23_169
private theorem rawpay10x165s18Bill_23_173 : ∀ u : Fin 1, Calc.Quick.Verify 23 10 (173+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (173+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (173+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 173 1 4422 (by decide +kernel)
private theorem pay10x165s18Bill_23_173 : Window 23 23 10 173 173 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_23_173
private theorem rawpay10x165s18Bill_24_165 : ∀ u : Fin 4, Calc.Quick.Verify 24 10 (165+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (165+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (165+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 165 4 4422 (by decide +kernel)
private theorem pay10x165s18Bill_24_165 : Window 24 24 10 165 168 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_24_165
private theorem rawpay10x165s18Bill_24_169 : ∀ u : Fin 4, Calc.Quick.Verify 24 10 (169+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (169+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (169+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 169 4 4422 (by decide +kernel)
private theorem pay10x165s18Bill_24_169 : Window 24 24 10 169 172 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_24_169
private theorem rawpay10x165s18Bill_24_173 : ∀ u : Fin 1, Calc.Quick.Verify 24 10 (173+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (173+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (173+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 173 1 4422 (by decide +kernel)
private theorem pay10x165s18Bill_24_173 : Window 24 24 10 173 173 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_24_173
private theorem rawpay10x165s18Bill_25_165 : ∀ u : Fin 4, Calc.Quick.Verify 25 10 (165+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (165+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (165+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 165 4 4422 (by decide +kernel)
private theorem pay10x165s18Bill_25_165 : Window 25 25 10 165 168 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_25_165
private theorem rawpay10x165s18Bill_25_169 : ∀ u : Fin 4, Calc.Quick.Verify 25 10 (169+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (169+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (169+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 169 4 4422 (by decide +kernel)
private theorem pay10x165s18Bill_25_169 : Window 25 25 10 169 172 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_25_169
private theorem rawpay10x165s18Bill_25_173 : ∀ u : Fin 1, Calc.Quick.Verify 25 10 (173+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (173+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (173+u.val)) 4422 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 173 1 4422 (by decide +kernel)
private theorem pay10x165s18Bill_25_173 : Window 25 25 10 173 173 4422 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x165s18Bill_25_173
private theorem pay10x165s18Bill : Window 18 25 10 165 173 4422 :=
  (windowS (windowS (windowS (windowJ pay10x165s18Bill_18_165 (windowJ pay10x165s18Bill_18_169 pay10x165s18Bill_18_173)) (windowJ pay10x165s18Bill_19_165 (windowJ pay10x165s18Bill_19_169 pay10x165s18Bill_19_173))) (windowS (windowJ pay10x165s18Bill_20_165 (windowJ pay10x165s18Bill_20_169 pay10x165s18Bill_20_173)) (windowJ pay10x165s18Bill_21_165 (windowJ pay10x165s18Bill_21_169 pay10x165s18Bill_21_173)))) (windowS (windowS (windowJ pay10x165s18Bill_22_165 (windowJ pay10x165s18Bill_22_169 pay10x165s18Bill_22_173)) (windowJ pay10x165s18Bill_23_165 (windowJ pay10x165s18Bill_23_169 pay10x165s18Bill_23_173))) (windowS (windowJ pay10x165s18Bill_24_165 (windowJ pay10x165s18Bill_24_169 pay10x165s18Bill_24_173)) (windowJ pay10x165s18Bill_25_165 (windowJ pay10x165s18Bill_25_169 pay10x165s18Bill_25_173)))))
private theorem coeffpay10x165s18L169 : Dual 18 165 10 4422 169 197 173 152631 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x165s18L169 : Against 18 165 10 4422 173 169 197 70 :=
  single_box (by decide) coeffpay10x165s18L169
private theorem coeffpay10x165s18L198 : Dual 18 165 10 4422 198 211 173 152631 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x165s18L198 : Against 18 165 10 4422 173 198 211 70 :=
  single_box (by decide) coeffpay10x165s18L198
private theorem coeffpay10x165s18L212 : Dual 18 165 10 4422 212 219 173 152631 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x165s18L212 : Against 18 165 10 4422 173 212 219 70 :=
  single_box (by decide) coeffpay10x165s18L212
private theorem coeffpay10x165s18L220 : Dual 18 165 10 4422 220 226 173 152631 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x165s18L220 : Against 18 165 10 4422 173 220 226 70 :=
  single_box (by decide) coeffpay10x165s18L220
private theorem coeffpay10x165s18L227 : Dual 18 165 10 4422 227 230 173 152631 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x165s18L227 : Against 18 165 10 4422 173 227 230 70 :=
  single_box (by decide) coeffpay10x165s18L227
private theorem pay10x165s18 : Done 18 25 10 165 173 70 :=
  through (d:=57) pay10x165s18Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x165s18L169 pay10x165s18L198) (glue_i pay10x165s18L212 (glue_i pay10x165s18L220 pay10x165s18L227))) (by decide)
private theorem rawpay10x174s18Bill_18_174 : ∀ u : Fin 4, Calc.Quick.Verify 18 10 (174+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (174+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (174+u.val)) 4287 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 174 4 4287 (by decide +kernel)
private theorem pay10x174s18Bill_18_174 : Window 18 18 10 174 177 4287 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s18Bill_18_174
private theorem rawpay10x174s18Bill_18_178 : ∀ u : Fin 4, Calc.Quick.Verify 18 10 (178+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 18 (178+u.val)) ((fun s j => 175+(15*s+7*j)/10) 18 (178+u.val)) 4287 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 18 10 178 4 4287 (by decide +kernel)
private theorem pay10x174s18Bill_18_178 : Window 18 18 10 178 181 4287 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s18Bill_18_178
private theorem rawpay10x174s18Bill_19_174 : ∀ u : Fin 4, Calc.Quick.Verify 19 10 (174+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (174+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (174+u.val)) 4287 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 174 4 4287 (by decide +kernel)
private theorem pay10x174s18Bill_19_174 : Window 19 19 10 174 177 4287 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s18Bill_19_174
private theorem rawpay10x174s18Bill_19_178 : ∀ u : Fin 4, Calc.Quick.Verify 19 10 (178+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 19 (178+u.val)) ((fun s j => 175+(15*s+7*j)/10) 19 (178+u.val)) 4287 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 19 10 178 4 4287 (by decide +kernel)
private theorem pay10x174s18Bill_19_178 : Window 19 19 10 178 181 4287 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s18Bill_19_178
private theorem rawpay10x174s18Bill_20_174 : ∀ u : Fin 4, Calc.Quick.Verify 20 10 (174+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (174+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (174+u.val)) 4287 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 174 4 4287 (by decide +kernel)
private theorem pay10x174s18Bill_20_174 : Window 20 20 10 174 177 4287 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s18Bill_20_174
private theorem rawpay10x174s18Bill_20_178 : ∀ u : Fin 4, Calc.Quick.Verify 20 10 (178+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 20 (178+u.val)) ((fun s j => 175+(15*s+7*j)/10) 20 (178+u.val)) 4287 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 20 10 178 4 4287 (by decide +kernel)
private theorem pay10x174s18Bill_20_178 : Window 20 20 10 178 181 4287 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s18Bill_20_178
private theorem rawpay10x174s18Bill_21_174 : ∀ u : Fin 4, Calc.Quick.Verify 21 10 (174+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (174+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (174+u.val)) 4287 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 174 4 4287 (by decide +kernel)
private theorem pay10x174s18Bill_21_174 : Window 21 21 10 174 177 4287 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s18Bill_21_174
private theorem rawpay10x174s18Bill_21_178 : ∀ u : Fin 4, Calc.Quick.Verify 21 10 (178+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 21 (178+u.val)) ((fun s j => 175+(15*s+7*j)/10) 21 (178+u.val)) 4287 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 21 10 178 4 4287 (by decide +kernel)
private theorem pay10x174s18Bill_21_178 : Window 21 21 10 178 181 4287 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s18Bill_21_178
private theorem rawpay10x174s18Bill_22_174 : ∀ u : Fin 4, Calc.Quick.Verify 22 10 (174+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (174+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (174+u.val)) 4287 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 174 4 4287 (by decide +kernel)
private theorem pay10x174s18Bill_22_174 : Window 22 22 10 174 177 4287 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s18Bill_22_174
private theorem rawpay10x174s18Bill_22_178 : ∀ u : Fin 4, Calc.Quick.Verify 22 10 (178+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 22 (178+u.val)) ((fun s j => 175+(15*s+7*j)/10) 22 (178+u.val)) 4287 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 22 10 178 4 4287 (by decide +kernel)
private theorem pay10x174s18Bill_22_178 : Window 22 22 10 178 181 4287 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s18Bill_22_178
private theorem rawpay10x174s18Bill_23_174 : ∀ u : Fin 4, Calc.Quick.Verify 23 10 (174+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (174+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (174+u.val)) 4287 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 174 4 4287 (by decide +kernel)
private theorem pay10x174s18Bill_23_174 : Window 23 23 10 174 177 4287 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s18Bill_23_174
private theorem rawpay10x174s18Bill_23_178 : ∀ u : Fin 4, Calc.Quick.Verify 23 10 (178+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 23 (178+u.val)) ((fun s j => 175+(15*s+7*j)/10) 23 (178+u.val)) 4287 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 23 10 178 4 4287 (by decide +kernel)
private theorem pay10x174s18Bill_23_178 : Window 23 23 10 178 181 4287 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s18Bill_23_178
private theorem rawpay10x174s18Bill_24_174 : ∀ u : Fin 4, Calc.Quick.Verify 24 10 (174+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (174+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (174+u.val)) 4287 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 174 4 4287 (by decide +kernel)
private theorem pay10x174s18Bill_24_174 : Window 24 24 10 174 177 4287 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s18Bill_24_174
private theorem rawpay10x174s18Bill_24_178 : ∀ u : Fin 4, Calc.Quick.Verify 24 10 (178+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 24 (178+u.val)) ((fun s j => 175+(15*s+7*j)/10) 24 (178+u.val)) 4287 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 24 10 178 4 4287 (by decide +kernel)
private theorem pay10x174s18Bill_24_178 : Window 24 24 10 178 181 4287 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s18Bill_24_178
private theorem rawpay10x174s18Bill_25_174 : ∀ u : Fin 4, Calc.Quick.Verify 25 10 (174+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (174+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (174+u.val)) 4287 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 174 4 4287 (by decide +kernel)
private theorem pay10x174s18Bill_25_174 : Window 25 25 10 174 177 4287 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s18Bill_25_174
private theorem rawpay10x174s18Bill_25_178 : ∀ u : Fin 4, Calc.Quick.Verify 25 10 (178+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 25 (178+u.val)) ((fun s j => 175+(15*s+7*j)/10) 25 (178+u.val)) 4287 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 25 10 178 4 4287 (by decide +kernel)
private theorem pay10x174s18Bill_25_178 : Window 25 25 10 178 181 4287 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x174s18Bill_25_178
private theorem pay10x174s18Bill : Window 18 25 10 174 181 4287 :=
  (windowS (windowS (windowS (windowJ pay10x174s18Bill_18_174 pay10x174s18Bill_18_178) (windowJ pay10x174s18Bill_19_174 pay10x174s18Bill_19_178)) (windowS (windowJ pay10x174s18Bill_20_174 pay10x174s18Bill_20_178) (windowJ pay10x174s18Bill_21_174 pay10x174s18Bill_21_178))) (windowS (windowS (windowJ pay10x174s18Bill_22_174 pay10x174s18Bill_22_178) (windowJ pay10x174s18Bill_23_174 pay10x174s18Bill_23_178)) (windowS (windowJ pay10x174s18Bill_24_174 pay10x174s18Bill_24_178) (windowJ pay10x174s18Bill_25_174 pay10x174s18Bill_25_178))))
private theorem coeffpay10x174s18L178 : Dual 18 174 10 4287 178 210 181 182810 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x174s18L178 : Against 18 174 10 4287 181 178 210 70 :=
  single_box (by decide) coeffpay10x174s18L178
private theorem coeffpay10x174s18L211 : Dual 18 174 10 4287 211 218 181 182810 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x174s18L211 : Against 18 174 10 4287 181 211 218 70 :=
  single_box (by decide) coeffpay10x174s18L211
private theorem pay10x174s18 : Done 18 25 10 174 181 70 :=
  through (d:=37) pay10x174s18Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i pay10x174s18L178 pay10x174s18L211) (by decide)
theorem paid10from18 : Done 18 25 10 138 181 70 :=
  (glue_j (glue_j pay10x138s18 (glue_j pay10x147s18 pay10x150s18)) (glue_j pay10x156s18 (glue_j pay10x165s18 pay10x174s18)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
