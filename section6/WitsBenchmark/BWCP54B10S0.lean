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
private theorem rawpay10x138s0Bill_0_138 : ∀ u : Fin 4, Calc.Quick.Verify 0 10 (138+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 0 (138+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (138+u.val)) 4791 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 10 138 4 4791 (by decide +kernel)
private theorem pay10x138s0Bill_0_138 : Window 0 0 10 138 141 4791 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x138s0Bill_0_138
private theorem rawpay10x138s0Bill_0_142 : ∀ u : Fin 4, Calc.Quick.Verify 0 10 (142+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 0 (142+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (142+u.val)) 4791 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 10 142 4 4791 (by decide +kernel)
private theorem pay10x138s0Bill_0_142 : Window 0 0 10 142 145 4791 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x138s0Bill_0_142
private theorem rawpay10x138s0Bill_0_146 : ∀ u : Fin 1, Calc.Quick.Verify 0 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 0 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (146+u.val)) 4791 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 10 146 1 4791 (by decide +kernel)
private theorem pay10x138s0Bill_0_146 : Window 0 0 10 146 146 4791 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x138s0Bill_0_146
private theorem rawpay10x138s0Bill_1_138 : ∀ u : Fin 4, Calc.Quick.Verify 1 10 (138+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 1 (138+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (138+u.val)) 4791 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 10 138 4 4791 (by decide +kernel)
private theorem pay10x138s0Bill_1_138 : Window 1 1 10 138 141 4791 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x138s0Bill_1_138
private theorem rawpay10x138s0Bill_1_142 : ∀ u : Fin 4, Calc.Quick.Verify 1 10 (142+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 1 (142+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (142+u.val)) 4791 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 10 142 4 4791 (by decide +kernel)
private theorem pay10x138s0Bill_1_142 : Window 1 1 10 142 145 4791 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x138s0Bill_1_142
private theorem rawpay10x138s0Bill_1_146 : ∀ u : Fin 1, Calc.Quick.Verify 1 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 1 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (146+u.val)) 4791 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 10 146 1 4791 (by decide +kernel)
private theorem pay10x138s0Bill_1_146 : Window 1 1 10 146 146 4791 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x138s0Bill_1_146
private theorem rawpay10x138s0Bill_2_138 : ∀ u : Fin 4, Calc.Quick.Verify 2 10 (138+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 2 (138+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (138+u.val)) 4791 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 10 138 4 4791 (by decide +kernel)
private theorem pay10x138s0Bill_2_138 : Window 2 2 10 138 141 4791 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x138s0Bill_2_138
private theorem rawpay10x138s0Bill_2_142 : ∀ u : Fin 4, Calc.Quick.Verify 2 10 (142+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 2 (142+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (142+u.val)) 4791 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 10 142 4 4791 (by decide +kernel)
private theorem pay10x138s0Bill_2_142 : Window 2 2 10 142 145 4791 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x138s0Bill_2_142
private theorem rawpay10x138s0Bill_2_146 : ∀ u : Fin 1, Calc.Quick.Verify 2 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 2 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (146+u.val)) 4791 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 10 146 1 4791 (by decide +kernel)
private theorem pay10x138s0Bill_2_146 : Window 2 2 10 146 146 4791 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x138s0Bill_2_146
private theorem rawpay10x138s0Bill_3_138 : ∀ u : Fin 4, Calc.Quick.Verify 3 10 (138+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 3 (138+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (138+u.val)) 4791 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 10 138 4 4791 (by decide +kernel)
private theorem pay10x138s0Bill_3_138 : Window 3 3 10 138 141 4791 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x138s0Bill_3_138
private theorem rawpay10x138s0Bill_3_142 : ∀ u : Fin 4, Calc.Quick.Verify 3 10 (142+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 3 (142+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (142+u.val)) 4791 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 10 142 4 4791 (by decide +kernel)
private theorem pay10x138s0Bill_3_142 : Window 3 3 10 142 145 4791 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x138s0Bill_3_142
private theorem rawpay10x138s0Bill_3_146 : ∀ u : Fin 1, Calc.Quick.Verify 3 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 3 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (146+u.val)) 4791 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 10 146 1 4791 (by decide +kernel)
private theorem pay10x138s0Bill_3_146 : Window 3 3 10 146 146 4791 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x138s0Bill_3_146
private theorem rawpay10x138s0Bill_4_138 : ∀ u : Fin 4, Calc.Quick.Verify 4 10 (138+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 4 (138+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (138+u.val)) 4791 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 10 138 4 4791 (by decide +kernel)
private theorem pay10x138s0Bill_4_138 : Window 4 4 10 138 141 4791 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x138s0Bill_4_138
private theorem rawpay10x138s0Bill_4_142 : ∀ u : Fin 4, Calc.Quick.Verify 4 10 (142+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 4 (142+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (142+u.val)) 4791 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 10 142 4 4791 (by decide +kernel)
private theorem pay10x138s0Bill_4_142 : Window 4 4 10 142 145 4791 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x138s0Bill_4_142
private theorem rawpay10x138s0Bill_4_146 : ∀ u : Fin 1, Calc.Quick.Verify 4 10 (146+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 4 (146+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (146+u.val)) 4791 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 10 146 1 4791 (by decide +kernel)
private theorem pay10x138s0Bill_4_146 : Window 4 4 10 146 146 4791 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x138s0Bill_4_146
private theorem pay10x138s0Bill : Window 0 4 10 138 146 4791 :=
  (windowS (windowS (windowJ pay10x138s0Bill_0_138 (windowJ pay10x138s0Bill_0_142 pay10x138s0Bill_0_146)) (windowJ pay10x138s0Bill_1_138 (windowJ pay10x138s0Bill_1_142 pay10x138s0Bill_1_146))) (windowS (windowJ pay10x138s0Bill_2_138 (windowJ pay10x138s0Bill_2_142 pay10x138s0Bill_2_146)) (windowS (windowJ pay10x138s0Bill_3_138 (windowJ pay10x138s0Bill_3_142 pay10x138s0Bill_3_146)) (windowJ pay10x138s0Bill_4_138 (windowJ pay10x138s0Bill_4_142 pay10x138s0Bill_4_146)))))
private theorem pay10x138s0 : Done 0 4 10 138 146 70 :=
  under pay10x138s0Bill (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem coeffpay10x147s0L151 : Dual 0 147 10 4588 151 166 150 31715 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s0L151 : Against 0 147 10 4588 150 151 166 70 :=
  single_box (by decide) coeffpay10x147s0L151
private theorem coeffpay10x147s0L167 : Dual 0 147 10 4588 167 176 150 31715 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s0L167 : Against 0 147 10 4588 150 167 176 70 :=
  single_box (by decide) coeffpay10x147s0L167
private theorem coeffpay10x147s0L177 : Dual 0 147 10 4588 177 181 150 31715 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s0L177 : Against 0 147 10 4588 150 177 181 70 :=
  single_box (by decide) coeffpay10x147s0L177
private theorem coeffpay10x147s0L182 : Dual 0 147 10 4588 182 184 150 31715 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x147s0L182 : Against 0 147 10 4588 150 182 184 70 :=
  single_box (by decide) coeffpay10x147s0L182
private theorem pay10x147s0 : Done 0 4 10 147 150 70 :=
  through (d:=34) wBackIII2 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x147s0L151 pay10x147s0L167) (glue_i pay10x147s0L177 pay10x147s0L182)) (by decide)
private theorem rawpay10x151s0Bill_0_151 : ∀ u : Fin 4, Calc.Quick.Verify 0 10 (151+u.val)
    ((fun s j => 159+(15*s+7*j)/10) 0 (151+u.val)) ((fun s j => 191+(15*s+7*j)/10) 0 (151+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) 0 10 151 4 4400 (by decide +kernel)
private theorem pay10x151s0Bill_0_151 : Window 0 0 10 151 154 4400 :=
  Calc.BackProof.stripe (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) rawpay10x151s0Bill_0_151
private theorem rawpay10x151s0Bill_0_155 : ∀ u : Fin 4, Calc.Quick.Verify 0 10 (155+u.val)
    ((fun s j => 159+(15*s+7*j)/10) 0 (155+u.val)) ((fun s j => 191+(15*s+7*j)/10) 0 (155+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) 0 10 155 4 4400 (by decide +kernel)
private theorem pay10x151s0Bill_0_155 : Window 0 0 10 155 158 4400 :=
  Calc.BackProof.stripe (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) rawpay10x151s0Bill_0_155
private theorem rawpay10x151s0Bill_0_159 : ∀ u : Fin 1, Calc.Quick.Verify 0 10 (159+u.val)
    ((fun s j => 159+(15*s+7*j)/10) 0 (159+u.val)) ((fun s j => 191+(15*s+7*j)/10) 0 (159+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) 0 10 159 1 4400 (by decide +kernel)
private theorem pay10x151s0Bill_0_159 : Window 0 0 10 159 159 4400 :=
  Calc.BackProof.stripe (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) rawpay10x151s0Bill_0_159
private theorem rawpay10x151s0Bill_1_151 : ∀ u : Fin 4, Calc.Quick.Verify 1 10 (151+u.val)
    ((fun s j => 159+(15*s+7*j)/10) 1 (151+u.val)) ((fun s j => 191+(15*s+7*j)/10) 1 (151+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) 1 10 151 4 4400 (by decide +kernel)
private theorem pay10x151s0Bill_1_151 : Window 1 1 10 151 154 4400 :=
  Calc.BackProof.stripe (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) rawpay10x151s0Bill_1_151
private theorem rawpay10x151s0Bill_1_155 : ∀ u : Fin 4, Calc.Quick.Verify 1 10 (155+u.val)
    ((fun s j => 159+(15*s+7*j)/10) 1 (155+u.val)) ((fun s j => 191+(15*s+7*j)/10) 1 (155+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) 1 10 155 4 4400 (by decide +kernel)
private theorem pay10x151s0Bill_1_155 : Window 1 1 10 155 158 4400 :=
  Calc.BackProof.stripe (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) rawpay10x151s0Bill_1_155
private theorem rawpay10x151s0Bill_1_159 : ∀ u : Fin 1, Calc.Quick.Verify 1 10 (159+u.val)
    ((fun s j => 159+(15*s+7*j)/10) 1 (159+u.val)) ((fun s j => 191+(15*s+7*j)/10) 1 (159+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) 1 10 159 1 4400 (by decide +kernel)
private theorem pay10x151s0Bill_1_159 : Window 1 1 10 159 159 4400 :=
  Calc.BackProof.stripe (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) rawpay10x151s0Bill_1_159
private theorem rawpay10x151s0Bill_2_151 : ∀ u : Fin 4, Calc.Quick.Verify 2 10 (151+u.val)
    ((fun s j => 159+(15*s+7*j)/10) 2 (151+u.val)) ((fun s j => 191+(15*s+7*j)/10) 2 (151+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) 2 10 151 4 4400 (by decide +kernel)
private theorem pay10x151s0Bill_2_151 : Window 2 2 10 151 154 4400 :=
  Calc.BackProof.stripe (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) rawpay10x151s0Bill_2_151
private theorem rawpay10x151s0Bill_2_155 : ∀ u : Fin 4, Calc.Quick.Verify 2 10 (155+u.val)
    ((fun s j => 159+(15*s+7*j)/10) 2 (155+u.val)) ((fun s j => 191+(15*s+7*j)/10) 2 (155+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) 2 10 155 4 4400 (by decide +kernel)
private theorem pay10x151s0Bill_2_155 : Window 2 2 10 155 158 4400 :=
  Calc.BackProof.stripe (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) rawpay10x151s0Bill_2_155
private theorem rawpay10x151s0Bill_2_159 : ∀ u : Fin 1, Calc.Quick.Verify 2 10 (159+u.val)
    ((fun s j => 159+(15*s+7*j)/10) 2 (159+u.val)) ((fun s j => 191+(15*s+7*j)/10) 2 (159+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) 2 10 159 1 4400 (by decide +kernel)
private theorem pay10x151s0Bill_2_159 : Window 2 2 10 159 159 4400 :=
  Calc.BackProof.stripe (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) rawpay10x151s0Bill_2_159
private theorem rawpay10x151s0Bill_3_151 : ∀ u : Fin 4, Calc.Quick.Verify 3 10 (151+u.val)
    ((fun s j => 159+(15*s+7*j)/10) 3 (151+u.val)) ((fun s j => 191+(15*s+7*j)/10) 3 (151+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) 3 10 151 4 4400 (by decide +kernel)
private theorem pay10x151s0Bill_3_151 : Window 3 3 10 151 154 4400 :=
  Calc.BackProof.stripe (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) rawpay10x151s0Bill_3_151
private theorem rawpay10x151s0Bill_3_155 : ∀ u : Fin 4, Calc.Quick.Verify 3 10 (155+u.val)
    ((fun s j => 159+(15*s+7*j)/10) 3 (155+u.val)) ((fun s j => 191+(15*s+7*j)/10) 3 (155+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) 3 10 155 4 4400 (by decide +kernel)
private theorem pay10x151s0Bill_3_155 : Window 3 3 10 155 158 4400 :=
  Calc.BackProof.stripe (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) rawpay10x151s0Bill_3_155
private theorem rawpay10x151s0Bill_3_159 : ∀ u : Fin 1, Calc.Quick.Verify 3 10 (159+u.val)
    ((fun s j => 159+(15*s+7*j)/10) 3 (159+u.val)) ((fun s j => 191+(15*s+7*j)/10) 3 (159+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) 3 10 159 1 4400 (by decide +kernel)
private theorem pay10x151s0Bill_3_159 : Window 3 3 10 159 159 4400 :=
  Calc.BackProof.stripe (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) rawpay10x151s0Bill_3_159
private theorem rawpay10x151s0Bill_4_151 : ∀ u : Fin 4, Calc.Quick.Verify 4 10 (151+u.val)
    ((fun s j => 159+(15*s+7*j)/10) 4 (151+u.val)) ((fun s j => 191+(15*s+7*j)/10) 4 (151+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) 4 10 151 4 4400 (by decide +kernel)
private theorem pay10x151s0Bill_4_151 : Window 4 4 10 151 154 4400 :=
  Calc.BackProof.stripe (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) rawpay10x151s0Bill_4_151
private theorem rawpay10x151s0Bill_4_155 : ∀ u : Fin 4, Calc.Quick.Verify 4 10 (155+u.val)
    ((fun s j => 159+(15*s+7*j)/10) 4 (155+u.val)) ((fun s j => 191+(15*s+7*j)/10) 4 (155+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) 4 10 155 4 4400 (by decide +kernel)
private theorem pay10x151s0Bill_4_155 : Window 4 4 10 155 158 4400 :=
  Calc.BackProof.stripe (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) rawpay10x151s0Bill_4_155
private theorem rawpay10x151s0Bill_4_159 : ∀ u : Fin 1, Calc.Quick.Verify 4 10 (159+u.val)
    ((fun s j => 159+(15*s+7*j)/10) 4 (159+u.val)) ((fun s j => 191+(15*s+7*j)/10) 4 (159+u.val)) 4400 := 
  @BW.Verify.strip_ok (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) 4 10 159 1 4400 (by decide +kernel)
private theorem pay10x151s0Bill_4_159 : Window 4 4 10 159 159 4400 :=
  Calc.BackProof.stripe (fun s j => 159+(15*s+7*j)/10) (fun s j => 191+(15*s+7*j)/10) rawpay10x151s0Bill_4_159
private theorem pay10x151s0Bill : Window 0 4 10 151 159 4400 :=
  (windowS (windowS (windowJ pay10x151s0Bill_0_151 (windowJ pay10x151s0Bill_0_155 pay10x151s0Bill_0_159)) (windowJ pay10x151s0Bill_1_151 (windowJ pay10x151s0Bill_1_155 pay10x151s0Bill_1_159))) (windowS (windowJ pay10x151s0Bill_2_151 (windowJ pay10x151s0Bill_2_155 pay10x151s0Bill_2_159)) (windowS (windowJ pay10x151s0Bill_3_151 (windowJ pay10x151s0Bill_3_155 pay10x151s0Bill_3_159)) (windowJ pay10x151s0Bill_4_151 (windowJ pay10x151s0Bill_4_155 pay10x151s0Bill_4_159)))))
private theorem coeffpay10x151s0L155 : Dual 0 151 10 4400 155 176 159 33771 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x151s0L155 : Against 0 151 10 4400 159 155 176 70 :=
  single_box (by decide) coeffpay10x151s0L155
private theorem coeffpay10x151s0L177 : Dual 0 151 10 4400 177 188 159 33771 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x151s0L177 : Against 0 151 10 4400 159 177 188 70 :=
  single_box (by decide) coeffpay10x151s0L177
private theorem coeffpay10x151s0L189 : Dual 0 151 10 4400 189 196 159 33771 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x151s0L189 : Against 0 151 10 4400 159 189 196 70 :=
  single_box (by decide) coeffpay10x151s0L189
private theorem coeffpay10x151s0L197 : Dual 0 151 10 4400 197 202 159 33771 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x151s0L197 : Against 0 151 10 4400 159 197 202 70 :=
  single_box (by decide) coeffpay10x151s0L197
private theorem coeffpay10x151s0L203 : Dual 0 151 10 4400 203 208 159 33771 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x151s0L203 : Against 0 151 10 4400 159 203 208 70 :=
  single_box (by decide) coeffpay10x151s0L203
private theorem coeffpay10x151s0L209 : Dual 0 151 10 4400 209 213 159 33771 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x151s0L209 : Against 0 151 10 4400 159 209 213 70 :=
  single_box (by decide) coeffpay10x151s0L209
private theorem pay10x151s0 : Done 0 4 10 151 159 70 :=
  through (d:=54) pay10x151s0Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x151s0L155 (glue_i pay10x151s0L177 pay10x151s0L189)) (glue_i pay10x151s0L197 (glue_i pay10x151s0L203 pay10x151s0L209))) (by decide)
private theorem rawpay10x160s0Bill_0_160 : ∀ u : Fin 4, Calc.Quick.Verify 0 10 (160+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 0 (160+u.val)) ((fun s j => 180+(15*s+7*j)/10) 0 (160+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 0 10 160 4 4393 (by decide +kernel)
private theorem pay10x160s0Bill_0_160 : Window 0 0 10 160 163 4393 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x160s0Bill_0_160
private theorem rawpay10x160s0Bill_0_164 : ∀ u : Fin 2, Calc.Quick.Verify 0 10 (164+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 0 (164+u.val)) ((fun s j => 180+(15*s+7*j)/10) 0 (164+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 0 10 164 2 4393 (by decide +kernel)
private theorem pay10x160s0Bill_0_164 : Window 0 0 10 164 165 4393 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x160s0Bill_0_164
private theorem rawpay10x160s0Bill_1_160 : ∀ u : Fin 4, Calc.Quick.Verify 1 10 (160+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 1 (160+u.val)) ((fun s j => 180+(15*s+7*j)/10) 1 (160+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 1 10 160 4 4393 (by decide +kernel)
private theorem pay10x160s0Bill_1_160 : Window 1 1 10 160 163 4393 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x160s0Bill_1_160
private theorem rawpay10x160s0Bill_1_164 : ∀ u : Fin 2, Calc.Quick.Verify 1 10 (164+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 1 (164+u.val)) ((fun s j => 180+(15*s+7*j)/10) 1 (164+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 1 10 164 2 4393 (by decide +kernel)
private theorem pay10x160s0Bill_1_164 : Window 1 1 10 164 165 4393 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x160s0Bill_1_164
private theorem rawpay10x160s0Bill_2_160 : ∀ u : Fin 4, Calc.Quick.Verify 2 10 (160+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 2 (160+u.val)) ((fun s j => 180+(15*s+7*j)/10) 2 (160+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 2 10 160 4 4393 (by decide +kernel)
private theorem pay10x160s0Bill_2_160 : Window 2 2 10 160 163 4393 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x160s0Bill_2_160
private theorem rawpay10x160s0Bill_2_164 : ∀ u : Fin 2, Calc.Quick.Verify 2 10 (164+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 2 (164+u.val)) ((fun s j => 180+(15*s+7*j)/10) 2 (164+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 2 10 164 2 4393 (by decide +kernel)
private theorem pay10x160s0Bill_2_164 : Window 2 2 10 164 165 4393 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x160s0Bill_2_164
private theorem rawpay10x160s0Bill_3_160 : ∀ u : Fin 4, Calc.Quick.Verify 3 10 (160+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 3 (160+u.val)) ((fun s j => 180+(15*s+7*j)/10) 3 (160+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 3 10 160 4 4393 (by decide +kernel)
private theorem pay10x160s0Bill_3_160 : Window 3 3 10 160 163 4393 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x160s0Bill_3_160
private theorem rawpay10x160s0Bill_3_164 : ∀ u : Fin 2, Calc.Quick.Verify 3 10 (164+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 3 (164+u.val)) ((fun s j => 180+(15*s+7*j)/10) 3 (164+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 3 10 164 2 4393 (by decide +kernel)
private theorem pay10x160s0Bill_3_164 : Window 3 3 10 164 165 4393 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x160s0Bill_3_164
private theorem rawpay10x160s0Bill_4_160 : ∀ u : Fin 4, Calc.Quick.Verify 4 10 (160+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 4 (160+u.val)) ((fun s j => 180+(15*s+7*j)/10) 4 (160+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 4 10 160 4 4393 (by decide +kernel)
private theorem pay10x160s0Bill_4_160 : Window 4 4 10 160 163 4393 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x160s0Bill_4_160
private theorem rawpay10x160s0Bill_4_164 : ∀ u : Fin 2, Calc.Quick.Verify 4 10 (164+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 4 (164+u.val)) ((fun s j => 180+(15*s+7*j)/10) 4 (164+u.val)) 4393 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 4 10 164 2 4393 (by decide +kernel)
private theorem pay10x160s0Bill_4_164 : Window 4 4 10 164 165 4393 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x160s0Bill_4_164
private theorem pay10x160s0Bill : Window 0 4 10 160 165 4393 :=
  (windowS (windowS (windowJ pay10x160s0Bill_0_160 pay10x160s0Bill_0_164) (windowJ pay10x160s0Bill_1_160 pay10x160s0Bill_1_164)) (windowS (windowJ pay10x160s0Bill_2_160 pay10x160s0Bill_2_164) (windowS (windowJ pay10x160s0Bill_3_160 pay10x160s0Bill_3_164) (windowJ pay10x160s0Bill_4_160 pay10x160s0Bill_4_164))))
private theorem coeffpay10x160s0L164 : Dual 0 160 10 4393 164 182 165 38935 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x160s0L164 : Against 0 160 10 4393 165 164 182 70 :=
  single_box (by decide) coeffpay10x160s0L164
private theorem coeffpay10x160s0L183 : Dual 0 160 10 4393 183 192 165 38935 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x160s0L183 : Against 0 160 10 4393 165 183 192 70 :=
  single_box (by decide) coeffpay10x160s0L183
private theorem coeffpay10x160s0L193 : Dual 0 160 10 4393 193 198 165 38935 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x160s0L193 : Against 0 160 10 4393 165 193 198 70 :=
  single_box (by decide) coeffpay10x160s0L193
private theorem coeffpay10x160s0L199 : Dual 0 160 10 4393 199 202 165 38935 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x160s0L199 : Against 0 160 10 4393 165 199 202 70 :=
  single_box (by decide) coeffpay10x160s0L199
private theorem coeffpay10x160s0L203 : Dual 0 160 10 4393 203 206 165 38935 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x160s0L203 : Against 0 160 10 4393 165 203 206 70 :=
  single_box (by decide) coeffpay10x160s0L203
private theorem coeffpay10x160s0L207 : Dual 0 160 10 4393 207 210 165 38935 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x160s0L207 : Against 0 160 10 4393 165 207 210 70 :=
  single_box (by decide) coeffpay10x160s0L207
private theorem coeffpay10x160s0L211 : Dual 0 160 10 4393 211 214 165 38935 32 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x160s0L211 : Against 0 160 10 4393 165 211 214 70 :=
  single_box (by decide) coeffpay10x160s0L211
private theorem coeffpay10x160s0L215 : Dual 0 160 10 4393 215 218 165 38935 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x160s0L215 : Against 0 160 10 4393 165 215 218 70 :=
  single_box (by decide) coeffpay10x160s0L215
private theorem pay10x160s0 : Done 0 4 10 160 165 70 :=
  through (d:=53) pay10x160s0Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay10x160s0L164 pay10x160s0L183) (glue_i pay10x160s0L193 pay10x160s0L199)) (glue_i (glue_i pay10x160s0L203 pay10x160s0L207) (glue_i pay10x160s0L211 pay10x160s0L215))) (by decide)
private theorem rawpay10x166s0Bill_0_166 : ∀ u : Fin 4, Calc.Quick.Verify 0 10 (166+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 0 (166+u.val)) ((fun s j => 180+(15*s+7*j)/10) 0 (166+u.val)) 4313 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 0 10 166 4 4313 (by decide +kernel)
private theorem pay10x166s0Bill_0_166 : Window 0 0 10 166 169 4313 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x166s0Bill_0_166
private theorem rawpay10x166s0Bill_0_170 : ∀ u : Fin 4, Calc.Quick.Verify 0 10 (170+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 0 (170+u.val)) ((fun s j => 180+(15*s+7*j)/10) 0 (170+u.val)) 4313 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 0 10 170 4 4313 (by decide +kernel)
private theorem pay10x166s0Bill_0_170 : Window 0 0 10 170 173 4313 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x166s0Bill_0_170
private theorem rawpay10x166s0Bill_0_174 : ∀ u : Fin 1, Calc.Quick.Verify 0 10 (174+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 0 (174+u.val)) ((fun s j => 180+(15*s+7*j)/10) 0 (174+u.val)) 4313 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 0 10 174 1 4313 (by decide +kernel)
private theorem pay10x166s0Bill_0_174 : Window 0 0 10 174 174 4313 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x166s0Bill_0_174
private theorem rawpay10x166s0Bill_1_166 : ∀ u : Fin 4, Calc.Quick.Verify 1 10 (166+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 1 (166+u.val)) ((fun s j => 180+(15*s+7*j)/10) 1 (166+u.val)) 4313 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 1 10 166 4 4313 (by decide +kernel)
private theorem pay10x166s0Bill_1_166 : Window 1 1 10 166 169 4313 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x166s0Bill_1_166
private theorem rawpay10x166s0Bill_1_170 : ∀ u : Fin 4, Calc.Quick.Verify 1 10 (170+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 1 (170+u.val)) ((fun s j => 180+(15*s+7*j)/10) 1 (170+u.val)) 4313 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 1 10 170 4 4313 (by decide +kernel)
private theorem pay10x166s0Bill_1_170 : Window 1 1 10 170 173 4313 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x166s0Bill_1_170
private theorem rawpay10x166s0Bill_1_174 : ∀ u : Fin 1, Calc.Quick.Verify 1 10 (174+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 1 (174+u.val)) ((fun s j => 180+(15*s+7*j)/10) 1 (174+u.val)) 4313 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 1 10 174 1 4313 (by decide +kernel)
private theorem pay10x166s0Bill_1_174 : Window 1 1 10 174 174 4313 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x166s0Bill_1_174
private theorem rawpay10x166s0Bill_2_166 : ∀ u : Fin 4, Calc.Quick.Verify 2 10 (166+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 2 (166+u.val)) ((fun s j => 180+(15*s+7*j)/10) 2 (166+u.val)) 4313 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 2 10 166 4 4313 (by decide +kernel)
private theorem pay10x166s0Bill_2_166 : Window 2 2 10 166 169 4313 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x166s0Bill_2_166
private theorem rawpay10x166s0Bill_2_170 : ∀ u : Fin 4, Calc.Quick.Verify 2 10 (170+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 2 (170+u.val)) ((fun s j => 180+(15*s+7*j)/10) 2 (170+u.val)) 4313 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 2 10 170 4 4313 (by decide +kernel)
private theorem pay10x166s0Bill_2_170 : Window 2 2 10 170 173 4313 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x166s0Bill_2_170
private theorem rawpay10x166s0Bill_2_174 : ∀ u : Fin 1, Calc.Quick.Verify 2 10 (174+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 2 (174+u.val)) ((fun s j => 180+(15*s+7*j)/10) 2 (174+u.val)) 4313 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 2 10 174 1 4313 (by decide +kernel)
private theorem pay10x166s0Bill_2_174 : Window 2 2 10 174 174 4313 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x166s0Bill_2_174
private theorem rawpay10x166s0Bill_3_166 : ∀ u : Fin 4, Calc.Quick.Verify 3 10 (166+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 3 (166+u.val)) ((fun s j => 180+(15*s+7*j)/10) 3 (166+u.val)) 4313 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 3 10 166 4 4313 (by decide +kernel)
private theorem pay10x166s0Bill_3_166 : Window 3 3 10 166 169 4313 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x166s0Bill_3_166
private theorem rawpay10x166s0Bill_3_170 : ∀ u : Fin 4, Calc.Quick.Verify 3 10 (170+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 3 (170+u.val)) ((fun s j => 180+(15*s+7*j)/10) 3 (170+u.val)) 4313 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 3 10 170 4 4313 (by decide +kernel)
private theorem pay10x166s0Bill_3_170 : Window 3 3 10 170 173 4313 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x166s0Bill_3_170
private theorem rawpay10x166s0Bill_3_174 : ∀ u : Fin 1, Calc.Quick.Verify 3 10 (174+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 3 (174+u.val)) ((fun s j => 180+(15*s+7*j)/10) 3 (174+u.val)) 4313 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 3 10 174 1 4313 (by decide +kernel)
private theorem pay10x166s0Bill_3_174 : Window 3 3 10 174 174 4313 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x166s0Bill_3_174
private theorem rawpay10x166s0Bill_4_166 : ∀ u : Fin 4, Calc.Quick.Verify 4 10 (166+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 4 (166+u.val)) ((fun s j => 180+(15*s+7*j)/10) 4 (166+u.val)) 4313 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 4 10 166 4 4313 (by decide +kernel)
private theorem pay10x166s0Bill_4_166 : Window 4 4 10 166 169 4313 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x166s0Bill_4_166
private theorem rawpay10x166s0Bill_4_170 : ∀ u : Fin 4, Calc.Quick.Verify 4 10 (170+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 4 (170+u.val)) ((fun s j => 180+(15*s+7*j)/10) 4 (170+u.val)) 4313 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 4 10 170 4 4313 (by decide +kernel)
private theorem pay10x166s0Bill_4_170 : Window 4 4 10 170 173 4313 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x166s0Bill_4_170
private theorem rawpay10x166s0Bill_4_174 : ∀ u : Fin 1, Calc.Quick.Verify 4 10 (174+u.val)
    ((fun s j => 170+(15*s+7*j)/10) 4 (174+u.val)) ((fun s j => 180+(15*s+7*j)/10) 4 (174+u.val)) 4313 := 
  @BW.Verify.strip_ok (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) 4 10 174 1 4313 (by decide +kernel)
private theorem pay10x166s0Bill_4_174 : Window 4 4 10 174 174 4313 :=
  Calc.BackProof.stripe (fun s j => 170+(15*s+7*j)/10) (fun s j => 180+(15*s+7*j)/10) rawpay10x166s0Bill_4_174
private theorem pay10x166s0Bill : Window 0 4 10 166 174 4313 :=
  (windowS (windowS (windowJ pay10x166s0Bill_0_166 (windowJ pay10x166s0Bill_0_170 pay10x166s0Bill_0_174)) (windowJ pay10x166s0Bill_1_166 (windowJ pay10x166s0Bill_1_170 pay10x166s0Bill_1_174))) (windowS (windowJ pay10x166s0Bill_2_166 (windowJ pay10x166s0Bill_2_170 pay10x166s0Bill_2_174)) (windowS (windowJ pay10x166s0Bill_3_166 (windowJ pay10x166s0Bill_3_170 pay10x166s0Bill_3_174)) (windowJ pay10x166s0Bill_4_166 (windowJ pay10x166s0Bill_4_170 pay10x166s0Bill_4_174)))))
private theorem coeffpay10x166s0L170 : Dual 0 166 10 4313 170 190 174 42842 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x166s0L170 : Against 0 166 10 4313 174 170 190 70 :=
  single_box (by decide) coeffpay10x166s0L170
private theorem coeffpay10x166s0L191 : Dual 0 166 10 4313 191 201 174 42842 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x166s0L191 : Against 0 166 10 4313 174 191 201 70 :=
  single_box (by decide) coeffpay10x166s0L191
private theorem coeffpay10x166s0L202 : Dual 0 166 10 4313 202 209 174 42842 24 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x166s0L202 : Against 0 166 10 4313 174 202 209 70 :=
  single_box (by decide) coeffpay10x166s0L202
private theorem coeffpay10x166s0L210 : Dual 0 166 10 4313 210 215 174 42842 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x166s0L210 : Against 0 166 10 4313 174 210 215 70 :=
  single_box (by decide) coeffpay10x166s0L210
private theorem pay10x166s0 : Done 0 4 10 166 174 70 :=
  through (d:=41) pay10x166s0Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x166s0L170 pay10x166s0L191) (glue_i pay10x166s0L202 pay10x166s0L210)) (by decide)
private theorem rawpay10x175s0Bill_0_175 : ∀ u : Fin 4, Calc.Quick.Verify 0 10 (175+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 0 (175+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (175+u.val)) 4282 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 10 175 4 4282 (by decide +kernel)
private theorem pay10x175s0Bill_0_175 : Window 0 0 10 175 178 4282 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x175s0Bill_0_175
private theorem rawpay10x175s0Bill_0_179 : ∀ u : Fin 3, Calc.Quick.Verify 0 10 (179+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 0 (179+u.val)) ((fun s j => 175+(15*s+7*j)/10) 0 (179+u.val)) 4282 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 0 10 179 3 4282 (by decide +kernel)
private theorem pay10x175s0Bill_0_179 : Window 0 0 10 179 181 4282 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x175s0Bill_0_179
private theorem rawpay10x175s0Bill_1_175 : ∀ u : Fin 4, Calc.Quick.Verify 1 10 (175+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 1 (175+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (175+u.val)) 4282 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 10 175 4 4282 (by decide +kernel)
private theorem pay10x175s0Bill_1_175 : Window 1 1 10 175 178 4282 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x175s0Bill_1_175
private theorem rawpay10x175s0Bill_1_179 : ∀ u : Fin 3, Calc.Quick.Verify 1 10 (179+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 1 (179+u.val)) ((fun s j => 175+(15*s+7*j)/10) 1 (179+u.val)) 4282 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 1 10 179 3 4282 (by decide +kernel)
private theorem pay10x175s0Bill_1_179 : Window 1 1 10 179 181 4282 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x175s0Bill_1_179
private theorem rawpay10x175s0Bill_2_175 : ∀ u : Fin 4, Calc.Quick.Verify 2 10 (175+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 2 (175+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (175+u.val)) 4282 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 10 175 4 4282 (by decide +kernel)
private theorem pay10x175s0Bill_2_175 : Window 2 2 10 175 178 4282 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x175s0Bill_2_175
private theorem rawpay10x175s0Bill_2_179 : ∀ u : Fin 3, Calc.Quick.Verify 2 10 (179+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 2 (179+u.val)) ((fun s j => 175+(15*s+7*j)/10) 2 (179+u.val)) 4282 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 2 10 179 3 4282 (by decide +kernel)
private theorem pay10x175s0Bill_2_179 : Window 2 2 10 179 181 4282 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x175s0Bill_2_179
private theorem rawpay10x175s0Bill_3_175 : ∀ u : Fin 4, Calc.Quick.Verify 3 10 (175+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 3 (175+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (175+u.val)) 4282 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 10 175 4 4282 (by decide +kernel)
private theorem pay10x175s0Bill_3_175 : Window 3 3 10 175 178 4282 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x175s0Bill_3_175
private theorem rawpay10x175s0Bill_3_179 : ∀ u : Fin 3, Calc.Quick.Verify 3 10 (179+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 3 (179+u.val)) ((fun s j => 175+(15*s+7*j)/10) 3 (179+u.val)) 4282 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 3 10 179 3 4282 (by decide +kernel)
private theorem pay10x175s0Bill_3_179 : Window 3 3 10 179 181 4282 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x175s0Bill_3_179
private theorem rawpay10x175s0Bill_4_175 : ∀ u : Fin 4, Calc.Quick.Verify 4 10 (175+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 4 (175+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (175+u.val)) 4282 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 10 175 4 4282 (by decide +kernel)
private theorem pay10x175s0Bill_4_175 : Window 4 4 10 175 178 4282 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x175s0Bill_4_175
private theorem rawpay10x175s0Bill_4_179 : ∀ u : Fin 3, Calc.Quick.Verify 4 10 (179+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 4 (179+u.val)) ((fun s j => 175+(15*s+7*j)/10) 4 (179+u.val)) 4282 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 4 10 179 3 4282 (by decide +kernel)
private theorem pay10x175s0Bill_4_179 : Window 4 4 10 179 181 4282 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x175s0Bill_4_179
private theorem pay10x175s0Bill : Window 0 4 10 175 181 4282 :=
  (windowS (windowS (windowJ pay10x175s0Bill_0_175 pay10x175s0Bill_0_179) (windowJ pay10x175s0Bill_1_175 pay10x175s0Bill_1_179)) (windowS (windowJ pay10x175s0Bill_2_175 pay10x175s0Bill_2_179) (windowS (windowJ pay10x175s0Bill_3_175 pay10x175s0Bill_3_179) (windowJ pay10x175s0Bill_4_175 pay10x175s0Bill_4_179))))
private theorem coeffpay10x175s0L179 : Dual 0 175 10 4282 179 198 181 49511 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x175s0L179 : Against 0 175 10 4282 181 179 198 70 :=
  single_box (by decide) coeffpay10x175s0L179
private theorem coeffpay10x175s0L199 : Dual 0 175 10 4282 199 209 181 49511 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x175s0L199 : Against 0 175 10 4282 181 199 209 70 :=
  single_box (by decide) coeffpay10x175s0L199
private theorem coeffpay10x175s0L210 : Dual 0 175 10 4282 210 217 181 49511 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x175s0L210 : Against 0 175 10 4282 181 210 217 70 :=
  single_box (by decide) coeffpay10x175s0L210
private theorem pay10x175s0 : Done 0 4 10 175 181 70 :=
  through (d:=36) pay10x175s0Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i pay10x175s0L179 (glue_i pay10x175s0L199 pay10x175s0L210)) (by decide)
theorem paid10from0 : Done 0 4 10 138 181 70 :=
  (glue_j (glue_j pay10x138s0 (glue_j pay10x147s0 pay10x151s0)) (glue_j pay10x160s0 (glue_j pay10x166s0 pay10x175s0)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
