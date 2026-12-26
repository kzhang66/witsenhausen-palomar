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
private theorem coeffpay10x138s12L142 : Dual 12 138 10 4880 142 161 143 60367 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x138s12L142 : Against 12 138 10 4880 143 142 161 70 :=
  single_box (by decide) coeffpay10x138s12L142
private theorem coeffpay10x138s12L162 : Dual 12 138 10 4880 162 174 143 60367 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x138s12L162 : Against 12 138 10 4880 143 162 174 70 :=
  single_box (by decide) coeffpay10x138s12L162
private theorem coeffpay10x138s12L175 : Dual 12 138 10 4880 175 181 143 60367 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x138s12L175 : Against 12 138 10 4880 143 175 181 70 :=
  single_box (by decide) coeffpay10x138s12L175
private theorem coeffpay10x138s12L182 : Dual 12 138 10 4880 182 182 143 60367 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x138s12L182 : Against 12 138 10 4880 143 182 182 70 :=
  single_box (by decide) coeffpay10x138s12L182
private theorem pay10x138s12 : Done 12 17 10 138 143 70 :=
  through (d:=39) wBackIIIb1 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x138s12L142 pay10x138s12L162) (glue_i pay10x138s12L175 pay10x138s12L182)) (by decide)
private theorem rawpay10x144s12Bill_12_144 : ∀ u : Fin 4, Calc.Quick.Verify 12 10 (144+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (144+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (144+u.val)) 4691 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 144 4 4691 (by decide +kernel)
private theorem pay10x144s12Bill_12_144 : Window 12 12 10 144 147 4691 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x144s12Bill_12_144
private theorem rawpay10x144s12Bill_13_144 : ∀ u : Fin 4, Calc.Quick.Verify 13 10 (144+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (144+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (144+u.val)) 4691 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 144 4 4691 (by decide +kernel)
private theorem pay10x144s12Bill_13_144 : Window 13 13 10 144 147 4691 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x144s12Bill_13_144
private theorem rawpay10x144s12Bill_14_144 : ∀ u : Fin 4, Calc.Quick.Verify 14 10 (144+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (144+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (144+u.val)) 4691 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 144 4 4691 (by decide +kernel)
private theorem pay10x144s12Bill_14_144 : Window 14 14 10 144 147 4691 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x144s12Bill_14_144
private theorem rawpay10x144s12Bill_15_144 : ∀ u : Fin 4, Calc.Quick.Verify 15 10 (144+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (144+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (144+u.val)) 4691 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 144 4 4691 (by decide +kernel)
private theorem pay10x144s12Bill_15_144 : Window 15 15 10 144 147 4691 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x144s12Bill_15_144
private theorem rawpay10x144s12Bill_16_144 : ∀ u : Fin 4, Calc.Quick.Verify 16 10 (144+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (144+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (144+u.val)) 4691 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 144 4 4691 (by decide +kernel)
private theorem pay10x144s12Bill_16_144 : Window 16 16 10 144 147 4691 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x144s12Bill_16_144
private theorem rawpay10x144s12Bill_17_144 : ∀ u : Fin 4, Calc.Quick.Verify 17 10 (144+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (144+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (144+u.val)) 4691 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 144 4 4691 (by decide +kernel)
private theorem pay10x144s12Bill_17_144 : Window 17 17 10 144 147 4691 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x144s12Bill_17_144
private theorem pay10x144s12Bill : Window 12 17 10 144 147 4691 :=
  (windowS (windowS pay10x144s12Bill_12_144 (windowS pay10x144s12Bill_13_144 pay10x144s12Bill_14_144)) (windowS pay10x144s12Bill_15_144 (windowS pay10x144s12Bill_16_144 pay10x144s12Bill_17_144)))
private theorem coeffpay10x144s12L148 : Dual 12 144 10 4691 148 171 147 67301 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x144s12L148 : Against 12 144 10 4691 147 148 171 70 :=
  single_box (by decide) coeffpay10x144s12L148
private theorem coeffpay10x144s12L172 : Dual 12 144 10 4691 172 185 147 67301 2 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x144s12L172 : Against 12 144 10 4691 147 172 185 70 :=
  single_box (by decide) coeffpay10x144s12L172
private theorem coeffpay10x144s12L186 : Dual 12 144 10 4691 186 192 147 67301 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x144s12L186 : Against 12 144 10 4691 147 186 192 70 :=
  single_box (by decide) coeffpay10x144s12L186
private theorem coeffpay10x144s12L193 : Dual 12 144 10 4691 193 196 147 67301 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x144s12L193 : Against 12 144 10 4691 147 193 196 70 :=
  single_box (by decide) coeffpay10x144s12L193
private theorem coeffpay10x144s12L197 : Dual 12 144 10 4691 197 198 147 67301 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x144s12L197 : Against 12 144 10 4691 147 197 198 70 :=
  single_box (by decide) coeffpay10x144s12L197
private theorem pay10x144s12 : Done 12 17 10 144 147 70 :=
  through (d:=51) pay10x144s12Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x144s12L148 pay10x144s12L172) (glue_i pay10x144s12L186 (glue_i pay10x144s12L193 pay10x144s12L197))) (by decide)
private theorem rawpay10x148s12Bill_12_148 : ∀ u : Fin 4, Calc.Quick.Verify 12 10 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (148+u.val)) ((fun s j => 185+(15*s+7*j)/10) 12 (148+u.val)) 4504 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 12 10 148 4 4504 (by decide +kernel)
private theorem pay10x148s12Bill_12_148 : Window 12 12 10 148 151 4504 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x148s12Bill_12_148
private theorem rawpay10x148s12Bill_12_152 : ∀ u : Fin 4, Calc.Quick.Verify 12 10 (152+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (152+u.val)) ((fun s j => 185+(15*s+7*j)/10) 12 (152+u.val)) 4504 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 12 10 152 4 4504 (by decide +kernel)
private theorem pay10x148s12Bill_12_152 : Window 12 12 10 152 155 4504 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x148s12Bill_12_152
private theorem rawpay10x148s12Bill_12_156 : ∀ u : Fin 1, Calc.Quick.Verify 12 10 (156+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 12 (156+u.val)) ((fun s j => 185+(15*s+7*j)/10) 12 (156+u.val)) 4504 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 12 10 156 1 4504 (by decide +kernel)
private theorem pay10x148s12Bill_12_156 : Window 12 12 10 156 156 4504 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x148s12Bill_12_156
private theorem rawpay10x148s12Bill_13_148 : ∀ u : Fin 4, Calc.Quick.Verify 13 10 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (148+u.val)) ((fun s j => 185+(15*s+7*j)/10) 13 (148+u.val)) 4504 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 13 10 148 4 4504 (by decide +kernel)
private theorem pay10x148s12Bill_13_148 : Window 13 13 10 148 151 4504 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x148s12Bill_13_148
private theorem rawpay10x148s12Bill_13_152 : ∀ u : Fin 4, Calc.Quick.Verify 13 10 (152+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (152+u.val)) ((fun s j => 185+(15*s+7*j)/10) 13 (152+u.val)) 4504 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 13 10 152 4 4504 (by decide +kernel)
private theorem pay10x148s12Bill_13_152 : Window 13 13 10 152 155 4504 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x148s12Bill_13_152
private theorem rawpay10x148s12Bill_13_156 : ∀ u : Fin 1, Calc.Quick.Verify 13 10 (156+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 13 (156+u.val)) ((fun s j => 185+(15*s+7*j)/10) 13 (156+u.val)) 4504 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 13 10 156 1 4504 (by decide +kernel)
private theorem pay10x148s12Bill_13_156 : Window 13 13 10 156 156 4504 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x148s12Bill_13_156
private theorem rawpay10x148s12Bill_14_148 : ∀ u : Fin 4, Calc.Quick.Verify 14 10 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (148+u.val)) ((fun s j => 185+(15*s+7*j)/10) 14 (148+u.val)) 4504 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 14 10 148 4 4504 (by decide +kernel)
private theorem pay10x148s12Bill_14_148 : Window 14 14 10 148 151 4504 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x148s12Bill_14_148
private theorem rawpay10x148s12Bill_14_152 : ∀ u : Fin 4, Calc.Quick.Verify 14 10 (152+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (152+u.val)) ((fun s j => 185+(15*s+7*j)/10) 14 (152+u.val)) 4504 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 14 10 152 4 4504 (by decide +kernel)
private theorem pay10x148s12Bill_14_152 : Window 14 14 10 152 155 4504 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x148s12Bill_14_152
private theorem rawpay10x148s12Bill_14_156 : ∀ u : Fin 1, Calc.Quick.Verify 14 10 (156+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 14 (156+u.val)) ((fun s j => 185+(15*s+7*j)/10) 14 (156+u.val)) 4504 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 14 10 156 1 4504 (by decide +kernel)
private theorem pay10x148s12Bill_14_156 : Window 14 14 10 156 156 4504 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x148s12Bill_14_156
private theorem rawpay10x148s12Bill_15_148 : ∀ u : Fin 4, Calc.Quick.Verify 15 10 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (148+u.val)) ((fun s j => 185+(15*s+7*j)/10) 15 (148+u.val)) 4504 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 15 10 148 4 4504 (by decide +kernel)
private theorem pay10x148s12Bill_15_148 : Window 15 15 10 148 151 4504 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x148s12Bill_15_148
private theorem rawpay10x148s12Bill_15_152 : ∀ u : Fin 4, Calc.Quick.Verify 15 10 (152+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (152+u.val)) ((fun s j => 185+(15*s+7*j)/10) 15 (152+u.val)) 4504 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 15 10 152 4 4504 (by decide +kernel)
private theorem pay10x148s12Bill_15_152 : Window 15 15 10 152 155 4504 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x148s12Bill_15_152
private theorem rawpay10x148s12Bill_15_156 : ∀ u : Fin 1, Calc.Quick.Verify 15 10 (156+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 15 (156+u.val)) ((fun s j => 185+(15*s+7*j)/10) 15 (156+u.val)) 4504 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 15 10 156 1 4504 (by decide +kernel)
private theorem pay10x148s12Bill_15_156 : Window 15 15 10 156 156 4504 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x148s12Bill_15_156
private theorem rawpay10x148s12Bill_16_148 : ∀ u : Fin 4, Calc.Quick.Verify 16 10 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (148+u.val)) ((fun s j => 185+(15*s+7*j)/10) 16 (148+u.val)) 4504 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 16 10 148 4 4504 (by decide +kernel)
private theorem pay10x148s12Bill_16_148 : Window 16 16 10 148 151 4504 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x148s12Bill_16_148
private theorem rawpay10x148s12Bill_16_152 : ∀ u : Fin 4, Calc.Quick.Verify 16 10 (152+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (152+u.val)) ((fun s j => 185+(15*s+7*j)/10) 16 (152+u.val)) 4504 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 16 10 152 4 4504 (by decide +kernel)
private theorem pay10x148s12Bill_16_152 : Window 16 16 10 152 155 4504 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x148s12Bill_16_152
private theorem rawpay10x148s12Bill_16_156 : ∀ u : Fin 1, Calc.Quick.Verify 16 10 (156+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 16 (156+u.val)) ((fun s j => 185+(15*s+7*j)/10) 16 (156+u.val)) 4504 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 16 10 156 1 4504 (by decide +kernel)
private theorem pay10x148s12Bill_16_156 : Window 16 16 10 156 156 4504 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x148s12Bill_16_156
private theorem rawpay10x148s12Bill_17_148 : ∀ u : Fin 4, Calc.Quick.Verify 17 10 (148+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (148+u.val)) ((fun s j => 185+(15*s+7*j)/10) 17 (148+u.val)) 4504 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 17 10 148 4 4504 (by decide +kernel)
private theorem pay10x148s12Bill_17_148 : Window 17 17 10 148 151 4504 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x148s12Bill_17_148
private theorem rawpay10x148s12Bill_17_152 : ∀ u : Fin 4, Calc.Quick.Verify 17 10 (152+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (152+u.val)) ((fun s j => 185+(15*s+7*j)/10) 17 (152+u.val)) 4504 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 17 10 152 4 4504 (by decide +kernel)
private theorem pay10x148s12Bill_17_152 : Window 17 17 10 152 155 4504 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x148s12Bill_17_152
private theorem rawpay10x148s12Bill_17_156 : ∀ u : Fin 1, Calc.Quick.Verify 17 10 (156+u.val)
    ((fun s j => 165+(15*s+7*j)/10) 17 (156+u.val)) ((fun s j => 185+(15*s+7*j)/10) 17 (156+u.val)) 4504 := 
  @BW.Verify.strip_ok (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) 17 10 156 1 4504 (by decide +kernel)
private theorem pay10x148s12Bill_17_156 : Window 17 17 10 156 156 4504 :=
  Calc.BackProof.stripe (fun s j => 165+(15*s+7*j)/10) (fun s j => 185+(15*s+7*j)/10) rawpay10x148s12Bill_17_156
private theorem pay10x148s12Bill : Window 12 17 10 148 156 4504 :=
  (windowS (windowS (windowJ pay10x148s12Bill_12_148 (windowJ pay10x148s12Bill_12_152 pay10x148s12Bill_12_156)) (windowS (windowJ pay10x148s12Bill_13_148 (windowJ pay10x148s12Bill_13_152 pay10x148s12Bill_13_156)) (windowJ pay10x148s12Bill_14_148 (windowJ pay10x148s12Bill_14_152 pay10x148s12Bill_14_156)))) (windowS (windowJ pay10x148s12Bill_15_148 (windowJ pay10x148s12Bill_15_152 pay10x148s12Bill_15_156)) (windowS (windowJ pay10x148s12Bill_16_148 (windowJ pay10x148s12Bill_16_152 pay10x148s12Bill_16_156)) (windowJ pay10x148s12Bill_17_148 (windowJ pay10x148s12Bill_17_152 pay10x148s12Bill_17_156)))))
private theorem coeffpay10x148s12L152 : Dual 12 148 10 4504 152 178 156 72387 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x148s12L152 : Against 12 148 10 4504 156 152 178 70 :=
  single_box (by decide) coeffpay10x148s12L152
private theorem coeffpay10x148s12L179 : Dual 12 148 10 4504 179 193 156 72387 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x148s12L179 : Against 12 148 10 4504 156 179 193 70 :=
  single_box (by decide) coeffpay10x148s12L179
private theorem coeffpay10x148s12L194 : Dual 12 148 10 4504 194 202 156 72387 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x148s12L194 : Against 12 148 10 4504 156 194 202 70 :=
  single_box (by decide) coeffpay10x148s12L194
private theorem coeffpay10x148s12L203 : Dual 12 148 10 4504 203 208 156 72387 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x148s12L203 : Against 12 148 10 4504 156 203 208 70 :=
  single_box (by decide) coeffpay10x148s12L203
private theorem coeffpay10x148s12L209 : Dual 12 148 10 4504 209 213 156 72387 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x148s12L209 : Against 12 148 10 4504 156 209 213 70 :=
  single_box (by decide) coeffpay10x148s12L209
private theorem coeffpay10x148s12L214 : Dual 12 148 10 4504 214 218 156 72387 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x148s12L214 : Against 12 148 10 4504 156 214 218 70 :=
  single_box (by decide) coeffpay10x148s12L214
private theorem coeffpay10x148s12L219 : Dual 12 148 10 4504 219 222 156 72387 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x148s12L219 : Against 12 148 10 4504 156 219 222 70 :=
  single_box (by decide) coeffpay10x148s12L219
private theorem pay10x148s12 : Done 12 17 10 148 156 70 :=
  through (d:=66) pay10x148s12Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x148s12L152 (glue_i pay10x148s12L179 pay10x148s12L194)) (glue_i (glue_i pay10x148s12L203 pay10x148s12L209) (glue_i pay10x148s12L214 pay10x148s12L219))) (by decide)
private theorem rawpay10x157s12Bill_12_157 : ∀ u : Fin 4, Calc.Quick.Verify 12 10 (157+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (157+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (157+u.val)) 4492 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 157 4 4492 (by decide +kernel)
private theorem pay10x157s12Bill_12_157 : Window 12 12 10 157 160 4492 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x157s12Bill_12_157
private theorem rawpay10x157s12Bill_12_161 : ∀ u : Fin 2, Calc.Quick.Verify 12 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (161+u.val)) 4492 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 161 2 4492 (by decide +kernel)
private theorem pay10x157s12Bill_12_161 : Window 12 12 10 161 162 4492 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x157s12Bill_12_161
private theorem rawpay10x157s12Bill_13_157 : ∀ u : Fin 4, Calc.Quick.Verify 13 10 (157+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (157+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (157+u.val)) 4492 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 157 4 4492 (by decide +kernel)
private theorem pay10x157s12Bill_13_157 : Window 13 13 10 157 160 4492 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x157s12Bill_13_157
private theorem rawpay10x157s12Bill_13_161 : ∀ u : Fin 2, Calc.Quick.Verify 13 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (161+u.val)) 4492 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 161 2 4492 (by decide +kernel)
private theorem pay10x157s12Bill_13_161 : Window 13 13 10 161 162 4492 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x157s12Bill_13_161
private theorem rawpay10x157s12Bill_14_157 : ∀ u : Fin 4, Calc.Quick.Verify 14 10 (157+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (157+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (157+u.val)) 4492 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 157 4 4492 (by decide +kernel)
private theorem pay10x157s12Bill_14_157 : Window 14 14 10 157 160 4492 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x157s12Bill_14_157
private theorem rawpay10x157s12Bill_14_161 : ∀ u : Fin 2, Calc.Quick.Verify 14 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (161+u.val)) 4492 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 161 2 4492 (by decide +kernel)
private theorem pay10x157s12Bill_14_161 : Window 14 14 10 161 162 4492 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x157s12Bill_14_161
private theorem rawpay10x157s12Bill_15_157 : ∀ u : Fin 4, Calc.Quick.Verify 15 10 (157+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (157+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (157+u.val)) 4492 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 157 4 4492 (by decide +kernel)
private theorem pay10x157s12Bill_15_157 : Window 15 15 10 157 160 4492 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x157s12Bill_15_157
private theorem rawpay10x157s12Bill_15_161 : ∀ u : Fin 2, Calc.Quick.Verify 15 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (161+u.val)) 4492 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 161 2 4492 (by decide +kernel)
private theorem pay10x157s12Bill_15_161 : Window 15 15 10 161 162 4492 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x157s12Bill_15_161
private theorem rawpay10x157s12Bill_16_157 : ∀ u : Fin 4, Calc.Quick.Verify 16 10 (157+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (157+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (157+u.val)) 4492 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 157 4 4492 (by decide +kernel)
private theorem pay10x157s12Bill_16_157 : Window 16 16 10 157 160 4492 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x157s12Bill_16_157
private theorem rawpay10x157s12Bill_16_161 : ∀ u : Fin 2, Calc.Quick.Verify 16 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (161+u.val)) 4492 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 161 2 4492 (by decide +kernel)
private theorem pay10x157s12Bill_16_161 : Window 16 16 10 161 162 4492 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x157s12Bill_16_161
private theorem rawpay10x157s12Bill_17_157 : ∀ u : Fin 4, Calc.Quick.Verify 17 10 (157+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (157+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (157+u.val)) 4492 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 157 4 4492 (by decide +kernel)
private theorem pay10x157s12Bill_17_157 : Window 17 17 10 157 160 4492 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x157s12Bill_17_157
private theorem rawpay10x157s12Bill_17_161 : ∀ u : Fin 2, Calc.Quick.Verify 17 10 (161+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (161+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (161+u.val)) 4492 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 161 2 4492 (by decide +kernel)
private theorem pay10x157s12Bill_17_161 : Window 17 17 10 161 162 4492 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x157s12Bill_17_161
private theorem pay10x157s12Bill : Window 12 17 10 157 162 4492 :=
  (windowS (windowS (windowJ pay10x157s12Bill_12_157 pay10x157s12Bill_12_161) (windowS (windowJ pay10x157s12Bill_13_157 pay10x157s12Bill_13_161) (windowJ pay10x157s12Bill_14_157 pay10x157s12Bill_14_161))) (windowS (windowJ pay10x157s12Bill_15_157 pay10x157s12Bill_15_161) (windowS (windowJ pay10x157s12Bill_16_157 pay10x157s12Bill_16_161) (windowJ pay10x157s12Bill_17_157 pay10x157s12Bill_17_161))))
private theorem coeffpay10x157s12L161 : Dual 12 157 10 4492 161 185 162 85379 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x157s12L161 : Against 12 157 10 4492 162 161 185 70 :=
  single_box (by decide) coeffpay10x157s12L161
private theorem coeffpay10x157s12L186 : Dual 12 157 10 4492 186 198 162 85379 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x157s12L186 : Against 12 157 10 4492 162 186 198 70 :=
  single_box (by decide) coeffpay10x157s12L186
private theorem coeffpay10x157s12L199 : Dual 12 157 10 4492 199 205 162 85379 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x157s12L199 : Against 12 157 10 4492 162 199 205 70 :=
  single_box (by decide) coeffpay10x157s12L199
private theorem coeffpay10x157s12L206 : Dual 12 157 10 4492 206 210 162 85379 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x157s12L206 : Against 12 157 10 4492 162 206 210 70 :=
  single_box (by decide) coeffpay10x157s12L206
private theorem coeffpay10x157s12L211 : Dual 12 157 10 4492 211 214 162 85379 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x157s12L211 : Against 12 157 10 4492 162 211 214 70 :=
  single_box (by decide) coeffpay10x157s12L211
private theorem coeffpay10x157s12L215 : Dual 12 157 10 4492 215 217 162 85379 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x157s12L215 : Against 12 157 10 4492 162 215 217 70 :=
  single_box (by decide) coeffpay10x157s12L215
private theorem coeffpay10x157s12L218 : Dual 12 157 10 4492 218 220 162 85379 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x157s12L218 : Against 12 157 10 4492 162 218 220 70 :=
  single_box (by decide) coeffpay10x157s12L218
private theorem coeffpay10x157s12L221 : Dual 12 157 10 4492 221 225 162 85379 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x157s12L221 : Against 12 157 10 4492 162 221 225 70 :=
  single_box (by decide) coeffpay10x157s12L221
private theorem coeffpay10x157s12L226 : Dual 12 157 10 4492 226 227 162 85379 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x157s12L226 : Against 12 157 10 4492 162 226 227 70 :=
  single_box (by decide) coeffpay10x157s12L226
private theorem pay10x157s12 : Done 12 17 10 157 162 70 :=
  through (d:=65) pay10x157s12Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay10x157s12L161 pay10x157s12L186) (glue_i pay10x157s12L199 pay10x157s12L206)) (glue_i (glue_i pay10x157s12L211 pay10x157s12L215) (glue_i pay10x157s12L218 (glue_i pay10x157s12L221 pay10x157s12L226)))) (by decide)
private theorem rawpay10x163s12Bill_12_163 : ∀ u : Fin 4, Calc.Quick.Verify 12 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (163+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 163 4 4403 (by decide +kernel)
private theorem pay10x163s12Bill_12_163 : Window 12 12 10 163 166 4403 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s12Bill_12_163
private theorem rawpay10x163s12Bill_12_167 : ∀ u : Fin 4, Calc.Quick.Verify 12 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (167+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 167 4 4403 (by decide +kernel)
private theorem pay10x163s12Bill_12_167 : Window 12 12 10 167 170 4403 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s12Bill_12_167
private theorem rawpay10x163s12Bill_12_171 : ∀ u : Fin 1, Calc.Quick.Verify 12 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (171+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 171 1 4403 (by decide +kernel)
private theorem pay10x163s12Bill_12_171 : Window 12 12 10 171 171 4403 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s12Bill_12_171
private theorem rawpay10x163s12Bill_13_163 : ∀ u : Fin 4, Calc.Quick.Verify 13 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (163+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 163 4 4403 (by decide +kernel)
private theorem pay10x163s12Bill_13_163 : Window 13 13 10 163 166 4403 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s12Bill_13_163
private theorem rawpay10x163s12Bill_13_167 : ∀ u : Fin 4, Calc.Quick.Verify 13 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (167+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 167 4 4403 (by decide +kernel)
private theorem pay10x163s12Bill_13_167 : Window 13 13 10 167 170 4403 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s12Bill_13_167
private theorem rawpay10x163s12Bill_13_171 : ∀ u : Fin 1, Calc.Quick.Verify 13 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (171+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 171 1 4403 (by decide +kernel)
private theorem pay10x163s12Bill_13_171 : Window 13 13 10 171 171 4403 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s12Bill_13_171
private theorem rawpay10x163s12Bill_14_163 : ∀ u : Fin 4, Calc.Quick.Verify 14 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (163+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 163 4 4403 (by decide +kernel)
private theorem pay10x163s12Bill_14_163 : Window 14 14 10 163 166 4403 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s12Bill_14_163
private theorem rawpay10x163s12Bill_14_167 : ∀ u : Fin 4, Calc.Quick.Verify 14 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (167+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 167 4 4403 (by decide +kernel)
private theorem pay10x163s12Bill_14_167 : Window 14 14 10 167 170 4403 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s12Bill_14_167
private theorem rawpay10x163s12Bill_14_171 : ∀ u : Fin 1, Calc.Quick.Verify 14 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (171+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 171 1 4403 (by decide +kernel)
private theorem pay10x163s12Bill_14_171 : Window 14 14 10 171 171 4403 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s12Bill_14_171
private theorem rawpay10x163s12Bill_15_163 : ∀ u : Fin 4, Calc.Quick.Verify 15 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (163+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 163 4 4403 (by decide +kernel)
private theorem pay10x163s12Bill_15_163 : Window 15 15 10 163 166 4403 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s12Bill_15_163
private theorem rawpay10x163s12Bill_15_167 : ∀ u : Fin 4, Calc.Quick.Verify 15 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (167+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 167 4 4403 (by decide +kernel)
private theorem pay10x163s12Bill_15_167 : Window 15 15 10 167 170 4403 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s12Bill_15_167
private theorem rawpay10x163s12Bill_15_171 : ∀ u : Fin 1, Calc.Quick.Verify 15 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (171+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 171 1 4403 (by decide +kernel)
private theorem pay10x163s12Bill_15_171 : Window 15 15 10 171 171 4403 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s12Bill_15_171
private theorem rawpay10x163s12Bill_16_163 : ∀ u : Fin 4, Calc.Quick.Verify 16 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (163+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 163 4 4403 (by decide +kernel)
private theorem pay10x163s12Bill_16_163 : Window 16 16 10 163 166 4403 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s12Bill_16_163
private theorem rawpay10x163s12Bill_16_167 : ∀ u : Fin 4, Calc.Quick.Verify 16 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (167+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 167 4 4403 (by decide +kernel)
private theorem pay10x163s12Bill_16_167 : Window 16 16 10 167 170 4403 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s12Bill_16_167
private theorem rawpay10x163s12Bill_16_171 : ∀ u : Fin 1, Calc.Quick.Verify 16 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (171+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 171 1 4403 (by decide +kernel)
private theorem pay10x163s12Bill_16_171 : Window 16 16 10 171 171 4403 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s12Bill_16_171
private theorem rawpay10x163s12Bill_17_163 : ∀ u : Fin 4, Calc.Quick.Verify 17 10 (163+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (163+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (163+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 163 4 4403 (by decide +kernel)
private theorem pay10x163s12Bill_17_163 : Window 17 17 10 163 166 4403 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s12Bill_17_163
private theorem rawpay10x163s12Bill_17_167 : ∀ u : Fin 4, Calc.Quick.Verify 17 10 (167+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (167+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (167+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 167 4 4403 (by decide +kernel)
private theorem pay10x163s12Bill_17_167 : Window 17 17 10 167 170 4403 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s12Bill_17_167
private theorem rawpay10x163s12Bill_17_171 : ∀ u : Fin 1, Calc.Quick.Verify 17 10 (171+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (171+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (171+u.val)) 4403 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 171 1 4403 (by decide +kernel)
private theorem pay10x163s12Bill_17_171 : Window 17 17 10 171 171 4403 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x163s12Bill_17_171
private theorem pay10x163s12Bill : Window 12 17 10 163 171 4403 :=
  (windowS (windowS (windowJ pay10x163s12Bill_12_163 (windowJ pay10x163s12Bill_12_167 pay10x163s12Bill_12_171)) (windowS (windowJ pay10x163s12Bill_13_163 (windowJ pay10x163s12Bill_13_167 pay10x163s12Bill_13_171)) (windowJ pay10x163s12Bill_14_163 (windowJ pay10x163s12Bill_14_167 pay10x163s12Bill_14_171)))) (windowS (windowJ pay10x163s12Bill_15_163 (windowJ pay10x163s12Bill_15_167 pay10x163s12Bill_15_171)) (windowS (windowJ pay10x163s12Bill_16_163 (windowJ pay10x163s12Bill_16_167 pay10x163s12Bill_16_171)) (windowJ pay10x163s12Bill_17_163 (windowJ pay10x163s12Bill_17_167 pay10x163s12Bill_17_171)))))
private theorem coeffpay10x163s12L167 : Dual 12 163 10 4403 167 192 171 95395 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x163s12L167 : Against 12 163 10 4403 171 167 192 70 :=
  single_box (by decide) coeffpay10x163s12L167
private theorem coeffpay10x163s12L193 : Dual 12 163 10 4403 193 205 171 95395 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x163s12L193 : Against 12 163 10 4403 171 193 205 70 :=
  single_box (by decide) coeffpay10x163s12L193
private theorem coeffpay10x163s12L206 : Dual 12 163 10 4403 206 213 171 95395 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x163s12L206 : Against 12 163 10 4403 171 206 213 70 :=
  single_box (by decide) coeffpay10x163s12L206
private theorem coeffpay10x163s12L214 : Dual 12 163 10 4403 214 220 171 95395 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x163s12L214 : Against 12 163 10 4403 171 214 220 70 :=
  single_box (by decide) coeffpay10x163s12L214
private theorem coeffpay10x163s12L221 : Dual 12 163 10 4403 221 225 171 95395 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x163s12L221 : Against 12 163 10 4403 171 221 225 70 :=
  single_box (by decide) coeffpay10x163s12L221
private theorem pay10x163s12 : Done 12 17 10 163 171 70 :=
  through (d:=54) pay10x163s12Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x163s12L167 pay10x163s12L193) (glue_i pay10x163s12L206 (glue_i pay10x163s12L214 pay10x163s12L221))) (by decide)
private theorem rawpay10x172s12Bill_12_172 : ∀ u : Fin 4, Calc.Quick.Verify 12 10 (172+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (172+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (172+u.val)) 4271 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 172 4 4271 (by decide +kernel)
private theorem pay10x172s12Bill_12_172 : Window 12 12 10 172 175 4271 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x172s12Bill_12_172
private theorem rawpay10x172s12Bill_12_176 : ∀ u : Fin 4, Calc.Quick.Verify 12 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (176+u.val)) 4271 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 176 4 4271 (by decide +kernel)
private theorem pay10x172s12Bill_12_176 : Window 12 12 10 176 179 4271 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x172s12Bill_12_176
private theorem rawpay10x172s12Bill_12_180 : ∀ u : Fin 1, Calc.Quick.Verify 12 10 (180+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (180+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (180+u.val)) 4271 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 180 1 4271 (by decide +kernel)
private theorem pay10x172s12Bill_12_180 : Window 12 12 10 180 180 4271 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x172s12Bill_12_180
private theorem rawpay10x172s12Bill_13_172 : ∀ u : Fin 4, Calc.Quick.Verify 13 10 (172+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (172+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (172+u.val)) 4271 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 172 4 4271 (by decide +kernel)
private theorem pay10x172s12Bill_13_172 : Window 13 13 10 172 175 4271 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x172s12Bill_13_172
private theorem rawpay10x172s12Bill_13_176 : ∀ u : Fin 4, Calc.Quick.Verify 13 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (176+u.val)) 4271 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 176 4 4271 (by decide +kernel)
private theorem pay10x172s12Bill_13_176 : Window 13 13 10 176 179 4271 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x172s12Bill_13_176
private theorem rawpay10x172s12Bill_13_180 : ∀ u : Fin 1, Calc.Quick.Verify 13 10 (180+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (180+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (180+u.val)) 4271 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 180 1 4271 (by decide +kernel)
private theorem pay10x172s12Bill_13_180 : Window 13 13 10 180 180 4271 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x172s12Bill_13_180
private theorem rawpay10x172s12Bill_14_172 : ∀ u : Fin 4, Calc.Quick.Verify 14 10 (172+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (172+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (172+u.val)) 4271 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 172 4 4271 (by decide +kernel)
private theorem pay10x172s12Bill_14_172 : Window 14 14 10 172 175 4271 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x172s12Bill_14_172
private theorem rawpay10x172s12Bill_14_176 : ∀ u : Fin 4, Calc.Quick.Verify 14 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (176+u.val)) 4271 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 176 4 4271 (by decide +kernel)
private theorem pay10x172s12Bill_14_176 : Window 14 14 10 176 179 4271 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x172s12Bill_14_176
private theorem rawpay10x172s12Bill_14_180 : ∀ u : Fin 1, Calc.Quick.Verify 14 10 (180+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (180+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (180+u.val)) 4271 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 180 1 4271 (by decide +kernel)
private theorem pay10x172s12Bill_14_180 : Window 14 14 10 180 180 4271 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x172s12Bill_14_180
private theorem rawpay10x172s12Bill_15_172 : ∀ u : Fin 4, Calc.Quick.Verify 15 10 (172+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (172+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (172+u.val)) 4271 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 172 4 4271 (by decide +kernel)
private theorem pay10x172s12Bill_15_172 : Window 15 15 10 172 175 4271 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x172s12Bill_15_172
private theorem rawpay10x172s12Bill_15_176 : ∀ u : Fin 4, Calc.Quick.Verify 15 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (176+u.val)) 4271 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 176 4 4271 (by decide +kernel)
private theorem pay10x172s12Bill_15_176 : Window 15 15 10 176 179 4271 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x172s12Bill_15_176
private theorem rawpay10x172s12Bill_15_180 : ∀ u : Fin 1, Calc.Quick.Verify 15 10 (180+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (180+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (180+u.val)) 4271 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 180 1 4271 (by decide +kernel)
private theorem pay10x172s12Bill_15_180 : Window 15 15 10 180 180 4271 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x172s12Bill_15_180
private theorem rawpay10x172s12Bill_16_172 : ∀ u : Fin 4, Calc.Quick.Verify 16 10 (172+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (172+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (172+u.val)) 4271 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 172 4 4271 (by decide +kernel)
private theorem pay10x172s12Bill_16_172 : Window 16 16 10 172 175 4271 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x172s12Bill_16_172
private theorem rawpay10x172s12Bill_16_176 : ∀ u : Fin 4, Calc.Quick.Verify 16 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (176+u.val)) 4271 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 176 4 4271 (by decide +kernel)
private theorem pay10x172s12Bill_16_176 : Window 16 16 10 176 179 4271 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x172s12Bill_16_176
private theorem rawpay10x172s12Bill_16_180 : ∀ u : Fin 1, Calc.Quick.Verify 16 10 (180+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (180+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (180+u.val)) 4271 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 180 1 4271 (by decide +kernel)
private theorem pay10x172s12Bill_16_180 : Window 16 16 10 180 180 4271 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x172s12Bill_16_180
private theorem rawpay10x172s12Bill_17_172 : ∀ u : Fin 4, Calc.Quick.Verify 17 10 (172+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (172+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (172+u.val)) 4271 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 172 4 4271 (by decide +kernel)
private theorem pay10x172s12Bill_17_172 : Window 17 17 10 172 175 4271 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x172s12Bill_17_172
private theorem rawpay10x172s12Bill_17_176 : ∀ u : Fin 4, Calc.Quick.Verify 17 10 (176+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (176+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (176+u.val)) 4271 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 176 4 4271 (by decide +kernel)
private theorem pay10x172s12Bill_17_176 : Window 17 17 10 176 179 4271 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x172s12Bill_17_176
private theorem rawpay10x172s12Bill_17_180 : ∀ u : Fin 1, Calc.Quick.Verify 17 10 (180+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (180+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (180+u.val)) 4271 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 180 1 4271 (by decide +kernel)
private theorem pay10x172s12Bill_17_180 : Window 17 17 10 180 180 4271 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x172s12Bill_17_180
private theorem pay10x172s12Bill : Window 12 17 10 172 180 4271 :=
  (windowS (windowS (windowJ pay10x172s12Bill_12_172 (windowJ pay10x172s12Bill_12_176 pay10x172s12Bill_12_180)) (windowS (windowJ pay10x172s12Bill_13_172 (windowJ pay10x172s12Bill_13_176 pay10x172s12Bill_13_180)) (windowJ pay10x172s12Bill_14_172 (windowJ pay10x172s12Bill_14_176 pay10x172s12Bill_14_180)))) (windowS (windowJ pay10x172s12Bill_15_172 (windowJ pay10x172s12Bill_15_176 pay10x172s12Bill_15_180)) (windowS (windowJ pay10x172s12Bill_16_172 (windowJ pay10x172s12Bill_16_176 pay10x172s12Bill_16_180)) (windowJ pay10x172s12Bill_17_172 (windowJ pay10x172s12Bill_17_176 pay10x172s12Bill_17_180)))))
private theorem coeffpay10x172s12L176 : Dual 12 172 10 4271 176 206 180 112820 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x172s12L176 : Against 12 172 10 4271 180 176 206 70 :=
  single_box (by decide) coeffpay10x172s12L176
private theorem coeffpay10x172s12L207 : Dual 12 172 10 4271 207 214 180 112820 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x172s12L207 : Against 12 172 10 4271 180 207 214 70 :=
  single_box (by decide) coeffpay10x172s12L207
private theorem pay10x172s12 : Done 12 17 10 172 180 70 :=
  through (d:=34) pay10x172s12Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i pay10x172s12L176 pay10x172s12L207) (by decide)
private theorem rawpay10x181s12Bill_12_181 : ∀ u : Fin 1, Calc.Quick.Verify 12 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 12 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 12 (181+u.val)) 4151 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 12 10 181 1 4151 (by decide +kernel)
private theorem pay10x181s12Bill_12_181 : Window 12 12 10 181 181 4151 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x181s12Bill_12_181
private theorem rawpay10x181s12Bill_13_181 : ∀ u : Fin 1, Calc.Quick.Verify 13 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 13 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 13 (181+u.val)) 4151 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 13 10 181 1 4151 (by decide +kernel)
private theorem pay10x181s12Bill_13_181 : Window 13 13 10 181 181 4151 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x181s12Bill_13_181
private theorem rawpay10x181s12Bill_14_181 : ∀ u : Fin 1, Calc.Quick.Verify 14 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 14 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 14 (181+u.val)) 4151 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 14 10 181 1 4151 (by decide +kernel)
private theorem pay10x181s12Bill_14_181 : Window 14 14 10 181 181 4151 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x181s12Bill_14_181
private theorem rawpay10x181s12Bill_15_181 : ∀ u : Fin 1, Calc.Quick.Verify 15 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 15 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 15 (181+u.val)) 4151 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 15 10 181 1 4151 (by decide +kernel)
private theorem pay10x181s12Bill_15_181 : Window 15 15 10 181 181 4151 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x181s12Bill_15_181
private theorem rawpay10x181s12Bill_16_181 : ∀ u : Fin 1, Calc.Quick.Verify 16 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 16 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 16 (181+u.val)) 4151 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 16 10 181 1 4151 (by decide +kernel)
private theorem pay10x181s12Bill_16_181 : Window 16 16 10 181 181 4151 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x181s12Bill_16_181
private theorem rawpay10x181s12Bill_17_181 : ∀ u : Fin 1, Calc.Quick.Verify 17 10 (181+u.val)
    ((fun s j => 175+(15*s+7*j)/10) 17 (181+u.val)) ((fun s j => 175+(15*s+7*j)/10) 17 (181+u.val)) 4151 := 
  @BW.Verify.strip_ok (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) 17 10 181 1 4151 (by decide +kernel)
private theorem pay10x181s12Bill_17_181 : Window 17 17 10 181 181 4151 :=
  Calc.BackProof.stripe (fun s j => 175+(15*s+7*j)/10) (fun s j => 175+(15*s+7*j)/10) rawpay10x181s12Bill_17_181
private theorem pay10x181s12Bill : Window 12 17 10 181 181 4151 :=
  (windowS (windowS pay10x181s12Bill_12_181 (windowS pay10x181s12Bill_13_181 pay10x181s12Bill_14_181)) (windowS pay10x181s12Bill_15_181 (windowS pay10x181s12Bill_16_181 pay10x181s12Bill_17_181)))
private theorem pay10x181s12 : Done 12 17 10 181 181 70 :=
  under pay10x181s12Bill (by decide) (by decide) (by decide) (by decide) (by decide)
theorem paid10from12 : Done 12 17 10 138 181 70 :=
  (glue_j (glue_j pay10x138s12 (glue_j pay10x144s12 pay10x148s12)) (glue_j (glue_j pay10x157s12 pay10x163s12) (glue_j pay10x172s12 pay10x181s12)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
