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
private theorem coeffpay5x138s7L142 : Dual 7 138 5 4704 142 156 141 19642 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x138s7L142 : Against 7 138 5 4704 141 142 156 70 :=
  single_box (by decide) coeffpay5x138s7L142
private theorem coeffpay5x138s7L157 : Dual 7 138 5 4704 157 167 141 19642 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x138s7L157 : Against 7 138 5 4704 141 157 167 70 :=
  single_box (by decide) coeffpay5x138s7L157
private theorem coeffpay5x138s7L168 : Dual 7 138 5 4704 168 172 141 19642 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x138s7L168 : Against 7 138 5 4704 141 168 172 70 :=
  single_box (by decide) coeffpay5x138s7L168
private theorem pay5x138s7 : Done 7 11 5 138 141 70 :=
  through (d:=31) wBackBandA4 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay5x138s7L142 (glue_i pay5x138s7L157 pay5x138s7L168)) (by decide)
private theorem coeffpay5x142s7L146 : Dual 7 142 5 4636 146 162 144 21064 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x142s7L146 : Against 7 142 5 4636 144 146 162 70 :=
  single_box (by decide) coeffpay5x142s7L146
private theorem coeffpay5x142s7L163 : Dual 7 142 5 4636 163 173 144 21064 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x142s7L163 : Against 7 142 5 4636 144 163 173 70 :=
  single_box (by decide) coeffpay5x142s7L163
private theorem coeffpay5x142s7L174 : Dual 7 142 5 4636 174 180 144 21064 3 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x142s7L174 : Against 7 142 5 4636 144 174 180 70 :=
  single_box (by decide) coeffpay5x142s7L174
private theorem coeffpay5x142s7L181 : Dual 7 142 5 4636 181 184 144 21064 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x142s7L181 : Against 7 142 5 4636 144 181 184 70 :=
  single_box (by decide) coeffpay5x142s7L181
private theorem coeffpay5x142s7L185 : Dual 7 142 5 4636 185 186 144 21064 4 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x142s7L185 : Against 7 142 5 4636 144 185 186 70 :=
  single_box (by decide) coeffpay5x142s7L185
private theorem pay5x142s7 : Done 7 11 5 142 144 70 :=
  through (d:=42) wBackBandA5 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x142s7L146 pay5x142s7L163) (glue_i pay5x142s7L174 (glue_i pay5x142s7L181 pay5x142s7L185))) (by decide)
private theorem rawpay5x145s7Bill_7_145 : ∀ u : Fin 4, Calc.Quick.Verify 7 5 (145+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 7 (145+u.val)) ((fun s j => 177+(15*s+7*j)/10) 7 (145+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 7 5 145 4 4447 (by decide +kernel)
private theorem pay5x145s7Bill_7_145 : Window 7 7 5 145 148 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_7_145
private theorem rawpay5x145s7Bill_7_149 : ∀ u : Fin 4, Calc.Quick.Verify 7 5 (149+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 7 (149+u.val)) ((fun s j => 177+(15*s+7*j)/10) 7 (149+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 7 5 149 4 4447 (by decide +kernel)
private theorem pay5x145s7Bill_7_149 : Window 7 7 5 149 152 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_7_149
private theorem rawpay5x145s7Bill_7_153 : ∀ u : Fin 1, Calc.Quick.Verify 7 5 (153+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 7 (153+u.val)) ((fun s j => 177+(15*s+7*j)/10) 7 (153+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 7 5 153 1 4447 (by decide +kernel)
private theorem pay5x145s7Bill_7_153 : Window 7 7 5 153 153 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_7_153
private theorem rawpay5x145s7Bill_8_145 : ∀ u : Fin 4, Calc.Quick.Verify 8 5 (145+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 8 (145+u.val)) ((fun s j => 177+(15*s+7*j)/10) 8 (145+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 8 5 145 4 4447 (by decide +kernel)
private theorem pay5x145s7Bill_8_145 : Window 8 8 5 145 148 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_8_145
private theorem rawpay5x145s7Bill_8_149 : ∀ u : Fin 4, Calc.Quick.Verify 8 5 (149+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 8 (149+u.val)) ((fun s j => 177+(15*s+7*j)/10) 8 (149+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 8 5 149 4 4447 (by decide +kernel)
private theorem pay5x145s7Bill_8_149 : Window 8 8 5 149 152 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_8_149
private theorem rawpay5x145s7Bill_8_153 : ∀ u : Fin 1, Calc.Quick.Verify 8 5 (153+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 8 (153+u.val)) ((fun s j => 177+(15*s+7*j)/10) 8 (153+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 8 5 153 1 4447 (by decide +kernel)
private theorem pay5x145s7Bill_8_153 : Window 8 8 5 153 153 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_8_153
private theorem rawpay5x145s7Bill_9_145 : ∀ u : Fin 4, Calc.Quick.Verify 9 5 (145+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 9 (145+u.val)) ((fun s j => 177+(15*s+7*j)/10) 9 (145+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 9 5 145 4 4447 (by decide +kernel)
private theorem pay5x145s7Bill_9_145 : Window 9 9 5 145 148 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_9_145
private theorem rawpay5x145s7Bill_9_149 : ∀ u : Fin 4, Calc.Quick.Verify 9 5 (149+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 9 (149+u.val)) ((fun s j => 177+(15*s+7*j)/10) 9 (149+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 9 5 149 4 4447 (by decide +kernel)
private theorem pay5x145s7Bill_9_149 : Window 9 9 5 149 152 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_9_149
private theorem rawpay5x145s7Bill_9_153 : ∀ u : Fin 1, Calc.Quick.Verify 9 5 (153+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 9 (153+u.val)) ((fun s j => 177+(15*s+7*j)/10) 9 (153+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 9 5 153 1 4447 (by decide +kernel)
private theorem pay5x145s7Bill_9_153 : Window 9 9 5 153 153 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_9_153
private theorem rawpay5x145s7Bill_10_145 : ∀ u : Fin 4, Calc.Quick.Verify 10 5 (145+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 10 (145+u.val)) ((fun s j => 177+(15*s+7*j)/10) 10 (145+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 10 5 145 4 4447 (by decide +kernel)
private theorem pay5x145s7Bill_10_145 : Window 10 10 5 145 148 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_10_145
private theorem rawpay5x145s7Bill_10_149 : ∀ u : Fin 4, Calc.Quick.Verify 10 5 (149+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 10 (149+u.val)) ((fun s j => 177+(15*s+7*j)/10) 10 (149+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 10 5 149 4 4447 (by decide +kernel)
private theorem pay5x145s7Bill_10_149 : Window 10 10 5 149 152 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_10_149
private theorem rawpay5x145s7Bill_10_153 : ∀ u : Fin 1, Calc.Quick.Verify 10 5 (153+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 10 (153+u.val)) ((fun s j => 177+(15*s+7*j)/10) 10 (153+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 10 5 153 1 4447 (by decide +kernel)
private theorem pay5x145s7Bill_10_153 : Window 10 10 5 153 153 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_10_153
private theorem rawpay5x145s7Bill_11_145 : ∀ u : Fin 4, Calc.Quick.Verify 11 5 (145+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 11 (145+u.val)) ((fun s j => 177+(15*s+7*j)/10) 11 (145+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 11 5 145 4 4447 (by decide +kernel)
private theorem pay5x145s7Bill_11_145 : Window 11 11 5 145 148 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_11_145
private theorem rawpay5x145s7Bill_11_149 : ∀ u : Fin 4, Calc.Quick.Verify 11 5 (149+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 11 (149+u.val)) ((fun s j => 177+(15*s+7*j)/10) 11 (149+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 11 5 149 4 4447 (by decide +kernel)
private theorem pay5x145s7Bill_11_149 : Window 11 11 5 149 152 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_11_149
private theorem rawpay5x145s7Bill_11_153 : ∀ u : Fin 1, Calc.Quick.Verify 11 5 (153+u.val)
    ((fun s j => 129+(15*s+7*j)/10) 11 (153+u.val)) ((fun s j => 177+(15*s+7*j)/10) 11 (153+u.val)) 4447 := 
  @BW.Verify.strip_ok (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) 11 5 153 1 4447 (by decide +kernel)
private theorem pay5x145s7Bill_11_153 : Window 11 11 5 153 153 4447 :=
  Calc.BackProof.stripe (fun s j => 129+(15*s+7*j)/10) (fun s j => 177+(15*s+7*j)/10) rawpay5x145s7Bill_11_153
private theorem pay5x145s7Bill : Window 7 11 5 145 153 4447 :=
  (windowS (windowS (windowJ pay5x145s7Bill_7_145 (windowJ pay5x145s7Bill_7_149 pay5x145s7Bill_7_153)) (windowJ pay5x145s7Bill_8_145 (windowJ pay5x145s7Bill_8_149 pay5x145s7Bill_8_153))) (windowS (windowJ pay5x145s7Bill_9_145 (windowJ pay5x145s7Bill_9_149 pay5x145s7Bill_9_153)) (windowS (windowJ pay5x145s7Bill_10_145 (windowJ pay5x145s7Bill_10_149 pay5x145s7Bill_10_153)) (windowJ pay5x145s7Bill_11_145 (windowJ pay5x145s7Bill_11_149 pay5x145s7Bill_11_153)))))
private theorem coeffpay5x145s7L149 : Dual 7 145 5 4447 149 170 153 22199 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x145s7L149 : Against 7 145 5 4447 153 149 170 70 :=
  single_box (by decide) coeffpay5x145s7L149
private theorem coeffpay5x145s7L171 : Dual 7 145 5 4447 171 184 153 22199 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x145s7L171 : Against 7 145 5 4447 153 171 184 70 :=
  single_box (by decide) coeffpay5x145s7L171
private theorem coeffpay5x145s7L185 : Dual 7 145 5 4447 185 193 153 22199 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x145s7L185 : Against 7 145 5 4447 153 185 193 70 :=
  single_box (by decide) coeffpay5x145s7L185
private theorem coeffpay5x145s7L194 : Dual 7 145 5 4447 194 199 153 22199 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x145s7L194 : Against 7 145 5 4447 153 194 199 70 :=
  single_box (by decide) coeffpay5x145s7L194
private theorem coeffpay5x145s7L200 : Dual 7 145 5 4447 200 205 153 22199 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x145s7L200 : Against 7 145 5 4447 153 200 205 70 :=
  single_box (by decide) coeffpay5x145s7L200
private theorem coeffpay5x145s7L206 : Dual 7 145 5 4447 206 212 153 22199 24 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x145s7L206 : Against 7 145 5 4447 153 206 212 70 :=
  single_box (by decide) coeffpay5x145s7L206
private theorem coeffpay5x145s7L213 : Dual 7 145 5 4447 213 213 153 22199 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x145s7L213 : Against 7 145 5 4447 153 213 213 70 :=
  single_box (by decide) coeffpay5x145s7L213
private theorem pay5x145s7 : Done 7 11 5 145 153 70 :=
  through (d:=60) pay5x145s7Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x145s7L149 (glue_i pay5x145s7L171 pay5x145s7L185)) (glue_i (glue_i pay5x145s7L194 pay5x145s7L200) (glue_i pay5x145s7L206 pay5x145s7L213))) (by decide)
private theorem rawpay5x154s7Bill_7_154 : ∀ u : Fin 4, Calc.Quick.Verify 7 5 (154+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 7 (154+u.val)) ((fun s j => 169+(15*s+7*j)/10) 7 (154+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 7 5 154 4 4388 (by decide +kernel)
private theorem pay5x154s7Bill_7_154 : Window 7 7 5 154 157 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_7_154
private theorem rawpay5x154s7Bill_7_158 : ∀ u : Fin 4, Calc.Quick.Verify 7 5 (158+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 7 (158+u.val)) ((fun s j => 169+(15*s+7*j)/10) 7 (158+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 7 5 158 4 4388 (by decide +kernel)
private theorem pay5x154s7Bill_7_158 : Window 7 7 5 158 161 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_7_158
private theorem rawpay5x154s7Bill_7_162 : ∀ u : Fin 1, Calc.Quick.Verify 7 5 (162+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 7 (162+u.val)) ((fun s j => 169+(15*s+7*j)/10) 7 (162+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 7 5 162 1 4388 (by decide +kernel)
private theorem pay5x154s7Bill_7_162 : Window 7 7 5 162 162 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_7_162
private theorem rawpay5x154s7Bill_8_154 : ∀ u : Fin 4, Calc.Quick.Verify 8 5 (154+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 8 (154+u.val)) ((fun s j => 169+(15*s+7*j)/10) 8 (154+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 8 5 154 4 4388 (by decide +kernel)
private theorem pay5x154s7Bill_8_154 : Window 8 8 5 154 157 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_8_154
private theorem rawpay5x154s7Bill_8_158 : ∀ u : Fin 4, Calc.Quick.Verify 8 5 (158+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 8 (158+u.val)) ((fun s j => 169+(15*s+7*j)/10) 8 (158+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 8 5 158 4 4388 (by decide +kernel)
private theorem pay5x154s7Bill_8_158 : Window 8 8 5 158 161 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_8_158
private theorem rawpay5x154s7Bill_8_162 : ∀ u : Fin 1, Calc.Quick.Verify 8 5 (162+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 8 (162+u.val)) ((fun s j => 169+(15*s+7*j)/10) 8 (162+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 8 5 162 1 4388 (by decide +kernel)
private theorem pay5x154s7Bill_8_162 : Window 8 8 5 162 162 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_8_162
private theorem rawpay5x154s7Bill_9_154 : ∀ u : Fin 4, Calc.Quick.Verify 9 5 (154+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 9 (154+u.val)) ((fun s j => 169+(15*s+7*j)/10) 9 (154+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 9 5 154 4 4388 (by decide +kernel)
private theorem pay5x154s7Bill_9_154 : Window 9 9 5 154 157 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_9_154
private theorem rawpay5x154s7Bill_9_158 : ∀ u : Fin 4, Calc.Quick.Verify 9 5 (158+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 9 (158+u.val)) ((fun s j => 169+(15*s+7*j)/10) 9 (158+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 9 5 158 4 4388 (by decide +kernel)
private theorem pay5x154s7Bill_9_158 : Window 9 9 5 158 161 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_9_158
private theorem rawpay5x154s7Bill_9_162 : ∀ u : Fin 1, Calc.Quick.Verify 9 5 (162+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 9 (162+u.val)) ((fun s j => 169+(15*s+7*j)/10) 9 (162+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 9 5 162 1 4388 (by decide +kernel)
private theorem pay5x154s7Bill_9_162 : Window 9 9 5 162 162 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_9_162
private theorem rawpay5x154s7Bill_10_154 : ∀ u : Fin 4, Calc.Quick.Verify 10 5 (154+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 10 (154+u.val)) ((fun s j => 169+(15*s+7*j)/10) 10 (154+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 10 5 154 4 4388 (by decide +kernel)
private theorem pay5x154s7Bill_10_154 : Window 10 10 5 154 157 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_10_154
private theorem rawpay5x154s7Bill_10_158 : ∀ u : Fin 4, Calc.Quick.Verify 10 5 (158+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 10 (158+u.val)) ((fun s j => 169+(15*s+7*j)/10) 10 (158+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 10 5 158 4 4388 (by decide +kernel)
private theorem pay5x154s7Bill_10_158 : Window 10 10 5 158 161 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_10_158
private theorem rawpay5x154s7Bill_10_162 : ∀ u : Fin 1, Calc.Quick.Verify 10 5 (162+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 10 (162+u.val)) ((fun s j => 169+(15*s+7*j)/10) 10 (162+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 10 5 162 1 4388 (by decide +kernel)
private theorem pay5x154s7Bill_10_162 : Window 10 10 5 162 162 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_10_162
private theorem rawpay5x154s7Bill_11_154 : ∀ u : Fin 4, Calc.Quick.Verify 11 5 (154+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 11 (154+u.val)) ((fun s j => 169+(15*s+7*j)/10) 11 (154+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 11 5 154 4 4388 (by decide +kernel)
private theorem pay5x154s7Bill_11_154 : Window 11 11 5 154 157 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_11_154
private theorem rawpay5x154s7Bill_11_158 : ∀ u : Fin 4, Calc.Quick.Verify 11 5 (158+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 11 (158+u.val)) ((fun s j => 169+(15*s+7*j)/10) 11 (158+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 11 5 158 4 4388 (by decide +kernel)
private theorem pay5x154s7Bill_11_158 : Window 11 11 5 158 161 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_11_158
private theorem rawpay5x154s7Bill_11_162 : ∀ u : Fin 1, Calc.Quick.Verify 11 5 (162+u.val)
    ((fun s j => 137+(15*s+7*j)/10) 11 (162+u.val)) ((fun s j => 169+(15*s+7*j)/10) 11 (162+u.val)) 4388 := 
  @BW.Verify.strip_ok (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) 11 5 162 1 4388 (by decide +kernel)
private theorem pay5x154s7Bill_11_162 : Window 11 11 5 162 162 4388 :=
  Calc.BackProof.stripe (fun s j => 137+(15*s+7*j)/10) (fun s j => 169+(15*s+7*j)/10) rawpay5x154s7Bill_11_162
private theorem pay5x154s7Bill : Window 7 11 5 154 162 4388 :=
  (windowS (windowS (windowJ pay5x154s7Bill_7_154 (windowJ pay5x154s7Bill_7_158 pay5x154s7Bill_7_162)) (windowJ pay5x154s7Bill_8_154 (windowJ pay5x154s7Bill_8_158 pay5x154s7Bill_8_162))) (windowS (windowJ pay5x154s7Bill_9_154 (windowJ pay5x154s7Bill_9_158 pay5x154s7Bill_9_162)) (windowS (windowJ pay5x154s7Bill_10_154 (windowJ pay5x154s7Bill_10_158 pay5x154s7Bill_10_162)) (windowJ pay5x154s7Bill_11_154 (windowJ pay5x154s7Bill_11_158 pay5x154s7Bill_11_162)))))
private theorem coeffpay5x154s7L158 : Dual 7 154 5 4388 158 180 162 26003 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x154s7L158 : Against 7 154 5 4388 162 158 180 70 :=
  single_box (by decide) coeffpay5x154s7L158
private theorem coeffpay5x154s7L181 : Dual 7 154 5 4388 181 193 162 26003 6 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x154s7L181 : Against 7 154 5 4388 162 181 193 70 :=
  single_box (by decide) coeffpay5x154s7L181
private theorem coeffpay5x154s7L194 : Dual 7 154 5 4388 194 201 162 26003 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x154s7L194 : Against 7 154 5 4388 162 194 201 70 :=
  single_box (by decide) coeffpay5x154s7L194
private theorem coeffpay5x154s7L202 : Dual 7 154 5 4388 202 208 162 26003 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x154s7L202 : Against 7 154 5 4388 162 202 208 70 :=
  single_box (by decide) coeffpay5x154s7L202
private theorem coeffpay5x154s7L209 : Dual 7 154 5 4388 209 214 162 26003 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x154s7L209 : Against 7 154 5 4388 162 209 214 70 :=
  single_box (by decide) coeffpay5x154s7L209
private theorem pay5x154s7 : Done 7 11 5 154 162 70 :=
  through (d:=52) pay5x154s7Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x154s7L158 pay5x154s7L181) (glue_i pay5x154s7L194 (glue_i pay5x154s7L202 pay5x154s7L209))) (by decide)
private theorem rawpay5x163s7Bill_7_163 : ∀ u : Fin 4, Calc.Quick.Verify 7 5 (163+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 7 (163+u.val)) ((fun s j => 163+(15*s+7*j)/10) 7 (163+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 7 5 163 4 4343 (by decide +kernel)
private theorem pay5x163s7Bill_7_163 : Window 7 7 5 163 166 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_7_163
private theorem rawpay5x163s7Bill_7_167 : ∀ u : Fin 4, Calc.Quick.Verify 7 5 (167+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 7 (167+u.val)) ((fun s j => 163+(15*s+7*j)/10) 7 (167+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 7 5 167 4 4343 (by decide +kernel)
private theorem pay5x163s7Bill_7_167 : Window 7 7 5 167 170 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_7_167
private theorem rawpay5x163s7Bill_7_171 : ∀ u : Fin 1, Calc.Quick.Verify 7 5 (171+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 7 (171+u.val)) ((fun s j => 163+(15*s+7*j)/10) 7 (171+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 7 5 171 1 4343 (by decide +kernel)
private theorem pay5x163s7Bill_7_171 : Window 7 7 5 171 171 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_7_171
private theorem rawpay5x163s7Bill_8_163 : ∀ u : Fin 4, Calc.Quick.Verify 8 5 (163+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 8 (163+u.val)) ((fun s j => 163+(15*s+7*j)/10) 8 (163+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 8 5 163 4 4343 (by decide +kernel)
private theorem pay5x163s7Bill_8_163 : Window 8 8 5 163 166 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_8_163
private theorem rawpay5x163s7Bill_8_167 : ∀ u : Fin 4, Calc.Quick.Verify 8 5 (167+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 8 (167+u.val)) ((fun s j => 163+(15*s+7*j)/10) 8 (167+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 8 5 167 4 4343 (by decide +kernel)
private theorem pay5x163s7Bill_8_167 : Window 8 8 5 167 170 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_8_167
private theorem rawpay5x163s7Bill_8_171 : ∀ u : Fin 1, Calc.Quick.Verify 8 5 (171+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 8 (171+u.val)) ((fun s j => 163+(15*s+7*j)/10) 8 (171+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 8 5 171 1 4343 (by decide +kernel)
private theorem pay5x163s7Bill_8_171 : Window 8 8 5 171 171 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_8_171
private theorem rawpay5x163s7Bill_9_163 : ∀ u : Fin 4, Calc.Quick.Verify 9 5 (163+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 9 (163+u.val)) ((fun s j => 163+(15*s+7*j)/10) 9 (163+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 9 5 163 4 4343 (by decide +kernel)
private theorem pay5x163s7Bill_9_163 : Window 9 9 5 163 166 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_9_163
private theorem rawpay5x163s7Bill_9_167 : ∀ u : Fin 4, Calc.Quick.Verify 9 5 (167+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 9 (167+u.val)) ((fun s j => 163+(15*s+7*j)/10) 9 (167+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 9 5 167 4 4343 (by decide +kernel)
private theorem pay5x163s7Bill_9_167 : Window 9 9 5 167 170 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_9_167
private theorem rawpay5x163s7Bill_9_171 : ∀ u : Fin 1, Calc.Quick.Verify 9 5 (171+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 9 (171+u.val)) ((fun s j => 163+(15*s+7*j)/10) 9 (171+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 9 5 171 1 4343 (by decide +kernel)
private theorem pay5x163s7Bill_9_171 : Window 9 9 5 171 171 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_9_171
private theorem rawpay5x163s7Bill_10_163 : ∀ u : Fin 4, Calc.Quick.Verify 10 5 (163+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 10 (163+u.val)) ((fun s j => 163+(15*s+7*j)/10) 10 (163+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 10 5 163 4 4343 (by decide +kernel)
private theorem pay5x163s7Bill_10_163 : Window 10 10 5 163 166 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_10_163
private theorem rawpay5x163s7Bill_10_167 : ∀ u : Fin 4, Calc.Quick.Verify 10 5 (167+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 10 (167+u.val)) ((fun s j => 163+(15*s+7*j)/10) 10 (167+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 10 5 167 4 4343 (by decide +kernel)
private theorem pay5x163s7Bill_10_167 : Window 10 10 5 167 170 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_10_167
private theorem rawpay5x163s7Bill_10_171 : ∀ u : Fin 1, Calc.Quick.Verify 10 5 (171+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 10 (171+u.val)) ((fun s j => 163+(15*s+7*j)/10) 10 (171+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 10 5 171 1 4343 (by decide +kernel)
private theorem pay5x163s7Bill_10_171 : Window 10 10 5 171 171 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_10_171
private theorem rawpay5x163s7Bill_11_163 : ∀ u : Fin 4, Calc.Quick.Verify 11 5 (163+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 11 (163+u.val)) ((fun s j => 163+(15*s+7*j)/10) 11 (163+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 11 5 163 4 4343 (by decide +kernel)
private theorem pay5x163s7Bill_11_163 : Window 11 11 5 163 166 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_11_163
private theorem rawpay5x163s7Bill_11_167 : ∀ u : Fin 4, Calc.Quick.Verify 11 5 (167+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 11 (167+u.val)) ((fun s j => 163+(15*s+7*j)/10) 11 (167+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 11 5 167 4 4343 (by decide +kernel)
private theorem pay5x163s7Bill_11_167 : Window 11 11 5 167 170 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_11_167
private theorem rawpay5x163s7Bill_11_171 : ∀ u : Fin 1, Calc.Quick.Verify 11 5 (171+u.val)
    ((fun s j => 143+(15*s+7*j)/10) 11 (171+u.val)) ((fun s j => 163+(15*s+7*j)/10) 11 (171+u.val)) 4343 := 
  @BW.Verify.strip_ok (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) 11 5 171 1 4343 (by decide +kernel)
private theorem pay5x163s7Bill_11_171 : Window 11 11 5 171 171 4343 :=
  Calc.BackProof.stripe (fun s j => 143+(15*s+7*j)/10) (fun s j => 163+(15*s+7*j)/10) rawpay5x163s7Bill_11_171
private theorem pay5x163s7Bill : Window 7 11 5 163 171 4343 :=
  (windowS (windowS (windowJ pay5x163s7Bill_7_163 (windowJ pay5x163s7Bill_7_167 pay5x163s7Bill_7_171)) (windowJ pay5x163s7Bill_8_163 (windowJ pay5x163s7Bill_8_167 pay5x163s7Bill_8_171))) (windowS (windowJ pay5x163s7Bill_9_163 (windowJ pay5x163s7Bill_9_167 pay5x163s7Bill_9_171)) (windowS (windowJ pay5x163s7Bill_10_163 (windowJ pay5x163s7Bill_10_167 pay5x163s7Bill_10_171)) (windowJ pay5x163s7Bill_11_163 (windowJ pay5x163s7Bill_11_167 pay5x163s7Bill_11_171)))))
private theorem coeffpay5x163s7L167 : Dual 7 163 5 4343 167 188 171 30490 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L167 : Against 7 163 5 4343 171 167 188 70 :=
  single_box (by decide) coeffpay5x163s7L167
private theorem coeffpay5x163s7L189 : Dual 7 163 5 4343 189 200 171 30490 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L189 : Against 7 163 5 4343 171 189 200 70 :=
  single_box (by decide) coeffpay5x163s7L189
private theorem coeffpay5x163s7L201 : Dual 7 163 5 4343 201 208 171 30490 16 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L201 : Against 7 163 5 4343 171 201 208 70 :=
  single_box (by decide) coeffpay5x163s7L201
private theorem coeffpay5x163s7L209 : Dual 7 163 5 4343 209 216 171 30490 32 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L209 : Against 7 163 5 4343 171 209 216 70 :=
  single_box (by decide) coeffpay5x163s7L209
private theorem coeffpay5x163s7L217 : Dual 7 163 5 4343 217 217 171 30490 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L217 : Against 7 163 5 4343 171 217 217 70 :=
  single_box (by decide) coeffpay5x163s7L217
private theorem pay5x163s7 : Done 7 11 5 163 171 70 :=
  through (d:=46) pay5x163s7Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x163s7L167 pay5x163s7L189) (glue_i pay5x163s7L201 (glue_i pay5x163s7L209 pay5x163s7L217))) (by decide)
private theorem rawpay5x172s7Bill_7_172 : ∀ u : Fin 4, Calc.Quick.Verify 7 5 (172+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 7 (172+u.val)) ((fun s j => 158+(15*s+7*j)/10) 7 (172+u.val)) 4315 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 7 5 172 4 4315 (by decide +kernel)
private theorem pay5x172s7Bill_7_172 : Window 7 7 5 172 175 4315 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x172s7Bill_7_172
private theorem rawpay5x172s7Bill_7_176 : ∀ u : Fin 3, Calc.Quick.Verify 7 5 (176+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 7 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 7 (176+u.val)) 4315 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 7 5 176 3 4315 (by decide +kernel)
private theorem pay5x172s7Bill_7_176 : Window 7 7 5 176 178 4315 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x172s7Bill_7_176
private theorem rawpay5x172s7Bill_8_172 : ∀ u : Fin 4, Calc.Quick.Verify 8 5 (172+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 8 (172+u.val)) ((fun s j => 158+(15*s+7*j)/10) 8 (172+u.val)) 4315 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 8 5 172 4 4315 (by decide +kernel)
private theorem pay5x172s7Bill_8_172 : Window 8 8 5 172 175 4315 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x172s7Bill_8_172
private theorem rawpay5x172s7Bill_8_176 : ∀ u : Fin 3, Calc.Quick.Verify 8 5 (176+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 8 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 8 (176+u.val)) 4315 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 8 5 176 3 4315 (by decide +kernel)
private theorem pay5x172s7Bill_8_176 : Window 8 8 5 176 178 4315 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x172s7Bill_8_176
private theorem rawpay5x172s7Bill_9_172 : ∀ u : Fin 4, Calc.Quick.Verify 9 5 (172+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 9 (172+u.val)) ((fun s j => 158+(15*s+7*j)/10) 9 (172+u.val)) 4315 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 9 5 172 4 4315 (by decide +kernel)
private theorem pay5x172s7Bill_9_172 : Window 9 9 5 172 175 4315 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x172s7Bill_9_172
private theorem rawpay5x172s7Bill_9_176 : ∀ u : Fin 3, Calc.Quick.Verify 9 5 (176+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 9 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 9 (176+u.val)) 4315 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 9 5 176 3 4315 (by decide +kernel)
private theorem pay5x172s7Bill_9_176 : Window 9 9 5 176 178 4315 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x172s7Bill_9_176
private theorem rawpay5x172s7Bill_10_172 : ∀ u : Fin 4, Calc.Quick.Verify 10 5 (172+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 10 (172+u.val)) ((fun s j => 158+(15*s+7*j)/10) 10 (172+u.val)) 4315 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 10 5 172 4 4315 (by decide +kernel)
private theorem pay5x172s7Bill_10_172 : Window 10 10 5 172 175 4315 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x172s7Bill_10_172
private theorem rawpay5x172s7Bill_10_176 : ∀ u : Fin 3, Calc.Quick.Verify 10 5 (176+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 10 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 10 (176+u.val)) 4315 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 10 5 176 3 4315 (by decide +kernel)
private theorem pay5x172s7Bill_10_176 : Window 10 10 5 176 178 4315 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x172s7Bill_10_176
private theorem rawpay5x172s7Bill_11_172 : ∀ u : Fin 4, Calc.Quick.Verify 11 5 (172+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 11 (172+u.val)) ((fun s j => 158+(15*s+7*j)/10) 11 (172+u.val)) 4315 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 11 5 172 4 4315 (by decide +kernel)
private theorem pay5x172s7Bill_11_172 : Window 11 11 5 172 175 4315 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x172s7Bill_11_172
private theorem rawpay5x172s7Bill_11_176 : ∀ u : Fin 3, Calc.Quick.Verify 11 5 (176+u.val)
    ((fun s j => 148+(15*s+7*j)/10) 11 (176+u.val)) ((fun s j => 158+(15*s+7*j)/10) 11 (176+u.val)) 4315 := 
  @BW.Verify.strip_ok (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) 11 5 176 3 4315 (by decide +kernel)
private theorem pay5x172s7Bill_11_176 : Window 11 11 5 176 178 4315 :=
  Calc.BackProof.stripe (fun s j => 148+(15*s+7*j)/10) (fun s j => 158+(15*s+7*j)/10) rawpay5x172s7Bill_11_176
private theorem pay5x172s7Bill : Window 7 11 5 172 178 4315 :=
  (windowS (windowS (windowJ pay5x172s7Bill_7_172 pay5x172s7Bill_7_176) (windowJ pay5x172s7Bill_8_172 pay5x172s7Bill_8_176)) (windowS (windowJ pay5x172s7Bill_9_172 pay5x172s7Bill_9_176) (windowS (windowJ pay5x172s7Bill_10_172 pay5x172s7Bill_10_176) (windowJ pay5x172s7Bill_11_172 pay5x172s7Bill_11_176))))
private theorem coeffpay5x172s7L176 : Dual 7 172 5 4315 176 196 178 35792 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x172s7L176 : Against 7 172 5 4315 178 176 196 70 :=
  single_box (by decide) coeffpay5x172s7L176
private theorem coeffpay5x172s7L197 : Dual 7 172 5 4315 197 207 178 35792 12 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x172s7L197 : Against 7 172 5 4315 178 197 207 70 :=
  single_box (by decide) coeffpay5x172s7L197
private theorem coeffpay5x172s7L208 : Dual 7 172 5 4315 208 215 178 35792 24 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x172s7L208 : Against 7 172 5 4315 178 208 215 70 :=
  single_box (by decide) coeffpay5x172s7L208
private theorem coeffpay5x172s7L216 : Dual 7 172 5 4315 216 220 178 35792 8 70 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x172s7L216 : Against 7 172 5 4315 178 216 220 70 :=
  single_box (by decide) coeffpay5x172s7L216
private theorem pay5x172s7 : Done 7 11 5 172 178 70 :=
  through (d:=42) pay5x172s7Bill (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x172s7L176 pay5x172s7L197) (glue_i pay5x172s7L208 pay5x172s7L216)) (by decide)
theorem paid5from7 : Done 7 11 5 138 178 70 :=
  (glue_j (glue_j pay5x138s7 (glue_j pay5x142s7 pay5x145s7)) (glue_j pay5x154s7 (glue_j pay5x163s7 pay5x172s7)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
