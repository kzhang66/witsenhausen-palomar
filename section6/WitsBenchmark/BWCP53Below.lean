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
private theorem coeffpay5x149s0L153 : Dual 0 149 5 4462 153 185 165 16389 24 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s0L153 : Against 0 149 5 4462 165 153 185 78 :=
  single_box (by decide) coeffpay5x149s0L153
private theorem coeffpay5x149s0L186 : Dual 0 149 5 4462 186 190 165 16389 3 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s0L186 : Against 0 149 5 4462 165 186 190 78 :=
  single_box (by decide) coeffpay5x149s0L186
private theorem pay5x149s0 : Done 0 4 5 149 165 78 :=
  through (d:=25) wBackBase2 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay5x149s0L153 pay5x149s0L186) (by decide)
private theorem pay5x166s0 : Done 0 4 5 166 180 78 :=
  under wBackBase3 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem pay5x181s0 : Done 0 4 5 181 181 78 :=
  under wBackBase4 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem coeffpay5x149s5L153 : Dual 5 149 5 4636 153 171 158 21401 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s5L153 : Against 5 149 5 4636 158 153 171 78 :=
  single_box (by decide) coeffpay5x149s5L153
private theorem coeffpay5x149s5L172 : Dual 5 149 5 4636 172 182 158 21401 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s5L172 : Against 5 149 5 4636 158 172 182 78 :=
  single_box (by decide) coeffpay5x149s5L172
private theorem coeffpay5x149s5L183 : Dual 5 149 5 4636 183 189 158 21401 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s5L183 : Against 5 149 5 4636 158 183 189 78 :=
  single_box (by decide) coeffpay5x149s5L183
private theorem coeffpay5x149s5L190 : Dual 5 149 5 4636 190 194 158 21401 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s5L190 : Against 5 149 5 4636 158 190 194 78 :=
  single_box (by decide) coeffpay5x149s5L190
private theorem coeffpay5x149s5L195 : Dual 5 149 5 4636 195 197 158 21401 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s5L195 : Against 5 149 5 4636 158 195 197 78 :=
  single_box (by decide) coeffpay5x149s5L195
private theorem coeffpay5x149s5L198 : Dual 5 149 5 4636 198 200 158 21401 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s5L198 : Against 5 149 5 4636 158 198 200 78 :=
  single_box (by decide) coeffpay5x149s5L198
private theorem coeffpay5x149s5L201 : Dual 5 149 5 4636 201 203 158 21401 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s5L201 : Against 5 149 5 4636 158 201 203 78 :=
  single_box (by decide) coeffpay5x149s5L201
private theorem coeffpay5x149s5L204 : Dual 5 149 5 4636 204 206 158 21401 24 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s5L204 : Against 5 149 5 4636 158 204 206 78 :=
  single_box (by decide) coeffpay5x149s5L204
private theorem coeffpay5x149s5L207 : Dual 5 149 5 4636 207 210 158 21401 32 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s5L207 : Against 5 149 5 4636 158 207 210 78 :=
  single_box (by decide) coeffpay5x149s5L207
private theorem coeffpay5x149s5L211 : Dual 5 149 5 4636 211 211 158 21401 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s5L211 : Against 5 149 5 4636 158 211 211 78 :=
  single_box (by decide) coeffpay5x149s5L211
private theorem pay5x149s5 : Done 5 6 5 149 158 78 :=
  through (d:=53) wBackNext5 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay5x149s5L153 pay5x149s5L172) (glue_i pay5x149s5L183 (glue_i pay5x149s5L190 pay5x149s5L195))) (glue_i (glue_i pay5x149s5L198 pay5x149s5L201) (glue_i pay5x149s5L204 (glue_i pay5x149s5L207 pay5x149s5L211)))) (by decide)
private theorem coeffpay5x159s5L163 : Dual 5 159 5 4558 163 182 173 25423 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x159s5L163 : Against 5 159 5 4558 173 163 182 78 :=
  single_box (by decide) coeffpay5x159s5L163
private theorem coeffpay5x159s5L183 : Dual 5 159 5 4558 183 193 173 25423 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x159s5L183 : Against 5 159 5 4558 173 183 193 78 :=
  single_box (by decide) coeffpay5x159s5L183
private theorem coeffpay5x159s5L194 : Dual 5 159 5 4558 194 199 173 25423 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x159s5L194 : Against 5 159 5 4558 173 194 199 78 :=
  single_box (by decide) coeffpay5x159s5L194
private theorem coeffpay5x159s5L200 : Dual 5 159 5 4558 200 204 173 25423 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x159s5L200 : Against 5 159 5 4558 173 200 204 78 :=
  single_box (by decide) coeffpay5x159s5L200
private theorem coeffpay5x159s5L205 : Dual 5 159 5 4558 205 208 173 25423 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x159s5L205 : Against 5 159 5 4558 173 205 208 78 :=
  single_box (by decide) coeffpay5x159s5L205
private theorem coeffpay5x159s5L209 : Dual 5 159 5 4558 209 212 173 25423 32 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x159s5L209 : Against 5 159 5 4558 173 209 212 78 :=
  single_box (by decide) coeffpay5x159s5L209
private theorem coeffpay5x159s5L213 : Dual 5 159 5 4558 213 218 173 25423 24 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x159s5L213 : Against 5 159 5 4558 173 213 218 78 :=
  single_box (by decide) coeffpay5x159s5L213
private theorem pay5x159s5 : Done 5 6 5 159 173 78 :=
  through (d:=45) wBackNext6 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay5x159s5L163 (glue_i pay5x159s5L183 pay5x159s5L194)) (glue_i (glue_i pay5x159s5L200 pay5x159s5L205) (glue_i pay5x159s5L209 pay5x159s5L213))) (by decide)
private theorem pay5x174s5 : Done 5 6 5 174 179 78 :=
  under wBackNext7 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem coeffpay7x149s0L153 : Dual 0 149 7 4613 153 171 159 22844 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x149s0L153 : Against 0 149 7 4613 159 153 171 78 :=
  single_box (by decide) coeffpay7x149s0L153
private theorem coeffpay7x149s0L172 : Dual 0 149 7 4613 172 182 159 22844 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x149s0L172 : Against 0 149 7 4613 159 172 182 78 :=
  single_box (by decide) coeffpay7x149s0L172
private theorem coeffpay7x149s0L183 : Dual 0 149 7 4613 183 189 159 22844 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x149s0L183 : Against 0 149 7 4613 159 183 189 78 :=
  single_box (by decide) coeffpay7x149s0L183
private theorem coeffpay7x149s0L190 : Dual 0 149 7 4613 190 194 159 22844 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x149s0L190 : Against 0 149 7 4613 159 190 194 78 :=
  single_box (by decide) coeffpay7x149s0L190
private theorem coeffpay7x149s0L195 : Dual 0 149 7 4613 195 198 159 22844 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x149s0L195 : Against 0 149 7 4613 159 195 198 78 :=
  single_box (by decide) coeffpay7x149s0L195
private theorem coeffpay7x149s0L199 : Dual 0 149 7 4613 199 202 159 22844 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x149s0L199 : Against 0 149 7 4613 159 199 202 78 :=
  single_box (by decide) coeffpay7x149s0L199
private theorem coeffpay7x149s0L203 : Dual 0 149 7 4613 203 206 159 22844 24 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x149s0L203 : Against 0 149 7 4613 159 203 206 78 :=
  single_box (by decide) coeffpay7x149s0L203
private theorem coeffpay7x149s0L207 : Dual 0 149 7 4613 207 212 159 22844 24 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x149s0L207 : Against 0 149 7 4613 159 207 212 78 :=
  single_box (by decide) coeffpay7x149s0L207
private theorem pay7x149s0 : Done 0 6 7 149 159 78 :=
  through (d:=53) wBackII3 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay7x149s0L153 pay7x149s0L172) (glue_i pay7x149s0L183 pay7x149s0L190)) (glue_i (glue_i pay7x149s0L195 pay7x149s0L199) (glue_i pay7x149s0L203 pay7x149s0L207))) (by decide)
private theorem coeffpay7x160s0L164 : Dual 0 160 7 4546 164 183 174 27234 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x160s0L164 : Against 0 160 7 4546 174 164 183 78 :=
  single_box (by decide) coeffpay7x160s0L164
private theorem coeffpay7x160s0L184 : Dual 0 160 7 4546 184 193 174 27234 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x160s0L184 : Against 0 160 7 4546 174 184 193 78 :=
  single_box (by decide) coeffpay7x160s0L184
private theorem coeffpay7x160s0L194 : Dual 0 160 7 4546 194 199 174 27234 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x160s0L194 : Against 0 160 7 4546 174 194 199 78 :=
  single_box (by decide) coeffpay7x160s0L194
private theorem coeffpay7x160s0L200 : Dual 0 160 7 4546 200 203 174 27234 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x160s0L200 : Against 0 160 7 4546 174 200 203 78 :=
  single_box (by decide) coeffpay7x160s0L200
private theorem coeffpay7x160s0L204 : Dual 0 160 7 4546 204 207 174 27234 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x160s0L204 : Against 0 160 7 4546 174 204 207 78 :=
  single_box (by decide) coeffpay7x160s0L204
private theorem coeffpay7x160s0L208 : Dual 0 160 7 4546 208 211 174 27234 32 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x160s0L208 : Against 0 160 7 4546 174 208 211 78 :=
  single_box (by decide) coeffpay7x160s0L208
private theorem coeffpay7x160s0L212 : Dual 0 160 7 4546 212 217 174 27234 24 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x160s0L212 : Against 0 160 7 4546 174 212 217 78 :=
  single_box (by decide) coeffpay7x160s0L212
private theorem pay7x160s0 : Done 0 6 7 160 174 78 :=
  through (d:=43) wBackII4 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x160s0L164 (glue_i pay7x160s0L184 pay7x160s0L194)) (glue_i (glue_i pay7x160s0L200 pay7x160s0L204) (glue_i pay7x160s0L208 pay7x160s0L212))) (by decide)
private theorem pay7x175s0 : Done 0 6 7 175 181 78 :=
  under wBackII5 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem coeffpay5x149s7L153 : Dual 7 149 5 4636 153 172 162 23813 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s7L153 : Against 7 149 5 4636 162 153 172 78 :=
  single_box (by decide) coeffpay5x149s7L153
private theorem coeffpay5x149s7L173 : Dual 7 149 5 4636 173 183 162 23813 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s7L173 : Against 7 149 5 4636 162 173 183 78 :=
  single_box (by decide) coeffpay5x149s7L173
private theorem coeffpay5x149s7L184 : Dual 7 149 5 4636 184 190 162 23813 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s7L184 : Against 7 149 5 4636 162 184 190 78 :=
  single_box (by decide) coeffpay5x149s7L184
private theorem coeffpay5x149s7L191 : Dual 7 149 5 4636 191 194 162 23813 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s7L191 : Against 7 149 5 4636 162 191 194 78 :=
  single_box (by decide) coeffpay5x149s7L191
private theorem coeffpay5x149s7L195 : Dual 7 149 5 4636 195 197 162 23813 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s7L195 : Against 7 149 5 4636 162 195 197 78 :=
  single_box (by decide) coeffpay5x149s7L195
private theorem coeffpay5x149s7L198 : Dual 7 149 5 4636 198 199 162 23813 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s7L198 : Against 7 149 5 4636 162 198 199 78 :=
  single_box (by decide) coeffpay5x149s7L198
private theorem coeffpay5x149s7L200 : Dual 7 149 5 4636 200 201 162 23813 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s7L200 : Against 7 149 5 4636 162 200 201 78 :=
  single_box (by decide) coeffpay5x149s7L200
private theorem coeffpay5x149s7L202 : Dual 7 149 5 4636 202 202 162 23813 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s7L202 : Against 7 149 5 4636 162 202 202 78 :=
  single_box (by decide) coeffpay5x149s7L202
private theorem coeffpay5x149s7L203 : Dual 7 149 5 4636 203 203 162 23813 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s7L203 : Against 7 149 5 4636 162 203 203 78 :=
  single_box (by decide) coeffpay5x149s7L203
private theorem coeffpay5x149s7L204 : Dual 7 149 5 4636 204 204 162 23813 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s7L204 : Against 7 149 5 4636 162 204 204 78 :=
  single_box (by decide) coeffpay5x149s7L204
private theorem coeffpay5x149s7L205 : Dual 7 149 5 4636 205 205 162 23813 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s7L205 : Against 7 149 5 4636 162 205 205 78 :=
  single_box (by decide) coeffpay5x149s7L205
private theorem coeffpay5x149s7L206 : Dual 7 149 5 4636 206 206 162 23813 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s7L206 : Against 7 149 5 4636 162 206 206 78 :=
  single_box (by decide) coeffpay5x149s7L206
private theorem coeffpay5x149s7L207 : Dual 7 149 5 4636 207 207 162 23813 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s7L207 : Against 7 149 5 4636 162 207 207 78 :=
  single_box (by decide) coeffpay5x149s7L207
private theorem coeffpay5x149s7L208 : Dual 7 149 5 4636 208 209 162 23813 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s7L208 : Against 7 149 5 4636 162 208 209 78 :=
  single_box (by decide) coeffpay5x149s7L208
private theorem coeffpay5x149s7L210 : Dual 7 149 5 4636 210 211 162 23813 24 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s7L210 : Against 7 149 5 4636 162 210 211 78 :=
  single_box (by decide) coeffpay5x149s7L210
private theorem coeffpay5x149s7L212 : Dual 7 149 5 4636 212 214 162 23813 32 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s7L212 : Against 7 149 5 4636 162 212 214 78 :=
  single_box (by decide) coeffpay5x149s7L212
private theorem coeffpay5x149s7L215 : Dual 7 149 5 4636 215 218 162 23813 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s7L215 : Against 7 149 5 4636 162 215 218 78 :=
  single_box (by decide) coeffpay5x149s7L215
private theorem pay5x149s7 : Done 7 15 5 149 162 78 :=
  through (d:=56) wBackBandA5 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i (glue_i pay5x149s7L153 pay5x149s7L173) (glue_i pay5x149s7L184 pay5x149s7L191)) (glue_i (glue_i pay5x149s7L195 pay5x149s7L198) (glue_i pay5x149s7L200 pay5x149s7L202))) (glue_i (glue_i (glue_i pay5x149s7L203 pay5x149s7L204) (glue_i pay5x149s7L205 pay5x149s7L206)) (glue_i (glue_i pay5x149s7L207 pay5x149s7L208) (glue_i pay5x149s7L210 (glue_i pay5x149s7L212 pay5x149s7L215))))) (by decide)
private theorem coeffpay5x163s7L167 : Dual 7 163 5 4636 167 182 166 30490 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L167 : Against 7 163 5 4636 166 167 182 78 :=
  single_box (by decide) coeffpay5x163s7L167
private theorem coeffpay5x163s7L183 : Dual 7 163 5 4636 183 191 166 30490 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L183 : Against 7 163 5 4636 166 183 191 78 :=
  single_box (by decide) coeffpay5x163s7L183
private theorem coeffpay5x163s7L192 : Dual 7 163 5 4636 192 196 166 30490 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L192 : Against 7 163 5 4636 166 192 196 78 :=
  single_box (by decide) coeffpay5x163s7L192
private theorem coeffpay5x163s7L197 : Dual 7 163 5 4636 197 199 166 30490 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L197 : Against 7 163 5 4636 166 197 199 78 :=
  single_box (by decide) coeffpay5x163s7L197
private theorem coeffpay5x163s7L200 : Dual 7 163 5 4636 200 201 166 30490 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L200 : Against 7 163 5 4636 166 200 201 78 :=
  single_box (by decide) coeffpay5x163s7L200
private theorem coeffpay5x163s7L202 : Dual 7 163 5 4636 202 203 166 30490 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L202 : Against 7 163 5 4636 166 202 203 78 :=
  single_box (by decide) coeffpay5x163s7L202
private theorem coeffpay5x163s7L204 : Dual 7 163 5 4636 204 204 166 30490 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L204 : Against 7 163 5 4636 166 204 204 78 :=
  single_box (by decide) coeffpay5x163s7L204
private theorem coeffpay5x163s7L205 : Dual 7 163 5 4636 205 205 166 30490 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L205 : Against 7 163 5 4636 166 205 205 78 :=
  single_box (by decide) coeffpay5x163s7L205
private theorem coeffpay5x163s7L206 : Dual 7 163 5 4636 206 206 166 30490 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L206 : Against 7 163 5 4636 166 206 206 78 :=
  single_box (by decide) coeffpay5x163s7L206
private theorem coeffpay5x163s7L207 : Dual 7 163 5 4636 207 207 166 30490 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L207 : Against 7 163 5 4636 166 207 207 78 :=
  single_box (by decide) coeffpay5x163s7L207
private theorem coeffpay5x163s7L208 : Dual 7 163 5 4636 208 208 166 30490 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L208 : Against 7 163 5 4636 166 208 208 78 :=
  single_box (by decide) coeffpay5x163s7L208
private theorem coeffpay5x163s7L209 : Dual 7 163 5 4636 209 209 166 30490 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L209 : Against 7 163 5 4636 166 209 209 78 :=
  single_box (by decide) coeffpay5x163s7L209
private theorem coeffpay5x163s7L210 : Dual 7 163 5 4636 210 210 166 30490 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L210 : Against 7 163 5 4636 166 210 210 78 :=
  single_box (by decide) coeffpay5x163s7L210
private theorem coeffpay5x163s7L211 : Dual 7 163 5 4636 211 211 166 30490 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L211 : Against 7 163 5 4636 166 211 211 78 :=
  single_box (by decide) coeffpay5x163s7L211
private theorem coeffpay5x163s7L212 : Dual 7 163 5 4636 212 212 166 30490 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L212 : Against 7 163 5 4636 166 212 212 78 :=
  single_box (by decide) coeffpay5x163s7L212
private theorem coeffpay5x163s7L213 : Dual 7 163 5 4636 213 213 166 30490 24 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L213 : Against 7 163 5 4636 166 213 213 78 :=
  single_box (by decide) coeffpay5x163s7L213
private theorem coeffpay5x163s7L214 : Dual 7 163 5 4636 214 215 166 30490 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L214 : Against 7 163 5 4636 166 214 215 78 :=
  single_box (by decide) coeffpay5x163s7L214
private theorem coeffpay5x163s7L216 : Dual 7 163 5 4636 216 218 166 30490 24 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L216 : Against 7 163 5 4636 166 216 218 78 :=
  single_box (by decide) coeffpay5x163s7L216
private theorem coeffpay5x163s7L219 : Dual 7 163 5 4636 219 222 166 30490 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s7L219 : Against 7 163 5 4636 166 219 222 78 :=
  single_box (by decide) coeffpay5x163s7L219
private theorem pay5x163s7 : Done 7 15 5 163 166 78 :=
  through (d:=56) wBackBandA5 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i (glue_i pay5x163s7L167 pay5x163s7L183) (glue_i pay5x163s7L192 pay5x163s7L197)) (glue_i (glue_i pay5x163s7L200 pay5x163s7L202) (glue_i pay5x163s7L204 (glue_i pay5x163s7L205 pay5x163s7L206)))) (glue_i (glue_i (glue_i pay5x163s7L207 pay5x163s7L208) (glue_i pay5x163s7L209 (glue_i pay5x163s7L210 pay5x163s7L211))) (glue_i (glue_i pay5x163s7L212 pay5x163s7L213) (glue_i pay5x163s7L214 (glue_i pay5x163s7L216 pay5x163s7L219))))) (by decide)
private theorem coeffpay5x167s7L171 : Dual 7 167 5 4460 171 201 178 32737 32 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x167s7L171 : Against 7 167 5 4460 178 171 201 78 :=
  single_box (by decide) coeffpay5x167s7L171
private theorem coeffpay5x167s7L202 : Dual 7 167 5 4460 202 203 178 32737 3 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x167s7L202 : Against 7 167 5 4460 178 202 203 78 :=
  single_box (by decide) coeffpay5x167s7L202
private theorem pay5x167s7 : Done 7 15 5 167 178 78 :=
  through (d:=25) wBackBandA6 (by decide) (by decide) (by decide) (by decide)
    (glue_i pay5x167s7L171 pay5x167s7L202) (by decide)
private theorem coeffpay5x149s16L153 : Dual 16 149 5 4683 153 175 162 38530 4 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s16L153 : Against 16 149 5 4683 162 153 175 78 :=
  single_box (by decide) coeffpay5x149s16L153
private theorem coeffpay5x149s16L176 : Dual 16 149 5 4683 176 188 162 38530 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s16L176 : Against 16 149 5 4683 162 176 188 78 :=
  single_box (by decide) coeffpay5x149s16L176
private theorem coeffpay5x149s16L189 : Dual 16 149 5 4683 189 195 162 38530 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s16L189 : Against 16 149 5 4683 162 189 195 78 :=
  single_box (by decide) coeffpay5x149s16L189
private theorem coeffpay5x149s16L196 : Dual 16 149 5 4683 196 200 162 38530 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s16L196 : Against 16 149 5 4683 162 196 200 78 :=
  single_box (by decide) coeffpay5x149s16L196
private theorem coeffpay5x149s16L201 : Dual 16 149 5 4683 201 203 162 38530 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s16L201 : Against 16 149 5 4683 162 201 203 78 :=
  single_box (by decide) coeffpay5x149s16L201
private theorem coeffpay5x149s16L204 : Dual 16 149 5 4683 204 205 162 38530 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s16L204 : Against 16 149 5 4683 162 204 205 78 :=
  single_box (by decide) coeffpay5x149s16L204
private theorem coeffpay5x149s16L206 : Dual 16 149 5 4683 206 207 162 38530 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s16L206 : Against 16 149 5 4683 162 206 207 78 :=
  single_box (by decide) coeffpay5x149s16L206
private theorem coeffpay5x149s16L208 : Dual 16 149 5 4683 208 208 162 38530 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s16L208 : Against 16 149 5 4683 162 208 208 78 :=
  single_box (by decide) coeffpay5x149s16L208
private theorem coeffpay5x149s16L209 : Dual 16 149 5 4683 209 209 162 38530 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s16L209 : Against 16 149 5 4683 162 209 209 78 :=
  single_box (by decide) coeffpay5x149s16L209
private theorem coeffpay5x149s16L210 : Dual 16 149 5 4683 210 210 162 38530 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s16L210 : Against 16 149 5 4683 162 210 210 78 :=
  single_box (by decide) coeffpay5x149s16L210
private theorem coeffpay5x149s16L211 : Dual 16 149 5 4683 211 211 162 38530 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s16L211 : Against 16 149 5 4683 162 211 211 78 :=
  single_box (by decide) coeffpay5x149s16L211
private theorem coeffpay5x149s16L212 : Dual 16 149 5 4683 212 212 162 38530 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s16L212 : Against 16 149 5 4683 162 212 212 78 :=
  single_box (by decide) coeffpay5x149s16L212
private theorem coeffpay5x149s16L213 : Dual 16 149 5 4683 213 213 162 38530 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s16L213 : Against 16 149 5 4683 162 213 213 78 :=
  single_box (by decide) coeffpay5x149s16L213
private theorem coeffpay5x149s16L214 : Dual 16 149 5 4683 214 214 162 38530 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s16L214 : Against 16 149 5 4683 162 214 214 78 :=
  single_box (by decide) coeffpay5x149s16L214
private theorem coeffpay5x149s16L215 : Dual 16 149 5 4683 215 216 162 38530 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s16L215 : Against 16 149 5 4683 162 215 216 78 :=
  single_box (by decide) coeffpay5x149s16L215
private theorem coeffpay5x149s16L217 : Dual 16 149 5 4683 217 218 162 38530 24 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s16L217 : Against 16 149 5 4683 162 217 218 78 :=
  single_box (by decide) coeffpay5x149s16L217
private theorem coeffpay5x149s16L219 : Dual 16 149 5 4683 219 222 162 38530 32 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s16L219 : Against 16 149 5 4683 162 219 222 78 :=
  single_box (by decide) coeffpay5x149s16L219
private theorem coeffpay5x149s16L223 : Dual 16 149 5 4683 223 224 162 38530 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x149s16L223 : Against 16 149 5 4683 162 223 224 78 :=
  single_box (by decide) coeffpay5x149s16L223
private theorem pay5x149s16 : Done 16 39 5 149 162 78 :=
  through (d:=62) wBackBandB2 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i (glue_i pay5x149s16L153 pay5x149s16L176) (glue_i pay5x149s16L189 pay5x149s16L196)) (glue_i (glue_i pay5x149s16L201 pay5x149s16L204) (glue_i pay5x149s16L206 (glue_i pay5x149s16L208 pay5x149s16L209)))) (glue_i (glue_i (glue_i pay5x149s16L210 pay5x149s16L211) (glue_i pay5x149s16L212 pay5x149s16L213)) (glue_i (glue_i pay5x149s16L214 pay5x149s16L215) (glue_i pay5x149s16L217 (glue_i pay5x149s16L219 pay5x149s16L223))))) (by decide)
private theorem coeffpay5x163s16L167 : Dual 16 163 5 4683 167 186 166 50674 4 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s16L167 : Against 16 163 5 4683 166 167 186 78 :=
  single_box (by decide) coeffpay5x163s16L167
private theorem coeffpay5x163s16L187 : Dual 16 163 5 4683 187 196 166 50674 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s16L187 : Against 16 163 5 4683 166 187 196 78 :=
  single_box (by decide) coeffpay5x163s16L187
private theorem coeffpay5x163s16L197 : Dual 16 163 5 4683 197 202 166 50674 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s16L197 : Against 16 163 5 4683 166 197 202 78 :=
  single_box (by decide) coeffpay5x163s16L197
private theorem coeffpay5x163s16L203 : Dual 16 163 5 4683 203 205 166 50674 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s16L203 : Against 16 163 5 4683 166 203 205 78 :=
  single_box (by decide) coeffpay5x163s16L203
private theorem coeffpay5x163s16L206 : Dual 16 163 5 4683 206 207 166 50674 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s16L206 : Against 16 163 5 4683 166 206 207 78 :=
  single_box (by decide) coeffpay5x163s16L206
private theorem coeffpay5x163s16L208 : Dual 16 163 5 4683 208 209 166 50674 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s16L208 : Against 16 163 5 4683 166 208 209 78 :=
  single_box (by decide) coeffpay5x163s16L208
private theorem coeffpay5x163s16L210 : Dual 16 163 5 4683 210 210 166 50674 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s16L210 : Against 16 163 5 4683 166 210 210 78 :=
  single_box (by decide) coeffpay5x163s16L210
private theorem coeffpay5x163s16L211 : Dual 16 163 5 4683 211 211 166 50674 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s16L211 : Against 16 163 5 4683 166 211 211 78 :=
  single_box (by decide) coeffpay5x163s16L211
private theorem coeffpay5x163s16L212 : Dual 16 163 5 4683 212 212 166 50674 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s16L212 : Against 16 163 5 4683 166 212 212 78 :=
  single_box (by decide) coeffpay5x163s16L212
private theorem coeffpay5x163s16L213 : Dual 16 163 5 4683 213 213 166 50674 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s16L213 : Against 16 163 5 4683 166 213 213 78 :=
  single_box (by decide) coeffpay5x163s16L213
private theorem coeffpay5x163s16L214 : Dual 16 163 5 4683 214 214 166 50674 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s16L214 : Against 16 163 5 4683 166 214 214 78 :=
  single_box (by decide) coeffpay5x163s16L214
private theorem coeffpay5x163s16L215 : Dual 16 163 5 4683 215 215 166 50674 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s16L215 : Against 16 163 5 4683 166 215 215 78 :=
  single_box (by decide) coeffpay5x163s16L215
private theorem coeffpay5x163s16L216 : Dual 16 163 5 4683 216 216 166 50674 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s16L216 : Against 16 163 5 4683 166 216 216 78 :=
  single_box (by decide) coeffpay5x163s16L216
private theorem coeffpay5x163s16L217 : Dual 16 163 5 4683 217 217 166 50674 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s16L217 : Against 16 163 5 4683 166 217 217 78 :=
  single_box (by decide) coeffpay5x163s16L217
private theorem coeffpay5x163s16L218 : Dual 16 163 5 4683 218 218 166 50674 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s16L218 : Against 16 163 5 4683 166 218 218 78 :=
  single_box (by decide) coeffpay5x163s16L218
private theorem coeffpay5x163s16L219 : Dual 16 163 5 4683 219 219 166 50674 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s16L219 : Against 16 163 5 4683 166 219 219 78 :=
  single_box (by decide) coeffpay5x163s16L219
private theorem coeffpay5x163s16L220 : Dual 16 163 5 4683 220 220 166 50674 24 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s16L220 : Against 16 163 5 4683 166 220 220 78 :=
  single_box (by decide) coeffpay5x163s16L220
private theorem coeffpay5x163s16L221 : Dual 16 163 5 4683 221 222 166 50674 24 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s16L221 : Against 16 163 5 4683 166 221 222 78 :=
  single_box (by decide) coeffpay5x163s16L221
private theorem coeffpay5x163s16L223 : Dual 16 163 5 4683 223 225 166 50674 32 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s16L223 : Against 16 163 5 4683 166 223 225 78 :=
  single_box (by decide) coeffpay5x163s16L223
private theorem coeffpay5x163s16L226 : Dual 16 163 5 4683 226 228 166 50674 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x163s16L226 : Against 16 163 5 4683 166 226 228 78 :=
  single_box (by decide) coeffpay5x163s16L226
private theorem pay5x163s16 : Done 16 39 5 163 166 78 :=
  through (d:=62) wBackBandB2 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i (glue_i pay5x163s16L167 pay5x163s16L187) (glue_i pay5x163s16L197 (glue_i pay5x163s16L203 pay5x163s16L206))) (glue_i (glue_i pay5x163s16L208 pay5x163s16L210) (glue_i pay5x163s16L211 (glue_i pay5x163s16L212 pay5x163s16L213)))) (glue_i (glue_i (glue_i pay5x163s16L214 pay5x163s16L215) (glue_i pay5x163s16L216 (glue_i pay5x163s16L217 pay5x163s16L218))) (glue_i (glue_i pay5x163s16L219 pay5x163s16L220) (glue_i pay5x163s16L221 (glue_i pay5x163s16L223 pay5x163s16L226))))) (by decide)
private theorem coeffpay5x167s16L171 : Dual 16 167 5 4683 171 189 167 54832 4 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x167s16L171 : Against 16 167 5 4683 167 171 189 78 :=
  single_box (by decide) coeffpay5x167s16L171
private theorem coeffpay5x167s16L190 : Dual 16 167 5 4683 190 198 167 54832 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x167s16L190 : Against 16 167 5 4683 167 190 198 78 :=
  single_box (by decide) coeffpay5x167s16L190
private theorem coeffpay5x167s16L199 : Dual 16 167 5 4683 199 203 167 54832 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x167s16L199 : Against 16 167 5 4683 167 199 203 78 :=
  single_box (by decide) coeffpay5x167s16L199
private theorem coeffpay5x167s16L204 : Dual 16 167 5 4683 204 207 167 54832 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x167s16L204 : Against 16 167 5 4683 167 204 207 78 :=
  single_box (by decide) coeffpay5x167s16L204
private theorem coeffpay5x167s16L208 : Dual 16 167 5 4683 208 209 167 54832 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x167s16L208 : Against 16 167 5 4683 167 208 209 78 :=
  single_box (by decide) coeffpay5x167s16L208
private theorem coeffpay5x167s16L210 : Dual 16 167 5 4683 210 211 167 54832 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x167s16L210 : Against 16 167 5 4683 167 210 211 78 :=
  single_box (by decide) coeffpay5x167s16L210
private theorem coeffpay5x167s16L212 : Dual 16 167 5 4683 212 212 167 54832 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x167s16L212 : Against 16 167 5 4683 167 212 212 78 :=
  single_box (by decide) coeffpay5x167s16L212
private theorem coeffpay5x167s16L213 : Dual 16 167 5 4683 213 213 167 54832 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x167s16L213 : Against 16 167 5 4683 167 213 213 78 :=
  single_box (by decide) coeffpay5x167s16L213
private theorem coeffpay5x167s16L214 : Dual 16 167 5 4683 214 214 167 54832 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x167s16L214 : Against 16 167 5 4683 167 214 214 78 :=
  single_box (by decide) coeffpay5x167s16L214
private theorem coeffpay5x167s16L215 : Dual 16 167 5 4683 215 215 167 54832 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x167s16L215 : Against 16 167 5 4683 167 215 215 78 :=
  single_box (by decide) coeffpay5x167s16L215
private theorem coeffpay5x167s16L216 : Dual 16 167 5 4683 216 216 167 54832 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x167s16L216 : Against 16 167 5 4683 167 216 216 78 :=
  single_box (by decide) coeffpay5x167s16L216
private theorem coeffpay5x167s16L217 : Dual 16 167 5 4683 217 217 167 54832 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x167s16L217 : Against 16 167 5 4683 167 217 217 78 :=
  single_box (by decide) coeffpay5x167s16L217
private theorem coeffpay5x167s16L218 : Dual 16 167 5 4683 218 218 167 54832 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x167s16L218 : Against 16 167 5 4683 167 218 218 78 :=
  single_box (by decide) coeffpay5x167s16L218
private theorem coeffpay5x167s16L219 : Dual 16 167 5 4683 219 219 167 54832 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x167s16L219 : Against 16 167 5 4683 167 219 219 78 :=
  single_box (by decide) coeffpay5x167s16L219
private theorem coeffpay5x167s16L220 : Dual 16 167 5 4683 220 220 167 54832 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x167s16L220 : Against 16 167 5 4683 167 220 220 78 :=
  single_box (by decide) coeffpay5x167s16L220
private theorem coeffpay5x167s16L221 : Dual 16 167 5 4683 221 221 167 54832 24 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x167s16L221 : Against 16 167 5 4683 167 221 221 78 :=
  single_box (by decide) coeffpay5x167s16L221
private theorem coeffpay5x167s16L222 : Dual 16 167 5 4683 222 223 167 54832 24 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x167s16L222 : Against 16 167 5 4683 167 222 223 78 :=
  single_box (by decide) coeffpay5x167s16L222
private theorem coeffpay5x167s16L224 : Dual 16 167 5 4683 224 226 167 54832 32 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x167s16L224 : Against 16 167 5 4683 167 224 226 78 :=
  single_box (by decide) coeffpay5x167s16L224
private theorem coeffpay5x167s16L227 : Dual 16 167 5 4683 227 229 167 54832 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x167s16L227 : Against 16 167 5 4683 167 227 229 78 :=
  single_box (by decide) coeffpay5x167s16L227
private theorem pay5x167s16 : Done 16 39 5 167 167 78 :=
  through (d:=62) wBackBandB2 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i (glue_i pay5x167s16L171 pay5x167s16L190) (glue_i pay5x167s16L199 pay5x167s16L204)) (glue_i (glue_i pay5x167s16L208 pay5x167s16L210) (glue_i pay5x167s16L212 (glue_i pay5x167s16L213 pay5x167s16L214)))) (glue_i (glue_i (glue_i pay5x167s16L215 pay5x167s16L216) (glue_i pay5x167s16L217 (glue_i pay5x167s16L218 pay5x167s16L219))) (glue_i (glue_i pay5x167s16L220 pay5x167s16L221) (glue_i pay5x167s16L222 (glue_i pay5x167s16L224 pay5x167s16L227))))) (by decide)
private theorem pay5x168s16 : Done 16 18 5 168 170 78 :=
  under clock5_16 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem coeffpay5x168s19L172 : Dual 19 168 5 4683 172 191 169 66506 4 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x168s19L172 : Against 19 168 5 4683 169 172 191 78 :=
  single_box (by decide) coeffpay5x168s19L172
private theorem coeffpay5x168s19L192 : Dual 19 168 5 4683 192 201 169 66506 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x168s19L192 : Against 19 168 5 4683 169 192 201 78 :=
  single_box (by decide) coeffpay5x168s19L192
private theorem coeffpay5x168s19L202 : Dual 19 168 5 4683 202 207 169 66506 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x168s19L202 : Against 19 168 5 4683 169 202 207 78 :=
  single_box (by decide) coeffpay5x168s19L202
private theorem coeffpay5x168s19L208 : Dual 19 168 5 4683 208 210 169 66506 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x168s19L208 : Against 19 168 5 4683 169 208 210 78 :=
  single_box (by decide) coeffpay5x168s19L208
private theorem coeffpay5x168s19L211 : Dual 19 168 5 4683 211 212 169 66506 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x168s19L211 : Against 19 168 5 4683 169 211 212 78 :=
  single_box (by decide) coeffpay5x168s19L211
private theorem coeffpay5x168s19L213 : Dual 19 168 5 4683 213 214 169 66506 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x168s19L213 : Against 19 168 5 4683 169 213 214 78 :=
  single_box (by decide) coeffpay5x168s19L213
private theorem coeffpay5x168s19L215 : Dual 19 168 5 4683 215 215 169 66506 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x168s19L215 : Against 19 168 5 4683 169 215 215 78 :=
  single_box (by decide) coeffpay5x168s19L215
private theorem coeffpay5x168s19L216 : Dual 19 168 5 4683 216 216 169 66506 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x168s19L216 : Against 19 168 5 4683 169 216 216 78 :=
  single_box (by decide) coeffpay5x168s19L216
private theorem coeffpay5x168s19L217 : Dual 19 168 5 4683 217 217 169 66506 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x168s19L217 : Against 19 168 5 4683 169 217 217 78 :=
  single_box (by decide) coeffpay5x168s19L217
private theorem coeffpay5x168s19L218 : Dual 19 168 5 4683 218 218 169 66506 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x168s19L218 : Against 19 168 5 4683 169 218 218 78 :=
  single_box (by decide) coeffpay5x168s19L218
private theorem coeffpay5x168s19L219 : Dual 19 168 5 4683 219 219 169 66506 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x168s19L219 : Against 19 168 5 4683 169 219 219 78 :=
  single_box (by decide) coeffpay5x168s19L219
private theorem coeffpay5x168s19L220 : Dual 19 168 5 4683 220 220 169 66506 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x168s19L220 : Against 19 168 5 4683 169 220 220 78 :=
  single_box (by decide) coeffpay5x168s19L220
private theorem coeffpay5x168s19L221 : Dual 19 168 5 4683 221 221 169 66506 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x168s19L221 : Against 19 168 5 4683 169 221 221 78 :=
  single_box (by decide) coeffpay5x168s19L221
private theorem coeffpay5x168s19L222 : Dual 19 168 5 4683 222 222 169 66506 24 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x168s19L222 : Against 19 168 5 4683 169 222 222 78 :=
  single_box (by decide) coeffpay5x168s19L222
private theorem coeffpay5x168s19L223 : Dual 19 168 5 4683 223 224 169 66506 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x168s19L223 : Against 19 168 5 4683 169 223 224 78 :=
  single_box (by decide) coeffpay5x168s19L223
private theorem coeffpay5x168s19L225 : Dual 19 168 5 4683 225 227 169 66506 24 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x168s19L225 : Against 19 168 5 4683 169 225 227 78 :=
  single_box (by decide) coeffpay5x168s19L225
private theorem coeffpay5x168s19L228 : Dual 19 168 5 4683 228 231 169 66506 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x168s19L228 : Against 19 168 5 4683 169 228 231 78 :=
  single_box (by decide) coeffpay5x168s19L228
private theorem pay5x168s19 : Done 19 39 5 168 169 78 :=
  through (d:=62) wBackBandB2 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i (glue_i pay5x168s19L172 pay5x168s19L192) (glue_i pay5x168s19L202 pay5x168s19L208)) (glue_i (glue_i pay5x168s19L211 pay5x168s19L213) (glue_i pay5x168s19L215 pay5x168s19L216))) (glue_i (glue_i (glue_i pay5x168s19L217 pay5x168s19L218) (glue_i pay5x168s19L219 pay5x168s19L220)) (glue_i (glue_i pay5x168s19L221 pay5x168s19L222) (glue_i pay5x168s19L223 (glue_i pay5x168s19L225 pay5x168s19L228))))) (by decide)
private theorem coeffpay5x170s19L174 : Dual 19 170 5 4683 174 192 170 69283 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s19L174 : Against 19 170 5 4683 170 174 192 78 :=
  single_box (by decide) coeffpay5x170s19L174
private theorem coeffpay5x170s19L193 : Dual 19 170 5 4683 193 202 170 69283 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s19L193 : Against 19 170 5 4683 170 193 202 78 :=
  single_box (by decide) coeffpay5x170s19L193
private theorem coeffpay5x170s19L203 : Dual 19 170 5 4683 203 207 170 69283 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s19L203 : Against 19 170 5 4683 170 203 207 78 :=
  single_box (by decide) coeffpay5x170s19L203
private theorem coeffpay5x170s19L208 : Dual 19 170 5 4683 208 210 170 69283 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s19L208 : Against 19 170 5 4683 170 208 210 78 :=
  single_box (by decide) coeffpay5x170s19L208
private theorem coeffpay5x170s19L211 : Dual 19 170 5 4683 211 212 170 69283 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s19L211 : Against 19 170 5 4683 170 211 212 78 :=
  single_box (by decide) coeffpay5x170s19L211
private theorem coeffpay5x170s19L213 : Dual 19 170 5 4683 213 214 170 69283 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s19L213 : Against 19 170 5 4683 170 213 214 78 :=
  single_box (by decide) coeffpay5x170s19L213
private theorem coeffpay5x170s19L215 : Dual 19 170 5 4683 215 215 170 69283 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s19L215 : Against 19 170 5 4683 170 215 215 78 :=
  single_box (by decide) coeffpay5x170s19L215
private theorem coeffpay5x170s19L216 : Dual 19 170 5 4683 216 216 170 69283 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s19L216 : Against 19 170 5 4683 170 216 216 78 :=
  single_box (by decide) coeffpay5x170s19L216
private theorem coeffpay5x170s19L217 : Dual 19 170 5 4683 217 217 170 69283 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s19L217 : Against 19 170 5 4683 170 217 217 78 :=
  single_box (by decide) coeffpay5x170s19L217
private theorem coeffpay5x170s19L218 : Dual 19 170 5 4683 218 218 170 69283 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s19L218 : Against 19 170 5 4683 170 218 218 78 :=
  single_box (by decide) coeffpay5x170s19L218
private theorem coeffpay5x170s19L219 : Dual 19 170 5 4683 219 219 170 69283 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s19L219 : Against 19 170 5 4683 170 219 219 78 :=
  single_box (by decide) coeffpay5x170s19L219
private theorem coeffpay5x170s19L220 : Dual 19 170 5 4683 220 220 170 69283 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s19L220 : Against 19 170 5 4683 170 220 220 78 :=
  single_box (by decide) coeffpay5x170s19L220
private theorem coeffpay5x170s19L221 : Dual 19 170 5 4683 221 221 170 69283 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s19L221 : Against 19 170 5 4683 170 221 221 78 :=
  single_box (by decide) coeffpay5x170s19L221
private theorem coeffpay5x170s19L222 : Dual 19 170 5 4683 222 222 170 69283 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s19L222 : Against 19 170 5 4683 170 222 222 78 :=
  single_box (by decide) coeffpay5x170s19L222
private theorem coeffpay5x170s19L223 : Dual 19 170 5 4683 223 223 170 69283 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s19L223 : Against 19 170 5 4683 170 223 223 78 :=
  single_box (by decide) coeffpay5x170s19L223
private theorem coeffpay5x170s19L224 : Dual 19 170 5 4683 224 224 170 69283 24 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s19L224 : Against 19 170 5 4683 170 224 224 78 :=
  single_box (by decide) coeffpay5x170s19L224
private theorem coeffpay5x170s19L225 : Dual 19 170 5 4683 225 226 170 69283 24 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s19L225 : Against 19 170 5 4683 170 225 226 78 :=
  single_box (by decide) coeffpay5x170s19L225
private theorem coeffpay5x170s19L227 : Dual 19 170 5 4683 227 229 170 69283 32 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s19L227 : Against 19 170 5 4683 170 227 229 78 :=
  single_box (by decide) coeffpay5x170s19L227
private theorem coeffpay5x170s19L230 : Dual 19 170 5 4683 230 232 170 69283 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay5x170s19L230 : Against 19 170 5 4683 170 230 232 78 :=
  single_box (by decide) coeffpay5x170s19L230
private theorem pay5x170s19 : Done 19 39 5 170 170 78 :=
  through (d:=62) wBackBandB2 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i (glue_i pay5x170s19L174 pay5x170s19L193) (glue_i pay5x170s19L203 pay5x170s19L208)) (glue_i (glue_i pay5x170s19L211 pay5x170s19L213) (glue_i pay5x170s19L215 (glue_i pay5x170s19L216 pay5x170s19L217)))) (glue_i (glue_i (glue_i pay5x170s19L218 pay5x170s19L219) (glue_i pay5x170s19L220 (glue_i pay5x170s19L221 pay5x170s19L222))) (glue_i (glue_i pay5x170s19L223 pay5x170s19L224) (glue_i pay5x170s19L225 (glue_i pay5x170s19L227 pay5x170s19L230))))) (by decide)
private theorem pay5x171s16 : Done 16 39 5 171 180 78 :=
  under wBackBandB3 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem pay5x181s16 : Done 16 39 5 181 181 78 :=
  under wBackBandB4 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem coeffpay7x149s7L153 : Dual 7 149 7 4789 153 169 153 34716 4 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x149s7L153 : Against 7 149 7 4789 153 153 169 78 :=
  single_box (by decide) coeffpay7x149s7L153
private theorem coeffpay7x149s7L170 : Dual 7 149 7 4789 170 179 153 34716 4 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x149s7L170 : Against 7 149 7 4789 153 170 179 78 :=
  single_box (by decide) coeffpay7x149s7L170
private theorem coeffpay7x149s7L180 : Dual 7 149 7 4789 180 185 153 34716 4 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x149s7L180 : Against 7 149 7 4789 153 180 185 78 :=
  single_box (by decide) coeffpay7x149s7L180
private theorem coeffpay7x149s7L186 : Dual 7 149 7 4789 186 188 153 34716 4 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x149s7L186 : Against 7 149 7 4789 153 186 188 78 :=
  single_box (by decide) coeffpay7x149s7L186
private theorem coeffpay7x149s7L189 : Dual 7 149 7 4789 189 189 153 34716 3 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x149s7L189 : Against 7 149 7 4789 153 189 189 78 :=
  single_box (by decide) coeffpay7x149s7L189
private theorem pay7x149s7 : Done 7 39 7 149 153 78 :=
  through (d:=36) wBackIIb3 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x149s7L153 pay7x149s7L170) (glue_i pay7x149s7L180 (glue_i pay7x149s7L186 pay7x149s7L189))) (by decide)
private theorem coeffpay7x154s7L158 : Dual 7 154 7 4577 158 182 162 37868 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x154s7L158 : Against 7 154 7 4577 162 158 182 78 :=
  single_box (by decide) coeffpay7x154s7L158
private theorem coeffpay7x154s7L183 : Dual 7 154 7 4577 183 196 162 37868 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x154s7L183 : Against 7 154 7 4577 162 183 196 78 :=
  single_box (by decide) coeffpay7x154s7L183
private theorem coeffpay7x154s7L197 : Dual 7 154 7 4577 197 207 162 37868 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x154s7L197 : Against 7 154 7 4577 162 197 207 78 :=
  single_box (by decide) coeffpay7x154s7L197
private theorem coeffpay7x154s7L208 : Dual 7 154 7 4577 208 210 162 37868 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x154s7L208 : Against 7 154 7 4577 162 208 210 78 :=
  single_box (by decide) coeffpay7x154s7L208
private theorem pay7x154s7 : Done 7 23 7 154 162 78 :=
  through (d:=48) clock7_7 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x154s7L158 pay7x154s7L183) (glue_i pay7x154s7L197 pay7x154s7L208)) (by decide)
private theorem coeffpay7x154s24L158 : Dual 24 154 7 4789 158 184 160 107720 3 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x154s24L158 : Against 24 154 7 4789 160 158 184 78 :=
  single_box (by decide) coeffpay7x154s24L158
private theorem coeffpay7x154s24L185 : Dual 24 154 7 4789 185 198 160 107720 4 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x154s24L185 : Against 24 154 7 4789 160 185 198 78 :=
  single_box (by decide) coeffpay7x154s24L185
private theorem coeffpay7x154s24L199 : Dual 24 154 7 4789 199 206 160 107720 4 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x154s24L199 : Against 24 154 7 4789 160 199 206 78 :=
  single_box (by decide) coeffpay7x154s24L199
private theorem coeffpay7x154s24L207 : Dual 24 154 7 4789 207 210 160 107720 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x154s24L207 : Against 24 154 7 4789 160 207 210 78 :=
  single_box (by decide) coeffpay7x154s24L207
private theorem coeffpay7x154s24L211 : Dual 24 154 7 4789 211 213 160 107720 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x154s24L211 : Against 24 154 7 4789 160 211 213 78 :=
  single_box (by decide) coeffpay7x154s24L211
private theorem coeffpay7x154s24L214 : Dual 24 154 7 4789 214 215 160 107720 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x154s24L214 : Against 24 154 7 4789 160 214 215 78 :=
  single_box (by decide) coeffpay7x154s24L214
private theorem coeffpay7x154s24L216 : Dual 24 154 7 4789 216 216 160 107720 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x154s24L216 : Against 24 154 7 4789 160 216 216 78 :=
  single_box (by decide) coeffpay7x154s24L216
private theorem coeffpay7x154s24L217 : Dual 24 154 7 4789 217 217 160 107720 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x154s24L217 : Against 24 154 7 4789 160 217 217 78 :=
  single_box (by decide) coeffpay7x154s24L217
private theorem coeffpay7x154s24L218 : Dual 24 154 7 4789 218 218 160 107720 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x154s24L218 : Against 24 154 7 4789 160 218 218 78 :=
  single_box (by decide) coeffpay7x154s24L218
private theorem coeffpay7x154s24L219 : Dual 24 154 7 4789 219 219 160 107720 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x154s24L219 : Against 24 154 7 4789 160 219 219 78 :=
  single_box (by decide) coeffpay7x154s24L219
private theorem pay7x154s24 : Done 24 39 7 154 160 78 :=
  through (d:=59) wBackIIb3 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay7x154s24L158 pay7x154s24L185) (glue_i pay7x154s24L199 (glue_i pay7x154s24L207 pay7x154s24L211))) (glue_i (glue_i pay7x154s24L214 pay7x154s24L216) (glue_i pay7x154s24L217 (glue_i pay7x154s24L218 pay7x154s24L219)))) (by decide)
private theorem coeffpay7x161s24L165 : Dual 24 161 7 4789 165 189 161 124996 4 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x161s24L165 : Against 24 161 7 4789 161 165 189 78 :=
  single_box (by decide) coeffpay7x161s24L165
private theorem coeffpay7x161s24L190 : Dual 24 161 7 4789 190 202 161 124996 4 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x161s24L190 : Against 24 161 7 4789 161 190 202 78 :=
  single_box (by decide) coeffpay7x161s24L190
private theorem coeffpay7x161s24L203 : Dual 24 161 7 4789 203 209 161 124996 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x161s24L203 : Against 24 161 7 4789 161 203 209 78 :=
  single_box (by decide) coeffpay7x161s24L203
private theorem coeffpay7x161s24L210 : Dual 24 161 7 4789 210 213 161 124996 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x161s24L210 : Against 24 161 7 4789 161 210 213 78 :=
  single_box (by decide) coeffpay7x161s24L210
private theorem coeffpay7x161s24L214 : Dual 24 161 7 4789 214 216 161 124996 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x161s24L214 : Against 24 161 7 4789 161 214 216 78 :=
  single_box (by decide) coeffpay7x161s24L214
private theorem coeffpay7x161s24L217 : Dual 24 161 7 4789 217 218 161 124996 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x161s24L217 : Against 24 161 7 4789 161 217 218 78 :=
  single_box (by decide) coeffpay7x161s24L217
private theorem coeffpay7x161s24L219 : Dual 24 161 7 4789 219 220 161 124996 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x161s24L219 : Against 24 161 7 4789 161 219 220 78 :=
  single_box (by decide) coeffpay7x161s24L219
private theorem coeffpay7x161s24L221 : Dual 24 161 7 4789 221 221 161 124996 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x161s24L221 : Against 24 161 7 4789 161 221 221 78 :=
  single_box (by decide) coeffpay7x161s24L221
private theorem coeffpay7x161s24L222 : Dual 24 161 7 4789 222 222 161 124996 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x161s24L222 : Against 24 161 7 4789 161 222 222 78 :=
  single_box (by decide) coeffpay7x161s24L222
private theorem pay7x161s24 : Done 24 39 7 161 161 78 :=
  through (d:=61) wBackIIb3 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay7x161s24L165 pay7x161s24L190) (glue_i pay7x161s24L203 pay7x161s24L210)) (glue_i (glue_i pay7x161s24L214 pay7x161s24L217) (glue_i pay7x161s24L219 (glue_i pay7x161s24L221 pay7x161s24L222)))) (by decide)
private theorem coeffpay7x162s24L166 : Dual 24 162 7 4789 166 190 162 127691 3 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s24L166 : Against 24 162 7 4789 162 166 190 78 :=
  single_box (by decide) coeffpay7x162s24L166
private theorem coeffpay7x162s24L191 : Dual 24 162 7 4789 191 202 162 127691 4 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s24L191 : Against 24 162 7 4789 162 191 202 78 :=
  single_box (by decide) coeffpay7x162s24L191
private theorem coeffpay7x162s24L203 : Dual 24 162 7 4789 203 209 162 127691 4 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s24L203 : Against 24 162 7 4789 162 203 209 78 :=
  single_box (by decide) coeffpay7x162s24L203
private theorem coeffpay7x162s24L210 : Dual 24 162 7 4789 210 213 162 127691 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s24L210 : Against 24 162 7 4789 162 210 213 78 :=
  single_box (by decide) coeffpay7x162s24L210
private theorem coeffpay7x162s24L214 : Dual 24 162 7 4789 214 216 162 127691 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s24L214 : Against 24 162 7 4789 162 214 216 78 :=
  single_box (by decide) coeffpay7x162s24L214
private theorem coeffpay7x162s24L217 : Dual 24 162 7 4789 217 218 162 127691 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s24L217 : Against 24 162 7 4789 162 217 218 78 :=
  single_box (by decide) coeffpay7x162s24L217
private theorem coeffpay7x162s24L219 : Dual 24 162 7 4789 219 219 162 127691 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s24L219 : Against 24 162 7 4789 162 219 219 78 :=
  single_box (by decide) coeffpay7x162s24L219
private theorem coeffpay7x162s24L220 : Dual 24 162 7 4789 220 220 162 127691 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s24L220 : Against 24 162 7 4789 162 220 220 78 :=
  single_box (by decide) coeffpay7x162s24L220
private theorem coeffpay7x162s24L221 : Dual 24 162 7 4789 221 221 162 127691 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s24L221 : Against 24 162 7 4789 162 221 221 78 :=
  single_box (by decide) coeffpay7x162s24L221
private theorem coeffpay7x162s24L222 : Dual 24 162 7 4789 222 222 162 127691 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s24L222 : Against 24 162 7 4789 162 222 222 78 :=
  single_box (by decide) coeffpay7x162s24L222
private theorem coeffpay7x162s24L223 : Dual 24 162 7 4789 223 223 162 127691 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s24L223 : Against 24 162 7 4789 162 223 223 78 :=
  single_box (by decide) coeffpay7x162s24L223
private theorem coeffpay7x162s24L224 : Dual 24 162 7 4789 224 224 162 127691 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s24L224 : Against 24 162 7 4789 162 224 224 78 :=
  single_box (by decide) coeffpay7x162s24L224
private theorem coeffpay7x162s24L225 : Dual 24 162 7 4789 225 225 162 127691 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s24L225 : Against 24 162 7 4789 162 225 225 78 :=
  single_box (by decide) coeffpay7x162s24L225
private theorem coeffpay7x162s24L226 : Dual 24 162 7 4789 226 226 162 127691 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x162s24L226 : Against 24 162 7 4789 162 226 226 78 :=
  single_box (by decide) coeffpay7x162s24L226
private theorem pay7x162s24 : Done 24 39 7 162 162 78 :=
  through (d:=64) wBackIIb3 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay7x162s24L166 (glue_i pay7x162s24L191 pay7x162s24L203)) (glue_i (glue_i pay7x162s24L210 pay7x162s24L214) (glue_i pay7x162s24L217 pay7x162s24L219))) (glue_i (glue_i pay7x162s24L220 (glue_i pay7x162s24L221 pay7x162s24L222)) (glue_i (glue_i pay7x162s24L223 pay7x162s24L224) (glue_i pay7x162s24L225 pay7x162s24L226)))) (by decide)
private theorem coeffpay7x163s7L167 : Dual 7 163 7 4515 167 192 181 44326 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x163s7L167 : Against 7 163 7 4515 181 167 192 78 :=
  single_box (by decide) coeffpay7x163s7L167
private theorem coeffpay7x163s7L193 : Dual 7 163 7 4515 193 204 181 44326 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x163s7L193 : Against 7 163 7 4515 181 193 204 78 :=
  single_box (by decide) coeffpay7x163s7L193
private theorem coeffpay7x163s7L205 : Dual 7 163 7 4515 205 213 181 44326 24 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x163s7L205 : Against 7 163 7 4515 181 205 213 78 :=
  single_box (by decide) coeffpay7x163s7L205
private theorem coeffpay7x163s7L214 : Dual 7 163 7 4515 214 218 181 44326 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay7x163s7L214 : Against 7 163 7 4515 181 214 218 78 :=
  single_box (by decide) coeffpay7x163s7L214
private theorem pay7x163s7 : Done 7 39 7 163 181 78 :=
  through (d:=37) wBackIIb4 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay7x163s7L167 pay7x163s7L193) (glue_i pay7x163s7L205 pay7x163s7L214)) (by decide)
private theorem coeffpay10x149s0L153 : Dual 0 149 10 4588 153 173 165 32725 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x149s0L153 : Against 0 149 10 4588 165 153 173 78 :=
  single_box (by decide) coeffpay10x149s0L153
private theorem coeffpay10x149s0L174 : Dual 0 149 10 4588 174 185 165 32725 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x149s0L174 : Against 0 149 10 4588 165 174 185 78 :=
  single_box (by decide) coeffpay10x149s0L174
private theorem coeffpay10x149s0L186 : Dual 0 149 10 4588 186 192 165 32725 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x149s0L186 : Against 0 149 10 4588 165 186 192 78 :=
  single_box (by decide) coeffpay10x149s0L186
private theorem coeffpay10x149s0L193 : Dual 0 149 10 4588 193 196 165 32725 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x149s0L193 : Against 0 149 10 4588 165 193 196 78 :=
  single_box (by decide) coeffpay10x149s0L193
private theorem coeffpay10x149s0L197 : Dual 0 149 10 4588 197 200 165 32725 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x149s0L197 : Against 0 149 10 4588 165 197 200 78 :=
  single_box (by decide) coeffpay10x149s0L197
private theorem coeffpay10x149s0L201 : Dual 0 149 10 4588 201 203 165 32725 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x149s0L201 : Against 0 149 10 4588 165 201 203 78 :=
  single_box (by decide) coeffpay10x149s0L201
private theorem coeffpay10x149s0L204 : Dual 0 149 10 4588 204 206 165 32725 24 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x149s0L204 : Against 0 149 10 4588 165 204 206 78 :=
  single_box (by decide) coeffpay10x149s0L204
private theorem coeffpay10x149s0L207 : Dual 0 149 10 4588 207 210 165 32725 32 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x149s0L207 : Against 0 149 10 4588 165 207 210 78 :=
  single_box (by decide) coeffpay10x149s0L207
private theorem coeffpay10x149s0L211 : Dual 0 149 10 4588 211 214 165 32725 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x149s0L211 : Against 0 149 10 4588 165 211 214 78 :=
  single_box (by decide) coeffpay10x149s0L211
private theorem pay10x149s0 : Done 0 11 10 149 165 78 :=
  through (d:=49) wBackIII2 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay10x149s0L153 pay10x149s0L174) (glue_i pay10x149s0L186 pay10x149s0L193)) (glue_i (glue_i pay10x149s0L197 pay10x149s0L201) (glue_i pay10x149s0L204 (glue_i pay10x149s0L207 pay10x149s0L211)))) (by decide)
private theorem pay10x166s0 : Done 0 11 10 166 180 78 :=
  under wBackIII3 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem pay10x181s0 : Done 0 11 10 181 181 78 :=
  under wBackIII4 (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem coeffpay10x149s12L153 : Dual 12 149 10 4880 153 172 154 73721 3 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x149s12L153 : Against 12 149 10 4880 154 153 172 78 :=
  single_box (by decide) coeffpay10x149s12L153
private theorem coeffpay10x149s12L173 : Dual 12 149 10 4880 173 183 154 73721 3 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x149s12L173 : Against 12 149 10 4880 154 173 183 78 :=
  single_box (by decide) coeffpay10x149s12L173
private theorem coeffpay10x149s12L184 : Dual 12 149 10 4880 184 189 154 73721 3 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x149s12L184 : Against 12 149 10 4880 154 184 189 78 :=
  single_box (by decide) coeffpay10x149s12L184
private theorem coeffpay10x149s12L190 : Dual 12 149 10 4880 190 192 154 73721 4 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x149s12L190 : Against 12 149 10 4880 154 190 192 78 :=
  single_box (by decide) coeffpay10x149s12L190
private theorem coeffpay10x149s12L193 : Dual 12 149 10 4880 193 194 154 73721 3 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x149s12L193 : Against 12 149 10 4880 154 193 194 78 :=
  single_box (by decide) coeffpay10x149s12L193
private theorem pay10x149s12 : Done 12 39 10 149 154 78 :=
  through (d:=40) wBackIIIb1 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x149s12L153 pay10x149s12L173) (glue_i pay10x149s12L184 (glue_i pay10x149s12L190 pay10x149s12L193))) (by decide)
private theorem coeffpay10x155s12L159 : Dual 12 155 10 4576 159 187 170 82292 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x155s12L159 : Against 12 155 10 4576 170 159 187 78 :=
  single_box (by decide) coeffpay10x155s12L159
private theorem coeffpay10x155s12L188 : Dual 12 155 10 4576 188 202 170 82292 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x155s12L188 : Against 12 155 10 4576 170 188 202 78 :=
  single_box (by decide) coeffpay10x155s12L188
private theorem coeffpay10x155s12L203 : Dual 12 155 10 4576 203 212 170 82292 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x155s12L203 : Against 12 155 10 4576 170 203 212 78 :=
  single_box (by decide) coeffpay10x155s12L203
private theorem coeffpay10x155s12L213 : Dual 12 155 10 4576 213 217 170 82292 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x155s12L213 : Against 12 155 10 4576 170 213 217 78 :=
  single_box (by decide) coeffpay10x155s12L213
private theorem pay10x155s12 : Done 12 25 10 155 170 78 :=
  through (d:=47) clock10_12 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i pay10x155s12L159 pay10x155s12L188) (glue_i pay10x155s12L203 pay10x155s12L213)) (by decide)
private theorem coeffpay10x155s26L159 : Dual 26 155 10 4709 159 191 170 220013 3 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x155s26L159 : Against 26 155 10 4709 170 159 191 78 :=
  single_box (by decide) coeffpay10x155s26L159
private theorem coeffpay10x155s26L192 : Dual 26 155 10 4709 192 207 170 220013 4 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x155s26L192 : Against 26 155 10 4709 170 192 207 78 :=
  single_box (by decide) coeffpay10x155s26L192
private theorem coeffpay10x155s26L208 : Dual 26 155 10 4709 208 215 170 220013 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x155s26L208 : Against 26 155 10 4709 170 208 215 78 :=
  single_box (by decide) coeffpay10x155s26L208
private theorem coeffpay10x155s26L216 : Dual 26 155 10 4709 216 220 170 220013 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x155s26L216 : Against 26 155 10 4709 170 216 220 78 :=
  single_box (by decide) coeffpay10x155s26L216
private theorem coeffpay10x155s26L221 : Dual 26 155 10 4709 221 224 170 220013 12 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x155s26L221 : Against 26 155 10 4709 170 221 224 78 :=
  single_box (by decide) coeffpay10x155s26L221
private theorem coeffpay10x155s26L225 : Dual 26 155 10 4709 225 228 170 220013 16 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x155s26L225 : Against 26 155 10 4709 170 225 228 78 :=
  single_box (by decide) coeffpay10x155s26L225
private theorem coeffpay10x155s26L229 : Dual 26 155 10 4709 229 233 170 220013 24 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x155s26L229 : Against 26 155 10 4709 170 229 233 78 :=
  single_box (by decide) coeffpay10x155s26L229
private theorem coeffpay10x155s26L234 : Dual 26 155 10 4709 234 235 170 220013 8 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x155s26L234 : Against 26 155 10 4709 170 234 235 78 :=
  single_box (by decide) coeffpay10x155s26L234
private theorem pay10x155s26 : Done 26 39 10 155 170 78 :=
  through (d:=65) clock10_26 (by decide) (by decide) (by decide) (by decide)
    (glue_i (glue_i (glue_i pay10x155s26L159 pay10x155s26L192) (glue_i pay10x155s26L208 pay10x155s26L216)) (glue_i (glue_i pay10x155s26L221 pay10x155s26L225) (glue_i pay10x155s26L229 pay10x155s26L234))) (by decide)
private theorem coeffpay10x171s12L175 : Dual 12 171 10 4457 175 205 181 110728 6 78 := BW.Fee.dual_of (by decide +kernel)
private theorem pay10x171s12L175 : Against 12 171 10 4457 181 175 205 78 :=
  single_box (by decide) coeffpay10x171s12L175
private theorem pay10x171s12 : Done 12 39 10 171 181 78 :=
  through (d:=24) wBackIIIb2 (by decide) (by decide) (by decide) (by decide)
    pay10x171s12L175 (by decide)
private theorem proved5x0 : Done 0 4 5 149 181 78 :=
  (glue_j pay5x149s0 (glue_j pay5x166s0 pay5x181s0))
private theorem proved5x5 : Done 5 6 5 149 179 78 :=
  (glue_j pay5x149s5 (glue_j pay5x159s5 pay5x174s5))
private theorem proved5x7 : Done 7 15 5 149 178 78 :=
  (glue_j pay5x149s7 (glue_j pay5x163s7 pay5x167s7))
private theorem proved5x16 : Done 16 39 5 149 181 78 :=
  (glue_j pay5x149s16 (glue_j pay5x163s16 (glue_j pay5x167s16 (glue_j (glue_s pay5x168s16 (glue_j pay5x168s19 pay5x170s19)) (glue_j pay5x171s16 pay5x181s16)))))
private theorem proved7x0 : Done 0 39 7 149 181 78 :=
  (glue_s (glue_j pay7x149s0 (glue_j pay7x160s0 pay7x175s0)) (glue_j pay7x149s7 (glue_j (glue_s pay7x154s7 (glue_j pay7x154s24 (glue_j pay7x161s24 pay7x162s24))) pay7x163s7)))
private theorem proved10x0 : Done 0 39 10 149 181 78 :=
  (glue_s (glue_j pay10x149s0 (glue_j pay10x166s0 pay10x181s0)) (glue_j pay10x149s12 (glue_j (glue_s pay10x155s12 pay10x155s26) pay10x171s12)))
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

theorem below78 (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : s < 40)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 78 := by
  by_contra! hk
  obtain ⟨hJ,he,ha,_⟩ := row_edges hp (by omega) hr hn
  specialize hJ hs
  have hi := (early_limits hp hr hs (by omega) hn).2.2.1
  have hj : 149 ≤ j := by
    by_contra! hj
    have hu := (Rows60.exact_price hn.gate (by omega)).1
    have := Nat.mul_le_mul (show j+1 ≤ 149 by omega) (show j+1 ≤ 149 by omega)
    omega
  cases hr with
  | short _ =>
    have hc : Necessary p false s i j k ((width 5:ℝ)/40) (span s 5)
        ((5:ℝ)/40) (shift 5) (pad 5) y w := by
      norm_num [width,span,shift,pad] at hn ⊢
      exact hn
    by_cases h4 : s ≤ 4
    · exact proved5x0 hp (by omega) (by omega) hj (by omega) hi hk hc
    by_cases h6 : s ≤ 6
    · exact proved5x5 hp (by omega) (by omega) hj (by omega) hi hk hc
    by_cases h15 : s ≤ 15
    · exact proved5x7 hp (by omega) (by omega) hj (by omega) hi hk hc
    exact proved5x16 hp (by omega) (by omega) hj (by omega) hi hk hc
  | medium _ =>
    have hc : Necessary p false s i j k ((width 7:ℝ)/40) (span s 7)
        ((7:ℝ)/40) (shift 7) (pad 7) y w := by
      norm_num [width,span,shift,pad] at hn ⊢
      exact hn
    exact proved7x0 hp (by omega) (by omega) hj (by omega) hi hk hc
  | long _ =>
    have hc : Necessary p false s i j k ((width 10:ℝ)/40) (span s 10)
        ((10:ℝ)/40) (shift 10) (pad 10) y w := by
      norm_num [width,span,shift,pad] at hn ⊢
      exact hn
    exact proved10x0 hp (by omega) (by omega) hj (by omega) hi hk hc
  | middle _ _ => omega
  | late _ => omega
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
