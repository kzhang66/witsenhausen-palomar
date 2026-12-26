/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP52Windows

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near GateCount
open Calc.BackProof.EarlyWindow
set_option maxHeartbeats 22000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {s i j k a A b x h t M N : ℕ} {m L β ξ c y w : ℝ}

theorem bill_gate (hp : p.σ=5) (hd : j ≤ i)
    (hb : Calc.Quick.Bill s b j M N t)
    (hn : Necessary p false s i j k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40)
        (shift b) (pad b) y w) :
    625*(400*k + (i-j)*(i-j)) < t*t := by
  have hc := price hp hb hn
  apply lt_of_not_ge
  intro hx
  have he := Nat.cast_le (α:=ℝ) |>.mpr hx
  push_cast at he
  have hd' : ((i-j:ℕ):ℝ)/40 ≤ max (max (floorD i j) (-floorD i j-0.025)) 0 := by
    apply le_max_of_le_left
    apply le_max_of_le_left
    rw [Nat.cast_sub hd]
    unfold floorD node
    linarith
  have hu : 0.04*(Calc.pt t)^2 ≤ minPrice i j k := by
    unfold minPrice
    apply le_max_of_le_right
    have hg := pow_le_pow_left₀ (by positivity) hd' 2
    unfold floorV minEffort Calc.pt
    linarith only [he,hg]
  linarith only [hu,hc,hn.nonneg]

theorem window_gate (hp : p.σ=5) (hd : j ≤ i)
    (hn : Necessary p false s i j k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40)
        (shift b) (pad b) y w)
    (hw : Calc.BackProof.Window a A b x h t) (hs : a ≤ s) (hS : s ≤ A)
    (hj : x ≤ j) (hJ : j ≤ h) :
    625*(400*k + (i-j)*(i-j)) < t*t := by
  obtain ⟨_,_,hb⟩ := hw s hs hS j hj hJ
  exact bill_gate hp hd hb hn


private theorem edge5 (hp : p.σ=5) (hd : j ≤ i) (hs : s < 40)
    (hj : 171 ≤ j) (hJ : j ≤ 181) (he : s = 5 ∨ s = 6 → j ≤ 179)
    (ha : 7 ≤ s → s ≤ 15 → j ≤ 178)
    (hn : Necessary p false s i j k ((width 5:ℝ)/40) (span s 5) ((5:ℝ)/40)
        (shift 5) (pad 5) y w) :
    400*k + (i-j)*(i-j) < 33241 := by
  by_cases hwBackBase3 : s ≤ 4 ∧ j ≤ 180
  · have := window_gate hp hd hn wBackBase3 (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases hwBackBase4 : s ≤ 4 ∧ j ≤ 181
  · have := window_gate hp hd hn wBackBase4 (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases hwBackNext6 : s ≤ 6 ∧ j ≤ 173
  · have := window_gate hp hd hn wBackNext6 (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases hwBackNext7 : s ≤ 6 ∧ j ≤ 179
  · have := window_gate hp hd hn wBackNext7 (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases hwBackBandA6 : s ≤ 15 ∧ j ≤ 178
  · have := window_gate hp hd hn wBackBandA6 (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases hwBackBandB3 : s ≤ 39 ∧ j ≤ 180
  · have := window_gate hp hd hn wBackBandB3 (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases hwBackBandB4 : s ≤ 39 ∧ j ≤ 181
  · have := window_gate hp hd hn wBackBandB4 (by omega) (by omega) (by omega) (by omega)
    omega
  omega

private theorem edge7 (hp : p.σ=5) (hd : j ≤ i) (hs : s < 40)
    (hj : 171 ≤ j) (hJ : j ≤ 181) (_he : s = 5 ∨ s = 6 → j ≤ 179)
    (_ha : 7 ≤ s → s ≤ 15 → j ≤ 178)
    (hn : Necessary p false s i j k ((width 7:ℝ)/40) (span s 7) ((7:ℝ)/40)
        (shift 7) (pad 7) y w) :
    400*k + (i-j)*(i-j) < 33241 := by
  by_cases hwBackII4 : s ≤ 6 ∧ j ≤ 174
  · have := window_gate hp hd hn wBackII4 (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases hwBackII5 : s ≤ 6 ∧ j ≤ 181
  · have := window_gate hp hd hn wBackII5 (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases hwBackIIb4 : s ≤ 39 ∧ j ≤ 181
  · have := window_gate hp hd hn wBackIIb4 (by omega) (by omega) (by omega) (by omega)
    omega
  omega

private theorem edge10 (hp : p.σ=5) (hd : j ≤ i) (hs : s < 40)
    (hj : 171 ≤ j) (hJ : j ≤ 181) (_he : s = 5 ∨ s = 6 → j ≤ 179)
    (_ha : 7 ≤ s → s ≤ 15 → j ≤ 178)
    (hn : Necessary p false s i j k ((width 10:ℝ)/40) (span s 10) ((10:ℝ)/40)
        (shift 10) (pad 10) y w) :
    400*k + (i-j)*(i-j) < 33241 := by
  by_cases hwBackIII3 : s ≤ 11 ∧ j ≤ 180
  · have := window_gate hp hd hn wBackIII3 (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases hwBackIII4 : s ≤ 11 ∧ j ≤ 181
  · have := window_gate hp hd hn wBackIII4 (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases hwBackIIIb2 : s ≤ 39 ∧ j ≤ 181
  · have := window_gate hp hd hn wBackIIIb2 (by omega) (by omega) (by omega) (by omega)
    omega
  omega

theorem early_price (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : s < 40)
    (hn : Necessary p false s i j k m L β ξ c y w) :
    400*k + (i-j)*(i-j) < 38041 ∧ k ≤ 95 ∧
    (171 ≤ j → 400*k + (i-j)*(i-j) < 33241 ∧ k ≤ 83) := by
  have hd := (universal_rows hp (by omega) hr hn).le
  obtain ⟨hJ,he,ha,_⟩ := row_edges hp (by omega) hr hn
  have h1 : 171 ≤ j → 400*k + (i-j)*(i-j) < 33241 := by
    intro hj
    cases hr with
    | short h =>
      apply edge5 hp hd hs hj (hJ hs) he ha
      norm_num [width,span,shift,pad] at hn ⊢
      exact hn
    | medium h =>
      apply edge7 hp hd hs hj (hJ hs) he ha
      norm_num [width,span,shift,pad] at hn ⊢
      exact hn
    | long h =>
      apply edge10 hp hd hs hj (hJ hs) he ha
      norm_num [width,span,shift,pad] at hn ⊢
      exact hn

    | middle _ _ => omega
    | late _ => omega
  have h2 : 400*k + (i-j)*(i-j) < 38041 := by
    rcases lt_or_ge j 171 with hj|hj
    · have hu := (Rows60.exact_price hn.gate hd).1
      have hh := Nat.mul_le_mul (show j+1 ≤ 171 by omega) (show j+1 ≤ 171 by omega)
      omega
    · specialize h1 hj
      omega
  exact ⟨h2,by omega,fun h => ⟨h1 h,by have := h1 h;omega⟩⟩
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
