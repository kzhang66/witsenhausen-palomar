/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeSplitTotals
public import WitsBenchmark.V14BridgeTwoPhysical

@[expose] public section

/- Each side may use a different bin. This is a reduction to checks on
   the observation integrals and source cells, not a proof that the integer
   rows are valid quadratures for the Gaussian optimization problem. -/
open MeasureTheory Set
noncomputable section
namespace Wits.Gaussian.V14.TwoPass
open Reference Allocation SplitTotals Fine
set_option maxHeartbeats 1800000

def represented (a : List ℕ) (z : ℝ) := ∃ x ∈ a, (x:ℝ)/10^43 ≤ z

def comparisons (T : ℝ → ℝ) (a : List ℕ) : Prop :=
  ∃ (r : Ray classical.source (classical.k^2) T (innerObs classical D T) (innerFit classical D T) (Ioi 0))
    (s : Ray classical.source (classical.k^2) T (innerObs classical D T) (innerFit classical D T) (Ioi 0)ᶜ),
    Disjoint r.states s.states ∧ r.states ∪ s.states ⊆ Dᶜ ∧
    represented a r.sum ∧ represented a s.sum

theorem price_from_bins {T : ℝ → ℝ} {a : List ℕ} {b : ℕ}
    (hc : comparisons T a) (hb : ∀ {x}, x ∈ a → b*10^10 ≤ x) :
    twoSides classical D T ((b:ℝ)/10^33) := by
  obtain ⟨r,s,hd,hs,hr,ht⟩ := hc
  have h {z : ℝ} (ha : represented a z) : (b:ℝ)/10^33 ≤ z := by
    obtain ⟨x,hx,he⟩ := ha
    have h₀ : (b:ℝ)*10^10 ≤ x := by exact_mod_cast hb hx
    exact le_trans (by linarith only [h₀] : (b:ℝ)/10^33 ≤ (x:ℝ)/10^43) he
  exact ⟨r,s,hd,hs,h hr,h ht⟩

theorem by_two_rows {T : ℝ → ℝ} {j t V W : ℝ}
    (ha : Admissible classical.source T (classical.fit T))
    (ho : classical.cost T (classical.fit T) = classical.optimum)
    (hi : ReferenceInterval benchmark) (hr : benchmark-j < 4.32112013e-23)
    (hc : j+sharp t V W ≤ inside classical D T)
    (hp : size V W ≤ 4.276e-11 → comparisons T row1)
    (hq : size V W ≤ 3.263e-12 → comparisons T row2) :
    4.32e-55 ≤ benchmark-classical.optimum ∧ benchmark-classical.optimum < 9.8006734e-26 ∧
    FineInterval classical.optimum ∧ |t| < 9.685e-10 ∧ size V W ≤ 2.344e-12 := by
  apply classical_two_sides ha ho hi hr hc
  · intro hs
    rw [show (2.1503250588e-23:ℝ) = (↑(21503250588:ℕ):ℝ)/10^33 by norm_num]
    exact price_from_bins (hp hs) bound1
  · intro hs
    rw [show (2.1557988283e-23:ℝ) = (↑(21557988283:ℕ):ℝ)/10^33 by norm_num]
    exact price_from_bins (hq hs) bound2

end Wits.Gaussian.V14.TwoPass
