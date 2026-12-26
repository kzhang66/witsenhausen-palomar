/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP56Primal
public import WitsBenchmark.V14CP53Boxes

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Gain Gain.Rows60Rapid.FirstGrid
open Gain.Rows60Rapid (radius)
set_option maxHeartbeats 3500000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {s b j i k l u A B z t n e : ℕ} {y w : ℝ} {H : Early.Band}

/-- An allowance shared by every signal index on the same row. -/
def Room (s b j A B z e : ℕ) : Prop :=
  Mass s b j z ∧ Admissible s b j A B ∧ Calc.Rebate.Below (offer s b j A B) (Calc.g e)
instance (s b j A B z e : ℕ) : Decidable (Room s b j A B z e) := by
  unfold Room;infer_instance

def Test (s b j i z e t n : ℕ) (H : Early.Band) : Prop :=
  Calc.Rebate.Cert (radius s j+275) (radius s j+275+(Rows60Rapid.width i j+25)) t n ∧
  Beats (radius s j) (Rows60Rapid.width i j) n H (debit b i j z) (Calc.g e)
instance (s b j i z e t n : ℕ) (H : Early.Band) : Decidable (Test s b j i z e t n H) := by
  unfold Test;infer_instance

def Clear (s b j l u K : ℕ) : Prop :=
  ∀ {p : Parameters} {i k : ℕ} {y w : ℝ}, p.σ=5 → l ≤ i → i ≤ u → k < K →
    Necessary p false s i j k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40)
      (shift b) (pad b) y w → False

private theorem four_bounds {K N U X Y Z E P : ℝ}
    (h₁ : K + 0.04*(N + (U - X - Y)) - Z ≤ y)
    (h₂ : 25*(y+w) ≤ E) (h₃ : P - (K+0.01) ≤ w)
    (h₄ : E + X + Y + 25*Z + 0.25 < N + U + 25*P) : False := by
  linarith only [h₁,h₂,h₃,h₄]

theorem tested (hp : p.σ=5) (hj : 101 ≤ j) (hd : j+2 ≤ i)
    (hq : Early.Rows40Advanced.Raised H) (hQ : 2000 ≤ H.Q) (h₀ : H.L ≤ i-j) (hk : k < H.K)
    (hr : Room s b j A B z e) (ht : Test s b j i z e t n H)
    (hn : Necessary p false s i j k ((width b:ℝ)/40) (span s b)
      ((b:ℝ)/40) (shift b) (pad b) y w) : False := by
  obtain ⟨hm,ha,he⟩ := hr
  obtain ⟨hc,hc'⟩ := ht
  have hv := rebate_bound hp hn hq hQ h₀ hd hk (by unfold radius;omega : 0 < radius s j) le_rfl hc
  exact four_bounds hv ((allowance hp ha hn).trans (Calc.Rebate.values he))
    (pressure hp hj hm hn) (beats hc')

theorem band (hj : 101 ≤ j) (hl : j+2 ≤ l) (hq : Early.Rows40Advanced.Raised H)
    (hQ : 2000 ≤ H.Q) (h₀ : H.L+j ≤ l) (hr : Room s b j A B z e)
    (h : ∀ i, l ≤ i → i ≤ u → ∃ t n, Test s b j i z e t n H) :
    Clear s b j l u H.K := by
  intro p i k y w hp hi hu hk hn
  obtain ⟨_,_,ht⟩ := h i hi hu
  exact tested hp hj (hl.trans hi) hq hQ (by omega) hk hr ht hn

private theorem first_split {a b : ℕ} (hk : 27 ≤ b)
    (hg : 700 ≤ 5*a-(101+1)) (hu : 400*b+(a-101)*(a-101) < 16804) :
    (161 ≤ a ∧ a ≤ 170 ∧ b < 34) ∨ (171 ≤ a ∧ a ≤ 178 ∧ b < 30) := by
  rcases le_or_gt a 170 with h|h
  · have hl := Nat.mul_le_mul (show 60 ≤ a-101 by omega) (show 60 ≤ a-101 by omega)
    left
    omega
  have hl := Nat.mul_le_mul (show 70 ≤ a-101 by omega) (show 70 ≤ a-101 by omega)
  by_cases he : a ≤ 178
  · right
    omega
  have hm := Nat.mul_le_mul (show 78 ≤ a-101 by omega) (show 78 ≤ a-101 by omega)
  omega

theorem first_band (hs : s ≤ 4) (hp : p.σ=5) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101)
    (h₁ : Clear s b 101 161 170 34) (h₂ : Clear s b 101 171 178 30)
    (hn : Necessary p false s i 101 k ((width b:ℝ)/40) (span s b) ((b:ℝ)/40)
      (shift b) (pad b) y w) : False := by
  unfold spanGap at hg
  have hu := dual_bound hs (le_refl 101) (by omega) hn
  rw [show topRisk 4 + (101+1)*(101+1) = 16804 by decide] at hu
  rcases first_split hk hg hu with ⟨hl,hu',hk'⟩|⟨hl,hu',hk'⟩
  · exact h₁ hp hl hu' hk' hn
  exact h₂ hp hl hu' hk' hn
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Primal
