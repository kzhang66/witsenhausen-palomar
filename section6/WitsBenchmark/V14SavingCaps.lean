/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingRowLower
public import WitsBenchmark.V14SavingPayment

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price

open Central
def jump (n : ℕ) := (gap (row n):ℝ)/10
def base (n : ℕ) := (12000+500*(bucket (row n):ℝ))/2000
def right (n : ℕ) := ((R (row n):ℝ)+250)/2000
def dlo (n : ℕ) := (D (row n):ℝ)/40
def dhi (n : ℕ) := ((D (row n):ℝ)+1)/40
def vlo (n : ℕ) := (V (row n):ℝ)/100
def vhi (n : ℕ) := ((V (row n):ℝ)+1)/100
def testAt (n : ℕ) := (choice n:ℝ)/40

def TraceCap (n : ℕ) :=
  ∃ H W : ℕ → ℝ,
    (∀ i < 2000, ∀ z ∈ Ioc (node i) (node (i+1)), φ 0 z ≤ H i) ∧
    (∀ i < 2000, WCell (jump n) (vhi n) (asDyadic (L n)) (testAt n) i (W i)) ∧
    upperMass H W+1/10^6*testAt n ≤ asDyadic (P n)

def MeanCap (p : Parameters) (n : ℕ) :=
  asDyadic (M n) ≤ 25*dens p (right n)/Geo.tail p (right n)-right n

def KnotCap (p : Parameters) (n : ℕ) :=
  ∃ (C : ℕ → ℤ) (U : ℕ → ℝ),
    (∀ j < 800, ∃ t > 0, (C j:ℝ)/10^9 ≤ savedLower (vhi n) (dlo n) t j) ∧
    (∀ i ≤ 320, max ((winningScore C i:ℝ)/10^9) (far (vhi n) (dlo n) (knot i)) ≤ U i) ∧
    Aupper p (base n) (vhi n) U ≤ asDyadic (B n)

theorem charges (n : ℕ) (h : Sound n) (h₁ : TraceCap n) (h₂ : MeanCap p n) (h₃ : KnotCap p n) :
    ∃ (C : ℕ → ℤ) (U H W : ℕ → ℝ),
      (∀ j < 800, ∃ t > 0, (C j:ℝ)/10^9 ≤ savedLower (vhi n) (dlo n) t j) ∧
      (∀ i ≤ 320, max ((winningScore C i:ℝ)/10^9) (far (vhi n) (dlo n) (knot i)) ≤ U i) ∧
      (∀ i < 2000, ∀ z ∈ Ioc (node i) (node (i+1)), φ 0 z ≤ H i) ∧
      (∀ i < 2000, WCell (jump n) (vhi n) (asDyadic (L n)) (testAt n) i (W i)) ∧
      0.0012439 < (1-asDyadic (L n))*vlo n-(upperMass H W+1/10^6*testAt n)-
        0.08*testAt n*(dhi n-(25*dens p (right n)/Geo.tail p (right n)-right n))-
        0.04*(testAt n)^2-Aupper p (base n) (vhi n) U := by
  obtain ⟨H,W,hH,hW,hP⟩ := h₁
  obtain ⟨C,U,hC,hU,hB⟩ := h₃
  refine ⟨C,U,H,W,hC,hU,hH,hW,?_⟩
  have hv := (final_operands n h).1.trans_le (final_operands n h).2
  change 0.0012439 < (1-asDyadic (L n))*vlo n-asDyadic (P n)-
    0.08*testAt n*(dhi n-asDyadic (M n))-0.04*(testAt n)^2-asDyadic (B n) at hv
  have hn : 0 ≤ testAt n := by unfold testAt; positivity
  unfold MeanCap at h₂
  linarith only [hv,hP,hB,mul_le_mul_of_nonneg_left h₂ hn]

end Hard.Price
end Wits.Gaussian.V14.Saving
