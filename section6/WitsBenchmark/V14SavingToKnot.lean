/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingTangentCost
public import WitsBenchmark.V14SavingBudget
public import WitsBenchmark.V14SavingHardSummary
public import WitsBenchmark.V14SavingPureCheck15
public import WitsBenchmark.V14SavingPurePolyData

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
namespace Acc

def ValidCharges : Prop :=
  (∀ i < 28, rightWeights i) ∧ (∀ j < 66, costs j) ∧
  (∀ i < 28, ∀ j : Fin 66, chargeTest i j) ∧ (∀ n < 11963, 0 < B n)

def ValidTaxes : Prop := ∀ j < 66, Taxed (102+j/3) (22+j%3) (curve j)

theorem knot_test (hp : p.σ=5) (checks : ValidCharges) (tax : ValidTaxes)
    (n : ℕ) (hn : n < 11963) : KnotCap p n := by
  obtain ⟨hw,hc,hm,hp'⟩ := checks
  obtain ⟨_,_,_,_,hd,hd',hv,hv',_⟩ := (checked11963 n hn).1
  obtain ⟨_,_,_,_,_,hl,hu,_⟩ := through11963 n hn
  let i := bucket (row n)-8
  let j := (D (row n)-102)*3+(V (row n)-22)
  have hi : i < 28 := by unfold i;omega
  have hj : j < 66 := by unfold j;omega
  have hdj : 102+j/3 = D (row n) := by unfold j;omega
  have hvj : 22+j%3 = V (row n) := by unfold j;omega
  have hbi : location (160+5*i) = base n := by
    unfold base location i
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hl]
    push_cast
    ring
  have hrij : reserve (66*i+j) = B n := by
    unfold B
    congr 1
    unfold i j
    omega
  have hp₀ : paidUp (160+5*i) (22+j%3) (reserve (66*i+j)) (WL i) (WR i) (curve j) :=
    (hm i hi ⟨j,hj⟩).resolve_left (by change reserve (66*i+j) ≠ 0;rw [hrij];exact (hp' n hn).ne')
  have hl₀ := budget_sum hp (by omega) (by omega) (hw i hi) (hc j hj) hp₀
  have hh := hc j hj
  unfold costs at hh
  rw [hbi,hvj,hrij] at hl₀
  have ht := tax j hj
  rw [hdj,hvj] at hh ht
  obtain ⟨C,h₁,h₂⟩ := natural_curve ht
  refine ⟨fun a => (C a:ℤ),smooth (curve j),?_,?_,hl₀⟩
  · intro a ha
    rw [Int.cast_natCast]
    exact h₂ a ha
  intro a ha
  refine max_le ?_ (far_price hh ha)
  unfold smooth
  have he := certifyMax hh ha h₁
  rw [show (10:ℝ)^9=1000000000 by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast he

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
