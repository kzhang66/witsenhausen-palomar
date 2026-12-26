/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingRateProof
public import WitsBenchmark.V14SavingMeasureUpper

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

def Enforced (m k j : ℕ) :=
   let index := (m-53)*14+(j-18)
   let priceIndex := ((m-53)*3+(k-22))*14+(j-18)
   ∃ H W : ℕ → ℝ,
    (∀ i < 2000, ∀ z ∈ Ioc (node i) (node (i+1)), φ 0 z ≤ H i) ∧
    (∀ i < 2000, WCell ((m:ℝ)/10) (((k:ℝ)+1)/100) (asDyadic (weight index)) ((j:ℝ)/40) i (W i)) ∧
    upperMass H W+1/10^6*((j:ℝ)/40) ≤ asDyadic (fine priceIndex)

theorem enforce {m k start l p c j : ℕ} {F : ℕ → ℕ × ℕ} (hf : GoodPick m k start F)
    (ht : Priced m l p j c F)
    (check : 0 < m ∧ 0 < l ∧ start ≤ c ∧ c ≤ 2000 ∧ j ≤ 40 ∧
      weight ((m-53)*14+(j-18)) = l ∧ fine (((m-53)*3+(k-22))*14+(j-18)) = p) :
    Enforced m k j := by
  obtain ⟨hm,hl,hs,hc,hj,hw,hp⟩ := check
  unfold Enforced
  dsimp only
  rw [hw,hp]
  refine ⟨fun i => readQ (bellNode i),fun i => readQ (rate m l j c F i),
    fun i _ _ h => node_major i h,?_,mass_pay ht⟩
  intro i hi
  rcases lt_or_ge i c with h|h
  · exact short_fee ht.1 hc hj h
  exact long_fee hf hm hl hs hj hi h

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
