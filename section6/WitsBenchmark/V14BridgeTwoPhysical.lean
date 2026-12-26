/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeTwoPass
public import WitsBenchmark.V14BridgePhysicalRays

@[expose] public section

/- Joining the central variation estimate and the actual tail integrals.
   Everything here is on the original Gaussian law. No symmetry restriction.
   The two group-price certificates and the central estimate are explicit
   inputs. The third exterior pass is not needed for the printed theorem. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.TwoPass
open Reference Fine Allocation
set_option maxHeartbeats 2300000
set_option maxRecDepth 4500

def D : Set ℝ := Icc (-49.4) 49.4
theorem mass_D : classical.source D ≠ 0 := by
  intro h
  have e := gaussianReal_absolutelyContinuous' 0 classical.Vpos h
  simp [D,Real.volume_Icc] at e
  norm_num at e

theorem classical_two_sides {T : ℝ → ℝ} {j t V W : ℝ}
    (ha : Admissible classical.source T (classical.fit T))
    (ho : classical.cost T (classical.fit T) = classical.optimum)
    (hi : ReferenceInterval benchmark) (hr : benchmark-j < 4.32112013e-23)
    (hc : j+sharp t V W ≤ inside classical D T)
    (hp : size V W ≤ 4.276e-11 → twoSides classical D T 2.1503250588e-23)
    (hq : size V W ≤ 3.263e-12 → twoSides classical D T 2.1557988283e-23) :
    4.32e-55 ≤ benchmark-classical.optimum ∧ benchmark-classical.optimum < 9.8006734e-26 ∧
    FineInterval classical.optimum ∧ |t| < 9.685e-10 ∧ size V W ≤ 2.344e-12 := by
  have h₀ := (discard ha mass_D measurableSet_Icc).trans_eq ho
  have he (b : ℝ) (h : twoSides classical D T b) :
      2*b ≤ classical.optimum-inside classical D T := by
    rw [←ho]
    exact physical ha mass_D measurableSet_Icc h
  obtain ⟨hu,ht,hv⟩ := close (sub_pos.mp eq_6_4_left).le hc hr h₀
    (fun h => he _ (hp h)) (fun h => he _ (hq h))
  exact ⟨TailPair.eq_6_4_left_explicit,hu,fine_cost hi eq_6_4_left (by linarith only [hu]),ht,hv⟩

end Wits.Gaussian.V14.TwoPass
