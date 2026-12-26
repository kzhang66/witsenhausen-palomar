/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterE22Alignment

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Align
variable {θ : ℝ}

theorem movement (hθ : |θ-phase| ≤ 0.00026) (j : Fin 14) (i : Fin 13) :
    |Local13.location j (Local13.argument θ)-Local13.location j (Local13.argument phase)| ≤
        1.34*|θ-phase| ∧
      |Local13.value i (Local13.argument θ)-Local13.value i (Local13.argument phase)| ≤
        1.39*|θ-phase| ∧
      |Wide13.location j (Wide13.argument θ)-Wide13.location j (Wide13.argument phase)| ≤
        1.34*|θ-phase| ∧
      |Wide13.value i (Wide13.argument θ)-Wide13.value i (Wide13.argument phase)| ≤
        1.39*|θ-phase| := by
  have h₀ : phase ∈ Icc (phase-0.003) (phase+0.003) := ⟨by linarith,by linarith⟩
  have h₁ : θ ∈ Icc (phase-0.003) (phase+0.003) :=
    ⟨by linarith only [(abs_le.mp hθ).1],by linarith only [(abs_le.mp hθ).2]⟩
  have he (x : ℝ) (hx : x ∈ Icc (phase-0.003) (phase+0.003)) : |x-phase| ≤ 0.003 :=
    abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hl := drift h₀ h₁ (curve_diff (Local13.cuts j) Local13.rate)
    (curve_diff (Local13.constant i) Local13.rate) (curve_diff (Local13.constant i) Local13.rate)
    (fun x hx => Local13.cut_speed (he x hx) j) (fun x hx => Local13.value_speed (he x hx) i)
    (fun x hx => Local13.value_speed (he x hx) i)
  have hw := drift h₀ h₁ (curve_diff (Wide13.cuts j) Wide13.rate)
    (curve_diff (Wide13.constant i) Wide13.rate) (curve_diff (Wide13.constant i) Wide13.rate)
    (fun x hx => Wide13.cut_speed ((he x hx).trans (by norm_num)) j)
    (fun x hx => Wide13.value_speed ((he x hx).trans (by norm_num)) i)
    (fun x hx => Wide13.value_speed ((he x hx).trans (by norm_num)) i)
  exact ⟨hl.1,hl.2.1,hw.1,hw.2.1⟩

theorem change_family (hθ : |θ-phase| ≤ 0.00026) (j : Fin 14) (i : Fin 13) :
    |Local13.location j (Local13.argument θ)-Wide13.location j (Wide13.argument θ)| < 0.00070 ∧
    |Local13.value i (Local13.argument θ)-Wide13.value i (Wide13.argument θ)| < 0.001 := by
  obtain ⟨a,b,c,d⟩ := movement hθ j i
  rw [cuts,abs_sub_comm] at c
  rw [values,abs_sub_comm] at d
  exact ⟨(abs_sub_le _ _ _).trans_lt (lt_of_le_of_lt (add_le_add a c) (by linarith only [hθ])),
    (abs_sub_le _ _ _).trans_lt (lt_of_le_of_lt (add_le_add b d) (by linarith only [hθ]))⟩

theorem sixth_move (hθ : |θ-phase| ≤ 0.00026) (alt : Bool) :
    |nominal alt θ-40.37166311| < 0.00035 := by
  have h : |nominal alt θ-nominal alt phase| ≤ 1.34*|θ-phase| := by
    cases alt
    · change |-Local13.location 1 (Local13.argument θ)- -Local13.location 1 (Local13.argument phase)| ≤ _
      rw [neg_sub_neg,abs_sub_comm]
      exact (movement hθ 1 0).1
    exact (movement hθ 12 0).1
  exact (abs_sub_le _ _ _).trans_lt
    (lt_of_le_of_lt (add_le_add h (sixth alt).le) (by linarith only [hθ]))

theorem local_radius (hθ : |θ-phase| ≤ 0.00026) (alt : Bool)
    {c : ℝ} (hc : c ∈ Icc (39.93:ℝ) 40.81) : |c-nominal alt θ| < 0.45 := by
  obtain ⟨hl,hr⟩ := abs_lt.mp (sixth_move hθ alt)
  apply abs_lt.mpr
  constructor <;> linarith only [hc.1,hc.2,hl,hr]
end Debit.Align

end Wits.Gaussian.V14.Outer
