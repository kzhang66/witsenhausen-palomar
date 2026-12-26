/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterNominalStart

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Local13
variable {θ c : ℝ}

theorem tight_range (alt : Bool) (ht : |θ-phase| ≤ 1.76e-7) :
    nominal alt θ ∈ Ioo (40.3716:ℝ) 40.3718 := by
  have he : |argument θ| ≤ (1:ℕ)/(10000:ℝ) := by
    change |(θ-phase)/0.004| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.004),div_le_iff₀ (by norm_num)]
    norm_num
    linarith only [ht]
  have hh {C : List ℤ} {m : ℤ} (h : lower phaseB 1 m C = true) :
      (m:ℝ)/10000 < curve C (argument θ) :=
    lower_curve (by decide) (by norm_num [phaseB,Axis.value])
      (he.trans (by norm_num [phaseB,Axis.value])) he h
  cases alt
  · have h₁ := hh (C:=minus [] (cuts 1)) (m:=403716) (by decide +kernel)
    have h₂ := hh (C:=cuts 1) (m:=-403718) (by decide +kernel)
    rw [curve_minus,show curve [] (argument θ) = 0 from rfl] at h₁
    change -curve (cuts 1) (argument θ) ∈ _
    norm_num at h₁ h₂
    constructor <;> linarith only [h₁,h₂]
  have h₁ := hh (C:=cuts 12) (m:=403716) (by decide +kernel)
  have h₂ := hh (C:=minus [] (cuts 12)) (m:=-403718) (by decide +kernel)
  rw [curve_minus,show curve [] (argument θ) = 0 from rfl] at h₂
  change curve (cuts 12) (argument θ) ∈ _
  norm_num at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

theorem cut_first (alt : Bool) (ht : |θ-phase| ≤ 1.76e-7)
    (hc : |c-nominal alt θ| ≤ 0.00965) : c ∈ Ioo (40.36:ℝ) 40.382 := by
  have hh := tight_range alt ht
  constructor <;> linarith only [hh.1,hh.2,(abs_le.mp hc).1,(abs_le.mp hc).2]

theorem cut_second (alt : Bool) (ht : |θ-phase| ≤ 3.45e-8)
    (hc : |c-nominal alt θ| ≤ 0.00189) : c ∈ Ioo (40.369:ℝ) 40.382 := by
  have hh := tight_range alt (ht.trans (by norm_num))
  constructor <;> linarith only [hh.1,hh.2,(abs_le.mp hc).1,(abs_le.mp hc).2]
end Debit

end Wits.Gaussian.V14.Outer
