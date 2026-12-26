/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterPhase12

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Twelve

def envelope (i : Cell) : ℝ := if i = 0 then 0.196 else 0.155
def localPoly (x : ℝ) (i : Cell) (z : ℝ) :=
  trial (Arc.cells i) x (2*(z-Arc.location i.castSucc x)/
    (Arc.location i.succ x-Arc.location i.castSucc x)-1)

theorem radius_le : ∀ i, radius i ≤ 430 := by decide +kernel
theorem terminal_fixed : ∀ i : Cell, (i = 0 ∨ i = 11) →
    radius i.castSucc = 0 ∧ radius i.succ = 0 := by decide +kernel

theorem lengths : ∀ i : Cell, 0 < short i+radius i.castSucc+radius i.succ ∧
    (¬ (i = 0 ∨ i = 11) → 6090 < short i+radius i.castSucc+radius i.succ) := by
  decide +kernel

theorem nominal {x : ℝ} (ht : |x| ≤ phaseA.value) (i : Cell) :
    0 < Arc.location i.succ x - Arc.location i.castSucc x ∧
    (¬ (i = 0 ∨ i = 11) → 6.09 < Arc.location i.succ x - Arc.location i.castSucc x) := by
  have h := lower12 ht (widths i).1
  have hn := (Int.cast_lt (R:=ℝ)).mpr (lengths i).1
  unfold Arc.location
  push_cast at h hn
  refine ⟨by linarith only [h,hn],?_⟩
  intro h'
  have hh := (Int.cast_lt (R:=ℝ)).mpr ((lengths i).2 h')
  push_cast at hh
  linarith only [h,hh]

theorem moved_le {x : ℝ} {c : Cut → ℝ} (hc : Moved c x) (i : Cut) :
    |c i-Arc.location i x| ≤ 0.43 := by
  have hn := (Int.cast_le (R:=ℝ)).mpr (radius_le i)
  push_cast at hn
  exact (hc.2.2 i).trans (by unfold coord;linarith only [hn])

theorem radius_fit {θ z : ℝ} (hθ : 0 ≤ θ) (he : θ ≤ 3.356)
    {c : Cut → ℝ} (hc : Moved c (2*θ/3.29462462351828166-1))
    {i : Cell} (hz : z ∈ Ioc (c i.castSucc) (c i.succ)) :
    |localPoly (2*θ/3.29462462351828166-1) i z - Arc.value i (2*θ/3.29462462351828166-1)| <
      envelope i := by
  apply Arc.deviation i hθ he
  let x := 2*θ/3.29462462351828166-1
  have hi := nominal (phase_ellipse hθ he) i
  have h₀ : 0 < Arc.location i.succ x - Arc.location i.castSucc x := hi.1
  change |2*(z-Arc.location i.castSucc x)/(Arc.location i.succ x-Arc.location i.castSucc x)-1| ≤ _
  rw [show 2*(z-Arc.location i.castSucc x)/(Arc.location i.succ x-Arc.location i.castSucc x)-1 =
      (2*z-Arc.location i.succ x-Arc.location i.castSucc x)/
      (Arc.location i.succ x-Arc.location i.castSucc x) by field_simp;ring]
  unfold Arc.axis
  split
  · next hi' =>
    have fixed (j : Cut) (h : radius j = 0) : c j = Arc.location j x := by
      have hh := hc.2.2 j
      rw [coord,h,Int.cast_zero,zero_div] at hh
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)
    rw [fixed _ (terminal_fixed i hi').1,fixed _ (terminal_fixed i hi').2] at hz
    rw [abs_div,abs_of_pos h₀,div_le_iff₀ h₀,show endA.value = 1 by norm_num [endA,Axis.value],
      one_mul,abs_le]
    constructor <;> linarith only [hz.1,hz.2]
  · next hi' =>
    have hm (j : Cut) : |c j-Arc.location j x| ≤ 0.43 := moved_le hc j
    exact cell12 (hi.2 hi') (by linarith only [hz.1,(abs_le.mp (hm i.castSucc)).1])
      (by linarith only [hz.2,(abs_le.mp (hm i.succ)).2])

end Rows.Twelve

end Wits.Gaussian.V14.Outer
