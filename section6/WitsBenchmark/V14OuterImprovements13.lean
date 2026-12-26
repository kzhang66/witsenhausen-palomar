/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterFold13
public import WitsBenchmark.V14OuterTail
public import WitsBenchmark.V14OuterTranslate

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Thirteen
variable {P : Cell → Polynomial} {t : ℝ} {a c : Cut → ℝ}
    {p : Parameters} {l h : Cell → ℝ} {T : ℝ → ℝ}

theorem two_synthetic (hf : Family P t a) (hc : Moved c a)
    (hterm : h 0 ≤ centers P t 0 ∧ centers P t 12 ≤ l 12)
    (hpen : c 2-4.57 ≤ l 1 ∧ h 11 ≤ c 11+4.57) :
    7.80 < l 1-h 0 ∧ 7.80 < l 12-h 11 := by
  have hl := hc.2.2 2
  have hr := hc.2.2 11
  rw [coord,show displacement 2 = 350 by decide] at hl
  rw [coord,show displacement 11 = 350 by decide] at hr
  push_cast at hl hr
  constructor
  · linarith only [(abs_le.mp hl).1,hterm.1,hpen.1,hf.synthetic.1]
  · linarith only [(abs_le.mp hr).2,hterm.2,hpen.2,hf.synthetic.2]

theorem left_mass (hp : p.σ = 5) {u v : ℝ} (hu : u ≤ v) :
    (cellLaw p u v).real univ = p.source.real (Ioc (-v) (-u)) := by
  have hh := congrArg (massUnit p * ·) (balance_reflect u v).symm
  dsimp only [balance] at hh
  rw [cell_mass hp hu,hh,← cell_mass hp (neg_le_neg hu)]
  simp [cellLaw,Measure.real]

theorem left_improved (hp : p.σ = 5) (hc : Cuts c)
    (hb : weights (laws p c) 1 / Q p (-c 1) < 280000) :
    weights (laws p c) 1 / weights (laws p c) 0 < 280100 := by
  have hl : -40.99 ≤ c 1 := by
    have h := (hc 1).1
    rw [coord,show bottom 1 = -40990 by decide] at h
    push_cast at h
    linarith
  have h₀ : c 0 = -49.4 := by
    apply le_antisymm
    · apply (hc 0).2.trans;rw [coord,show top 0 = -49400 by decide];norm_num
    · apply le_trans _ (hc 0).1;rw [coord,show bottom 0 = -49400 by decide];norm_num
  have he : weights (laws p c) 0 = p.source.real (Ioc (-c 1) 49.4) := by
    change (cellLaw p (c 0) (c 1)).real univ = _
    rw [left_mass hp (by linarith only [hl,h₀]),h₀,neg_neg]
  rw [he]
  exact improved_ratio hp (by linarith only [hl]) hb

theorem right_improved (hp : p.σ = 5) (hc : Cuts c)
    (hb : weights (laws p c) 11 / Q p (c 12) < 280000) :
    weights (laws p c) 11 / weights (laws p c) 12 < 280100 := by
  have hr : c 12 ≤ 40.99 := by
    have h := (hc 12).2
    rw [coord,show top 12 = 40990 by decide] at h
    push_cast at h
    linarith
  have h₁ : c 13 = 49.4 := by
    apply le_antisymm
    · apply (hc 13).2.trans;rw [coord,show top 13 = 49400 by decide];norm_num
    · apply le_trans _ (hc 13).1;rw [coord,show bottom 13 = 49400 by decide];norm_num
  have he : weights (laws p c) 12 = p.source.real (Ioc (c 12) 49.4) := by
    change (cellLaw p (c 12) (c 13)).real univ = _
    simp [cellLaw,h₁,Measure.real]
  rw [he]
  exact improved_ratio hp hr hb

end Rows.Thirteen

end Wits.Gaussian.V14.Outer
