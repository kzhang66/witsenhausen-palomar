/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterImprovements13
public import WitsBenchmark.V14OuterIncident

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

def TailGap (p : Parameters) (s r d : ℝ) := 7.40 < d ∧ (280000 ≤ Q p s / Q p r - 1 → 7.80 < d)

theorem odds_tail (p : Parameters) {s r : ℝ} (hr : s ≤ r) :
    p.source.real (Ioc s r) / Q p r = Q p s / Q p r - 1 := by
  rw [←Ioi_diff_Ioi,measureReal_diff (Ioi_subset_Ioi hr) measurableSet_Ioi]
  change (Q p s - Q p r) / Q p r = _
  rw [sub_div,div_self (Q_pos p r).ne']

theorem left_tail (hp : p.σ = 5) (hc : Cuts c) {d : ℝ}
    (ht : TailGap p (-c 2) (-c 1) d) :
    7.40 ≤ d ∧ (7.80 ≤ d ∨ weights (laws p c) 1 / weights (laws p c) 0 ≤ 280100) := by
  refine ⟨ht.1.le,?_⟩
  by_cases hb : 280000 ≤ Q p (-c 2)/Q p (-c 1)-1
  · exact Or.inl (ht.2 hb).le
  right
  refine (left_improved hp hc ?_).le
  have hh : 3 < c 2 - c 1 := cell_length hc 1
  have hl : c 1 ≤ c 2 := by linarith
  change (cellLaw p (c 1) (c 2)).real univ / _ < _
  rw [left_mass hp hl,odds_tail p (neg_le_neg hl)]
  exact lt_of_not_ge hb

theorem right_tail (hp : p.σ = 5) (hc : Cuts c) {d : ℝ} (ht : TailGap p (c 11) (c 12) d) :
    7.40 ≤ d ∧ (7.80 ≤ d ∨ weights (laws p c) 11 / weights (laws p c) 12 ≤ 280100) := by
  refine ⟨ht.1.le,?_⟩
  by_cases hb : 280000 ≤ Q p (c 11)/Q p (c 12)-1
  · exact Or.inl (ht.2 hb).le
  right
  have hh : 3 < c 12 - c 11 := cell_length hc 11
  have hl : c 11 ≤ c 12 := by linarith
  have he : weights (laws p c) 11 = p.source.real (Ioc (c 11) (c 12)) := by
    change (cellLaw p (c 11) (c 12)).real univ = _
    simp [cellLaw,Measure.real]
  refine (right_improved hp hc ?_).le
  rw [he,odds_tail p hl]
  exact lt_of_not_ge hb

theorem second_coordinates (hc : Cuts c) :
    -c 2 ∈ Icc (31.47:ℝ) 32.47 ∧ c 11 ∈ Icc (31.47:ℝ) 32.47 := by
  have hl := hc 2
  have hr := hc 11
  rw [show bottom 2 = -32470 by decide,show top 2 = -31470 by decide] at hl
  rw [show bottom 11 = 31470 by decide,show top 11 = 32470 by decide] at hr
  norm_num [coord] at hl hr
  constructor <;> constructor <;> linarith

theorem final_coordinates (hc : Cuts c) :
    -c 1 ∈ Icc (39.76:ℝ) 40.99 ∧ c 12 ∈ Icc (39.76:ℝ) 40.99 := by
  have hl := hc 1
  have hr := hc 12
  rw [show bottom 1 = -40990 by decide,show top 1 = -39760 by decide] at hl
  rw [show bottom 12 = 39760 by decide,show top 12 = 40990 by decide] at hr
  norm_num [coord] at hl hr
  constructor <;> constructor <;> linarith

end Rows.Thirteen

end Wits.Gaussian.V14.Outer
