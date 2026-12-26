/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracIntervalChoice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites

structure Facing where
  z : ℝ
  g : ℝ
  m : ℝ
  n : ℝ
  P : ℝ → ℕ
  Q : ℝ → ℕ
  low : 4.6 ≤ g
  high : g < 8
  small : ∀ t ∈ Ico (0:ℝ) 1, (P t:ℝ)/10^11 ≤ m
  other : ∀ t ∈ Ico (0:ℝ) 1, (Q t:ℝ)/10^11 ≤ n

def Facing.dist (E : Facing) (t : ℝ) := move (E.z+E.g) t - move E.z t
def Facing.index (E : Facing) (t : ℝ) := pickGap (lowerGap E.g) (E.dist t)
def Facing.fee (E : Facing) (t : ℝ) :=
  if E.index t < 200 then due (E.index t) (E.P t) (E.Q t) else 0
def Facing.ceiling (E : Facing) := envelope E.m E.n E.g E.z
def Facing.physical (E : Facing) (h : ℝ → ℝ) :=
  E.m*rightPart h E.z+E.n*leftPart h (E.z+E.g)

theorem Facing.correct (E : Facing) (t : ℝ) :
    E.dist t = gap (E.index t) ∧ 88 ≤ E.index t ∧ E.index t ≤ 200 := by
  obtain ⟨h1,h2,h3⟩ := gap_number E.low E.high
  have hx := rounded_step E.z t h3
  change E.dist t = _ ∨ E.dist t = _ at hx
  unfold index
  rcases hx with h|h
  · rw [h,lookup_at (Or.inl rfl)]
    exact ⟨rfl,h1,by omega⟩
  rw [h,lookup_at (Or.inr rfl)]
  exact ⟨rfl,by omega,h2⟩

theorem Facing.below (E : Facing) (ht : t ∈ Ico (0:ℝ) 1) : E.fee t ≤ E.ceiling t := by
  rw [fee]
  split
  · exact round_cap E.low E.high (E.correct t).1 (E.small t ht) (E.other t ht)
  exact div_nonneg (Nat.cast_nonneg _) (by norm_num : (0:ℝ) ≤ 10^11)

theorem Facing.integral (E : Facing) (hc : Continuous h) (hD : 0 ≤ D)
    (hh : ∀ y, |h y| ≤ 2*|y|+D) :
    Integrable E.ceiling uniform ∧ (∫ t, E.ceiling t ∂uniform) ≤ E.physical h := by
  have ht : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl,one_pos⟩
  have hm := le_trans (by positivity) (E.small 0 ht)
  have hn := le_trans (by positivity) (E.other 0 ht)
  obtain ⟨h1,h2,h3⟩ := gap_number E.low E.high
  exact ⟨(gap_test E.z E.g (capPrice _ E.m E.n)).1,cap_expected h1 h2 h3 hm hn hc hD hh E.z E.low⟩

end Wits.Gaussian.Local.Table
