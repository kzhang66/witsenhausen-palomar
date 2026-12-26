/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingWCell
public import WitsBenchmark.V14SavingWTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

def node (i : ℕ) : ℝ := -5+(i:ℝ)/200
def Wsum (g l t : ℝ) (P U : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range 2000, (1/200:ℝ)*(P i*bill (U i) g l (ratio t (node (i+1))) t)

theorem span (i : ℕ) : node i ≤ node (i+1) ∧ node (i+1)-node i = 1/200 := by
  unfold node
  push_cast
  constructor <;> linarith

theorem sum_payment (hm : Antitone f) (hf : ∀ z, 0 < f z) (hg : 3.5 ≤ g)
    (ht : 0.025 ≤ t) (ht' : t ≤ 1) (hl : 1/16 < l)
    (h₀ : exp (-2.74*t) < l) (hl₁ : l ≤ 1)
    (hb : f 5 ≤ 10.4*3.01*exp (-3.5*5.8)) (P U : ℕ → ℝ)
    (hP : ∀ i < 2000, ∀ z ∈ Ioc (node i) (node (i+1)), φ 0 z ≤ P i)
    (hU : ∀ i < 2000, f (node i) ≤ U i) :
    (∫ z, φ 0 z * charge f g l t z) < Wsum g l t P U + 1/10^6*t := by
  have ht₀ : 0 < t := by linarith
  have hg₀ : 0 < g := by linarith
  have hl₀ : 0 < l := by linarith
  apply lt_of_lt_of_le (W_tail hm hf hg ht ht' hl h₀ hl₁ hb)
  refine add_le_add ?_ le_rfl
  have hi := charge_int hf hm ht₀ hl₀ hg₀
  have hh : ∀ i < 2000, IntervalIntegrable (fun z => φ 0 z * charge f g l t z)
      volume (node i) (node (i+1)) := fun _ _ => hi.intervalIntegrable
  have he := intervalIntegral.sum_integral_adjacent_intervals hh
  rw [show node 0 = -5 by norm_num [node],show node 2000 = 5 by norm_num [node],
    intervalIntegral.integral_of_le (by norm_num)] at he
  rw [← he,Wsum]
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.mem_range.mp hi
  simpa only [(span i).2] using interval_payment hf hm ht₀ hg₀ hl₀ (span i).1 (hP i h) (hU i h)

end Wits.Gaussian.V14.Saving
