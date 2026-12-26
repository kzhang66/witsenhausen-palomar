/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracWayPoint

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

def shortRight (x : ℝ) := 0.2 * min 4.55 (x-25)
def meanPart (y x : ℝ) := shortRight x*exp (shortRight x*y)
def lastPart (y : ℝ) := (y+0.607)*exp (y^2/2)
def beforePart (y : ℝ) := exp (-0.46*y-0.46^2/2)
def signEnvelope (c y x : ℝ) :=
  (Ioi 25).indicator (meanPart y) x +
  (Ici 29.55).indicator (fun _ => lastPart y) x -
  (Ioc 22.5 25).indicator (fun _ => c*beforePart y) x

theorem mean_part_pos (y : ℝ) (hx : 25 < x) : 0 ≤ meanPart y x := by
  have : 0 ≤ shortRight x := by
    apply mul_nonneg (by norm_num) (le_min (by norm_num) (by linarith))
  exact mul_nonneg this (Real.exp_pos _).le

theorem sign_envelope (hy : 0 ≤ y) (hc : 0 ≤ c) :
    (∀ x ≤ 25, signEnvelope c y x ≤ 0) ∧ (∀ x > 25, 0 ≤ signEnvelope c y x) := by
  constructor
  · intro x hx
    rw [signEnvelope,indicator_of_notMem (show x ∉ Ioi 25 from not_lt.mpr hx),
      indicator_of_notMem (show x ∉ Ici 29.55 from not_le.mpr (show x < (29.55:ℝ) by linarith only [hx])),zero_add]
    exact sub_nonpos.mpr (indicator_nonneg (fun _ _ => mul_nonneg hc (Real.exp_pos _).le) _)
  intro x hx
  rw [signEnvelope,indicator_of_mem (show x ∈ Ioi 25 from hx),
    indicator_of_notMem (show x ∉ Ioc 22.5 25 from fun h => not_lt.mpr h.2 hx),sub_zero]
  exact add_nonneg (mean_part_pos _ hx) (indicator_nonneg (fun _ _ =>
    mul_nonneg (by linarith only [hy]) (Real.exp_pos _).le) _)

structure FarSignals (T : ℝ → ℝ) (a : ℝ) : Prop where
  before : ∀ s, s ≤ 0 → T (a+s) ≤ a
  inside : ∀ s ∈ Ioc (-2.5:ℝ) 0, -0.46 ≤ T (a+s)-a
  after : ∀ s ∈ Ioo (0:ℝ) 4.55, T (a+s)-a ≤ 0.2*s

theorem score_envelope (ht : FarSignals T a) (hy : 0 ≤ y) (hc : 0 ≤ c) (x : ℝ) :
    heightScore c y (T (a-25+x)-a) ≤ signEnvelope c y x := by
  rw [show a-25+x=a+(x-25) by ring,signEnvelope]
  rcases le_or_gt x 25 with hx|hx
  · have hu := sub_nonpos.mpr (ht.before (x-25) (by linarith))
    rw [indicator_of_notMem (show x ∉ Ioi 25 from not_lt.mpr hx),
      indicator_of_notMem (show x ∉ Ici 29.55 from not_le.mpr (show x < (29.55:ℝ) by linarith only [hx])),zero_add,zero_sub]
    by_cases h : x ∈ Ioc (22.5:ℝ) 25
    · rw [indicator_of_mem h]
      exact left_inside hy hc ⟨ht.inside _ ⟨by linarith only [h.1],by linarith⟩,hu⟩
    rw [indicator_of_notMem h,neg_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hu,hc]) (Real.exp_pos _).le
  rw [indicator_of_mem (show x ∈ Ioi 25 from hx),
    indicator_of_notMem (show x ∉ Ioc 22.5 25 from fun h => not_lt.mpr h.2 hx),sub_zero]
  rcases le_or_gt 29.55 x with hu|hu
  · rw [indicator_of_mem (show x ∈ Ici 29.55 from hu)]
    exact (right_unbounded hy hc _).trans (le_add_of_nonneg_left (mean_part_pos _ hx))
  rw [indicator_of_notMem (show x ∉ Ici 29.55 from not_le.mpr hu),add_zero,meanPart,shortRight,
    min_eq_right (by linarith)]
  exact right_inside hy hc (ht.after _ ⟨by linarith,by linarith⟩)
    (by linarith only [hx])

end Wits.Gaussian.Local.Low
