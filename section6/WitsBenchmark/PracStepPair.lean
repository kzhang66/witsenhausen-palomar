/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRound

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

theorem knot_integer (x y t : ℝ) :
    ⌊x+t⌋-⌊y+t⌋ = ⌊x-y⌋ ∨ ⌊x+t⌋-⌊y+t⌋ = ⌊x-y⌋+1 := by
  have hk : ⌊x-y⌋-1 < ⌊x+t⌋-⌊y+t⌋ := by
    have h : (⌊x-y⌋:ℝ)-1 < (⌊x+t⌋:ℝ)-⌊y+t⌋ := by
      linarith only [Int.floor_le (x-y),Int.lt_floor_add_one (x+t),Int.floor_le (y+t)]
    exact_mod_cast h
  have hm : ⌊x+t⌋-⌊y+t⌋ < ⌊x-y⌋+2 := by
    have h : (⌊x+t⌋:ℝ)-⌊y+t⌋ < (⌊x-y⌋:ℝ)+2 := by
      linarith only [Int.floor_le (x+t),Int.lt_floor_add_one (y+t),Int.lt_floor_add_one (x-y)]
    exact_mod_cast h
  omega

theorem wave_distance (x y : ℝ) :
    (∫ t, (wave x t-wave y t)^2 ∂uniform) = charge (x-y) := by
  have hv : (fun t => (wave x t-wave y t)^2) =
      (fun t => (1-2*Int.fract (x-y))*(err x t-err y t)+charge (x-y)) := by
    ext t
    rw [wave_err,wave_err]
    unfold err knot charge Int.fract
    rcases knot_integer x y t with h|h
    · have he : (⌊x+t⌋:ℝ)-⌊y+t⌋=⌊x-y⌋ := by exact_mod_cast h
      rw [show (⌊x+t⌋:ℝ)=⌊x-y⌋+⌊y+t⌋ by linarith];ring
    have he : (⌊x+t⌋:ℝ)-⌊y+t⌋=⌊x-y⌋+1 := by exact_mod_cast h
    rw [show (⌊x+t⌋:ℝ)=⌊x-y⌋+1+⌊y+t⌋ by linarith];ring
  have h1 := err_mean x
  have h2 := err_mean y
  erw [hv,integral_add ((h1.1.sub h2.1).const_mul _) (integrable_const _),
    integral_const_mul,integral_sub h1.1 h2.1,h1.2,h2.2,integral_const,probReal_univ]
  simp

theorem wave_area (x : ℝ) : (∫ t, wave x t^2 ∂uniform) = 1/12 := by
  rw [uniform,← integral_Icc_eq_integral_Ico,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact Wide.one_period x

theorem wave_bound (x t : ℝ) : |wave x t| ≤ 1/2 := by
  unfold wave
  rw [abs_le]
  constructor <;> linarith only [Int.fract_nonneg (x+t),Int.fract_lt_one (x+t)]

end Wits.Gaussian.Local.Sites
