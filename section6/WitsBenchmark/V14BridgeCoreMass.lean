/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeSixStripDensity

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference ClassicalBounds Central
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/-- A uniform density floor covering the middle of all eleven internal cells.
    Only a short interval in each cell will be used. -/
theorem density_floor {x : ℝ} (hx : |x| ≤ 37) : 1e-14 ≤ dens classical x := by
  have h : dens classical 37 ∈ Icc (1e-14:ℝ) 1 := by
    apply density_window 27 0.38 0.38 <;>
      norm_num [lowExp,highExp,Finset.sum_range_succ,Nat.factorial]
  apply h.1.trans
  rw [density_identity,density_identity]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity))) (by have := classical.hs; positivity)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2

def middle (a b : ℝ) := Icc ((a+b)/2-0.1) ((a+b)/2+0.1)

theorem mass_middle {a b : ℝ} (hc : |(a+b)/2| ≤ 36.9) :
    2e-15 ≤ classical.source.real (middle a b) := by
  have hm : MeasurableSet (middle a b) := measurableSet_Icc
  have hi : Integrable ((middle a b).indicator (fun _ => (1:ℝ))) classical.source :=
    (integrable_const _).indicator hm
  obtain ⟨hf,he⟩ := Gain.to_density (p := classical) hi
  have h : (fun x => dens classical x * (middle a b).indicator (fun _ => (1:ℝ)) x) =
      (middle a b).indicator (dens classical) := by
    funext x;by_cases hh : x ∈ middle a b <;> simp [hh]
  rw [h] at hf he
  rw [integral_indicator hm,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one] at he
  rw [← he]
  have hk : IntegrableOn (fun _ => (1e-14:ℝ)) (middle a b) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  refine le_trans ?_ (setIntegral_mono_on hk ((integrable_indicator_iff hm).mp hf) hm ?_)
  · rw [setIntegral_const,smul_eq_mul,middle,Real.volume_real_Icc,
      max_eq_left (by linarith)]
    linarith
  intro x hx
  apply density_floor
  rw [abs_le] at hc ⊢
  change (a+b)/2-0.1 ≤ x ∧ x ≤ (a+b)/2+0.1 at hx
  constructor <;> linarith

end Wits.Gaussian.V14.Inward.Reach
