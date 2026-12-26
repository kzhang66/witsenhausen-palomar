/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreExit

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference ClassicalBounds Remote Cutoff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
variable {T h : ℝ → ℝ} {c u r v z : ℝ}

def scoreZ (h : ℝ → ℝ) (v z : ℝ) := 2*(v-h (v+z))+z*(v-h (v+z))^2
def tilted (h : ℝ → ℝ) (v l z : ℝ) :=
    (1-l*z)*(v-h (v+z))^2 - 2*l*(v-h (v+z))

theorem Best.score_int (b : Best T h) (v : ℝ) : Integrable (scoreZ h v) noise := by
  have hg : ∀ y, |h y| ≤ 2*|y|+2*4+1 := fun y => by linarith only [b.growth y]
  have hc := b.cont
  apply (M_integrable (2*|v|) 4).mono' (by apply Continuous.aestronglyMeasurable;unfold scoreZ;fun_prop)
  filter_upwards with z
  have hv := (global_residual (v:=v) (m:=2*|v|) (by linarith) hg z).1
  have hp := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at hp
  rw [Real.norm_eq_abs,scoreZ]
  unfold Cutoff.M
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg (v-h (v+z)))]
  exact add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num))
    (mul_le_mul_of_nonneg_left hp (abs_nonneg _))

theorem Best.tilted_formula (b : Best T h) (v l : ℝ) :
    Integrable (tilted h v l) noise ∧
    (∫ z, tilted h v l z ∂noise) = R h v - l * deriv (R h) v := by
  have he : tilted h v l = fun z => (v-h (v+z))^2 - l*scoreZ h v z := by
    funext z;unfold tilted scoreZ;ring
  have hi : Integrable (fun z => (v-h (v+z))^2) noise := R_integrable b.cont (by norm_num : (0:ℝ) ≤ 8) b.growth v
  have hj := (b.score_int v).const_mul l
  have hd : deriv (R h) v = ∫ z, scoreZ h v z ∂noise :=
    (formula_risk b.cont (by norm_num : (0:ℝ) ≤ 4) (fun y => by linarith only [b.growth y]) v).deriv
  rw [he,hd]
  simp only [integral_sub hi hj,integral_const_mul]
  exact ⟨hi.sub hj,rfl⟩

/-- The stationarity correction is exact at the outgoing trace, regardless
    of which minimizer was selected at the discontinuity. -/
theorem Best.row_identity (b : Best T h) (ho : Opt 0.04 (R h) r v) (l : ℝ) :
    row 0.04 (R h) r v = 0.04*(v-r)^2-0.08*l*(v-r) + ∫ z, tilted h v l z ∂noise := by
  have hs := stationary ho (formula_risk b.cont (by norm_num : (0:ℝ) ≤ 4)
    (fun y => by linarith only [b.growth y]) v).differentiableAt.hasDerivAt
  rw [row,(b.tilted_formula v l).2]
  linarith only [congrArg (fun x : ℝ => l*x) hs]

def testBand : Set ℝ := Icc (-5.8) (-1.5)
def onBand (h : ℝ → ℝ) (r v l : ℝ) :=
    0.04*(v-r)^2-0.08*l*(v-r) + ∫ z in testBand, tilted h v l z ∂noise
def offBand (h : ℝ → ℝ) (v l : ℝ) := ∫ z in testBandᶜ, tilted h v l z ∂noise

theorem Best.band_identity (b : Best T h) (ho : Opt 0.04 (R h) r v) (l : ℝ) :
    row 0.04 (R h) r v = onBand h r v l + offBand h v l := by
  rw [b.row_identity ho l,onBand,offBand,add_assoc,integral_add_compl
    (show MeasurableSet testBand from measurableSet_Icc) (b.tilted_formula v l).1]

theorem off_nonneg (h : ℝ → ℝ) (v : ℝ) : 0 ≤ offBand h v 0 :=
  integral_nonneg (fun z => by simp [tilted,sq_nonneg])

end Wits.Gaussian.V14.Inward.Reach
