/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracWayEnvelope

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

def rightQ (p : Parameters) (x : ℝ) := p.source.real (Ioi x)
def outMean (p : Parameters) (y : ℝ) :=
  ∫ x, meanPart y x ∂ProbabilityTheory.cond p.source (Ioi 25)
def upperFar (p : Parameters) (y : ℝ) :=
  (outMean p y+lastPart y*rightQ p 29.55/rightQ p 25) /
    ((rightQ p 22.5/rightQ p 25-1)*beforePart y)

theorem rightQ_pos (p : Parameters) (x : ℝ) : 0 < rightQ p x := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have h' := gaussianReal_absolutelyContinuous' 0 p.Vpos h
  simp at h'

theorem spanQ (p : Parameters) :
    p.source.real (Ioc 22.5 25) = rightQ p 22.5 - rightQ p 25 := by
  rw [← Ioi_diff_Ioi, measureReal_diff (Ioi_subset_Ioi (by norm_num)) measurableSet_Ioi]
  rfl

theorem rightQ_drop (p : Parameters) : 0 < rightQ p 22.5 - rightQ p 25 := by
  rw [← spanQ]
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have h' := gaussianReal_absolutelyContinuous' 0 p.Vpos h
  norm_num at h'

theorem mean_integral (p : Parameters) (y : ℝ) :
    (∫ x, (Ioi 25).indicator (meanPart y) x ∂p.source) = rightQ p 25*outMean p y := by
  have h := (rightQ_pos p 25).ne'
  unfold rightQ Measure.real at h
  rw [integral_indicator measurableSet_Ioi,outMean,ProbabilityTheory.cond,
    integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,rightQ,Measure.real,
    ← mul_assoc,mul_inv_cancel₀ h,one_mul]

theorem far_pos (p : Parameters) (hy : 0 ≤ y) : 0 ≤ upperFar p y := by
  have hp := rightQ_pos p 25
  have h1 : 0 < rightQ p 22.5/rightQ p 25-1 := by
    rw [sub_pos,lt_div_iff₀ hp,one_mul]
    exact sub_pos.mp (rightQ_drop p)
  have h2 : 0 ≤ outMean p y := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_cond_mem measurableSet_Ioi] with x hx
    exact mean_part_pos _ hx
  have h3 := rightQ_pos p 29.55
  unfold upperFar lastPart beforePart
  positivity

theorem env_int (p : Parameters) (hy : 0 ≤ y) (c : ℝ) :
    Integrable (signEnvelope c y) p.source ∧
    (∫ x, signEnvelope c y x ∂p.source) =
      rightQ p 25*outMean p y + rightQ p 29.55*lastPart y -
        (rightQ p 22.5-rightQ p 25)*(c*beforePart y) := by
  have hi : Integrable ((Ioi 25).indicator (meanPart y)) p.source := by
    have hc : Continuous (meanPart y) := by unfold meanPart shortRight;fun_prop
    apply (integrable_const (0.91*exp (0.91*y))).mono'
      (hc.measurable.indicator measurableSet_Ioi).aestronglyMeasurable
    filter_upwards with x
    by_cases hx : x ∈ Ioi (25:ℝ)
    · rw [indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg (mean_part_pos _ hx)]
      have hu : shortRight x ≤ 0.91 := by
        unfold shortRight;linarith only [min_le_left (4.55:ℝ) (x-25)]
      exact mul_le_mul hu (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu hy))
        (Real.exp_pos _).le (by norm_num)
    rw [indicator_of_notMem hx,norm_zero]
    positivity
  have hj : Integrable ((Ici 29.55).indicator (fun _ => lastPart y)) p.source :=
    (integrable_const _).indicator measurableSet_Ici
  have hk : Integrable ((Ioc 22.5 25).indicator (fun _ => c*beforePart y)) p.source :=
    (integrable_const _).indicator measurableSet_Ioc
  refine ⟨(hi.add hj).sub hk,?_⟩
  unfold signEnvelope
  rw [integral_sub (f:=fun x => (Ioi 25).indicator (meanPart y) x +
      (Ici 29.55).indicator (fun _ => lastPart y) x) (hi.add hj) hk,
    integral_add hi hj,mean_integral,integral_indicator measurableSet_Ici,
    integral_indicator measurableSet_Ioc,setIntegral_const,setIntegral_const,smul_eq_mul,
    smul_eq_mul,spanQ,measureReal_congr Ioi_ae_eq_Ici.symm]
  rfl

end Wits.Gaussian.Local.Low
