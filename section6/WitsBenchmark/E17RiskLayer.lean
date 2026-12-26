/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17SharpPaid
public import WitsBenchmark.E17RiskTail

@[expose] public section

/-! E.17, risk tables, step 3: the half-line risk by layers. `posPost Φ` is monotone, so its integral
up to the current knot plus the current level times the remaining tail moves by the rise of the level
times one tail value. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Risk
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {Φ : Measure ℝ} {x y F G : ℝ}

def part (Φ : Measure ℝ) (x : ℝ) : ℝ := ∫ z in Ioc 0 x, posPost Φ z ∂noise

def Tame (Φ : Measure ℝ) : Prop := IsProbabilityMeasure Φ ∧ ∀ z, |post Φ z| ≤ 2*|z|+11

theorem part_step (h : Tame Φ) (hx : 0 ≤ x) (hy : x ≤ y) :
    part Φ y = part Φ x+∫ z in Ioc x y, posPost Φ z ∂noise := by
  letI := h.1
  have hi := paid_integrable h.2
  unfold part
  rw [←Ioc_union_Ioc_eq_Ioc hx hy,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc hi.integrableOn hi.integrableOn]

theorem part_zero (Φ : Measure ℝ) : part Φ 0 = 0 := by simp [part]

/-- Upper layers. -/
theorem layer_up (h : Tame Φ) (hx : 0 ≤ x) (hy : x ≤ y) (hG : posPost Φ y ≤ G) :
    part Φ y+G*TableBound.Q y ≤ part Φ x+F*TableBound.Q x+(G-F)*TableBound.Q x := by
  letI := h.1
  have h₁ := (rectangles Φ x y).2
  rw [noise_Ioc hy] at h₁
  rw [part_step h hx hy]
  change _ ≤ (TableBound.Q x-TableBound.Q y)*posPost Φ y at h₁
  have h₂ := mul_le_mul_of_nonneg_left hG (sub_nonneg.mpr (Q_anti hy))
  change (∫ z in Ioc x y, posPost Φ z ∂noise) ≤ _ at h₁
  linarith only [h₁,h₂]

theorem layer_start (h : Tame Φ) (hy : 0 ≤ y) (hG : posPost Φ y ≤ G) :
    part Φ y+G*TableBound.Q y ≤ G*(1/2) := by
  have := layer_up (F:=0) h le_rfl hy hG
  rw [part_zero,TableBound.Q_zero] at this
  linarith only [this]

theorem half_eq (h : Tame Φ) (hx : 0 ≤ x) :
    halfPaid Φ = part Φ x+∫ z in Ioi x, posPost Φ z ∂noise := by
  letI := h.1
  have hi := paid_integrable h.2
  change (∫ z in Ioi 0, posPost Φ z ∂noise) = _
  rw [part,←Ioc_union_Ioi_eq_Ioi hx,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    hi.integrableOn hi.integrableOn]

theorem posPost_nonneg (Φ : Measure ℝ) (z : ℝ) : 0 ≤ posPost Φ z := sq_nonneg _

theorem layer_end (h : Tame Φ) (hx : 8 ≤ x) (hF : 0 ≤ F) :
    halfPaid Φ ≤ part Φ x+F*TableBound.Q x+1e-11 := by
  letI := h.1
  have hi := paid_integrable h.2
  rw [half_eq h (by linarith only [hx] : 0 ≤ x)]
  have h₁ : (∫ z in Ioi x, posPost Φ z ∂noise) ≤ ∫ z in Ioi (8:ℝ), posPost Φ z ∂noise :=
    setIntegral_mono_set hi.integrableOn (.of_forall fun z => posPost_nonneg Φ z)
      (.of_forall (Ioi_subset_Ioi hx))
  have h₂ := mul_nonneg hF (TableBound.Q_nn x)
  linarith only [h₁,h₂,paid_tail h.2]

/-- Lower layers. -/
theorem layer_lo (h : Tame Φ) (hx : 0 ≤ x) (hy : x ≤ y) (hF : F ≤ posPost Φ x) :
    part Φ x+F*TableBound.Q x+(G-F)*TableBound.Q y ≤ part Φ y+G*TableBound.Q y := by
  letI := h.1
  have h₁ := (rectangles Φ x y).1
  rw [noise_Ioc hy] at h₁
  rw [part_step h hx hy]
  change (TableBound.Q x-TableBound.Q y)*posPost Φ x ≤ (∫ z in Ioc x y, posPost Φ z ∂noise) at h₁
  have h₂ := mul_le_mul_of_nonneg_left hF (sub_nonneg.mpr (Q_anti hy))
  linarith only [h₁,h₂]

theorem posPost_mono (h : Tame Φ) : Monotone (posPost Φ) := by
  letI := h.1
  exact positive_step Φ

theorem layer_stop (h : Tame Φ) (hx : 0 ≤ x) (hF : F ≤ posPost Φ x) :
    part Φ x+F*TableBound.Q x ≤ halfPaid Φ := by
  letI := h.1
  have hi := paid_integrable h.2
  rw [half_eq h hx]
  have h₁ : F*TableBound.Q x ≤ ∫ z in Ioi x, posPost Φ z ∂noise := by
    have h₂ : noise.real (Ioi x) = TableBound.Q x := by
      letI : NullSingletonClass noise :=
        ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton y)⟩
      exact congrArg ENNReal.toReal (measure_congr Ioi_ae_eq_Ici)
    have h₃ := setIntegral_mono_on (integrable_const F).integrableOn hi.integrableOn measurableSet_Ioi
      (fun z (hz : z ∈ Ioi x) => hF.trans (posPost_mono h (le_of_lt hz)))
    rw [setIntegral_const,smul_eq_mul,h₂] at h₃
    linarith only [h₃]
  linarith only [h₁]

theorem posPost_le {z : ℝ} (h : post Φ z ≤ x) (hx : 0 ≤ x) : posPost Φ z ≤ x^2 :=
  pow_le_pow_left₀ (le_max_right _ _) (max_le h hx) 2
theorem le_posPost {z : ℝ} (h : x ≤ post Φ z) (hx : 0 ≤ x) : x^2 ≤ posPost Φ z :=
  pow_le_pow_left₀ hx (h.trans (le_max_left _ _)) 2

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Risk
end
