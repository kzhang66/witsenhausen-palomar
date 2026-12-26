/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseStripAnalytic_M
public import WitsBenchmark.V14PhaseEllipseInterior
public import WitsBenchmark.V14PhaseEllipseStripQuadrature

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ u : ℝ} {v : Fin 14 → ℝ} {i : Fin 13} {k : Fin 11} {q : Bool}

def complexTest (θ : ℝ) (v : Fin 14 → ℝ) (u : ℝ) (i : Fin 13) (k : Fin 11)
    (q : Bool) (z : ℂ) :=
  testFactor q (cReceiver (moveM θ v) (moveU θ v) z) z u * complexPhi (z-u) * stripH θ v i k z
def complexEndpoint (θ : ℝ) (v : Fin 14 → ℝ) (u : ℝ) (z : ℂ) :=
  endpointFactor (cReceiver (moveM θ v) (moveU θ v) z) z u * complexPhi (z-u)

def meshTest (θ : ℝ) (v : Fin 14 → ℝ) (u : ℝ) (i : Fin 13) (k : Fin 11)
    (q : Bool) (y : ℝ) := kernelReal q (meshFitted θ v y) y u * meshH θ v y i k
def actualTest (θ : ℝ) (v : Fin 14 → ℝ) (u : ℝ) (i : Fin 13) (k : Fin 11)
    (q : Bool) (y : ℝ) := kernelReal q (fitted θ v y) y u * trueH θ v y i k

theorem complex_test_cast (θ : ℝ) (v : Fin 14 → ℝ) (u y : ℝ) (i : Fin 13)
    (k : Fin 11) (q : Bool) :
    complexTest θ v u i k q y = (meshTest θ v u i k q y:ℂ) := by
  rw [complexTest,receiver_cast,column_cast,←Complex.ofReal_sub,real_phi]
  cases q <;> simp [meshTest,kernelReal,testFactor,V13.Flow.D,V13.Flow.E]

theorem complex_end_cast (θ : ℝ) (v : Fin 14 → ℝ) (u y : ℝ) :
    complexEndpoint θ v u y = (rowPart true (meshFitted θ v) u y:ℂ) := by
  rw [complexEndpoint,receiver_cast,part_cast]
  rfl

theorem stripPhi_bound {z : ℂ} (hz : |z.im| ≤ 0.084) (u : ℝ) :
    ‖complexPhi (z-u)‖ ≤ gauss (z.re-u)*1.005 := by
  rw [exact_envelope,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  exact mul_le_mul_of_nonneg_left (gaussian_scale hz) (bell_positive _).le

theorem complex_test_bound (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (hu : |u| ≤ 45) (i : Fin 13) (k : Fin 11) (q : Bool) :
    StripBound (complexTest θ v u i k q) u where
  analytic z hz := by
    have hh := (moved_receiver_strip ht hv hz).2.2.1
    exact ((analytic_testFactor hh u q).mul (analytic_phi u)).mul (stripH_analytic ht hv hz i k)
  major z hz := by
    have hh := (moved_receiver_strip ht hv hz).2.2.2.le
    rw [complexTest,norm_mul,norm_mul]
    refine le_trans ?_ (shifts_bound (hu.trans (by norm_num)) z.re)
    have hp := bell_positive (z.re-u)
    exact mul_le_mul (mul_le_mul (testFactor_size hh hz hu q) (stripPhi_bound hz u)
      (norm_nonneg _) (by positivity)) (stripH_size ht hv hz i k) (norm_nonneg _) (by positivity)

theorem complex_end_bound (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (hu : |u| ≤ 45) :
    StripBound (complexEndpoint θ v u) u where
  analytic z hz := by
    have hh := (moved_receiver_strip ht hv hz).2.2.1
    exact (analytic_endpointFactor hh u).mul (analytic_phi u)
  major z hz := by
    have hh := (moved_receiver_strip ht hv hz).2.2.2.le
    rw [complexEndpoint,norm_mul]
    refine le_trans ?_ (shifts_bound (hu.trans (by norm_num)) z.re)
    have hi := endpointFactor_size hh hz hu
    exact (mul_le_mul hi (stripPhi_bound hz u) (norm_nonneg _)
      ((norm_nonneg _).trans hi)).trans_eq (by ring)

theorem strip_observation (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (hu : |u| ≤ 45) (i : Fin 13) (k : Fin 11) (q : Bool) :
    |observe (meshTest θ v u i k q) - ∫ y, meshTest θ v u i k q y| < 1.1/10^10 ∧
    |observe (rowPart true (meshFitted θ v) u) -
      ∫ y, rowPart true (meshFitted θ v) u y| < 1.1/10^10 :=
  ⟨(complex_test_bound ht hv hu i k q).integral hu (fun y => complex_test_cast θ v u y i k q),
   (complex_end_bound ht hv hu).integral hu (fun y => complex_end_cast θ v u y)⟩

end Ellipse

end Wits.Gaussian.V14.Phase
