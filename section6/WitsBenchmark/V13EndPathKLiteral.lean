/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKFinalCurve

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

def whole (θ : ℝ) (v : Fin 14 → ℝ) (g : Fin 13 → ℝ → ℝ) :=
  ∑ i, ∫ x in displaced θ v i.castSucc..displaced θ v i.succ, sourcePdf x*g i x
def onPath (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) (a : ℝ) (i : Fin 13) (x : ℝ) :=
  raised θ v i x + a*(T x-raised θ v i x)
def weightedReceiver (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) (a y : ℝ) :=
  whole θ v (fun i x => onPath θ v T a i x*gauss (y-onPath θ v T a i x)) /
    whole θ v (fun i x => gauss (y-onPath θ v T a i x))

def physicalF (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) (a : ℝ) :=
  whole θ v (fun i x => 0.04*(onPath θ v T a i x-x)^2) +
    ∫ y, whole θ v (fun i x =>
      (onPath θ v T a i x-weightedReceiver θ v T a y)^2*gauss (y-onPath θ v T a i x))

theorem integral_labels (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    {g : Label → ℝ} (hg : Integrable g (combined θ v)) (hm : Measurable g) :
    (∫ p, g p ∂combined θ v) = whole θ v (fun i x => g (i,x)) := by
  unfold combined at hg ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hg),whole]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [local_integral θ v i _ hm,intervalIntegral.integral_of_le (proper_interval ht hv i).le]
    rfl)

theorem test_labels {P Q : Label → ℝ} {R : ℝ}
    (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (h : Data (combined θ v) P Q R) {F : ℝ × ℝ → ℝ} (hf : Continuous F) :
    avg (combined θ v) P Q F =
    whole θ v (fun i x => F (position P Q (i,x))) :=
  integral_labels ht hv (average_integrable h hf) (hf.measurable.comp (h.first.prodMk h.second))

theorem receiver_formula (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hm : Measurable T) (ha : permitted θ v T L) (a y : ℝ) :
    post (combined θ v) (realStart θ v) (direction θ v T) a y = weightedReceiver θ v T a y := by
  have h := (path_data ht hv hm ha).1
  rw [post,mass,test_labels ht hv h (F:=factor y 0 a) (by unfold factor bell atTime gauss;fun_prop),
    test_labels ht hv h (F:=bell y a) (by unfold bell atTime gauss;fun_prop)]
  simp only [factor,sub_zero,bell]
  rfl

theorem cost_formula (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hm : Measurable T) (ha : permitted θ v T L) :
    fixedF θ v T = physicalF θ v T := by
  obtain ⟨h,h'⟩ := path_data ht hv hm ha
  funext a
  unfold fixedF paymentCost penalty mmse physicalF
  congr 1
  · rw [test_labels ht hv h' (by unfold atTime;fun_prop)]
    congr 1
    funext i x
    simp only [atTime,position,direction,realStart,onPath]
    ring
  · apply integral_congr_ae
    filter_upwards with y
    rw [fit,receiver_formula ht hv hm ha,test_labels ht hv h
      (by unfold cost bell atTime gauss;fun_prop)]
    rfl

theorem v13_fixed_curvature (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hm : Measurable T) (ha : permitted θ v T L) (a : ℝ) (ha' : a ∈ Icc (0:ℝ) 1) :
    DifferentiableAt ℝ (physicalF θ v T) a ∧ DifferentiableAt ℝ (deriv (physicalF θ v T)) a ∧
      0.08 * whole θ v (fun i x => (T x-raised θ v i x)^2) ≤
        deriv (deriv (physicalF θ v T)) a := by
  rw [←cost_formula ht hv hm ha]
  obtain ⟨h₁,h₂⟩ := fixed_second_exists ht hv hm ha a
  refine ⟨h₁,h₂,?_⟩
  have hh := all_profile_curvature ht hv hm ha a ha'
  have hi := test_labels ht hv (path_data ht hv hm ha).1
    (F:=fun p => p.2^2) (by fun_prop)
  change travelSq θ v T = _ at hi
  rw [hi] at hh
  exact hh

end Wits.Gaussian.V13.FixedPath
