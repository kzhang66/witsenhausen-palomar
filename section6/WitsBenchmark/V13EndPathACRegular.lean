/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathACDiscrete

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

open Metric
variable {f : ℂ → ℝ → ℂ} {R M : ℝ}

variable {A : Type} [TopologicalSpace A] {T : A → ℂ} {X₀ : A → ℝ} {d : Bool}

def clip60 (y : ℝ) := max (-60) (min y 60)

theorem clip60_range (y : ℝ) : |clip60 y| ≤ 60 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem clip60_eq (hy : |y| ≤ 60) : clip60 y = y := by
  rw [clip60,min_eq_left (abs_le.mp hy).2,max_eq_right (abs_le.mp hy).1]

theorem cRow_cont_param (ht : Continuous T) (hx : Continuous X₀) (hr : ∀ p, regularPhase d (T p))
    (q : Bool) (i : Fin 13) : Continuous (fun p => cRow d q i (T p) (X₀ p)) := by
  let g (p : A) (y : ℝ) := cPart d q i (T p) (X₀ p) (clip60 y)
  have hg : Continuous (Function.uncurry g) := by
    apply continuousOn_univ.mp
    have hh : Continuous (fun p : A × ℝ => clip60 p.2) := by unfold clip60;fun_prop
    exact cPart_cont (d:=d) q i (ht.comp continuous_fst).continuousOn
      (hx.comp continuous_fst).continuousOn hh.continuousOn
      fun p _ => hr p.1 _ (clip60_range p.2)
  have hi : Continuous (fun p => ∫ y in (-60:ℝ)..60, cPart d q i (T p) (X₀ p) y) := by
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg (-60) 60).congr
      (fun p => intervalIntegral.integral_congr ?_)
    intro y hy
    rw [uIcc_of_le (by norm_num : (-60:ℝ) ≤ 60)] at hy
    simp only [g,clip60_eq (abs_le.mpr hy)]
  have hn := joint_node ht (Complex.continuous_ofReal.comp hx) i
  have hu := joint_signal ht (Complex.continuous_ofReal.comp hx) i
  cases q
  · exact (continuous_const.mul ((hu.sub hn).pow 2)).add hi
  exact (continuous_const.mul (hu.sub hn)).add hi

end Wits.Gaussian.V13.FixedPath
