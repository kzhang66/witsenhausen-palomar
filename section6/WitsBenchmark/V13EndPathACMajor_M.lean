/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathACReal_M

@[expose] public section

/-! ### V13EndPathACMajor -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

theorem cRowPoint_dominance (q : Bool) (hu : ‖U‖ ≤ 45) (hi : |U.im| ≤ 0.00556)
    (hh : ‖Z‖ ≤ 57) (y : ℝ) : ‖cRowPoint q U Z y‖ ≤ polyMajor U.re y := by
  have he : ‖U-Z‖ ≤ 102 := (norm_sub_le _ _).trans ((add_le_add hu hh).trans (by norm_num))
  have ht := (displacement_complex (z:=U) y).trans (add_le_add (le_refl _) hi)
  have h₁ : 2*|y-U.re| ≤ 1+(y-U.re)^2 := by
    nlinarith only [sq_nonneg (|y-U.re|-1),sq_abs (y-U.re)]
  have hb : ‖integrandFactor q (U-Z) (y-U)‖*1.005 ≤ 60000+(y-U.re)^2*20000 := by
    linarith only [factor_estimate q he ht,h₁,sq_nonneg (y-U.re)]
  have hp : 0 < gauss (y-U.re) := bell_positive _
  have hc : ‖complexPhi (y-U)‖ ≤ gauss (y-U.re)*1.005 := by
    rw [exact_envelope,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
      zero_sub,neg_sq]
    exact mul_le_mul_of_nonneg_left (gaussian_scale (hi.trans (by norm_num))) hp.le
  rw [cRowPoint,norm_mul]
  refine (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans ?_
  unfold polyMajor
  linarith only [mul_le_mul_of_nonneg_left hb hp.le]

theorem cPart_integral_bound (ht : phaseOk τ) (hx : |x| ≤ 1) (d q : Bool) (i : Fin 13) :
    ‖∫ y in (-60:ℝ)..60, cPart d q i τ x y‖ ≤ 80000 := by
  let u := signalDisk i τ x
  have ⟨_,_,hu,hi,_⟩ := phase_node_bounds ht hx i
  obtain ⟨hm,he⟩ := major_integral u.re
  rw [intervalIntegral.integral_of_le (by norm_num : (-60:ℝ) ≤ 60)]
  refine (norm_integral_le_of_norm_le hm.integrableOn ?_).trans
    ((setIntegral_le_integral hm ?_).trans_eq he)
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with y hy
    exact cRowPoint_dominance q hu hi
      (phase_mean_bound ht (abs_le.mpr ⟨hy.1.le,hy.2⟩) d).2.2.le y
  exact .of_forall fun y => by
    unfold polyMajor
    have := bell_positive (y-u.re)
    positivity

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathACSmooth -/
section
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

variable {A : Type} [TopologicalSpace A] {S : Set A}
    {T : A → ℂ} {Y X₀ : A → ℝ} {d : Bool}

theorem cPart_cont (q : Bool) (i : Fin 13) (ht : ContinuousOn T S) (hx : ContinuousOn X₀ S)
    (hy : ContinuousOn Y S) (he : ∀ p ∈ S, phaseDen d (T p) (Y p) ≠ 0) :
    ContinuousOn (fun p => cPart d q i (T p) (X₀ p) (Y p)) S := by
  have hu := (joint_signal (T:=fun p : ℂ × ℝ => p.1) continuous_fst
      (Complex.continuous_ofReal.comp continuous_snd) i).comp_continuousOn (ht.prodMk hx)
  have hm := (phase_num_cont d).comp_continuousOn (ht.prodMk hy)
  have hn := (phase_den_cont d).comp_continuousOn (ht.prodMk hy)
  have hf := (cRowPoint_cont q).comp_continuousOn (hu.prodMk ((hm.div hn he).prodMk hy))
  simp only [Function.comp_def,Function.uncurry] at hf
  exact hf

theorem cRow_diff (h : regularPhase d τ) (q : Bool) (i : Fin 13) (x : ℝ) :
    DifferentiableAt ℂ (fun z => cRow d q i z x) τ := by
  obtain ⟨R,hR,hb⟩ := phase_tube h
  have hi : DifferentiableAt ℂ (fun z => ∫ y in (-60:ℝ)..60, cPart d q i z x y) τ := by
    refine phase_diff_integral (f:=fun z => cPart d q i z x) (by norm_num) hR ?_
      (fun z hz y hy => cPart_diff d q i x (hb z hz y (abs_le.mpr hy)))
    exact cPart_cont (d:=d) (X₀:=fun _ => x) q i continuous_fst.continuousOn
      continuousOn_const continuous_snd.continuousOn fun p hp => hb _ hp.1 _ (abs_le.mpr hp.2)
  have hn := (disk_derivatives i τ x).2.2.1.differentiableAt
  have hs := (signal_calculus i τ x).1.differentiableAt
  cases q
  · exact ((hs.sub hn).pow 2 |>.const_mul _).add hi
  · exact ((hs.sub hn).const_mul _).add hi

theorem cJump_diff (h : regularPhase d τ) (k : Fin 12) :
    DifferentiableAt ℂ (cJump d k) τ :=
  (cRow_diff h false k.castSucc 1).sub (cRow_diff h false k.succ (-1))

end Wits.Gaussian.V13.FixedPath
end
end
