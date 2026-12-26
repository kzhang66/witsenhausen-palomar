/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14PhaseEllipseStripColumns

@[expose] public section

/-! ### V14PhaseEllipseStripAnalytic -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ : ℝ} {v : Fin 14 → ℝ} {z : ℂ}

theorem analytic_phi (u : ℝ) : AnalyticAt ℂ (fun p : ℂ => complexPhi (p-u)) z := by
  apply Differentiable.analyticAt
  unfold complexPhi
  fun_prop

theorem analytic_denominator (θ : ℝ) (v : Fin 14 → ℝ) :
    AnalyticAt ℂ (cDensity (moveM θ v) (moveU θ v)) z := by
  apply Differentiable.analyticAt
  unfold cDensity cWeight complexPhi
  fun_prop

theorem stripBulk_analytic (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hz : |z.im| ≤ 0.084) (i : Fin 13) :
    AnalyticAt ℂ (fun p => stripBulk θ v p i) z := by
  obtain ⟨_,hp,hh,_⟩ := moved_receiver_strip ht hv hz
  unfold stripBulk
  refine AnalyticAt.div ?_ (analytic_denominator θ v) hp
  refine Finset.analyticAt_fun_sum _ ?_
  intro j _
  exact (analyticAt_const.mul (analytic_phi _)).mul (analytic_testFactor hh _ true)

theorem stripEdge_analytic (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hz : |z.im| ≤ 0.084) (c : ℝ) (i : Fin 13) :
    AnalyticAt ℂ (fun p => stripEdge θ v p c i) z := by
  obtain ⟨_,hp,hh,_⟩ := moved_receiver_strip ht hv hz
  unfold stripEdge
  exact ((analyticAt_const.mul (analytic_phi _)).mul
    (analyticAt_const.sub hh)).div (analytic_denominator θ v) hp

theorem stripH_analytic (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hz : |z.im| ≤ 0.084) (i : Fin 13) (k : Fin 11) :
    AnalyticAt ℂ (stripH θ v i k) z := by
  unfold stripH cColumn
  dsimp only
  refine AnalyticAt.add ?_ (analyticAt_const.mul
    ((stripEdge_analytic ht hv hz _ _).sub (stripEdge_analytic ht hv hz _ _)))
  refine Finset.analyticAt_fun_sum _ ?_
  intro l _
  exact analyticAt_const.mul (stripBulk_analytic ht hv hz l)

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/-! ### V14PhaseEllipseStripReal -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

theorem density_cast (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) :
    cDensity (moveM θ v) (moveU θ v) y = (rDensity (moveM θ v) (moveU θ v) y:ℂ) := by
  simp only [cDensity,cWeight,rDensity,rWeight,Complex.ofReal_sum,Complex.ofReal_mul,
    ←Complex.ofReal_sub,real_phi]

theorem receiver_cast (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) :
    cReceiver (moveM θ v) (moveU θ v) y = (meshFitted θ v y:ℂ) := by
  rw [cReceiver,cMoment,density_cast,meshFitted,Complex.ofReal_div]
  simp only [Fintype.sum_prod_type,cWeight,meshMoment,meshFiltered,id_eq,
    Complex.ofReal_sum,Complex.ofReal_mul,←Complex.ofReal_sub,real_phi,mul_assoc]

theorem bulk_cast (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) (i : Fin 13) :
    stripBulk θ v y i = (meshBulk θ v y i:ℂ) := by
  rw [stripBulk,density_cast,meshBulk,Complex.ofReal_div]
  simp only [cWeight,receiver_cast,testFactor,if_true,meshFiltered,drow,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one,←Complex.ofReal_sub,real_phi,mul_assoc]

theorem edge_cast (θ : ℝ) (v : Fin 14 → ℝ) (y c : ℝ) (i : Fin 13) :
    stripEdge θ v y c i = (meshEdge θ v y c i:ℂ) := by
  rw [stripEdge,density_cast,receiver_cast,←Complex.ofReal_sub,real_phi,meshEdge,V13.Flow.E,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

theorem column_cast (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) (i : Fin 13) (k : Fin 11) :
    stripH θ v i k y = (meshH θ v y i k:ℂ) := by
  simp only [stripH,cColumn,bulk_cast,edge_cast,meshH,column,Complex.ofReal_add,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_inv]

theorem meshH_size {θ y : ℝ} {v : Fin 14 → ℝ} (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (i : Fin 13) (k : Fin 11) :
    |meshH θ v y i k| ≤ columnMax y := by
  have h := stripH_size ht hv (z:=y) (by norm_num) i k
  rwa [column_cast,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re] at h

end Ellipse

end Wits.Gaussian.V14.Phase
end
end
