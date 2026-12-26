/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.S3Edges

@[expose] public section

/-! Layer 'outputs', part 5: the total mass of the nodes of a family is at most 1.01. -/
set_option autoImplicit false
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
open Real V13.FixedPath MeasureTheory Finset Phase.Ellipse.Motion
variable {m n : ℕ} {x D B : ℝ}

def priorAt (t : ℝ) : ℝ := Arithmetic.normal (t/5)/5

theorem priorAt_eq (t : ℝ) : priorAt t = Arithmetic.unit/5*exp (-(1/50)*t^2) := by
  unfold priorAt Arithmetic.normal
  rw [show -(t/5)*(t/5)/2 = -(1/50)*t^2 by ring]
  ring

theorem priorAt_cont : Continuous priorAt := by
  simp only [funext priorAt_eq]
  fun_prop

theorem priorAt_nonneg (t : ℝ) : 0 ≤ priorAt t := by
  rw [priorAt_eq]
  have : 0 < Arithmetic.unit := Arithmetic.unit_pos
  positivity

theorem priorAt_integrable : Integrable priorAt := by
  simp only [funext priorAt_eq]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/50)).const_mul _

theorem priorAt_total : ∫ t, priorAt t = 1 := by
  simp only [funext priorAt_eq]
  rw [integral_const_mul,integral_gaussian]
  have h : √(π/(1/50)) = 5*√(2*π) := by
    rw [show π/(1/50) = 5^2*(2*π) by ring,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
  have h₁ : 0 < √(2*π) := by positivity
  rw [h]
  unfold Arithmetic.unit
  field_simp
  (try ring)

theorem priorAt_interval {a b : ℝ} (h : a ≤ b) : ∫ t in a..b, priorAt t ≤ 1 := by
  rw [intervalIntegral.integral_of_le h,←priorAt_total]
  exact setIntegral_le_integral priorAt_integrable (.of_forall priorAt_nonneg)

theorem density_integral {a b : ℝ} (h : a < b) :
    referenceW (density a b) = ∫ t in a..b, priorAt t := by
  have hc : (b-a)/2 ≠ 0 := by linarith only [h]
  have e : density a b = fun z => (b-a)/2*priorAt ((b-a)/2*z+(a+b)/2) := by
    funext z
    unfold density priorAt blend
    rw [show ((1-z)*a+(1+z)*b)/2/5 = ((b-a)/2*z+(a+b)/2)/5 by ring]
    ring
  rw [referenceW,e,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add _ hc,smul_eq_mul,
    ←mul_assoc,mul_inv_cancel₀ hc,one_mul]
  congr 1 <;> ring

theorem fin_telescope (n : ℕ) (f : Fin (n+1) → ℝ) :
    ∑ i : Fin n, (f i.succ-f i.castSucc) = f (Fin.last n)-f 0 := by
  have h₁ := Fin.sum_univ_succ f
  have h₂ := Fin.sum_univ_castSucc f
  rw [sum_sub_distrib]
  linarith only [h₁,h₂]

theorem ok.mass_total {g : Family m} (hg : g.ok n D B) (hE : (m:ℝ)*(B*ruleBudget) ≤ 0.01) :
    ∑ i, ∑ j, g.nodeMass i j ≤ 1.01 := by
  have h₁ (i : Fin m) : ∑ j, g.nodeMass i j ≤ (∫ t in cutPos g.phase (g.cuts i.castSucc)..cutPos g.phase (g.cuts i.succ),
      priorAt t)+B*ruleBudget := by
    have h := disk_error (hg i).source
    rw [density_integral (by linarith only [(hg i).facts.length])] at h
    have h₂ : ∑ j, g.nodeMass i j =
      discreteW (density (cutPos g.phase (g.cuts i.castSucc)) (cutPos g.phase (g.cuts i.succ))) := rfl
    rw [h₂]
    linarith only [(abs_le.mp h).2]
  have h₂ : ∑ i : Fin m, (∫ t in cutPos g.phase (g.cuts i.castSucc)..cutPos g.phase (g.cuts i.succ), priorAt t) ≤ 1 := by
    have h (i : Fin m) : (∫ t in cutPos g.phase (g.cuts i.castSucc)..cutPos g.phase (g.cuts i.succ), priorAt t) =
        (∫ t in (0:ℝ)..cutPos g.phase (g.cuts i.succ), priorAt t)-
          ∫ t in (0:ℝ)..cutPos g.phase (g.cuts i.castSucc), priorAt t :=
      (intervalIntegral.integral_interval_sub_left (priorAt_cont.intervalIntegrable _ _)
        (priorAt_cont.intervalIntegrable _ _)).symm
    simp only [h]
    rw [fin_telescope m (fun i => ∫ t in (0:ℝ)..cutPos g.phase (g.cuts i), priorAt t),
      intervalIntegral.integral_interval_sub_left (priorAt_cont.intervalIntegrable _ _)
        (priorAt_cont.intervalIntegrable _ _)]
    refine priorAt_interval ?_
    have hm (i : Fin (m+1)) : cutPos g.phase (g.cuts 0) ≤ cutPos g.phase (g.cuts i) := by
      induction i using Fin.induction with
      | zero => exact le_rfl
      | succ i ih => linarith only [ih,(hg i).facts.length]
    exact hm _
  have h₃ := sum_le_sum fun i (_ : i ∈ univ) => h₁ i
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₃
  linarith only [h₂,h₃,hE]

theorem arc_total (hx : |x| ≤ 1.05) : ∑ i, ∑ j, (arcFamily x).nodeMass i j ≤ 1.01 :=
  (arc hx).mass_total (by norm_num [ruleBudget])
theorem wide_total (hx : |x| ≤ 1.05) : ∑ i, ∑ j, (wideFamily x).nodeMass i j ≤ 1.01 :=
  (wide hx).mass_total (by norm_num [ruleBudget])

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family
end
