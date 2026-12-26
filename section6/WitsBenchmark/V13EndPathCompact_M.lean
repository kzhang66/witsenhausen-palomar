/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathContinuous

@[expose] public section

/-! ### V13EndPathCompact -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

def scaled (p : ℝ × ℝ × ℝ × ℝ) :=
  let w := p.1
  let e := p.2.1
  let z := p.2.2.1
  let s := p.2.2.2
  |e^2*s^2| + |w*e*(2*s^2+e*z*s)| + |w*(s+e*z)| +
    |w^2*(2*s^2+4*e*z*s+e^2*(z^2-s^2))|

theorem poly_bound {R : ℝ} (hr : 1 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w u b y : ℝ, |w| ≤ R → |u| ≤ R → |b| ≤ R →
      |(u-b)^2| ≤ B*(1+|y|)^2 ∧
      |w*(u-b)*(2+(u-b)*(y-u))| ≤ B*(1+|y|)^2 ∧
      |w*(1+(u-b)*(y-u))| ≤ B*(1+|y|) ∧
      |w^2*(2+4*(u-b)*(y-u)+(u-b)^2*((y-u)^2-1))| ≤ B*(1+|y|)^2 := by
  let S := Icc (-(2*R)) (2*R)
  have hc : IsCompact S := isCompact_Icc
  have ht : Continuous scaled := by unfold scaled;dsimp;fun_prop
  obtain ⟨M,hM⟩ := (hc.prod (hc.prod (hc.prod hc))).exists_bound_of_continuousOn ht.continuousOn
  refine ⟨|M|,abs_nonneg _,?_⟩
  intro w u b y hw hu hb
  let e := u-b
  let z := y-u
  let T := 1+|y|
  have h₁ : 1 ≤ T := le_add_of_nonneg_right (abs_nonneg _)
  have h₂ : 0 < T := zero_lt_one.trans_le h₁
  have h₃ : |e| ≤ 2*R := (abs_sub u b).trans (by linarith only [hu,hb])
  have h₄ : |z/T| ≤ 2*R := by
    rw [abs_div,abs_of_pos h₂,div_le_iff₀ h₂]
    refine (abs_sub y u).trans ?_
    unfold T
    linarith only [hu,hr,mul_le_mul_of_nonneg_right hr (abs_nonneg y),abs_nonneg y]
  have h₅ : |1/T| ≤ 2*R := by
    rw [abs_of_pos (by positivity : 0 < 1/T)]
    exact (one_div_le_one_div_of_le zero_lt_one h₁).trans (by linarith)
  have hh := hM (w,e,z/T,1/T) ⟨abs_le.mp (hw.trans (by linarith)),abs_le.mp h₃,
    abs_le.mp h₄,abs_le.mp h₅⟩
  rw [Real.norm_eq_abs] at hh
  have he := (le_abs_self _).trans (hh.trans (le_abs_self M))
  simp only [scaled] at he
  have hl (x : ℝ) : |x| ≤ |M| * T^2 ↔ |x/T^2| ≤ |M| := by
    rw [abs_div,abs_of_pos (sq_pos_of_pos h₂),div_le_iff₀ (sq_pos_of_pos h₂)]
  change |e^2| ≤ |M| * T^2 ∧ |w*e*(2+e*z)| ≤ |M| * T^2 ∧
    |w*(1+e*z)| ≤ |M| * T ∧ |w^2*(2+4*e*z+e^2*(z^2-1))| ≤ |M| * T^2
  have hi (x : ℝ) : |x| ≤ |M| * T ↔ |x/T| ≤ |M| := by
    rw [abs_div,abs_of_pos h₂,div_le_iff₀ h₂]
  rw [hl,hl,hl,hi]
  have hA := abs_nonneg (e^2*(1/T)^2)
  have hB := abs_nonneg (w*e*(2*(1/T)^2+e*(z/T)*(1/T)))
  have hC := abs_nonneg (w*(1/T+e*(z/T)))
  have hD := abs_nonneg (w^2*(2*(1/T)^2+4*e*(z/T)*(1/T)+e^2*((z/T)^2-(1/T)^2)))
  rw [show e^2/T^2 = e^2*(1/T)^2 by field_simp,
      show w*e*(2+e*z)/T^2 = w*e*(2*(1/T)^2+e*(z/T)*(1/T)) by field_simp; try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply];ring,
      show w*(1+e*z)/T = w*(1/T+e*(z/T)) by field_simp,
      show w^2*(2+4*e*z+e^2*(z^2-1))/T^2 =
        w^2*(2*(1/T)^2+4*e*(z/T)*(1/T)+e^2*((z/T)^2-(1/T)^2)) by field_simp]
  exact ⟨by linarith only [he,hB,hC,hD],by linarith only [he,hA,hC,hD],
    by linarith only [he,hA,hB,hD],by linarith only [he,hA,hB,hC]⟩

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathGauss -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def tail (R y : ℝ) := unitFactor * Real.exp (R^2/2)*Real.exp (-(y^2)/4)
def weighted (R y : ℝ) := (1+|y|)^2*tail R y

theorem tail_le {R u : ℝ} (hu : |u| ≤ R) (y : ℝ) : gauss (y-u) ≤ tail R y := by
  have he := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at he
  rw [tail,mul_assoc,←Real.exp_add,gauss]
  apply mul_le_mul_of_nonneg_left _ norm_pos.le
  rw [Real.exp_le_exp]
  nlinarith [sq_nonneg (y-2*u)]

theorem weighted_int (R : ℝ) : Integrable (weighted R) := by
  have h₀ := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
  have h₂ : Integrable (fun y : ℝ => y^2*Real.exp (-(1/4)*y^2)) := by
    simpa only [Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
        (by norm_num : (-1:ℝ)<((2:ℕ):ℝ))
  have hc : Continuous (weighted R) := by unfold weighted tail;fun_prop
  refine ((h₀.add h₂).const_mul (2*(unitFactor*Real.exp (R^2/2)))).mono'
    hc.aestronglyMeasurable (.of_forall fun y => ?_)
  have hi : 0 < tail R y := by have := norm_pos;unfold tail;positivity
  rw [Real.norm_eq_abs,weighted,abs_of_nonneg (by positivity)]
  have he : (1+|y|)^2 ≤ 2*(1+y^2) := by nlinarith [sq_nonneg (1-|y|),sq_abs y]
  refine (mul_le_mul_of_nonneg_right he hi.le).trans_eq ?_
  simp only [Pi.add_apply,tail,show -(y^2)/4 = -(1/4)*y^2 by ring]
  ring

omit [IsFiniteMeasure μ] in
theorem radius (h : Data μ U V M) (a : ℝ) :
    ∃ R, 1 ≤ R ∧ M ≤ R ∧ ∀ r ∈ Metric.ball a 1, ∀ p ∈ squareBox M, |atTime r p| ≤ R := by
  have hm : 0 < M := zero_lt_one.trans_le h.size
  have hi : M ≤ M+(1+|a|)*M := le_add_of_nonneg_right (by positivity)
  refine ⟨_,h.size.trans hi,hi,?_⟩
  intro r hr p hp
  rw [Metric.mem_ball,Real.dist_eq] at hr
  have hu : |r| ≤ 1+|a| := by
    simpa using (abs_add_le (r-a) a).trans (add_le_add hr.le le_rfl)
  refine (abs_add_le p.1 (r*p.2)).trans (add_le_add (abs_le.mpr hp.1) ?_)
  rw [abs_mul]
  exact mul_le_mul hu (abs_le.mpr hp.2) (abs_nonneg _) (by positivity)

theorem upper_mass (h : Data μ U V M) {R : ℝ}
    (hu : ∀ p ∈ squareBox M, |atTime a p| ≤ R) (y : ℝ) :
    mass μ U V a y ≤ μ.real univ * tail R y := by
  have hi := average_integrable h (F:=bell y a) (by unfold bell gauss atTime;fun_prop)
  rw [←smul_eq_mul,←integral_const]
  exact integral_mono_ae hi (integrable_const _)
    ((data_ae h).mono fun x hx => tail_le (hu _ hx) y)

end Wits.Gaussian.V13.FixedPath
end
end
