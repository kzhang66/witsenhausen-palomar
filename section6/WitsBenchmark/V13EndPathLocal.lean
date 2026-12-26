/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathCompact_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem uniform_estimates (h : Data μ U V M) {R : ℝ} (hr : 1 ≤ R) (hm : M ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, (∀ p ∈ squareBox M, |atTime t p| ≤ R) →
      ∀ y, ∀ p ∈ squareBox M,
        let b := post μ U V t y
        |cost y b t p| ≤ B*(1+|y|)^2*bell y t p ∧
        |change y b t p| ≤ B*(1+|y|)^2*bell y t p ∧
        |l1 y b t p| ≤ B*(1+|y|)*bell y t p ∧
        |diag y b t p| ≤ B*(1+|y|)^2*bell y t p := by
  obtain ⟨B,hb,hu⟩ := poly_bound hr
  refine ⟨B,hb,?_⟩
  intro t ht y p hp
  obtain ⟨he,hq,hd,hr'⟩ := hu p.2 _ _ y ((abs_le.mpr hp.2).trans hm)
    (ht p hp) (mean_bound h ht y)
  have hn := bell_pos y t p
  have lift {x z : ℝ} (h : |x| ≤ z) : |x*bell y t p| ≤ z*bell y t p := by
    rw [abs_mul,abs_of_pos hn]
    exact mul_le_mul_of_nonneg_right h hn.le
  refine ⟨lift he,lift hq,?_,lift hr'⟩
  rw [l1,Flow.D,←mul_assoc]
  exact lift hd

theorem local_bound (h : Data μ U V M) (a : ℝ) :
    ∃ R B : ℝ, 0 ≤ B ∧ ∀ t ∈ Metric.ball a 1, ∀ y,
      |fit μ U V t y| ≤ B*weighted R y ∧ |firstVar μ U V t y| ≤ B*weighted R y ∧
      |secondVar μ U V t y| ≤ B*weighted R y := by
  obtain ⟨R,hr,hm,hu⟩ := radius h a
  obtain ⟨B,hb,hw⟩ := uniform_estimates h hr hm
  refine ⟨R,(B+2*B^2)*μ.real univ,by positivity,?_⟩
  intro t ht y
  let b := post μ U V t y
  let T := 1+|y|
  let P := mass μ U V t y
  have hp : 0 < P := mass_pos h t y
  have he := hw t (hu t ht) y
  have h₁ : |fit μ U V t y| ≤ B*T^2*P := mass_bound h t y (F:=cost y b t)
    (by unfold cost bell gauss atTime;fun_prop) (fun p hp => (he p hp).1)
  have h₂ : |firstVar μ U V t y| ≤ B*T^2*P := mass_bound h t y (F:=change y b t)
    (by unfold change bell gauss atTime;fun_prop) (fun p hp => (he p hp).2.1)
  have h₃ : |avg μ U V (l1 y b t)| ≤ B*T*P := mass_bound h t y
    (by unfold l1 Flow.D gauss atTime;fun_prop) (fun p hp => (he p hp).2.2.1)
  have h₄ : |avg μ U V (diag y b t)| ≤ B*T^2*P := mass_bound h t y
    (by unfold diag bell gauss atTime;fun_prop) (fun p hp => (he p hp).2.2.2)
  have h₅ : |postD μ U V t y| ≤ B*T := by
    rw [postD,abs_div,abs_of_pos hp,(div_le_iff₀ hp)]
    exact h₃
  have hc : (B+2*B^2)*T^2*P ≤ (B+2*B^2)*μ.real univ*weighted R y := by
    refine (mul_le_mul_of_nonneg_left (upper_mass h (hu t ht) y) (by positivity)).trans_eq ?_
    unfold weighted T;ring
  have hh : B*T^2*P ≤ (B+2*B^2)*T^2*P := by
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨h₁.trans (hh.trans hc),h₂.trans (hh.trans hc),le_trans ?_ hc⟩
  refine (abs_sub _ _).trans (le_trans (b:=B*T^2*P+2*(B*T)*(B*T*P)) (add_le_add h₄ ?_) ?_)
  · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₅ (by norm_num)) h₃ (abs_nonneg _)
      (by unfold T;positivity)
  · exact le_of_eq (by ring)

end Wits.Gaussian.V13.FixedPath
