/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Wits.BoxConclusions
public import Wits.V13FiniteLog
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {u x y z : ℝ}

/-- Exact rationals at 49.4/5. The exponential bound follows from
a lower Taylor bound at 1 and the tangent bound at 0.1009. -/
theorem at_cut :
    bell 9.88 < 2.8e-22 ∧ TableBound.Q 9.88 < 2.84e-23 := by
  have h : (2.718:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h' : (1.1009:ℝ) ≤ Real.exp 0.1009 := by linarith [Real.add_one_le_exp (0.1009:ℝ)]
  have hx : (1.45e21:ℝ) < Real.exp (9.88^2/2) := by
    calc
      _ < (2.718:ℝ)^48 * 1.1009^8 := by norm_num
      _ ≤ Real.exp 1 ^ 48 * Real.exp 0.1009 ^ 8 :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) h _) (pow_le_pow_left₀ (by norm_num) h' _)
          (by norm_num) (by positivity)
      _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add];norm_num
  have hb : bell 9.88 < 2.8e-22 := by
    rw [bell_eq,Quad.shape,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
    linarith only [V13.Fin.factor,hx]
  have hm : 9.88*TableBound.Q 9.88 ≤ bell 9.88 := by
    rw [← moment_tail,TableBound.Q,mul_comm,← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on (integrable_const _) Remote.centered_noise.1.integrableOn
      measurableSet_Ici (fun x hx => hx)
  exact ⟨hb,by linarith⟩

def outside := {x : ℝ | 49.4 < |x|}
theorem outside_meas : MeasurableSet outside :=
  measurableSet_lt measurable_const measurable_id.abs

theorem sym_tail (F : ℝ → ℝ) (hm : Measurable F) (hi : Integrable F classical.source)
    (hn : ∀ x, 0 ≤ F x) (he : ∀ x, F (-x) = F x) :
    (∫ x in outside, F x ∂classical.source) ≤ 2 * ∫ x in Ici 9.88, F (5*x) ∂noise := by
  let A := fun x : ℝ => 5*x
  let G := (Ici 9.88).indicator (fun x => F (5*x))
  have ha : Measurable A := by unfold A;fun_prop
  have hs : noise.map A = classical.source := rescaled classical
  have hg : Measurable G := (hm.comp ha).indicator measurableSet_Ici
  have hg' : Integrable G noise := by
    have hi' : Integrable F (noise.map A) := hs.symm ▸ hi
    exact ((integrable_map_measure hm.aestronglyMeasurable ha.aemeasurable).mp hi').indicator
      measurableSet_Ici
  have hg'' : Integrable (fun x => G (-x)) noise := by
    have hx : noise.map (fun x => -x) = noise := Remote.reflect_map _
    exact (integrable_map_measure hg.aestronglyMeasurable measurable_neg.aemeasurable).mp (by rwa [hx])
  have hng (x : ℝ) : 0 ≤ G x := indicator_nonneg (fun _ _ => hn _) x
  rw [← integral_indicator outside_meas,← hs,integral_map ha.aemeasurable
    (hm.indicator outside_meas).aestronglyMeasurable]
  have hj := (integrable_map_measure (hm.indicator outside_meas).aestronglyMeasurable
    ha.aemeasurable (μ := noise)).mp (by rw [hs];exact hi.indicator outside_meas)
  apply le_trans _ (le_of_eq (show (∫ x, G x + G (-x) ∂noise) =
    2 * ∫ x in Ici 9.88, F (5*x) ∂noise by
    have heq : (∫ x, G (-x) ∂noise) = ∫ x, G x ∂noise := Remote.reflect_int 1 hg
    rw [integral_add hg' hg'',heq,two_mul]
    unfold G;rw [integral_indicator measurableSet_Ici]))
  apply integral_mono hj (hg'.add hg'')
  intro x
  change outside.indicator F (5*x) ≤ G x + G (-x)
  by_cases h : 5*x ∈ outside
  · rw [indicator_of_mem h]
    change 49.4 < |5*x| at h
    rcases lt_abs.mp h with h|h
    · exact le_add_of_le_of_nonneg (by
        unfold G;rw [indicator_of_mem (show x ∈ Ici (9.88:ℝ) from by change 9.88 ≤ x;linarith)])
        (hng (-x))
    exact le_add_of_nonneg_of_le (hng x) (by
      unfold G
      rw [indicator_of_mem (show -x ∈ Ici (9.88:ℝ) from by change 9.88 ≤ -x;linarith),mul_neg,he])
  rw [indicator_of_notMem h]
  exact add_nonneg (hng _) (hng _)

theorem tail_numbers :
    classical.source.real outside < 6e-23 ∧
    (∫ x in outside, x^2 ∂classical.source) < 1.6e-19 := by
  obtain ⟨hb,hq⟩ := at_cut
  have h0 := sym_tail (fun _ => 1) measurable_const (integrable_const _)
    (fun _ => zero_le_one) (fun _ => rfl)
  rw [setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h0
  have h1 := sym_tail (fun x => x^2) (by fun_prop) classical.source_moment.1
    (fun _ => sq_nonneg _) (fun _ => neg_sq _)
  have h2 := Resolution.tail_two 9.88
  rw [integral_sub (noise_int 2).integrableOn (integrable_const _),setIntegral_const,
    smul_eq_mul,mul_one] at h2
  simp_rw [mul_pow,integral_const_mul] at h1
  unfold TableBound.Q at hq
  exact ⟨by linarith only [h0,hq],by linarith only [h1,h2,hq,hb]⟩
end Wits.Gaussian.V14.ClassicalBounds
