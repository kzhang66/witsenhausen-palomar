/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeSixCutAlign
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer Central
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}
namespace Strips
def remote := {x : ℝ | 40.36 < |x|}
theorem remote_meas : MeasurableSet remote :=
  measurableSet_lt measurable_const measurable_id.abs

private theorem double_tail (F : ℝ → ℝ) (hm : Measurable F) (hi : Integrable F classical.source)
    (hn : ∀ x, 0 ≤ F x) (he : ∀ x, F (-x) = F x) :
    (∫ x in remote, F x ∂classical.source) ≤ 2 * ∫ x in Ici 8.072, F (5*x) ∂noise := by
  let A := fun x : ℝ => 5*x
  let G := (Ici 8.072).indicator (fun x => F (5*x))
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
  rw [← integral_indicator remote_meas,← hs,integral_map ha.aemeasurable
    (hm.indicator remote_meas).aestronglyMeasurable]
  have hj := (integrable_map_measure (hm.indicator remote_meas).aestronglyMeasurable
    ha.aemeasurable (μ := noise)).mp (by rw [hs];exact hi.indicator remote_meas)
  apply le_trans _ (le_of_eq (show (∫ x, G x + G (-x) ∂noise) =
    2 * ∫ x in Ici 8.072, F (5*x) ∂noise by
    have heq : (∫ x, G (-x) ∂noise) = ∫ x, G x ∂noise := Remote.reflect_int 1 hg
    rw [integral_add hg' hg'',heq,two_mul]
    unfold G;rw [integral_indicator measurableSet_Ici]))
  apply integral_mono hj (hg'.add hg'')
  intro x
  change remote.indicator F (5*x) ≤ G x + G (-x)
  by_cases h : 5*x ∈ remote
  · rw [indicator_of_mem h]
    change 40.36 < |5*x| at h
    rcases lt_abs.mp h with h|h
    · exact le_add_of_le_of_nonneg (by
        unfold G;rw [indicator_of_mem (show x ∈ Ici (8.072:ℝ) from by change 8.072 ≤ x;linarith)])
        (hng (-x))
    exact le_add_of_nonneg_of_le (hng x) (by
      unfold G
      rw [indicator_of_mem (show -x ∈ Ici (8.072:ℝ) from by change 8.072 ≤ -x;linarith),mul_neg,he])
  rw [indicator_of_notMem h]
  exact add_nonneg (hng _) (hng _)


theorem remote_probability : classical.source.real remote ≤ 2e-12 := by
  have h : (2.718:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he : (1e12:ℝ) ≤ Real.exp (8.072^2/2) := by
    calc
      _ ≤ (2.718:ℝ)^30 := by norm_num
      _ ≤ Real.exp 1^30 := pow_le_pow_left₀ (by norm_num) h _
      _ ≤ _ := by rw [←Real.exp_nat_mul,Real.exp_le_exp];norm_num
  have hb : bell 8.072 < 1e-12 := by
    rw [bell_eq,Quad.shape,Real.exp_neg,←div_eq_mul_inv,div_lt_iff₀ (by positivity)]
    linarith only [V13.Fin.factor,he]
  have hm : 8.072 * TableBound.Q 8.072 ≤ bell 8.072 := by
    rw [←moment_tail,TableBound.Q,mul_comm,←smul_eq_mul,←setIntegral_const]
    exact setIntegral_mono_on (integrable_const _) Remote.centered_noise.1.integrableOn
      measurableSet_Ici (fun x hx => hx)
  have h0 := double_tail (fun _ => 1) measurable_const (integrable_const _)
    (fun _ => zero_le_one) (fun _ => rfl)
  rw [setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h0
  unfold TableBound.Q at hm
  linarith only [h0,hm,hb]

def farCharge := remote.indicator (fun _ => (7e-8:ℝ))
theorem far_bound : Bound classical.source farCharge 1.4e-13 := by
  have hm : Measurable farCharge := measurable_const.indicator remote_meas
  have eq : (fun x => farCharge x ^2) = remote.indicator (fun _ => (7e-8:ℝ)^2) := by
    funext x; by_cases h : x ∈ remote <;> simp [farCharge,h]
  refine ⟨hm,?_,?_⟩
  · rw [eq];exact (integrable_const _).indicator remote_meas
  rw [eq,integral_indicator remote_meas,setIntegral_const,smul_eq_mul]
  linarith only [remote_probability]

variable {d : Fin 12 → ℝ} {g : ℝ → ℝ}

/-- g bounds the remaining variation of the optimal branch. The phase coefficient,
the interior polynomial error and the two outer cells are charged separately. -/
theorem off_bound (ht : T ∈ classical.canonical) (hd : narrow d)
    (hg : Bound classical.source g (4*2.79e-12))
    (he : ∀ᵐ x ∂classical.source, x ∈ mid \ moved (align d) →
        |I94 x-T x| ≤ |g x| + (3e-13+1.42*1.02e-9) + farCharge x) :
    Bound classical.source (offStrip T (align d)) 1.47e-9 := by
  have hg' : Bound classical.source (fun x => |g x|) (4*2.79e-12) :=
    ⟨hg.meas.abs,by simpa only [sq_abs] using hg.int,by simpa only [sq_abs] using hg.sq⟩
  have hc : Bound classical.source (fun _ => (3e-13+1.42*1.02e-9:ℝ)) (3e-13+1.42*1.02e-9) :=
    ⟨measurable_const,integrable_const _,by simp [Measure.real]⟩
  have hb := ((hg'.add hc (by norm_num) (by norm_num)).add far_bound (by norm_num) (by norm_num))
  have hf : Measurable (offStrip T (align d)) :=
    (reference_meas.sub ht.1.sig).indicator (mid_meas.diff (covers hd).moved_meas)
  have hi : ∀ᵐ x ∂classical.source, (offStrip T (align d) x)^2 ≤
      (|g x| + (3e-13+1.42*1.02e-9) + farCharge x)^2 := by
    filter_upwards [he] with x hx
    by_cases h : x ∈ mid \ moved (align d)
    · rw [offStrip,indicator_of_mem h,firstError,←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx h) 2
    rw [offStrip,indicator_of_notMem h,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  have hint : Integrable (fun x => offStrip T (align d) x ^ 2) classical.source := by
    apply hb.int.mono' (hf.pow_const _).aestronglyMeasurable
    filter_upwards [hi] with x hx
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact ⟨hf,hint,(integral_mono_ae hint hb.int hi).trans (hb.sq.trans (by norm_num))⟩
end Strips

end Wits.Gaussian.V14.ClassicalBounds
