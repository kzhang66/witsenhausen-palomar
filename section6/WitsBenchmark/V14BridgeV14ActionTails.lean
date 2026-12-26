/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeV14ClassicalPosterior

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {u x y z : ℝ}

theorem integrate {F : ℝ → ℝ} {a b : ℝ} (hf : Integrable F classical.source)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ x, F x ≤ a*x^2+b) :
    (∫ x in outside, F x ∂classical.source) ≤ a*1.6e-19 + b*6e-23 := by
  have h1 := (classical.source_moment.1.const_mul a).integrableOn (s := outside)
  have h2 : IntegrableOn (fun _ => b) outside classical.source := (integrable_const _).integrableOn
  have hm := integral_mono (hf.integrableOn (s := outside)) (h1.add h2) h
  apply hm.trans
  change (∫ x in outside, a*x^2+b ∂classical.source) ≤ _
  rw [integral_add h1 h2,integral_const_mul,setIntegral_const,smul_eq_mul,mul_comm _ b]
  exact add_le_add (mul_le_mul_of_nonneg_left tail_numbers.2.le ha)
    (mul_le_mul_of_nonneg_left tail_numbers.1.le hb)

theorem cross_tail (ht : T ∈ classical.canonical) :
    (∫ x in outside, row (classical.k^2) (R (classical.fit T)) x (I94 x)
      ∂classical.source) < 6e-19 := by
  have hr (x) : R (classical.fit T) (I94 x) ≤ (2+84)^2 := by
    rw [← major_mean]
    apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (major_integrable 84)
    filter_upwards with z
    exact major_bound (by norm_num : (0:ℝ) ≤ 84)
      (show |I94 x-classical.fit T (I94 x+z)| ≤ 2*|z|+84 by
        linarith only [residual ht (I94 x) z,reference_bound x])
  apply lt_of_le_of_lt (integrate (row_int (feasible_cross ht) (classical.k^2))
    (by norm_num : (0:ℝ) ≤ 0.08) (by norm_num : (0:ℝ) ≤ 7900) _) (by norm_num)
  intro x
  have hh := pow_le_pow_left₀ (abs_nonneg _) (reference_bound x) 2
  rw [sq_abs] at hh
  rw [row,show classical.k^2 = 0.04 by norm_num [classical]]
  linarith only [hr x,hh,sq_nonneg (I94 x+x)]

theorem signal_tail (ht : T ∈ classical.canonical) :
    (∫ x in outside, T x^2 ∂classical.source) < (1e-9)^2 :=
  lt_of_le_of_lt (integrate (signal_moment classical.source_moment.1 ht.1).1
    (by norm_num : (0:ℝ) ≤ 4) (by norm_num : (0:ℝ) ≤ 200)
    (fun x => (signal_and_risk ht x).1)) (by norm_num)

theorem bound_mask {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → ℝ} {I : Set Ω} {a : ℝ} (hm : Measurable F) (hi : MeasurableSet I)
    (hf : Integrable (fun x => F x^2) μ)
    (hb : (∫ x in I, F x ^ 2 ∂μ) ≤ a^2) : Bound μ (I.indicator F) a := by
  have he : (fun x => (I.indicator F x)^2) = I.indicator (fun x => F x^2) := by
    funext x;by_cases h : x ∈ I <;> simp [h]
  refine ⟨hm.indicator hi,?_,?_⟩
  · rw [he];exact hf.indicator hi
  rw [he,integral_indicator hi]
  exact hb

theorem first_tail (ht : T ∈ classical.canonical) :
    Bound classical.source (outside.indicator (firstError T)) 1.42e-9 := by
  have hi : MemLp I94 2 classical.source :=
    (memLp_two_iff_integrable_sq reference_meas.aestronglyMeasurable).mpr
      (signal_moment classical.source_moment.1 (reference_feasible classical)).1
  have hj : MemLp T 2 classical.source :=
    (memLp_two_iff_integrable_sq ht.1.sig.aestronglyMeasurable).mpr
      (signal_moment classical.source_moment.1 ht.1).1
  have hk : Integrable (fun x => (firstError T x)^2) classical.source :=
    (memLp_two_iff_integrable_sq (hi.sub hj).aestronglyMeasurable).mp (hi.sub hj)
  apply bound_mask (reference_meas.sub ht.1.sig) outside_meas hk
  apply le_trans (integrate hk (by norm_num : (0:ℝ) ≤ 8) (by norm_num : (0:ℝ) ≤ 11952) _)
    (by norm_num)
  intro x
  have hh := pow_le_pow_left₀ (abs_nonneg _) (reference_bound x) 2
  rw [sq_abs] at hh
  unfold firstError
  linarith only [hh,(signal_and_risk ht x).1,sq_nonneg (I94 x + T x)]

def pairs : Set (ℝ × ℝ) := Prod.fst ⁻¹' outside
def compare (T g : ℝ → ℝ) (w : ℝ × ℝ) :=
  executed T (classical.fit T) w - executed I94 g w

theorem second_moment (ht : T ∈ classical.canonical)
    {g : ℝ → ℝ} (hg : Admissible classical.source I94 g) :
    Integrable (fun w => compare T g w ^ 2) law := by
  have h1 := (classical.energy_integral ht.1).1
  have h2 := (classical.energy_integral hg).1
  apply ((h1.add h2).const_mul (6/classical.k^2+4)).mono'
  · have hs := ht.1.sig
    have hh := ht.1.recv
    have hr := hg.recv
    have hi := hg.sig
    unfold compare executed
    apply Measurable.aestronglyMeasurable
    fun_prop
  filter_upwards with w
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (classical.energy_comparison T
    (classical.fit T) I94 g w)

theorem by_source {F : ℝ × ℝ → ℝ} (hi : Integrable F law) :
    (∫ w in pairs, F w ∂law) =
      ∫ x in outside, (∫ z, F (x,z) ∂noise) ∂classical.source := by
  have hm : MeasurableSet pairs := measurable_fst outside_meas
  rw [← integral_indicator hm,← integral_indicator outside_meas,Reference.law,integral_prod _ (hi.indicator hm)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ outside
  · simp [pairs,h]
  simp [pairs,h]

theorem second_tail {g : ℝ → ℝ} {B a : ℝ} (ht : T ∈ classical.canonical)
    (hg : Admissible classical.source I94 g) (hb : 0 ≤ B)
    (hB : ∀ x z, |g (I94 x+z)| ≤ 2*|z|+B)
    (ha : 16.16*1.6e-19 + (816+2*(2+B)^2)*6e-23 ≤ a^2) :
    Bound law (pairs.indicator (compare T g)) a := by
  have hm : Measurable (compare T g) := by
    have hs := ht.1.sig
    have hh := ht.1.recv
    have hr := hg.recv
    have hi := hg.sig
    unfold compare executed
    fun_prop
  have hi := second_moment ht hg
  apply bound_mask hm (show MeasurableSet pairs from measurable_fst outside_meas) hi
  rw [by_source hi]
  apply le_trans _ ha
  apply integrate hi.integral_prod_left (by norm_num) (by positivity)
  intro x
  have hj : Integrable (fun z => (T x - classical.fit T (T x+z))^2) noise := by
    letI : IsProbabilityMeasure (classical.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
    exact R_integrable (post_cont _) (by norm_num : (0:ℝ) ≤ 8)
      (fun y => (posterior ht y).2.2.2) _
  have hk : Integrable (major B) noise := major_integrable B
  have hl := ((hj.const_mul (4:ℝ)).add (integrable_const (4*T x^2))).add (hk.const_mul 2)
  refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hl ?_) ?_
  · filter_upwards with z
    change (classical.fit T (T x+z)-g (I94 x+z))^2 ≤
      4*(T x-classical.fit T (T x+z))^2+4*T x^2+2*major B z
    linarith only [major_bound hb (hB x z),sq_nonneg (2*T x-classical.fit T (T x+z)),
      sq_nonneg (classical.fit T (T x+z)+g (I94 x+z))]
  change (∫ z, 4*(T x-classical.fit T (T x+z))^2+4*T x^2+2*major B z ∂noise) ≤ _
  have he : (∫ z, major B z ∂noise) = (2+B)^2 := major_mean B
  have hsum : Integrable (fun z => 4*(T x-classical.fit T (T x+z))^2+4*T x^2) noise :=
    (hj.const_mul _).add (integrable_const _)
  rw [integral_add hsum (hk.const_mul _),
    integral_add (hj.const_mul _) (integrable_const _),integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul,integral_const_mul,he]
  change 4*R (classical.fit T) (T x)+4*T x^2+2*(2+B)^2 ≤ _
  linarith only [(signal_and_risk ht x).1,(signal_and_risk ht x).2]

theorem actual_tail (ht : T ∈ classical.canonical) :
    Bound law (pairs.indicator (secondError T (classical.fit T))) 1.86e-9 :=
  second_tail ht (reference_feasible classical) (by norm_num : (0:ℝ) ≤ 76)
    (fun x z => (fitted_bound _).trans (by linarith [abs_nonneg z])) (by norm_num)

theorem moving_tail (ht : T ∈ classical.canonical) :
    Bound law (pairs.indicator (compare T (classical.fit T))) 2.41e-9 := by
  apply second_tail ht (feasible_cross ht) (by norm_num : (0:ℝ) ≤ 160) _ (by norm_num)
  intro x z
  exact (posterior ht _).2.2.2.trans (by linarith only [reference_bound x,abs_add_le (I94 x) z])
end Wits.Gaussian.V14.ClassicalBounds
