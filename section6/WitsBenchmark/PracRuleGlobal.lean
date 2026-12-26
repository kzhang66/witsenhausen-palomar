/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleClip
public import WitsBenchmark.PracRuleRestore

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem total_missing (hf : Receiver f) :
    (∫ x in coreᶜ, payAt I94 f x) ≤ missing := by
  let k := (0.08:ℝ)*4.2*(4970.25*exp (-99.405))
  obtain ⟨hl,hr,he⟩ := ray_total
  have hi : Integrable (fun x => k*(ray x+ray (-x))) := (hl.add hr).const_mul _
  have h : (∫ x, k*(ray x+ray (-x)))=missing := by
    rw [integral_const_mul,he];rfl
  rw [← h]
  apply le_trans _ (setIntegral_le_integral hi (s:=coreᶜ) ?_)
  · apply integral_mono_ae
      (physical_int (bounded_policy reference_meas reference_bound hf)).1.integrableOn
      hi.integrableOn
    filter_upwards [ae_restrict_mem (show MeasurableSet coreᶜ from measurableSet_Icc.compl)]
      with x hx
    exact omitted_payment hf hx
  filter_upwards with x
  exact mul_nonneg (by unfold k;positivity) (add_nonneg (ray_pos _) (ray_pos _))

theorem restore_bound : benchmark ≤ optimal (aggregate priceCell (doubled pieces)) + missing := by
  apply sub_le_iff_le_add.mp
  apply below_inf
  intro f hf
  have ha := bounded_policy reference_meas reference_bound hf
  have ht : benchmark ≤ classical.cost I94 f := refit classical.source_moment.1 ha _
  obtain ⟨hi,he⟩ := physical_int ha
  rw [← he,← integral_add_compl (show MeasurableSet core from measurableSet_Icc) hi] at ht
  rw [reference_integral hf,intervalIntegral.integral_of_le (by norm_num),
      ← integral_Icc_eq_integral_Ioc]
  apply sub_le_iff_le_add.mpr
  exact ht.trans (add_le_add le_rfl (total_missing hf))

def atomOpt := optimal (aggregate estimate (doubled pieces))

theorem full_source_error :
    atomOpt-3/10^41 < benchmark ∧ benchmark < atomOpt+13/10^41 := by
  have hh := abs_lt.mp reference_quadrature
  have ht : missing < 1/10^40 := small_tail_scalar
  unfold atomOpt
  constructor
  · linarith only [hh.2,core_le]
  linarith only [hh.1,ht,restore_bound]

theorem full_source_absolute : |atomOpt-benchmark| < 13/10^41 := by
  rw [abs_lt]
  constructor <;> linarith only [full_source_error.1,full_source_error.2]

end Wits.Gaussian.Reference.Rule
