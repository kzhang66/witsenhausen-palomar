/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRulePhysical
public import Wits.Uniform

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Wits.Uniform

theorem clip_cost (hv : |v| ≤ 65) (z : ℝ) :
    (v-clip 65 z)^2 ≤ (v-z)^2 := by
  have hs := abs_le.mp hv
  unfold clip
  rcases le_total z (-65) with hl|hl
  · rw [min_eq_right (by linarith),max_eq_left hl]
    nlinarith [sq_nonneg (z+65)]
  rcases le_total z 65 with hu|hu
  · rw [min_eq_right hu,max_eq_right hl]
  rw [min_eq_left hu,max_eq_right (by norm_num : (-65:ℝ) ≤ 65)]
  nlinarith [sq_nonneg (z-65)]

def cutRecv (y : ℝ) := clip 65 (recv classical y)

theorem receiver_cont : Continuous (recv classical) := by
  letI : IsProbabilityMeasure (classical.source.map I94) :=
    (Measure.isProbabilityMeasure_map_iff reference_meas.aemeasurable).mpr inferInstance
  exact post_cont _

theorem cut_good : Receiver cutRecv := by
  have hc := receiver_cont
  refine ⟨?_,fun _ => clip_bd (by norm_num) _⟩
  apply Continuous.measurable
  unfold cutRecv clip
  fun_prop

theorem clip_lowers (hx : x ∈ Ioo (-70.5:ℝ) 70.5) :
    payAt I94 cutRecv x ≤ payAt I94 (recv classical) x := by
  have hsig : |I94 x| ≤ 65 := by
    by_cases he : x=0
    · rw [I94,odd,if_pos he];norm_num
    exact (reference_inside hx he).le
  have hm := (signal_moment classical.source_moment.1 (reference_feasible classical)).2.1
  letI : IsProbabilityMeasure (classical.source.map I94) :=
    (Measure.isProbabilityMeasure_map_iff reference_meas.aemeasurable).mpr inferInstance
  have hg := post_growth hm
  have hi := R_integrable receiver_cont (Real.sqrt_nonneg _) hg (I94 x)
  unfold payAt row
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (gaussianPDFReal_nonneg ..)
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi
    (.of_forall fun _ => clip_cost hsig _)

theorem core_le : optimal (aggregate priceCell (doubled pieces)) ≤ benchmark := by
  have h1 := physical_int (bounded_policy reference_meas reference_bound cut_good)
  have h2 := physical_int (reference_feasible classical)
  apply (inf_below (price_nonnegative all_reference.2) cut_good).trans
  rw [reference_integral cut_good,intervalIntegral.integral_of_le (by norm_num),
    benchmark,← h2.2]
  apply le_trans _ (setIntegral_le_integral h2.1 (s:=Ioc (-70.5) 70.5)
    (.of_forall fun _ => mul_nonneg (gaussianPDFReal_nonneg ..)
      (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (R_nn _ _))))
  apply integral_mono_ae h1.1.integrableOn h2.1.integrableOn
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 70.5 := by simp [ae_iff]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(-70.5:ℝ)) (b:=70.5)),
    ae_restrict_of_ae hne] with x hx hn
  exact clip_lowers ⟨hx.1,lt_of_le_of_ne hx.2 hn⟩

end Wits.Gaussian.Reference.Rule
