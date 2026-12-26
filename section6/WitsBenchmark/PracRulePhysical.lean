/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleCover_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Parameters
variable {T : ℝ → ℝ}

theorem anchor_abs (x : ℝ) : |anchorSignal x| ≤ 65 := by
  have h {cs : List Piece} (hs : ∀ c ∈ cs, ValidCell c) : |choose 0 cs x| ≤ 65 := by
    induction cs with
    | nil => norm_num [choose]
    | cons c cs ih =>
      rw [choose]
      split
      · exact (small_real (hs c List.mem_cons_self).2.2.2 _).le
      exact ih fun d hd => hs d (List.mem_cons_of_mem _ hd)
  exact h all_anchor.2

theorem bounded_policy (ht : Measurable T) (hb : ∀ x, |T x| ≤ B) (hf : Receiver f) :
    Admissible classical.source T f := by
  have h0 := classical.bounded_feasible ht hb
  refine ⟨ht,hf.1,h0.effort,?_⟩
  have hm := hf.1
  refine (integrable_const ((B+65)^2)).mono' ?_ (.of_forall fun z => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold squareErr
    fun_prop
  rw [squareErr,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hh := (abs_sub _ _).trans (add_le_add (hb z.1) (hf.2 (T z.1+z.2)))
  simpa using pow_le_pow_left₀ (abs_nonneg _) hh 2

set_option backward.isDefEq.respectTransparency false in
theorem physical_int (h : Admissible classical.source T f) :
    Integrable (payAt T f) ∧ (∫ x, payAt T f x) = classical.cost T f := by
  have hi := row_int h 0.04
  have he := (J_row h 0.04).symm
  rw [source,gaussianReal_of_var_ne_zero _ classical.Vpos,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  have hh : (∫ x, row 0.04 (R f) x (T x) ∂classical.source) =
      classical.cost T f := by
    rw [cost,show classical.k^2=(0.04:ℝ) by norm_num [classical]]
    exact he
  rw [source,integral_gaussianReal_eq_integral_smul classical.Vpos] at hh
  simp only [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..),smul_eq_mul] at hi hh
  exact ⟨hi,hh⟩

theorem reference_integral (hf : Receiver f) :
    aggregate priceCell (doubled pieces) f = ∫ x in (-70.5:ℝ)..70.5, payAt I94 f x :=
  joined_cells ref_partition ref_match
    ((physical_int (bounded_policy reference_meas reference_bound hf)).1.intervalIntegrable)

theorem anchor_integral (hf : Receiver f) :
    aggregate priceCell cellsD f = ∫ x in (-49.4:ℝ)..49.4, payAt anchorSignal f x :=
  joined_cells arc_chain anchor_match
    ((physical_int (bounded_policy (choose_meas _ _) anchor_abs hf)).1.intervalIntegrable)

end Wits.Gaussian.Reference.Rule
