/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeAllRepresentatives

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.MatrixProof
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000
variable {θ a t x y z : ℝ} {v : Fin 14 → ℝ}
open Remote Reference Inward
variable {S T h : ℝ → ℝ}

theorem neg_source : MeasurePreserving (fun x : ℝ => -x) classical.source classical.source :=
  ⟨measurable_neg,reflect_map _⟩

theorem both_preserve : MeasurePreserving Orient.both Reference.law Reference.law :=
  neg_source.prod (show MeasurePreserving (fun z : ℝ => -z) noise noise from
    ⟨measurable_neg,reflect_map _⟩)

theorem square_flip (T h : ℝ → ℝ) :
    squareErr (flipLaw T) (flipLaw h) = (squareErr T h) ∘ Orient.both := by
  funext w
  simp only [squareErr,Orient.both,Function.comp_apply,Prod.map_fst,Prod.map_snd,
    flipLaw,neg_add_rev,neg_neg]
  rw [add_comm (-w.2),neg_sub_neg]
  ring

theorem effort_flip (T : ℝ → ℝ) :
    (fun x => (flipLaw T x-x)^2) = (fun x => (T x-x)^2) ∘ (fun x => -x) := by
  funext x
  simp only [flipLaw,Function.comp_apply]
  ring

theorem admissible_flip (hT : Admissible classical.source T h) :
    Admissible classical.source (flipLaw T) (flipLaw h) := by
  refine ⟨(hT.sig.comp measurable_neg).neg,(hT.recv.comp measurable_neg).neg,?_,?_⟩
  · rw [effort_flip]
    exact (neg_source.integrable_comp hT.effort.aestronglyMeasurable).mpr hT.effort
  rw [square_flip]
  exact (both_preserve.integrable_comp hT.est.aestronglyMeasurable).mpr hT.est

theorem cost_flip (hT : Admissible classical.source T h) :
    classical.cost (flipLaw T) (flipLaw h) = classical.cost T h := by
  unfold Parameters.cost J
  rw [effort_flip,square_flip]
  have hm := hT.sig
  have hn := hT.recv
  rw [show (∫ x, ((fun x => (T x-x)^2) ∘ (fun x => -x)) x ∂classical.source) =
      ∫ x, (T x-x)^2 ∂classical.source from
      reflect_int _ (show Measurable (fun x => (T x-x)^2) by fun_prop)]
  congr 1
  exact Orient.change (squareErr T h) (by unfold squareErr;fun_prop)

theorem flip_flip (T : ℝ → ℝ) : flipLaw (flipLaw T) = T := by
  funext x;simp [flipLaw]

theorem flip_ae (he : S =ᵐ[classical.source] T) :
    flipLaw S =ᵐ[classical.source] flipLaw T := by
  have hm : S =ᵐ[classical.source.map (fun x => -x)] T := by
    rw [neg_source.map_eq];exact he
  filter_upwards [ae_of_ae_map measurable_neg.aemeasurable hm] with x hx
  exact congrArg Neg.neg hx

theorem reflect_rep (ht : T ∈ classical.canonical) :
    ∃ U ∈ classical.canonical, flipLaw T =ᵐ[classical.source] U := by
  obtain ⟨r,hr,he⟩ := classical.exact_optimal_rep (admissible_flip ht.1)
    ((cost_flip ht.1).trans ht.2.1)
  exact ⟨_,(classical.in_canonical hr).1,he.1⟩
end Wits.Gaussian.V14.MatrixProof
