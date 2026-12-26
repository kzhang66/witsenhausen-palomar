/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterE22Restriction

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Central Parameters Rows.Thirteen Local13
variable {p : Parameters} {T S h g : ℝ → ℝ} {θ z x m : ℝ} {c : Cut → ℝ}

theorem value_at (hθ : |θ-phase| ≤ 0.003) (hc : Moved c (refcut θ))
    (alt : Bool) (hx : x ∈ Ioo (position alt c) 49.4) :
    orient alt (anchorSignal θ c) x = edge alt θ x + translate alt θ c := by
  have hf : Cuts c := (family (small_argument hθ)).cuts c hc
  cases alt
  · have he : -x ∈ Ioc (c 0) (c 1) := by
      rw [hc.1]
      change x ∈ Ioo (-c 1) 49.4 at hx
      exact ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
    change -piecewise cells (argument θ) (refcut θ) c (-x) =
      edge false θ x + -shift c (refcut θ) 0
    rw [piecewise_eq hf (i:=0) he,(edges hθ x).1,neg_add]
    rfl
  have he : x ∈ Ioc (c 12) (c 13) := by
    rw [hc.2.1]
    exact ⟨hx.1,hx.2.le⟩
  change piecewise cells (argument θ) (refcut θ) c x =
    edge true θ x + shift c (refcut θ) 12
  rw [piecewise_eq hf (i:=12) he,(edges hθ x).2]
  rfl

theorem offsets (hd : ∀ i, |diffcut c θ i| ≤ m) (alt : Bool) :
    |position alt c-nominal alt θ| ≤ m ∧ |translate alt θ c| ≤ 1.10*m := by
  cases alt
  · change |-c 1- -refcut θ 1| ≤ m ∧ |-shift c (refcut θ) 0| ≤ 1.10*m
    rw [neg_sub_neg,abs_sub_comm,abs_neg]
    exact ⟨hd 0,row_norm hd 0⟩
  exact ⟨hd 10,row_norm hd 12⟩

theorem observed (hθ : |θ-phase| ≤ 0.003) (hc : Moved c (refcut θ))
    (ht : Admissible (p.source.restrict (Icc (-49.4) 49.4)) S h)
    (alt : Bool) (ha : -49.4 ≤ position alt c) (hz : z < 49.4)
    (he : EqOn (orient alt S) T (Ioc (position alt c) z)) :
    (∫ x in Ioc (position alt c) z, (T x-edge alt θ x-translate alt θ c)^2 ∂p.source) ≤
      (norm p 49.4 (anchorSignal θ c) S)^2 := by
  refine le_trans (le_of_eq ?_) (orient_bound ht.sig (trial_measurable ..)
    (admissible_norm ht θ c) alt ha hz.le)
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  change (T x-edge alt θ x-translate alt θ c)^2 = (orient alt S x-orient alt (anchorSignal θ c) x)^2
  rw [he hx,value_at hθ hc alt ⟨hx.1,hx.2.trans_lt hz⟩,sub_add_eq_sub_sub]

theorem at_terminal (ht : Remote.Policy p T g) (alt : Bool) (θ a z q : ℝ) :
    IntegrableOn (fun x => (T x-edge alt θ x-q)^2) (Ioc a z) p.source := by
  have hc : Continuous (edge alt θ) :=
    continuous_iff_continuousAt.mpr fun x => (edge_deriv alt θ x).continuousAt
  have hi := (memLp_two_iff_integrable_sq (ht.adm.sig.sub hc.measurable).aestronglyMeasurable).mpr
    (near_integrable ht alt θ a z)
  exact (hi.sub (memLp_const q)).integrable_sq
end Debit

end Wits.Gaussian.V14.Outer
