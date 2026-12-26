/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingFrontMean_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q θ : ℝ}
theorem negative_income (ht : Measurable T) (hp : p.σ=5) (ha : A ≤ a)
    (hq : Q ≤ q) (hQ : 0 ≤ Q) (hw : Saving.Front.Window T a q) (hy : 1 ≤ y) :
    (∑ i ∈ Finset.range 27, stepWeight p A Q i * bell (y+stepShift i)) ≤
      (accum p T (a+q) (a+y) a-accum p T (a+q) (a+y) (a-2.7))/tail p (a+q) := by
  let F := fun i => -accum p T (a+q) (a+y) (a+(-lag i))/tail p (a+q)
  have h' : (∑ i ∈ Finset.range 27, stepWeight p A Q i * bell (y+stepShift i)) ≤ F 27-F 0 := by
    rw [← Finset.sum_range_sub F 27]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨h0,h1,h2⟩ := lag_range hi
    unfold F stepWeight stepShift
    rw [← sub_div,neg_sub_neg]
    apply step_lower ht hp ha hq (neg_le_neg h1) (by linarith)
    intro x hx _
    have he : x ∈ Icc (a-2.7) a := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    exact ⟨by linarith only [hw.near x he,hx.1],by linarith [hw.prior x he.2]⟩
  unfold F at h'
  rw [show lag 27 = 2.7 by norm_num [lag],show lag 0=0 by norm_num [lag],
    neg_zero,add_zero,← sub_div,neg_sub_neg,show a+(-2.7) = a-2.7 by ring] at h'
  exact h'

theorem positive_income (ht : Measurable T) (hp : p.σ=5) (ha : A ≤ a)
    (hq : Q ≤ q) (hQ : 0 ≤ Q) (hu : q ≤ 4.2) (hw : Saving.Front.Window T a q) (hy : 1 ≤ y) :
    weight p A Q 0 Q * bell y ≤
      (accum p T (a+q) (a+y) (a+Q)-accum p T (a+q) (a+y) a)/tail p (a+q) := by
  have he (x) (hx : x ∈ Ioc (a+0) (a+Q)) (h : x<a+q) :
      -(0:ℝ) ≤ T x-a ∧ T x-a ≤ y := by
    have hx' : a ≤ x := by linarith [hx.1]
    obtain ⟨h1,h2⟩ := hw.active x ⟨hx',h⟩
    exact ⟨by linarith,by linarith⟩
  simpa only [add_zero] using step_lower ht hp ha hq hQ le_rfl he

theorem lower_envelope (ht : Measurable T) (hp : p.σ=5) (ha : A ≤ a)
    (hq : Q ≤ q) (hQ : 0 ≤ Q) (hu : q ≤ 4.2) (hw : Saving.Front.Window T a q) :
    ∀ y ∈ Ici (a+1), M₀ p A Q * φ (a-meanShift p A Q) y ≤ Packet.P p.source (Iic (a+q)) T y := by
  intro z hz
  let y := z-a
  have hy : 1 ≤ y := by unfold y;linarith [show a+1 ≤ z from hz]
  have hs : φ (a-meanShift p A Q) z = bell (y+meanShift p A Q) := by
    unfold φ bell y
    rw [normalize,normalize]
    unfold W
    ring_nf
  have h1 := negative_income ht hp ha hq hQ hw hy
  have h2 := positive_income ht hp ha hq hQ hu hw hy
  have h3 := shifted_jensen p A hQ hy
  have h4 : 0 ≤ accum p T (a+q) (a+y) (a-2.7) :=
    integral_nonneg (fun x => piece_nn T _ _ x)
  have h5 : accum p T (a+q) (a+y) (a+Q) ≤ ∫ x, piece T (a+q) (a+y) x ∂p.source :=
    setIntegral_le_integral (piece_int ht p _ _) (.of_forall fun x => piece_nn T _ _ _)
  rw [hs,prefix_integral ht]
  rw [show z = a+y by unfold y;ring]
  refine le_trans (h3.trans (add_le_add h1 h2)) ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [h4,h5]) (tpos p _).le

end Wits.Gaussian.V14.Geo.Opening
