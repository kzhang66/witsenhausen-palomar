/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoJensen
public import WitsBenchmark.V14GeoWindows
public import WitsBenchmark.V14GeoBlocks

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q : ℝ}

theorem negative_income (ht : Measurable T) (hp : p.σ=5) (ha : A ≤ a)
    (hq : Q ≤ q) (hQ : 0 ≤ Q) (hw : Windows T a q) (hy : 1 ≤ y) :
    (∑ i ∈ Finset.range 25, stepWeight p A Q i * bell (y+stepShift i)) ≤
      (accum p T (a+q) (a+y) a-accum p T (a+q) (a+y) (a-2.5))/tail p (a+q) := by
  let F := fun i => -accum p T (a+q) (a+y) (a+(-lag i))/tail p (a+q)
  have h' : (∑ i ∈ Finset.range 25, stepWeight p A Q i * bell (y+stepShift i)) ≤ F 25-F 0 := by
    rw [← Finset.sum_range_sub F 25]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨h0,h1,h2⟩ := lag_range hi
    unfold F stepWeight stepShift
    rw [← sub_div,neg_sub_neg]
    apply step_lower ht hp ha hq (neg_le_neg h1) (by linarith)
    intro x hx _
    have he : x ∈ Icc (a-2.5) a := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hs : a-x ∈ Icc (0:ℝ) 4.2 := ⟨by linarith [he.2],by linarith [he.1]⟩
    have hl : lag (i+1) ∈ Icc (0:ℝ) 4.2 := ⟨h0.trans h1,by linarith⟩
    have hm := gamma_order.monotoneOn hs hl (by linarith [hx.1])
    exact ⟨le_trans (neg_le_neg hm) (hw.near x he),by linarith [hw.prior x he.2]⟩
  unfold F at h'
  rw [show lag 25 = 2.5 by norm_num [lag],show lag 0=0 by norm_num [lag],
    neg_zero,add_zero,← sub_div,neg_sub_neg,show a+(-2.5) = a-2.5 by ring] at h'
  exact h'

theorem positive_income (ht : Measurable T) (hp : p.σ=5) (ha : A ≤ a)
    (hq : Q ≤ q) (hQ : 0 ≤ Q) (hu : q ≤ 4.2) (hw : Windows T a q) (hy : 1 ≤ y) :
    weight p A Q 0 Q * bell y ≤
      (accum p T (a+q) (a+y) (a+Q)-accum p T (a+q) (a+y) a)/tail p (a+q) := by
  have he (x) (hx : x ∈ Ioc (a+0) (a+Q)) (h : x<a+q) :
      -(0:ℝ) ≤ T x-a ∧ T x-a ≤ y := by
    have hx' : a ≤ x := by linarith [hx.1]
    obtain ⟨h1,h2⟩ := hw.active x ⟨hx',h⟩
    have hs := gamma_spec (show x-a ∈ Icc (0:ℝ) 4.2 from ⟨by linarith,by linarith⟩)
    exact ⟨by linarith,by linarith [hs.1.2]⟩
  simpa only [add_zero] using step_lower ht hp ha hq hQ le_rfl he

theorem lower_envelope (ht : Measurable T) (hp : p.σ=5) (ha : A ≤ a)
    (hq : Q ≤ q) (hQ : 0 ≤ Q) (hu : q ≤ 4.2) (hw : Windows T a q) :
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
  have h4 : 0 ≤ accum p T (a+q) (a+y) (a-2.5) :=
    integral_nonneg (fun x => piece_nn T _ _ x)
  have h5 : accum p T (a+q) (a+y) (a+Q) ≤ ∫ x, piece T (a+q) (a+y) x ∂p.source :=
    setIntegral_le_integral (piece_int ht p _ _) (.of_forall fun x => piece_nn T _ _ _)
  rw [hs,prefix_integral ht]
  rw [show z = a+y by unfold y;ring]
  refine le_trans (h3.trans (add_le_add h1 h2)) ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [h4,h5]) (tpos p _).le

end Wits.Gaussian.V14.Geo
