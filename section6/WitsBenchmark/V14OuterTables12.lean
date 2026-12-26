/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWOuterFrameLeft12_M
public import WitsBenchmark.V14OuterPhase12
public import WitsBenchmark.V14OuterControl12
public import WitsBenchmark.V14OuterChain

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Twelve

theorem leftTests : PhaseTests false Left12.frame := by decide +kernel
theorem rightTests : PhaseTests true Right12.frame := by decide +kernel

theorem regions (x : ℝ) : ∃ f s, Assessed f ∧ PhaseTests s f ∧ Side s x := by
  rcases le_total x 0 with h|h
  · exact ⟨_,false,Left12.complete,leftTests,h⟩
  · exact ⟨_,true,Right12.complete,rightTests,h⟩

variable {f : Frame} {c : Cut → ℝ} {p : Parameters}
    {B : Cell → Window} {U T : ℝ → ℝ} {t : ℝ}

theorem all_pairs (h : Assessed f) (ho : ∀ i, Ordered (B i))
    (ha : ∀ k : Edge, (B k.castSucc).right (B k.succ) (pick (f.gaps k)))
    (i j : Cell) (hn : j ≠ i) : 5.39 ≤ (frameInput f).D i j ∧
      ((B i).right (B j) ((frameInput f).D i j) ∨ (B j).right (B i) ((frameInput f).D i j)) := by
  have he {i j : Cell} (hij : i < j) :
      5.39 ≤ pick (f.dist i j) ∧ f.dist i j = f.dist j i ∧
      (B i).right (B j) (pick (f.dist i j)) := by
    obtain ⟨hm,hd,hp⟩ := h.geometry.2.2.2.2.1 i j hij
    refine ⟨?_,hd,chain h.geometry.1 ho ha hij hm⟩
    have hw : (539:ℝ) ≤ f.dist i j := by exact_mod_cast hp
    unfold pick
    linarith
  change 5.39 ≤ pick (f.dist i j) ∧ _
  rcases lt_or_gt_of_ne hn with hj|hj
  · obtain ⟨hs,hx,hy⟩ := he hj
    rw [hx] at hs hy
    exact ⟨hs,Or.inr hy⟩
  · exact ⟨(he hj).1,Or.inl (he hj).2.2⟩

theorem adaptive (hp : p.σ = 5) (hc : Cuts f c) (h : Assessed f)
    (hu : Measurable U) (hv : Measurable T)
    (hf : ∀ i, ∀ᵐ x ∂laws p c i, (B i).fits (U x) (T x))
    (hw : ∀ i, (B i).short 0.42)
    (ha : ∀ k : Edge, (B k.castSucc).right (B k.succ) (pick (f.gaps k)))
    (ht : t ∈ Icc (0:ℝ) 1) :
    let φ := fun a => fittedJ (p.source.restrict (Icc (-44) 44)) 0.04 (along U T a)
    DifferentiableAt ℝ φ t ∧ DifferentiableAt ℝ (deriv φ) t ∧
      (1/2)*deriv (deriv φ) t ≥ 0.04*(∫ x in Icc (-44) 44, (T x-U x)^2 ∂p.source) := by
  have ho (i : Cell) : Ordered (B i) := by
    have : NeZero (laws p c i) := ⟨positive hc p i⟩
    obtain ⟨x,hx⟩ := (hf i).exists
    exact ⟨hx.1.1.trans hx.1.2,hx.2.1.trans hx.2.2⟩
  have he (i : Cell) : (frameInput f).W i = 0.42 := by norm_num [Input.W,frameInput,pick]
  apply fold_along (B:=B) (by norm_num) _ (all_tables hp hc h) ht
  exact ⟨split_closed p c (fun i => (hc.sep i).le) hc.start hc.finish,positive hc p,hu,hv,hf,
    fun i => by rw [he];exact hw i,all_pairs h ho ha,fun i => Or.inl (he i)⟩

end Rows.Twelve

end Wits.Gaussian.V14.Outer
