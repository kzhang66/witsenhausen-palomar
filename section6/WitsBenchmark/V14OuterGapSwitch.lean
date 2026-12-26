/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapPanel
public import WitsBenchmark.V14OuterPressure
public import WitsBenchmark.V14OuterTraces13
public import WitsBenchmark.V14OuterEnvelope

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

variable {p : Parameters} {s r v : ℝ} {T f h : ℝ → ℝ}

theorem jump_width (hs : s ∈ Icc (31.47:ℝ) 32.47) (hr : r ∈ Icc (39.76:ℝ) 40.99)
    (hf : Branch f s r) : f r - f s < 0.42 := by
  have hsr : s ≤ r := by linarith only [hs.2,hr.1]
  linarith only [(hf.difference le_rfl le_rfl hsr).2,hs.1,hr.2]

theorem profile (ht : Remote.Policy p T h)
    (hs : s ∈ Icc (31.47:ℝ) 32.47) (hr : r ∈ Icc (39.76:ℝ) 40.99)
    (hf : Branch f s r) (ho : ∀ x ∈ Icc s r, Opt (p.k^2) (R h) x (f x))
    (hv : Opt (p.k^2) (R h) r v) :
    Spread p T s r v (v-f r) := by
  have hsr : s ≤ r := by linarith only [hs.2,hr.1]
  refine ⟨ht.adm.sig,(signal_moment p.source_moment.1 ht.adm).1,hsr,?_⟩
  have hn : ∀ᵐ x ∂p.source, x ≠ r := by simp [ae_iff]
  filter_upwards [hn] with x hx
  refine ⟨fun h₁ => sub_le_sub_left (ordered p.Kpos (lt_of_le_of_ne h₁ hx)
      (ht.opt x) (ho r ⟨hsr,le_rfl⟩)) _,?_,fun h₁ => sub_nonpos.mpr
      (ordered p.Kpos h₁ hv (ht.opt x))⟩
  intro h₁ _
  linarith only [ordered p.Kpos h₁ (ho s ⟨le_rfl,hsr⟩) (ht.opt x),jump_width hs hr hf]

theorem jump (hp : p.σ = 5) (ht : Remote.Policy p T h)
    (hs : s ∈ Icc (31.47:ℝ) 32.47) (hr : r ∈ Icc (39.76:ℝ) 40.99)
    (hf : Branch f s r) (ho : ∀ x ∈ Icc s r, Opt (p.k^2) (R h) x (f x))
    (hv : Opt (p.k^2) (R h) r v) (hd : 4.2 ≤ v - f r) (hu : R h v < 0.22) :
    Rows.Thirteen.TailGap p s r (v - f r) := by
  have hh := profile ht hs hr hf ho hv
  rw [ht.fit] at hu
  constructor
  · by_contra! hq
    linarith only [hu,exclude74 hh hd hq (mills hp hs.2 hr.1).le]
  · intro hb
    by_contra! hq
    linarith only [hu,exclude78 hh hd hq hb]

end Gap

end Wits.Gaussian.V14.Outer
