/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapCrossPolicy
public import WitsBenchmark.V14OuterGapCrossBoxes

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Cross

variable {p : Parameters} {r s u v : ℝ} {T h : ℝ → ℝ}

theorem Crossing.jump (c : Crossing p T h r s u v)
    (hp : p.σ = 5) (hk : p.k^2 = 0.04) (hr : 39.76 ≤ r)
    (hs : s ≤ 9.66) (hd : 3.5 ≤ v-u) : 5.5 < v-u := by
  by_contra! hu
  have hm := marginA hp hr ⟨c.displacement.trans c.beyond,hs⟩ ⟨hd,hu⟩ c.before
  linarith only [hm,c.upper hk c.displacement (by linarith only [hd])]

theorem Crossing.late (c : Crossing p T h r s u v)
    (hp : p.σ = 5) (hk : p.k^2 = 0.04) (hr : 39.76 ≤ r)
    (hd : 3.5 ≤ v-u) : 47 < r+s := by
  by_contra! he
  have hs : s ≤ 7.24 := by linarith
  have hg := c.jump hp hk hr (by linarith only [hs]) hd
  have hu := below_ten c hk (by linarith only [hs,c.displacement])
  have hm := marginB hp hr ⟨c.displacement.trans c.beyond,hs⟩ ⟨hg.le,hu.le⟩ c.before
  linarith only [hm,c.upper hk c.displacement (by linarith only [hd])]

theorem Crossing.later (c : Crossing p T h r s u v)
    (hp : p.σ = 5) (hk : p.k^2 = 0.04)
    (hr : r ∈ Icc (40.34:ℝ) 40.40) (hu : 44.40 ≤ u) (hd : 3.5 ≤ v-u) :
    48.5 < r+s := by
  by_contra! he
  have hs : s ≤ 8.16 := by linarith only [he,hr.1]
  have h₁ : 4 ≤ u-r := by linarith only [hu,hr.2]
  have hg := c.jump hp hk (by linarith only [hr.1]) (by linarith only [hs]) hd
  have h₂ := below_ten c hk (by linarith only [hs,h₁])
  have hm := marginC hp hr.1 ⟨h₁.trans c.beyond,hs⟩ ⟨hg.le,h₂.le⟩ c.before
  linarith only [hm,c.upper hk h₁ (by linarith only [hd])]

end Cross
end Gap

end Wits.Gaussian.V14.Outer
