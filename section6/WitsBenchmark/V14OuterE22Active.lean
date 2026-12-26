/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterE22Minkowski
public import WitsBenchmark.V14OuterE22Receiver

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Remote Parameters Rows Rows.Thirteen
variable {p : Parameters} {T h : ℝ → ℝ} {x a s r A u z d U : ℝ}

structure Active (p : Parameters) (T h : ℝ → ℝ) (a s r A u : ℝ) where
  f : ℝ → ℝ
  g : ℝ → ℝ
  first : a < s
  second : s ∈ Icc (31.90:ℝ) 32.04
  endcut : r ∈ Ioc (39.93:ℝ) 40.81
  length : s-a ≤ 8.35
  inward : Branch f a s
  outward : Branch g s r
  gap : retainedLower s ≤ intervalMean p g s r - intervalMean p f a s
  offset : intervalMean p g s r-s ≤ 4.15
  near : ∀ y ∈ Ioo a s, |T y-A| ≤ 0.57
  keep : EqOn T f (Ioo a s)
  full : EqOn T g (Ioo s r)
  center : ∃ b ∈ Ioo s r, g b = b
  optimal : Opt (p.k^2) (R h) r u
  jump : 4.2 ≤ u-g r
  risk : R h u < 0.22
  incoming : 3.25 < u-r → ∀ x ∈ Ioc r (r+3.25), T x ≤ u+0.074*(x-r)

namespace Active
variable (b : Active p T h a s r A u)
include b

theorem start (ht : Policy p T h) (hp : p.σ = 5) (hk : p.k^2 = 0.04) :
    Gap.Lift.Initial p T h r u ∧ 3.25 < u-r ∧ 43.18 < u := by
  have ho := (Gap.traces ht (by linarith only [b.second.2,b.endcut.1]) b.outward b.full).2
  obtain ⟨x,hx,hg⟩ := b.center
  have hh := (Gap.force hp hk ht
    ⟨by linarith only [b.second.1],by linarith only [b.second.2]⟩
    ⟨by linarith only [b.endcut.1],by linarith only [b.endcut.2]⟩
    b.outward ho hx hg b.optimal b.jump b.risk).1
  exact ⟨⟨ht,hp,by linarith only [b.endcut.1],b.optimal,b.risk,b.incoming hh⟩,
    hh,by linarith only [hh,b.endcut.1]⟩

theorem diameter : b.g r-b.g s ≤ 0.42 := by
  have hr : s ≤ r := by linarith only [b.second.2,b.endcut.1]
  linarith only [b.second.1,b.endcut.2,(b.outward.difference le_rfl le_rfl hr).2]

theorem selected {P : ℝ → ℝ} (ht : Policy p T h)
    (he : EqOn P T (Ioo a r)) (hb : InBand P r 49.4 u (u+0.52)) (U : ℝ) :
    ∃ q : Ray p P a s r A, q.Last13 U 49.4 := by
  have hr : s < r := by linarith only [b.second.2,b.endcut.1]
  have ha (x : ℝ) (hx : x ∈ Ioo a s) : P x = T x := he ⟨hx.1,hx.2.trans hr⟩
  let q : Ray p P a s r A :=
    ⟨b.f,b.g,r,r,b.first,hr,b.length,⟨hr.le,le_rfl⟩,le_rfl,b.inward,b.outward,b.gap,b.offset,
      fun y hy => by rw [ha _ hy];exact b.near _ hy,
      b.diameter,fun x hx => (ha x hx).trans (b.keep hx),
      fun x hx => by rw [he ⟨b.first.trans hx.1,hx.2⟩,b.full hx,min_eq_left hx.2.le]⟩
  exact ⟨q,Or.inr ⟨rfl,rfl,T,h,u,ht,b.full,b.optimal,b.jump,b.risk,hb⟩⟩

theorem loss (ht : Policy p T h) (hp : p.σ = 5) (hk : p.k^2 = 0.04) (hz : 47 ≤ z)
    (hw : T z-u < 0.5)
    (hs : (z = 47 ∧ d = 13.6) ∨ (z = 48.5 ∧ 44.4 ≤ u ∧ d = 11.2)) :
    (∫ x, overrun p T h z x ∂p.source) ≤ charge p z d := by
  have hh := b.start ht hp hk
  rw [overrun,integral_indicator measurableSet_Ioc]
  apply integrated_loss hh.1 hk (by linarith only [b.endcut.2,hz]) hw
  exact hs.imp (fun h => ⟨h.1,hh.2.2.le,h.2⟩) id

end Active
end Debit

end Wits.Gaussian.V14.Outer
