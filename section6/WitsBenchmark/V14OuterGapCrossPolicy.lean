/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapCrossError
public import WitsBenchmark.V14OuterGapCrossC8_M
public import WitsBenchmark.V14OuterEnvelope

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

structure Crossing (p : Parameters) (T h : ℝ → ℝ) (r s u v : ℝ) : Prop where
  policy : Remote.Policy p T h
  first : Opt (p.k^2) (R h) r u
  hit : Opt (p.k^2) (R h) (r+s) v
  stays : ∀ x ∈ Ioo r (r+s), T x ≤ u+0.50
  beyond : u-r ≤ s
  displacement : 3.25 ≤ u-r
  risk : R h u < 0.22

theorem Crossing.before (c : Crossing p T h r s u v) :
    Before p T r (r+s) v ((v-u)-0.5) := by
  have ht := c.policy
  have hs : 3.25 ≤ s := c.displacement.trans c.beyond
  refine ⟨ht.adm.sig,(signal_moment p.source_moment.1 ht.adm).1,by linarith only [hs],?_⟩
  have hn : ∀ᵐ x ∂p.source, x ≠ r+s := by simp [ae_iff]
  filter_upwards [hn] with x hx
  refine ⟨?_,?_,fun hr => sub_nonpos.mpr (ordered p.Kpos hr c.hit (ht.opt x))⟩
  · intro h₁
    obtain ⟨y,hy,hz⟩ := exists_between
      (max_lt (show r < r+s by linarith only [hs]) (lt_of_le_of_ne h₁ hx))
    linarith only [c.stays y ⟨lt_of_le_of_lt (le_max_left _ _) hy,hz⟩,
      ordered p.Kpos (lt_of_le_of_lt (le_max_right _ _) hy) (ht.opt x) (ht.opt y)]
  · intro h₁ _
    linarith only [ordered p.Kpos h₁ c.first (ht.opt x)]

theorem Crossing.upper (c : Crossing p T h r s u v)
    (hk : p.k^2 = 0.04) {D : ℝ} (hl : D ≤ u-r) (hd : 0 ≤ v-u) :
    R (post (p.source.map T)) v < Cross.upper s D (v-u) := by
  have hh := c.hit u
  rw [row,row,hk] at hh
  rw [←c.policy.fit]
  unfold Cross.upper
  linarith only [c.risk,hh,mul_le_mul_of_nonneg_right hl hd]

theorem below_ten (c : Crossing p T h r s u v)
    (hk : p.k^2 = 0.04) (hs : s-(u-r) ≤ 4.16) : v-u < 10 := by
  by_contra! hh
  have hu := c.upper hk le_rfl (by linarith)
  unfold upper at hu
  linarith only [hu,R_nn (post (p.source.map T)) v,
    mul_nonneg (by linarith : 0 ≤ v-u-10)
      (by linarith : 0 ≤ (v-u)+10-2*(s-(u-r))),hs]

end Cross
end Gap

end Wits.Gaussian.V14.Outer
