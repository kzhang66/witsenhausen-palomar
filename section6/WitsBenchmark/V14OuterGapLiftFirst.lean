/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapLiftAvoid

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {p : Parameters} {T h : ℝ → ℝ} {r u v x : ℝ}

theorem Initial.first_crossing (h₀ : Initial p T h r u) (hk : p.k^2 = 0.04)
    (hD : 3.25 ≤ u-r) (hx : x ≤ 49.4) (hv : Opt (p.k^2) (R h) x v)
    (hd : 3.5 ≤ v-u) :
    ∃ s w, r+s ≤ x ∧ w ≤ v ∧ 3.5 ≤ w-u ∧ Cross.Crossing p T h r s u w := by
  let E := {y | ∃ w, Opt (p.k^2) (R h) y w ∧ 3.5 ≤ w-u}
  let b := sInf E
  have hx' : x ∈ E := ⟨v,hv,hd⟩
  have he : E.Nonempty := ⟨_,hx'⟩
  have lb : u ∈ lowerBounds E := by
    rintro y ⟨w,hw,hw'⟩
    exact (h₀.past hk hw hw').le
  have hb : BddBelow E := ⟨u,lb⟩
  have hu : u ≤ b := le_csInf he lb
  have hl : b ≤ x := csInf_le hb hx'
  have hw : ∃ w, w ≤ v ∧ 3.5 ≤ w-u ∧ Opt (p.k^2) (R h) b w := by
    rcases hl.eq_or_lt with his|his
    · exact ⟨v,le_rfl,hd,his.symm ▸ hv⟩
    have hh := R_cont h₀.continuous (by linarith [p.hs] : 0 ≤ 2*p.σ) h₀.policy.recv
    have hm := (right_choice p.Kpos hh h₀.policy.opt b).1
    refine ⟨_,ordered p.Kpos his hm hv,?_,hm⟩
    rw [le_sub_iff_add_le]
    apply le_csInf (nonempty_Ioi.image T)
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,⟨w,h₁,h₂⟩,hz⟩ := exists_lt_of_csInf_lt he (show sInf E < y from hy)
    exact (le_sub_iff_add_le.mp h₂).trans (ordered p.Kpos hz h₁ (h₀.policy.opt y))
  obtain ⟨w,hw,hj,ho⟩ := hw
  refine ⟨b-r,w,by rwa [add_sub_cancel],hw,hj,h₀.policy,h₀.first,by rwa [add_sub_cancel],
    ?_,sub_le_sub_right hu _,hD,h₀.trace⟩
  rw [add_sub_cancel]
  intro y hy
  have hh := h₀.avoid hk hD (hy.2.le.trans (hl.trans hx)) (h₀.policy.opt y)
  rcases hh with ha|ha
  · linarith only [ha]
  · exact False.elim ((not_lt_of_ge (csInf_le hb (show y ∈ E from
      ⟨T y,h₀.policy.opt y,ha.le⟩))) hy.2)

end Lift
end Gap

end Wits.Gaussian.V14.Outer
