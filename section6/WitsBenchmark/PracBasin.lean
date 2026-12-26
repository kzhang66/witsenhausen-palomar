/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracSpacing

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

theorem Forced.local_min (hf : Forced f) (hx : f x < 0.35) :
    ∃ a ∈ basin f x, Center f a := by
  have hr := reach_pos
  have h1 := hf.poles (x-reach)
  have h2 := hf.poles (x+reach)
  rw [sub_add_cancel,sub_sub,← two_mul] at h1
  rw [show x+reach-reach=x by ring,add_assoc,← two_mul] at h2
  have hl : 0.35 ≤ f (x-2*reach) := by linarith
  have hu : 0.35 ≤ f (x+2*reach) := by linarith
  have hh : x ∈ Icc (x-2*reach) (x+2*reach) := ⟨by linarith,by linarith⟩
  obtain ⟨b,hb,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x,hh⟩ hf.diff.continuous.continuousOn
  have hb' : f b < 0.35 := lt_of_le_of_lt (hmin hh) hx
  have h3 := hb.1.lt_of_ne (fun e => (not_lt.mpr hl) (e.symm ▸ hb'))
  have h4 := hb.2.lt_of_ne (fun e => (not_lt.mpr hu) (e ▸ hb'))
  exact ⟨b,hf.close hx hb' (abs_le.mpr ⟨by linarith,by linarith⟩),
    hb',(hmin.isLocalMin (Icc_mem_nhds h3 h4)).deriv_eq_zero⟩

theorem Forced.positive (hf : Forced f) (ha : f a < 0.35) :
    0 < deriv (deriv f) a := by
  have hh := hf.force a
  linarith only [hh,mul_pos (sq_pos_of_pos freq_pos) (sub_pos.mpr ha)]

theorem Forced.strict (hf : Forced f) (x : ℝ) :
    StrictConvexOn ℝ (basin f x) f := by
  exact strictConvexOn_of_deriv2_pos' isPreconnected_connectedComponentIn.convex
    hf.diff.continuous.continuousOn (fun _ h => hf.positive (connectedComponentIn_subset (low f) x h))

theorem Forced.grad (hf : Forced f) (x : ℝ) : StrictMonoOn (deriv f) (basin f x) := by
  apply strictMonoOn_of_deriv_pos isPreconnected_connectedComponentIn.convex
    hf.diff₂.continuous.continuousOn
  exact fun _ h => hf.positive (connectedComponentIn_subset (low f) x (interior_subset h))

theorem Forced.unique (hf : Forced f) (hx : f x < 0.35) :
    ∃! a, a ∈ basin f x ∧ Center f a := by
  obtain ⟨a,h1,h2⟩ := hf.local_min hx
  refine ⟨a,⟨h1,h2⟩,fun y hy => ?_⟩
  exact (hf.grad x).injOn hy.1 h1 (hy.2.2.trans h2.2.symm)

theorem Forced.gap (hf : Forced f) (ha : Center f a) (hu : Center f u) (hne : u ≠ a) :
    2*reach < |u-a| := by
  by_contra! hh
  exact hne ((hf.grad a).injOn (hf.close ha.1 hu.1 hh)
    (mem_connectedComponentIn ha.1) (hu.2.trans ha.2.symm))

end Wits.Gaussian.Local.Low
