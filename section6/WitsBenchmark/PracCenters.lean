/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBasin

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

theorem Forced.edge (hf : Forced f) (ha : Center f a) (he : e^2=1) :
    0.35 ≤ f (a+e*reach) := by
  have hh := (hf.cosine ha.2 he reach_pos.le (le_refl _)).1
  simpa [reach_eq] using hh

theorem Forced.radius (hf : Forced f) (ha : Center f a) (hx : x ∈ basin f a) :
    |x-a| < reach := by
  have h₀ : a ∈ basin f a := mem_connectedComponentIn (show a ∈ low f from ha.1)
  have hm (z : ℝ) (hz : z ∈ basin f a) : f z < 0.35 :=
    connectedComponentIn_subset (low f) a hz
  have hs : IsPreconnected (basin f a) := isPreconnected_connectedComponentIn
  have hr := reach_pos
  rw [abs_lt]
  constructor
  · by_contra! h
    apply (not_lt.mpr (hf.edge ha (by norm_num : (-1:ℝ)^2=1)))
    apply hm
    exact hs.Icc_subset hx h₀ ⟨by linarith,by linarith⟩
  by_contra! h
  apply (not_lt.mpr (hf.edge ha (by norm_num : (1:ℝ)^2=1)))
  apply hm
  exact hs.Icc_subset h₀ hx ⟨by linarith,by linarith⟩

theorem Forced.increase (hf : Forced f) (ha : Center f a) (hx : x ∈ basin f a) :
    f a+(0.35-f a)*(|x-a|/0.972)^2 ≤ f x := by
  have ht := (hf.radius ha hx).le
  rcases le_total a x with h|h
  · have hs := hf.coarse ha (by norm_num : (1:ℝ)^2=1) (abs_nonneg _) ht
    rwa [show a+(1:ℝ)*|x-a|=x by rw [abs_of_nonneg (sub_nonneg.mpr h)];ring] at hs
  have hs := hf.coarse ha (by norm_num : (-1:ℝ)^2=1) (abs_nonneg _) ht
  rwa [show a+(-1:ℝ)*|x-a|=x by rw [abs_of_nonpos (sub_nonpos.mpr h)];ring] at hs

end Wits.Gaussian.Local.Low
