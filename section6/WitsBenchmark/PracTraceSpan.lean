/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracSidesFull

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

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

def TraceProfile (f : ℝ → ℝ) (r u b α β : ℝ) :=
  let G := inverseBranch f b
  Center f b ∧ u ∈ basin f b ∧ u < b ∧ f b < f u ∧ G r = u ∧ G b = b ∧
  (∀ x ∈ Ioc r b, OneSide f b x) ∧
  (∀ x ∈ Icc r b, AnalyticAt ℝ G x ∧ 0 < deriv G x ∧ deriv G x < α) ∧
  (b-u)/(u-r) < β

theorem center_before (hf : Forced f) (hb : Center f b)
    (hu : u ∈ basin f b) (hn : u ≤ q) (he : 0 < deriv f q) : b < q := by
  by_contra! h
  have h1 : b ∈ basin f b := mem_connectedComponentIn hb.1
  have hq : q ∈ basin f b := isPreconnected_connectedComponentIn.ordConnected.out hu h1 ⟨hn,h⟩
  exact (not_lt_of_ge ((hf.grad b).monotoneOn hq h1 h)) (hb.2.trans_lt he)

theorem ratio_by_slope {G : ℝ → ℝ} (hr : r < u) (hu : u < b) (he : G r = u) (hh : G b = b)
    (hs : ∀ x ∈ Icc r b, AnalyticAt ℝ G x ∧ 0 < deriv G x ∧ deriv G x < α)
    (ha : α < 1) (hab : α ≤ β*(1-α)) : (b-u)/(u-r) < β := by
  have h0 := hr.trans hu
  have h1 : ContinuousOn G (Icc r b) := fun x hx => (hs _ hx).1.continuousAt.continuousWithinAt
  obtain ⟨x,hx,hd⟩ := exists_hasDerivAt_eq_slope G (deriv G) h0 h1
    (fun x hx => (hs x (Ioo_subset_Icc_self hx)).1.differentiableAt.hasDerivAt)
  have ht := hd.symm.trans_lt (hs x (Ioo_subset_Icc_self hx)).2.2
  rw [he,hh,div_lt_iff₀ (sub_pos.mpr h0)] at ht
  rw [div_lt_iff₀ (sub_pos.mpr hr)]
  have hb := mul_le_mul_of_nonneg_right hab (sub_pos.mpr hr).le
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr ha).le
  linarith only [ht,hb]

end Wits.Gaussian.Local.Low
