/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterPosterior
public import WitsBenchmark.V14SavingNearWindow
public import WitsBenchmark.V14SavingNearLimits

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near

theorem min_incoming (hi : IncomingData T f r a) : 1.9 ≤ a-r :=
  (limits a).1.trans hi.length.1

theorem frame_from (ht : T ∈ p.canonical)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q) :
    Frame p T r a q := by
  have hq : 0 < q := lt_of_lt_of_le (by norm_num) ho.lower
  have hk := ho.slab 0 ⟨le_rfl,hq.le⟩
  simp only [sideValue,if_neg hq.ne,add_zero,mul_zero] at hk
  have ha : T a = a := by linarith only [hk.2.1,hk.2.2.2.1]
  have hm := mono_choice p.Kpos (Remote.canonical_policy ht).opt
  refine ⟨hi.jump.le,hi.traceRisk.le,Ioo_subset_Icc_self hi.offset,by linarith only [min_incoming hi],
    fun x hx => (hm hx).trans_eq ha,hq.le,?_⟩
  intro x hx
  have he : x-a < q := by linarith only [hx.2]
  have hf := ho.slab (x-a) ⟨sub_nonneg.mpr hx.1.le,he.le⟩
  simp only [sideValue,if_neg he.ne,add_sub_cancel] at hf
  exact ⟨hf.2.1,hf.2.2.2.1⟩

theorem displacement (hi : IncomingData T f r a) :
    a-T r < boundSlope a*(a-r) := by
  obtain ⟨β,_,_,_,_,he,hh,_,hs,_⟩ := hi.profile
  have hr : r < a := by linarith only [min_incoming hi]
  let G := inverseBranch f a
  have h1 : ContinuousOn G (Icc r a) := fun x hx => (hs x hx).1.continuousAt.continuousWithinAt
  obtain ⟨x,hx,hd⟩ := exists_hasDerivAt_eq_slope G (deriv G) hr h1
    (fun x hx => (hs x (Ioo_subset_Icc_self hx)).1.differentiableAt.hasDerivAt)
  have hb := hd.symm.trans_lt (hs x (Ioo_subset_Icc_self hx)).2.2
  unfold G at hb
  rwa [he,hh,div_lt_iff₀ (sub_pos.mpr hr)] at hb

def RadiusOK (a L d : ℝ) :=
  (a < 20 ∧ L ≤ 2.7 ∧ d=0.26) ∨ (a < 20 ∧ L ≤ 3.65 ∧ d=0.35) ∨ d=0.46

theorem deficit_radius (hi : IncomingData T f r a) (hd : RadiusOK a (a-r) d) :
    a-T r+0.00004 < d := by
  have hb := displacement hi
  have hl := hi.length.2
  have hh := (limits a).2.1
  unfold boundSlope at hb
  rcases hd with ⟨ha,hr,rfl⟩|⟨ha,hr,rfl⟩|rfl
  · rw [if_pos ha] at hb
    linarith
  · rw [if_pos ha] at hb
    linarith
  split at hb
  · rw [maxLength,if_pos (by linarith)] at hl
    linarith
  linarith

theorem lower_radius (ht : T ∈ p.canonical) (hp : p.σ=5)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hd : RadiusOK a (a-r) d) (hy : 1.5 ≤ y) :
    -d ≤ Packet.H p.source (Iic (a+q)) T (a+y) - a := by
  have hh := posterior_lower ht hp (by linarith only [hi.first] : 10 ≤ a)
    (min_incoming hi) ho.lower ho.upper (frame_from ht hi ho) hy
  linarith only [hh,deficit_radius hi hd]


end Wits.Gaussian.V14.Geo.OuterTrial
