/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingFrontShape
public import WitsBenchmark.V14GeoCertFlight

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q θ : ℝ}

variable {i j α k : ℝ}

theorem future_rows (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hg : Saving.EntryGrid a (r-a) (T r-r) (R (p.fit T) (T r)) i j α k) :
    ∀ n ≤ 80, certLine α k n ∈ Icc (0:ℝ) (costAt p T (sourceKnot r n)) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hc : Continuous (p.fit T) := post_cont _
  have hm : Monotone (p.fit T) := post_mono _
  obtain ⟨B,hb,hw⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |p.fit T y| ≤ 2*|y|+B :=
    ⟨_,by have := p.hs;positivity,(Remote.canonical_policy ht).recv⟩
  have ho := (Remote.canonical_policy ht).opt
  rw [hk] at ho
  intro n hn
  let d := (n:ℝ)/10
  let e := T (r+d)-T r
  have h : 0 ≤ e := sub_nonneg.mpr (mono_choice (by norm_num) ho
    (le_add_of_nonneg_right (by unfold d;positivity)))
  have he := later_risks hc hm hb hw (ho r) h
  have hl := flight_bound (cert_flight α k) (Ico_subset_Icc_self hg.D_mem) hg.V_mem h he hn
  rw [costAt,sourceKnot,show (n:ℝ)*0.1=d by unfold d;ring,row]
  apply Icc_subset_Icc le_rfl _ hl
  refine le_of_eq ?_
  change R (p.fit T) (T r+e)+0.04*(T r-r+e-d)^2 = _
  unfold e
  rw [add_sub_cancel]
  unfold d
  ring


end Wits.Gaussian.V14.Geo.Opening
