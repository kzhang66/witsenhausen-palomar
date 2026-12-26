/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatrixMass
public import WitsBenchmark.V14BridgeCoreCentral

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
variable {s : Bool} {j : Bin}

/-- Lower tests on the two possible group assignments. The same f is used
    in a straddling source bin. No unknown signal occurs in this test. -/
structure Minorant (s : Bool) (j : Bin) (w z : Window) (b : ℝ) (f : ℝ → ℝ) : Prop where
  integrable : IntegrableOn f (states s) classical.source
  sum : b ≤ ∫ x in states s, f x ∂classical.source
  lo : ∀ x ∈ states s, (j.val < 1000 → dir s x ≤ edge j + 0.001) →
    ∀ v, dir s v < 49.5 →
      f x ≤ testPrice s w (ceilingMass s 49.4 / 0.0004) x v
  hi : ∀ x ∈ states s, edge j ≤ dir s x →
    ∀ v, 49.5 ≤ dir s v →
      f x ≤ testPrice s z (ceilingMass s (edge j) / 0.9996) x v

theorem from_assignment {w z : Window} {b : ℝ} {f : ℝ → ℝ}
    (ht : T ∈ classical.canonical) (hw : Valid s T w) (hz : Valid s T z)
    (ha : Assigned s T j) (hm : Minorant s j w z b f) :
    b ≤ exactTail T s := by
  have hu : low s T ∪ high s T = states s := ray_states ht s
  have h₁ : IntegrableOn f (low s T) classical.source := hm.integrable.mono_set inter_subset_left
  have h₂ : IntegrableOn f (high s T) classical.source := hm.integrable.mono_set inter_subset_left
  have h₃ := on_group ht hw (by norm_num : (0:ℝ)<0.0004) (low_meas ht s)
    (div_le_div_of_nonneg_right (lo_mass s T) (by norm_num)) h₁
    (fun x hx => hm.lo x hx.1 (ha.lo x hx) (T x) hx.2)
  have h₄ := on_group ht hz (by norm_num : (0:ℝ)<0.9996) (high_meas ht s)
    (div_le_div_of_nonneg_right (hi_mass ha) (by norm_num)) h₂
    (fun x hx => hm.hi x hx.1 (ha.hi x hx) (T x) hx.2)
  refine hm.sum.trans ?_
  have hd : Disjoint (low s T) (high s T) := (actualRay ht s).split
  rw [←hu,setIntegral_union hd (high_meas ht s) h₁ h₂]
  exact add_le_add h₃ h₄

/-- All 1001 tests may be prepared before T is given. -/
def covers (s : Bool) (w z : Window) (b : ℝ) :=
  ∀ j, ∃ f, Minorant s j w z b f

theorem by_bins {w z : Window} {b : ℝ}
    (ht : T ∈ classical.canonical) (hw : Valid s T w) (hz : Valid s T z)
    (hc : covers s w z b) : b ≤ exactTail T s := by
  obtain ⟨j,hj⟩ := assigned ht s
  obtain ⟨f,hf⟩ := hc j
  exact from_assignment ht hw hz hj hf
end Wits.Gaussian.V14.RayProof
