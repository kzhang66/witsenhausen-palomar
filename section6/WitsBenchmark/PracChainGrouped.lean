/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainFrontiers

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

open Parameters
variable {D : Vertex → ℤ} {T : ℝ → ℝ}

def CheckEnds (D : Vertex → ℤ) :=
  ∀ u v, 200 ≤ coord v-coord u →
    ∃ u' v' w, sameBucket u u' ∧ sameBucket v v' ∧ sameBucket v w ∧
      left100 D u' ≤ left100 D u ∧ right100 D v' ≤ right100 D v ∧
      reverse100 D w ≤ reverse100 D v ∧ endpoints D u' v' w

structure IntegerChecks (D : Vertex → ℤ) : Prop where
  vertices : ∀ v, singleTest D v
  long : CheckEnds D
  short : CheckFrontiers D

theorem checks_labels (h : IntegerChecks D) : Labels D := by
  apply integer_criterion.mpr
  refine ⟨h.vertices,?_,fun _ _ he hs => frontiers_ok h.short he hs⟩
  intro u v hh
  obtain ⟨_,_,_,h1,h2,_,ha,hb,hc,he⟩ := h.long _ _ hh
  exact compare_ends h1 h2 ha hb hc he

theorem checks_equivalent : IntegerChecks D ↔ Labels D := by
  refine ⟨checks_labels,?_⟩
  intro hd
  obtain ⟨hv,hl,hs⟩ := integer_criterion.mp hd
  constructor
  · exact hv
  · intro u v hh
    exact ⟨u,v,v,same_bucket_refl _,same_bucket_refl _,same_bucket_refl _,le_rfl,le_rfl,le_rfl,
      endpoints_iff hh (same_bucket_refl _) hl⟩
  intro u v he hh j
  exact ⟨u,v,⟨rfl,rfl⟩,⟨rfl,rfl⟩,le_rfl,le_rfl,le_rfl,le_rfl,
    (trial_exact u v).mp (hs _ _ he hh) j⟩

theorem path_bound_checked (hs : p.σ=5) (hk : p.k^2=0.04) (h : IntegerChecks D) :
    0.16577160197 < p.optimum ∧ Tests costs.program D :=
  ⟨S1_lower hs hk (lower_amount (checks_labels h)), tests_of_labels (checks_labels h)⟩

theorem clustered_checked (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (h : IntegerChecks D) (hu : p.optimum ≤ 0.166922311) :
    Located (R (p.fit T)) ∧
    (∀ a z, Neighbors (R (p.fit T)) a z → Meets a z 4 → SingleSwitch (R (p.fit T)) a z) ∧
    ∃ S, CompleteCenters S (R (p.fit T)) ∧
      ((coreSet S).card = 1 ∨ (coreSet S).card = 2) ∧
      (∃ a z, Consecutive S a z ∧ a < -4 ∧ -4 ≤ z ∧ -11.222 < a ∧ R (p.fit T) a < 0.16) ∧
      (∃ a z, Consecutive S a z ∧ a ≤ 4 ∧ 4 < z ∧ z < 11.222 ∧ R (p.fit T) z < 0.16) :=
  central_from_S1 ht hs hk hu (path_bound_checked hs hk h).2

end Wits.Gaussian.Local.Chain
