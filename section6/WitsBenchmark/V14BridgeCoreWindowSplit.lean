/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreAnchorCost
public import WitsBenchmark.V13EndPathZAnchors_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Link
open Parameters Search Reference V13 V13.FixedPath V13.Flow
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

open Rule
variable {θ : ℝ} {v : Fin 14 → ℝ}

theorem endpoint_pair (θ : ℝ) (h₀ : v 0 = 0) (h₁ : v 13 = 0) : ends θ v := by
  have he := anchored_switches θ
  change displaced θ v 0 = -49.4 ∧ displaced θ v 13 = 49.4
  simp only [displaced,h₀,h₁,add_zero,he.1,he.2.1,and_self]

theorem window_admissible (ht : T ∈ classical.canonical) :
    Admissible coreLaw T (classical.fit T) ∧
    Admissible classical.source T (post (coreLaw.map T)) ∧
    Admissible coreLaw T (post (coreLaw.map T)) := by
  haveI := core_prob
  have hm := ht.1.sig
  haveI := (Measure.isProbabilityMeasure_map_iff (μ:=classical.source) hm.aemeasurable).mpr inferInstance
  haveI := (Measure.isProbabilityMeasure_map_iff (μ:=coreLaw) hm.aemeasurable).mpr inferInstance
  obtain ⟨h₂,hν,_⟩ := signal_moment classical.source_moment.1 ht.1
  have hc : Admissible coreLaw T (classical.fit T) :=
    Packet.moment_policy core_moment hm (Packet.cond_integrable core_pos h₂)
      (post_cont _) (Real.sqrt_nonneg _) (post_growth hν)
  have hr := (signal_moment core_moment hc).2.1
  exact ⟨hc,Packet.moment_policy classical.source_moment.1 hm h₂ (post_cont _)
    (Real.sqrt_nonneg _) (post_growth hr),fitted_admissible core_moment hc⟩

def outsideCost (T : ℝ → ℝ) :=
  ∫ x in coreDᶜ, row 0.04 (R (classical.fit T)) x (T x) ∂classical.source

def saving (T : ℝ → ℝ) :=
  mass * ∫ y, (classical.fit T y - post (coreLaw.map T) y)^2 * Gaussian.density (coreLaw.map T) y

theorem exact_split (he : ends θ v) (ht : T ∈ classical.canonical) :
    classical.optimum - finalCost θ v T = saving T + outsideCost T := by
  haveI := core_prob
  obtain ⟨ha,hb,hc⟩ := window_admissible ht
  have eq := ht.2.1
  rw [Parameters.cost,show classical.k^2=0.04 by norm_num [classical],J_row ht.1,
    ←integral_add_compl (show MeasurableSet coreD from measurableSet_Icc) (row_int ht.1 _),
    restricted,←J_row ha,projection_formula core_moment ha] at eq
  rw [←eq,window_identity he hb hc,restricted,←J_row hc,saving,outsideCost]
  ring

theorem first_pass (he : ends θ v) (ht : T ∈ classical.canonical) :
    finalCost θ v T ≤ classical.optimum := by
  haveI := core_prob
  haveI := (Measure.isProbabilityMeasure_map_iff (μ:=coreLaw) ht.1.sig.aemeasurable).mpr inferInstance
  rw [←sub_nonneg,exact_split he ht]
  refine add_nonneg (mul_nonneg positive_mass.le (integral_nonneg fun y =>
    mul_nonneg (sq_nonneg _) (density_pos _ y).le)) ?_
  exact integral_nonneg fun x =>
    add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (R_nn _ _)

end Wits.Gaussian.V14.Link
