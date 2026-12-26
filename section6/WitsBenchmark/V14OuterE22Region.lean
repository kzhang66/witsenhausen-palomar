/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterE22Select

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Parameters Rows Rows.Thirteen Local13
variable {p : Parameters} {T h : ℝ → ℝ} {θ I z d : ℝ} {c : Cut → ℝ} {u : Bool → ℝ}

def previous (alt : Bool) (c : Cut → ℝ) := if alt then c 11 else -c 2
def fourth (alt : Bool) (c : Cut → ℝ) := if alt then c 10 else -c 3
def fixedCenter (θ : ℝ) := centers cells (argument θ)
def outgoing (alt : Bool) (θ : ℝ) := if alt then fixedCenter θ 10 else -fixedCenter θ 2
def rowValue (p : Parameters) (θ : ℝ) :=
  fittedJ (p.source.restrict (Icc (-49.4) 49.4)) 0.04 (anchorSignal θ (refcut θ))
def rowError (p : Parameters) (T : ℝ → ℝ) (θ : ℝ) (c : Cut → ℝ) (z : ℝ) :=
  norm p 49.4 (anchorSignal θ c) (stopped T z)
def gramBound (p : Parameters) (T : ℝ → ℝ) (θ : ℝ) (c : Cut → ℝ) (z : ℝ) :=
  ∃ A, A^2 = (1e-14)^2+2.3*(5e-11)^2*V p θ c ∧
    Gram p 49.4 (anchorSignal θ c) (stopped T z) (rowValue p θ)
      (part p θ c false) (part p θ c true) (V p θ c) A 1.5 1e-14

structure Region (p : Parameters) (T h : ℝ → ℝ) (θ I : ℝ) (c : Cut → ℝ) (u : Bool → ℝ) where
  policy : Remote.Policy p T h
  scale : p.σ = 5
  cost : p.k^2 = 0.04
  phaseBound : |θ-phase| ≤ 0.00026
  moved : Moved c (refcut θ)
  interior : ∀ i : Cell, 3 ≤ i.val → i.val ≤ 9 → Core (laws p c i) T (fixedCenter θ i)
  side : ∀ alt, Active p (orient alt T) (orient alt h) (fourth alt c) (previous alt c)
    (position alt c) (outgoing alt θ) (u alt)
  baseline : p.optimum ≤ I
  phasePrice : I-4.324e-23+1e-7*(θ-phase)^2 ≤ rowValue p θ

namespace Region
variable (b : Region p T h θ I c u)
include b

theorem ray (alt : Bool) : Remote.Policy p (orient alt T) (orient alt h) := by
  cases alt
  · exact Remote.reflect_policy b.policy
  exact b.policy

theorem terminal (alt : Bool) :
    Gap.Lift.Initial p (orient alt T) (orient alt h) (position alt c) (u alt) ∧
      3.25 < u alt-position alt c ∧ 43.18 < u alt :=
  (b.side alt).start (b.ray alt) b.scale b.cost

theorem stops (hz : 47 ≤ z) (hw : ∀ alt, orient alt T z-u alt < 0.5) :
    Eligible p c (fixedCenter θ) (stopped T z) := by
  have hc : Cuts c := (family (small_argument (b.phaseBound.trans (by norm_num)))).cuts c b.moved
  obtain ⟨l,hl⟩ := select_active false (b.side false) (b.ray false) b.scale b.cost hz
    (hw false) (-fixedCenter θ 0)
  obtain ⟨r,hr⟩ := select_active true (b.side true) (b.ray true) b.scale b.cost hz
    (hw true) (fixedCenter θ 12)
  refine ⟨stop_measurable b.policy.adm.sig _,fun i hi hj =>
    stop_core hc hz hi hj (b.interior i hi hj),l,r,?_,?_⟩
  · rw [b.moved.1,neg_neg]
    exact hl
  rw [b.moved.2.1]
  exact hr

theorem acquires (hz : 47 ≤ z) (hw : ∀ alt, orient alt T z-u alt < 0.5)
    (hs : ∀ alt, (z = 47 ∧ d = 13.6) ∨ (z = 48.5 ∧ 44.4 ≤ u alt ∧ d = 11.2))
    (hg : gramBound p T θ c z) :
    Costs p 49.4 (anchorSignal θ c) (stopped T z) (rowValue p θ)
      (part p θ c false) (part p θ c true) 1.5 1e-14 1e-14 (2*charge p z d) :=
  ⟨hg,h,stop_receiver b.policy b.cost (by linarith only [hz])
    ((b.side true).loss (b.ray true) b.scale b.cost hz (hw true) (hs true))
    ((b.side false).loss (b.ray false) b.scale b.cost hz (hw false) (hs false))⟩

theorem end_budget (hz : 47 ≤ z) (hw : ∀ alt, orient alt T z-u alt < 0.5)
    (hs : ∀ alt, (z = 47 ∧ d = 13.6) ∨ (z = 48.5 ∧ 44.4 ≤ u alt ∧ d = 11.2))
    (hg : gramBound p T θ c z) :
    I-p.optimum+total p θ c (rowError p T θ c z) ≤ 2*charge p z d + 4.394e-23 ∧
    Admissible (p.source.restrict (Icc (-49.4) 49.4)) (stopped T z) h := by
  refine ⟨budget b.scale b.phaseBound b.moved (b.stops hz hw) (b.acquires hz hw hs hg)
    b.phasePrice,?_⟩
  exact (stop_receiver b.policy b.cost (by linarith only [hz])
    ((b.side true).loss (b.ray true) b.scale b.cost hz (hw true) (hs true))
    ((b.side false).loss (b.ray false) b.scale b.cost hz (hw false) (hs false))).1
end Region
end Debit

end Wits.Gaussian.V14.Outer
