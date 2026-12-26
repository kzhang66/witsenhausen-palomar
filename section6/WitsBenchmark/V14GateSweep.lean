/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GateSum

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 25000
variable {p : Parameters} {s i j k z l t r : ℕ} {m L β ξ c a b : ℝ} {next : Bool}

/-- Each initial risk interval is cut at this index. The second pass uses only
the same lower bound as the first. It never feeds data back to the first. -/
def cut (s i j : ℕ) := threshold (level s j) (5*(i/5)) i j
def start (next : Bool) (s i j : ℕ) := max (lo next s i j) (cut s i j)

theorem level_pos (s j : ℕ) : 0 < level s j := by
  have hx : width s ≤ origin s := by unfold width origin;split <;> omega
  have hs : 400 ≤ origin s := by unfold origin;omega
  have ht : 76 ≤ width s := by unfold width; split <;> decide
  have h : origin s - width s + 76 ≤ origin s := by omega
  have h₁ : 40000 + (origin s - width s)^2 ≤ (origin s+j)^2 := by
    have hn : 300 ≤ origin s - width s := by unfold origin width;split <;> omega
    have hh : (origin s-width s+76)^2 ≤ (origin s+j)^2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith only [hh,hn]
  unfold level
  omega

theorem truncate (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hi : 101 ≤ i) (hj : j ≤ 229) (f : ℕ) :
    Failed p s i j f (cut s i j) m L β ξ c :=
  failed hp hc (l:=5*(i/5)) (z:=level s j) (by omega) (by omega) (by omega)
    hi hj (level_pos _ _) le_rfl le_rfl f

theorem removed (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hi : 101 ≤ i) (hj : j ≤ 229) (f : ℕ) :
    Covered p next s i j f (cut s i j) m L β ξ c :=
  solved hp (truncate hp hc hi hj f)

theorem covered_iff (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hi : 101 ≤ i) (hj : j ≤ 229) :
    Covered p next s i j (lo next s i j) (FineGate.hi next s i j) m L β ξ c ↔
    Covered p next s i j (start next s i j) (FineGate.hi next s i j) m L β ξ c := by
  constructor
  · intro h q hq
    obtain ⟨ha,hb⟩ := mem_Ico.mp hq
    exact h q (mem_Ico.mpr ⟨(le_max_left _ _).trans ha,hb⟩)
  intro h q hq
  obtain ⟨ha,hb⟩ := mem_Ico.mp hq
  rcases lt_or_ge q (cut s i j) with hlt|hge
  · exact removed hp hc hi hj _ q (mem_Ico.mpr ⟨ha,hlt⟩)
  exact h q (mem_Ico.mpr ⟨max_le ha hge,hb⟩)

/-- The two iterations need only the parts of each interval at or above cut. -/
def Rest (p : Parameters) (next : Bool) : Prop :=
  ∀ s < 124, ∀ j ∈ Ico (firstJ s) (endJ s), ∀ i ∈ Ico 101 480,
    start next s i j < hi next s i j →
    ∀ (m L β ξ c : ℝ), RowCode s m L β ξ c →
    Covered p next s i j (start next s i j) (hi next s i j) m L β ξ c

theorem to_indices (hj : j ∈ Ico (firstJ s) (endJ s)) : j ≤ 229 := by
  have h := (mem_Ico.mp hj).2
  unfold endJ at h;split at h <;> omega

theorem trimmed (hp : p.σ=5) : Blocks p next ↔ Rest p next := by
  constructor
  · intro h s hs j hj i hi n m L β ξ c hc
    exact (covered_iff hp hc (mem_Ico.mp hi).1 (to_indices hj)).mp
      (h s hs j hj i hi ((le_max_left _ _).trans_lt n) m L β ξ c hc)
  intro h s hs j hj i hi _ m L β ξ c hc
  apply (covered_iff hp hc (mem_Ico.mp hi).1 (to_indices hj)).mpr
  intro k hk
  exact h s hs j hj i hi (lt_of_le_of_lt (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)
    m L β ξ c hc k hk

def Done (next : Bool) (s i j : ℕ) :=
  s < 124 ∧ j ∈ Ico (firstJ s) (endJ s) ∧ i ∈ Ico 101 480 ∧
    lo next s i j < hi next s i j ∧ hi next s i j ≤ cut s i j
instance (next : Bool) (s i j : ℕ) : Decidable (Done next s i j) := by
  unfold Done; infer_instance

theorem closed (h : Done next s i j) (hp : p.σ=5) (hc : RowCode s m L β ξ c) :
    Covered p next s i j (lo next s i j) (hi next s i j) m L β ξ c := by
  apply (covered_iff hp hc (mem_Ico.mp h.2.2.1).1 (to_indices h.2.1)).mpr
  intro k hk
  exact False.elim ((not_lt.mpr (h.2.2.2.2.trans ((le_max_right _ _).trans (mem_Ico.mp hk).1)))
    (mem_Ico.mp hk).2)

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force
