/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracLocalizedResults_T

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
variable {u c s : ℝ} {p : Parameters}

variable {S : Finset ℝ}

def earlier (S : Finset ℝ) (a : ℝ) := S.filter fun y => y < a
def later (S : Finset ℝ) (a : ℝ) := S.filter fun y => a < y

def predC (S : Finset ℝ) (a : ℝ) : Option ℝ :=
  if h : (earlier S a).Nonempty then some ((earlier S a).max' h) else none
def succC (S : Finset ℝ) (a : ℝ) : Option ℝ :=
  if h : (later S a).Nonempty then some ((later S a).min' h) else none

theorem prev_link (hz : z ∈ S) (hp : predC S z=some a) : Consecutive S a z := by
  unfold predC at hp
  split at hp
  next hn =>
    obtain rfl := Option.some.inj hp
    have ha := Finset.mem_filter.mp (show (earlier S z).max' hn ∈ earlier S z from Finset.max'_mem _ _)
    refine ⟨ha.1,hz,ha.2,fun y hy hl => le_of_not_gt fun hu => ?_⟩
    exact not_le.mpr hl (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hy,hu⟩))
  cases hp

theorem next_link (ha : a ∈ S) (hp : succC S a=some z) : Consecutive S a z := by
  unfold succC at hp
  split at hp
  next hn =>
    obtain rfl := Option.some.inj hp
    have hz := Finset.mem_filter.mp (show (later S a).min' hn ∈ later S a from Finset.min'_mem _ _)
    exact ⟨ha,hz.1,hz.2,fun y hy hl => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hy,hl⟩)⟩
  cases hp

theorem both_links (hc : Consecutive S a z) : predC S z=some a ∧ succC S a=some z := by
  have hp : a ∈ earlier S z := Finset.mem_filter.mpr ⟨hc.1,hc.2.2.1⟩
  have hq : z ∈ later S a := Finset.mem_filter.mpr ⟨hc.2.1,hc.2.2.1⟩
  have hp' : (earlier S z).Nonempty := ⟨_,hp⟩
  have hq' : (later S a).Nonempty := ⟨_,hq⟩
  rw [predC,succC,dif_pos hp',dif_pos hq']
  constructor
  · apply congrArg some
    refine le_antisymm (le_of_not_gt fun h => ?_) (Finset.le_max' _ _ hp)
    obtain ⟨ha,hl⟩ := Finset.mem_filter.mp (show (earlier S z).max' hp' ∈ earlier S z from Finset.max'_mem _ _)
    exact not_le.mpr hl (hc.2.2.2 _ ha h)
  apply congrArg some
  obtain ⟨hz,hl⟩ := Finset.mem_filter.mp (show (later S a).min' hq' ∈ later S a from Finset.min'_mem _ _)
  exact le_antisymm (Finset.min'_le _ _ hq) (hc.2.2.2 _ hz hl)

set_option backward.isDefEq.respectTransparency false in
theorem starts_here : predC S a=none ↔ ∀ x ∈ S, a ≤ x := by
  simp [predC,earlier,Finset.Nonempty]

set_option backward.isDefEq.respectTransparency false in
theorem ends_here : succC S z=none ↔ ∀ x ∈ S, x ≤ z := by
  simp [succC,later,Finset.Nonempty]

end Wits.Gaussian.Local.Chain
