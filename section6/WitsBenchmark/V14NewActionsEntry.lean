/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewActionsTable
public import WitsBenchmark.V14BridgeCoreEnter

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Arc.Ledger Trace
open Reach
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false
variable {d : Fin 12 → ℝ} {T : ℝ → ℝ} {θ x y a b u v : ℝ} {z : Fin 14 → ℝ}

theorem exact_location (θ : ℝ) (z : Fin 14 → ℝ) (s : Bool) (i : Fin 6) :
    location (Arc.offset θ z) s i =
    mirror s (V13.FixedPath.displaced θ z (Arc.rank (key s i))) := by
  rw [location,Arc.offset,same_displaced,Strips.center,side_key,level_key]
  cases s <;> simp only [mirror,Bool.false_eq_true,if_false,if_true] <;> ring

theorem cell_width (g : Box θ z) {j : Fin 13} (hj : Reach.Inner j) :
    1 < hi θ z j - lo θ z j := by
  have hl := abs_le.mp (V13.FixedPath.cut_displacement g.small g.smallV j.castSucc)
  have hr := abs_le.mp (V13.FixedPath.cut_displacement g.small g.smallV j.succ)
  unfold Reach.lo Reach.hi
  linarith only [hl.2,hr.1,(reference_spacing hj).1]

theorem slope_flip (h : slope T a b) : slope (outward T false) (-b) (-a) := by
  intro x hx
  have hx' : -x ∈ Ioo a b := ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  obtain ⟨hd,he⟩ := h (-x) hx'
  have hh : HasDerivAt (outward T false) (-(deriv T (-x) * (-1))) x :=
    (hd.hasDerivAt.comp x (hasDerivAt_id' x).neg).neg
  exact ⟨hh.differentiableAt,by rw [hh.deriv,mul_neg_one,neg_neg];exact he⟩

theorem near_cell (g : Box θ z) (hs : Slopes T θ z) (s : Bool)
    {j : Fin 13} (hj : Reach.Inner j) :
    (s = true → slope (outward T s) (hi θ z j - 0.21) (hi θ z j)) ∧
    (s = true → slope (outward T s) (lo θ z j) (lo θ z j + 0.21)) ∧
    (s = false → slope (outward T s) (-(lo θ z j) - 0.21) (-(lo θ z j))) ∧
    (s = false → slope (outward T s) (-(hi θ z j)) (-(hi θ z j) + 0.21)) := by
  have hw := cell_width g hj
  have hp := hs j hj
  have hm := slope_flip hp
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl x hx
    exact hp x ⟨by linarith only [hx.1,hw],hx.2⟩
  · rintro rfl x hx
    exact hp x ⟨hx.1,by linarith only [hx.2,hw]⟩
  · rintro rfl x hx
    exact hm x ⟨by linarith only [hx.1,hw],hx.2⟩
  rintro rfl x hx
  exact hm x ⟨hx.1,by linarith only [hx.2,hw]⟩

def innerIndex (s : Bool) (i : Fin 6) : Fin 13 :=
  ⟨if s then 6+i.val else 6-i.val,by split <;> omega⟩
def outerIndex (s : Bool) (i : Fin 6) : Fin 13 :=
  ⟨if s then 7+i.val else 5-i.val,by split <;> omega⟩

theorem innerSlope (g : Box θ z) (hs : Slopes T θ z) (s : Bool) (i : Fin 6) :
    slope (outward T s) (location (Arc.offset θ z) s i - 0.21)
      (location (Arc.offset θ z) s i) := by
  have h : Reach.Inner (innerIndex s i) := by unfold Reach.Inner; cases s <;> fin_cases i <;> decide
  have ht := near_cell g hs s h
  rw [exact_location]
  cases s
  · rw [show Arc.rank (key false i) = (innerIndex false i).castSucc by fin_cases i <;> rfl]
    exact ht.2.2.1 rfl
  rw [show Arc.rank (key true i) = (innerIndex true i).succ by fin_cases i <;> rfl]
  exact ht.1 rfl

theorem outerSlope (g : Box θ z) (hs : Slopes T θ z) (s : Bool) (i : Fin 6) (hi' : i ≠ 5) :
    slope (outward T s) (location (Arc.offset θ z) s i)
      (location (Arc.offset θ z) s i + 0.21) := by
  have h : Reach.Inner (outerIndex s i) := by
    have h₀ : ∀ t k, k ≠ 5 → Reach.Inner (outerIndex t k) := by unfold Reach.Inner; decide +kernel
    exact h₀ s i hi'
  have ht := near_cell g hs s h
  rw [exact_location]
  cases s
  · rw [show Arc.rank (key false i) = (outerIndex false i).succ by fin_cases i <;> rfl]
    exact ht.2.2.2 rfl
  rw [show Arc.rank (key true i) = (outerIndex true i).castSucc by fin_cases i <;> rfl]
  exact ht.2.1 rfl

theorem outerSeed (h : Entry T θ z a b) (s : Bool) :
    Seed (outward T s) (location (Arc.offset θ z) s 5) (if s then b else a) := by
  rw [exact_location]
  cases s
  · exact h.left.seed
  exact h.right.seed

end Wits.Gaussian.V14.Inward.Jumps
