/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeArgumentRange

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open ClassicalBounds ClassicalBounds.Strips Central Reference
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
variable {θ : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ} {l : ℝ → Fin 13} {x W : ℝ}

/-- Work in the fixed central domain [-49.4,49.4]. Only the twelve
    interior coordinates of v participate. -/
def interior (v : Fin 14 → ℝ) (i : Fin 14) := if i = 0 ∨ i = 13 then 0 else v i

def indexUpTo (a : Fin 14 → ℝ) : (n : ℕ) → n < 13 → ℝ → Fin 13
  | 0, _, _ => 0
  | n+1, h, x => if x ≤ a ⟨n+1,by omega⟩ then indexUpTo a n (by omega) x else ⟨n+1,h⟩

theorem index_meas (a : Fin 14 → ℝ) (n : ℕ) (h : n < 13) :
    Measurable (indexUpTo a n h) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [show indexUpTo a (n+1) h = fun x =>
      if x ≤ a ⟨n+1,by omega⟩ then indexUpTo a n (by omega) x else ⟨n+1,h⟩ from rfl]
    exact Measurable.ite (measurableSet_le measurable_id measurable_const)
      (ih (by omega)) measurable_const

theorem index_mem (a : Fin 14 → ℝ) (n : ℕ) (h : n < 13)
    (ha : a 0 ≤ x) (hb : x ≤ a ⟨n+1,by omega⟩) :
    x ∈ Icc (a (indexUpTo a n h x).castSucc) (a (indexUpTo a n h x).succ) := by
  induction n with
  | zero => exact ⟨ha,hb⟩
  | succ n ih =>
    rw [indexUpTo]
    split
    next hh => exact ih (by omega) hh
    next hh => exact ⟨le_of_not_ge hh,hb⟩

def label (θ : ℝ) (v : Fin 14 → ℝ) := indexUpTo (displaced θ (interior v)) 12 (by decide)

theorem stays (hθ : |θ-pinned| ≤ 9.685e-10) (i : Fin 14)
    (h : moment2 (arcColumns (initial i)) = 0) : phaseCut θ i = cutRef i := by
  have he := arc_speed hθ (arcColumns (initial i))
  rw [h] at he
  norm_num at he
  rw [←switch_zero,phaseCut,phaseCut,show phaseVar pinned = 0 by simp [phaseVar]]
  apply sub_eq_zero.mp;simpa using he

theorem label_correct (hθ : |θ-pinned| ≤ 9.685e-10) (v : Fin 14 → ℝ) :
    labelsOk θ (interior v) (label θ v) := by
  have ha : displaced θ (interior v) 0 = -49.4 := by
    rw [displaced,stays hθ 0 (by decide +kernel),interior,if_pos (Or.inl rfl),
      cutRef,show cutZ 0 = -39520000000000000000000 by decide +kernel]
    norm_num [arcScale]
  have hb : displaced θ (interior v) 13 = 49.4 := by
    rw [displaced,stays hθ 13 (by decide +kernel),interior,if_pos (Or.inr rfl),
      cutRef,show cutZ 13 = 39520000000000000000000 by decide +kernel]
    norm_num [arcScale]
  intro x hx
  have h := abs_le.mp (show |x| ≤ 49.4 from le_of_not_gt hx)
  exact index_mem (displaced θ (interior v)) 12 (by decide)
    (ha.le.trans h.1) (h.2.trans hb.ge)

end Wits.Gaussian.V14.Inward.Arc
