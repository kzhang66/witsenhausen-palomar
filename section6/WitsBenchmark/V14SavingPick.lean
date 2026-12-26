/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingTrialSum

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price
namespace Acc

def Allowed (m k : ℕ) (v : ℕ × ℕ) :=
  ∃ j : Fin 445, ∃ a : Fin 109, v.1 = zCount a ∧ (v.2:ℝ)/two68 = weightAt j ∧
    ((k:ℝ)+1)/100 < traceSum ((m:ℝ)/10) (weightAt j) a

def GoodPick (m k start : ℕ) (F : ℕ → ℕ × ℕ) :=
  ∀ i, start ≤ i → (F i).1 ≤ i ∧ Allowed m k (F i)

theorem picked {m k h w : ℕ} (j : Fin 445) (a : Fin 109) (hw : 0 < w)
    (he : (w:ℤ) = actual68 j) (hc : h = zCount a) (ht : trialOK m k w h) :
    Allowed m k (h,w) := by
  have hv : (w:ℝ)/two68 = weightAt j := by
    rw [weightAt,← he,to68,Int.cast_natCast]
  subst h
  refine ⟨j,a,rfl,hv,?_⟩
  rw [← hv]
  exact seed hw a ht

theorem first_pick {m k h w : ℕ} (hh : Allowed m k (h,w)) :
    GoodPick m k h (fun _ => (h,w)) := fun _ hi => ⟨hi,hh⟩

theorem new_pick {m k h w b : ℕ} {F : ℕ → ℕ × ℕ} (hh : GoodPick m k b F) (hu : Allowed m k (h,w)) :
    GoodPick m k b (fun i => if h ≤ i then (h,w) else F i) := by
  intro i hi
  dsimp only
  by_cases hh' : h ≤ i
  · rw [if_pos hh']
    exact ⟨hh',hu⟩
  rw [if_neg hh']
  exact hh i hi

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
