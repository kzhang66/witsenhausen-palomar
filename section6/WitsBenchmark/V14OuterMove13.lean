/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterMass13
public import WitsBenchmark.V14OuterArc_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Thirteen

def displacement : Cut → ℤ := ![0,450,350,160,160,160,160,0,160,160,160,350,450,0]

def Moved (c u : Cut → ℝ) : Prop :=
  c 0 = -49.4 ∧ c 13 = 49.4 ∧ ∀ i, |c i-u i| ≤ coord (displacement i)

def Checked (u : Cut → List ℤ) : Prop := ∀ i, i ≠ 0 → i ≠ 13 →
  Outer.lower phaseB 7500 (10*(bottom i+displacement i)) (minus (u i) []) = true ∧
  Outer.lower phaseB 7500 (-10*(top i-displacement i)) (minus [] (u i)) = true

instance (u : Cut → List ℤ) : Decidable (Checked u) := by unfold Checked;infer_instance

theorem moved_bounds {c : Cut → ℝ} {u : Cut → List ℤ} {t : ℝ}
    (ht : |t| ≤ 0.75) (h : Moved c (fun i => curve (u i) t)) (hu : Checked u) : Cuts c := by
  intro i
  by_cases h₀ : i = 0
  · subst i
    rw [h.1]
    norm_num [coord,bottom,top]
  by_cases h₁ : i = 13
  · subst i
    rw [h.2.1,show bottom 13 = 49400 by decide,show top 13 = 49400 by decide]
    norm_num [coord]
  have hl := lower13 ht (hu i h₀ h₁).1
  have hr := lower13 ht (hu i h₀ h₁).2
  have hs := abs_le.mp (h.2.2 i)
  rw [show curve [] t = 0 by rfl] at hl hr
  push_cast at hl hr
  unfold coord at hs ⊢
  constructor <;> linarith only [hl,hr,hs.1,hs.2]

def GapCheck (C : Cell → List ℤ) := ∀ k : Fin 12, 2 ≤ k.val → k.val ≤ 9 →
  Outer.lower phaseB 7500 (100*((adjacent k : ℤ)+114))
    (minus (C k.succ) (C k.castSucc)) = true

instance (C : Cell → List ℤ) : Decidable (GapCheck C) := by unfold GapCheck;infer_instance

theorem gaps {C : Cell → List ℤ} {t : ℝ} (ht : |t| ≤ 0.75) (h : GapCheck C)
    (k : Fin 12) (hl : 2 ≤ k.val) (hr : k.val ≤ 9) :
    pick (adjacent k) + 1.14 < curve (C k.succ) t - curve (C k.castSucc) t := by
  refine lt_of_eq_of_lt ?_ (lower13 ht (h k hl hr))
  unfold pick
  push_cast
  ring

end Rows.Thirteen

end Wits.Gaussian.V14.Outer
