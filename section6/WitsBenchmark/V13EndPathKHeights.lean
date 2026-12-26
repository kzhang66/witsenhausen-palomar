/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKNode0_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


def withinHeight (x : ℝ) (l r : ℤ) : Prop :=
  (l:ℝ) ≤ (unitsH:ℝ)*Harea x ∧ (unitsH:ℝ)*Harea x ≤ r

theorem high_side {l r m n : ℕ} (h : tested l r m n) {x : ℝ}
    (hl : valH l ≤ x) (hr : x ≤ valH r) :
    withinHeight x m n := by
  unfold withinHeight
  push_cast
  exact bracketing h hl hr

theorem low_side {l r m n : ℕ} (h : tested l r m n) {x : ℝ}
    (hl : valH l ≤ -x) (hr : -x ≤ valH r) :
    withinHeight x (-(n:ℤ)) (-(m:ℤ)) := by
  obtain ⟨h₁,h₂⟩ := bracketing h hl hr
  rw [area_reflect] at h₁ h₂
  unfold withinHeight
  push_cast
  constructor <;> linarith

def physicalMass (l r : ℝ) := ∫ x in l..r, (unitFactor/5)*sourceShape x

theorem interval_mass (l r : ℝ) :
    physicalMass l r = unitFactor/5*(Harea r-Harea l) := by
  have hi (a b : ℝ) : IntervalIntegrable sourceShape volume a b :=
    Continuous.intervalIntegrable (by unfold sourceShape;fun_prop) _ _
  unfold Harea physicalMass
  rw [intervalIntegral.integral_const_mul,←intervalIntegral.integral_add_adjacent_intervals
    (hi 0 l) (hi l r),add_sub_cancel_left]

def massUnit := unitFactor/5/(unitsH:ℝ)
theorem massUnit_pos : 0 < massUnit :=
  div_pos (div_pos norm_pos (by norm_num)) units_positive

theorem mass_between {l r : ℝ} {e f g h : ℤ} (hl : withinHeight l e f)
    (hr : withinHeight r g h) (m n : ℕ) (hm : (m:ℤ) ≤ g-f) (hn : h-e ≤ (n:ℤ)) :
    massUnit*m ≤ physicalMass l r ∧ physicalMass l r ≤ massUnit*n := by
  have h₁ : (m:ℝ) ≤ (g:ℝ)-f := by exact_mod_cast hm
  have h₂ : (h:ℝ)-e ≤ (n:ℝ) := by exact_mod_cast hn
  have HE (k : ℕ) : massUnit*k = unitFactor/5*((k:ℝ)/unitsH) := by unfold massUnit;ring
  rw [interval_mass,HE m,HE n]
  have hp := div_pos norm_pos (by norm_num : (0:ℝ)<5)
  constructor
  · refine mul_le_mul_of_nonneg_left ((div_le_iff₀ units_positive).mpr ?_) hp.le
    linarith only [h₁,hr.1,hl.2]
  · refine mul_le_mul_of_nonneg_left ((le_div_iff₀ units_positive).mpr ?_) hp.le
    linarith only [h₂,hr.2,hl.1]

end Wits.Gaussian.V13.FixedPath
