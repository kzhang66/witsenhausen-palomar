/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCapExp
public import WitsBenchmark.V14BridgeCapMills

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Estimate
open Reference Outer Central
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000
variable {r x : ℝ}

theorem numeric {c a w : ℕ} (hc : (0:ℝ) < c) (ht : test c a w = true) :
    398942281 / 10^9 * m (5/((c:ℝ)/1000)) ≤
    w / (10:ℝ)^33 * ((a:ℝ)/10000) * units (down c) := by
  have h₁ : ((factor*plus c : ℕ):ℝ) ≤ ↑(w*a*c^11*10^9*down c + factor*minus c : ℕ) :=
    Nat.cast_le.mpr (of_decide_eq_true ht)
  have h₂ : m (5/((c:ℝ)/1000)) * (c:ℝ)^11 = (plus c:ℝ) - minus c := by
    unfold m plus minus
    push_cast
    field_simp
    ring
  refine le_of_mul_le_mul_right ?_ (pow_pos hc 11)
  rw [mul_assoc, h₂]
  unfold factor at h₁
  push_cast at h₁
  unfold units
  unfold scale at *
  push_cast at *
  linarith only [h₁]

theorem tail_ceiling {c a w : ℕ} (hc : 49400 ≤ c) (ha : 0 < a)
    (ht : test c a w = true) :
    Outer.Q classical ((c:ℝ)/1000) / ((a:ℝ)/10000) ≤ (w:ℝ) / 10^33 := by
  have hc' : (49400:ℝ) ≤ c := by exact_mod_cast hc
  have hr : 49.4 ≤ (c:ℝ)/1000 := by linarith
  rw [div_le_iff₀ (by positivity : 0 < (a:ℝ)/10000)]
  refine (mass_bound hr).trans ?_
  rw [Debit.dens_eq (p:=classical) rfl,neg_div,Real.exp_neg]
  have he : 5 * (unitFactor / 5 * (Real.exp (((c:ℝ)/1000)^2/50))⁻¹) *
      m (5/((c:ℝ)/1000)) = unitFactor * m (5/((c:ℝ)/1000)) /
      Real.exp (((c:ℝ)/1000)^2/50) := by ring
  rw [show (Real.sqrt (2*Real.pi))⁻¹ = unitFactor from rfl,he,
    div_le_iff₀ (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right normal (m_pos hr).le).trans
    ((numeric (by linarith : (0:ℝ) < c) ht).trans
      (mul_le_mul_of_nonneg_left (down_le c) (by positivity)))

theorem member_test {c n : ℕ} {l : List ℕ} (hl : n < l.length)
    (hall : allFrom c l = true) :
    test (c+n) 9996 ((l[n]?).getD 0) = true := by
  induction n generalizing l c with
  | zero =>
    cases l with
    | nil => simp at hl
    | cons w l => exact (Bool.and_eq_true_iff.mp (show (_ && allFrom (c+1) l) = true from hall)).1
  | succ n ih =>
    cases l with
    | nil => simp at hl
    | cons w l =>
      have h : allFrom (c+1) l = true := (Bool.and_eq_true_iff.mp
        (show (_ && allFrom (c+1) l) = true from hall)).2
      rw [show c+n.succ = (c+1)+n by omega]
      exact ih (by simpa using hl) h
end Wits.Gaussian.V14.RayProof.Midpoint.Estimate
