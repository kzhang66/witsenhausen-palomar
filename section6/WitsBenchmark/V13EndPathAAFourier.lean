/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndLevelFourier
public import WitsBenchmark.V13EndPathAAForceBudget

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Wits.Gaussian.V13.Discrete
variable {F : ℂ → ℂ} {A B D M W : ℝ}

def edgeDecay (M W : ℝ) := 2*Real.pi*M*W

theorem signed_shift (hm : 0 < M) (hw : 0 < W) (n : ℤ) :
    ∃ c : ℝ, |c| = W ∧ omega M n * c = (n.natAbs:ℝ)*(-edgeDecay M W) ∧ omega M n*c ≤ 0 := by
  have he : 0 < edgeDecay M W := by unfold edgeDecay;positivity
  rw [Nat.cast_natAbs,Int.cast_abs]
  have hd : |(n:ℝ)| *(-edgeDecay M W) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (neg_nonpos.mpr he.le)
  rcases le_total (0:ℝ) n with h|h
  · have h1 : omega M n*(-W) = |(n:ℝ)| *(-edgeDecay M W) := by
      rw [abs_of_nonneg h,omega,edgeDecay];ring
    exact ⟨-W,by rw [abs_neg,abs_of_pos hw],h1,h1.trans_le hd⟩
  have h1 : omega M n*W = |(n:ℝ)| *(-edgeDecay M W) := by
    rw [abs_of_nonpos h,omega,edgeDecay];ring
  exact ⟨W,abs_of_pos hw,h1,h1.trans_le hd⟩

theorem shifted_mode (h : Band F A B D) (hm : 0 < M) (hw : 0 < W) (ha : W ≤ 1/A) (n : ℤ) :
    ‖fourierCoeff (circleSum h hm) n‖ ≤ B * Real.exp (-edgeDecay M W)^n.natAbs := by
  rw [coefficient]
  obtain ⟨c,hc,he,hs⟩ := signed_shift hm hw n
  simpa only [he,Real.exp_nat_mul] using damp h (hc.trans_le ha) hs

theorem geometric_edges (B : ℝ) {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℤ => B*Real.exp (-a)^n.natAbs) (B + 2*B/(Real.exp a-1)) := by
  have hp := Real.one_lt_exp_iff.mpr ha
  have hq := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  convert geometric_pair B _ (Real.exp_pos _).le hq using 1
  rw [Real.exp_neg]
  have he : 0 < Real.exp a-1 := by linarith
  have hs := Real.exp_pos a
  have h₁ : 0 < 1-(Real.exp a)⁻¹ := by rw [←Real.exp_neg];exact sub_pos.mpr hq
  field_simp
  ring

theorem trapezoid (h : Band F A B D) (hm : 0 < M) (hw : 0 < W) (ha : W ≤ 1/A) :
    ‖periodicSum F M 0 - ∫ x : ℝ, F x‖ ≤ 2*B/(Real.exp (2*Real.pi*M*W)-1) := by
  have he : 0 < edgeDecay M W := by unfold edgeDecay;positivity
  have hsum := geometric_edges B he
  have hs := Summable.of_norm_bounded hsum.summable (shifted_mode h hm hw ha)
  have hv : HasSum (fourierCoeff (circleSum h hm)) (periodicSum F M 0) := by
    have hz := has_pointwise_sum_fourier_series_of_summable (f:=circleSum h hm) hs
      ((0:ℝ):UnitAddCircle)
    simpa only [circle_coe,fourier_coe_apply,Complex.ofReal_zero,mul_zero,zero_div,
      Complex.exp_zero,smul_eq_mul,mul_one] using hz
  rw [←zero_coefficient h hm]
  have hu := hv.sub (hasSum_ite_eq (0:ℤ) (fourierCoeff (circleSum h hm) 0))
  have hb := hsum.sub (hasSum_ite_eq (0:ℤ) B)
  rw [add_sub_cancel_left] at hb
  refine hu.norm_le_of_bounded hb fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simpa [hn] using shifted_mode h hm hw ha n

end Wits.Gaussian.V13.FixedPath
