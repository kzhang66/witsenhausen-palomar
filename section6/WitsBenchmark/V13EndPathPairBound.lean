/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathVanishing_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {L : (ℝ × ℝ → ℝ) → ℝ}

def current (U V : Ω → ℝ) (a : ℝ) (x : Ω) := atTime a (position U V x)

def measurePair (μ : Measure Ω) (U V : Ω → ℝ) (a y : ℝ) (p : Ω × Ω) :=
  let u := current U V a p.1
  let v := current U V a p.2
  w μ U V a u v y * Wits.Variation.P (y-u) (y-v) * (V p.1-V p.2)^2

theorem pair_bound {s t R : ℝ} (hR : 1 ≤ R) (hs : |s| ≤ R) (ht : |t| ≤ R) :
    |Wits.Variation.P s t| ≤ 4*R^4 := by
  have h₁ : |s^2*t^2| ≤ R^4 := by
    rw [abs_mul,abs_pow,abs_pow,show R^4 = R^2*R^2 by ring]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs 2)
      (pow_le_pow_left₀ (abs_nonneg _) ht 2) (by positivity) (by positivity)
  have h₂ : |s*t| ≤ R^4 := by
    rw [abs_mul]
    exact (mul_le_mul hs ht (abs_nonneg _) (zero_le_one.trans hR)).trans
      (by rw [←sq];exact pow_le_pow_right₀ hR (by decide))
  have h₃ : s^2 ≤ R^4 := by
    rw [←sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans (pow_le_pow_right₀ hR (by decide))
  have h₄ : t^2 ≤ R^4 := by
    rw [←sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans (pow_le_pow_right₀ hR (by decide))
  rw [Wits.Variation.P,abs_le]
  constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,
    (abs_le.mp h₂).2,sq_nonneg s,sq_nonneg t,sq_nonneg (R^2)]

theorem pair_major (h : Data μ U V M) (a : ℝ) :
    ∃ B : ℝ, ∀ᵐ p ∂μ.prod μ, ∀ y,
      ‖measurePair μ U V a y p‖ ≤
        B*((1+|y|^4)*Real.exp (-(y^2)/4)) := by
  obtain ⟨R,hr,hm,hu⟩ := radius h a
  have hk := hu a (Metric.mem_ball_self zero_lt_one)
  have hp := positive_mass h
  have h₀ := norm_pos
  have hR := zero_lt_one.trans_le hr
  let Z := (unitFactor / μ.real univ)*Real.exp (5*R^2/2+7*(R^2+R^2)/2)
  refine ⟨Z*(4*(1+R)^4*2^4)*(2*R)^2,?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae (data_ae h),
      (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae (data_ae h)] with p h₁ h₂ y
  let u := current U V a p.1
  let v := current U V a p.2
  have hU : |u| ≤ R := hk _ h₁
  have hV : |v| ≤ R := hk _ h₂
  have hh : w μ U V a u v y ≤ Z*Real.exp (-(y^2)/4) := by
    refine (w_decay h a hk u v y).trans ?_
    have hu' := pow_le_pow_left₀ (abs_nonneg _) hU 2
    have hv' := pow_le_pow_left₀ (abs_nonneg _) hV 2
    rw [sq_abs] at hu' hv'
    unfold Z
    gcongr
  let T := (1+R)*(1+|y|)
  have he (s : ℝ) (hs : |s| ≤ R) : |y-s| ≤ T := (abs_sub _ _).trans
    (by unfold T;linarith [mul_nonneg hR.le (abs_nonneg y)])
  have ht : 1 ≤ T := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right hR.le) (le_add_of_nonneg_right (abs_nonneg _))
  have hd : |V p.1-V p.2| ≤ 2*R := by
    have hi : |V p.1| ≤ M := abs_le.mpr h₁.2
    have hj : |V p.2| ≤ M := abs_le.mpr h₂.2
    exact (abs_sub _ _).trans (by linarith)
  have hb := pair_bound ht (he u hU) (he v hV)
  unfold T at hb
  rw [mul_pow,←mul_assoc] at hb
  have hb' := hb.trans (mul_le_mul_of_nonneg_left (power_growth 4 y) (by positivity))
  simp only [measurePair,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (w_pos h _ _ _ _)]
  refine (mul_le_mul (mul_le_mul hh hb' (abs_nonneg _) ((w_pos h _ _ _ _).le.trans hh))
    (pow_le_pow_left₀ (abs_nonneg _) hd 2) (by positivity) (by unfold Z;positivity)).trans_eq ?_
  ring

end Wits.Gaussian.V13.FixedPath
