/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingRounded
public import WitsBenchmark.V14SavingPureGaussData
public import WitsBenchmark.V14TrialMachin
public import WitsBenchmark.V14GeoArithmetic_M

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

open Central

def location (i : ℕ) := (i:ℝ)/20

theorem sharp_exp {n : ℕ} (h : n < 4294967296) :
    exp (-(n:ℝ)/2000000) ≤ readQ (loE n+(2*n+3)) := by
  have hx := (partial_bound h).2
  unfold readQ loE
  rw [if_pos h,Nat.cast_add,le_div_iff₀ qpos,mul_comm _ (Q:ℝ)]
  exact hx

theorem pdf_true {i : ℕ} (hp : p.σ=5) (hi : i ≤ 615) (h : cdfOK i) :
    readQ (fLow i) ≤ dens p (location i) ∧ dens p (location i) ≤ readQ (fHigh i) := by
  let y := 100*i*i
  have hy : y < 4294967296 := by
    have ht := Nat.mul_le_mul (Nat.mul_le_mul_left 100 hi) hi
    unfold y
    omega
  obtain ⟨hl,hu,_⟩ := h
  have h₁ : (fLow i:ℝ)*(5*10^40) ≤ loE y*(unitLo:ℝ) := by exact_mod_cast hl
  have h₂ : ((loE y:ℝ)+(2*y+3))*(unitHi:ℝ) ≤ fHigh i*(5*(10:ℝ)^40) := by exact_mod_cast hu
  have he : (-(1:ℝ)/50)*location i^2 = -(y:ℝ)/2000000 := by
    unfold y location
    push_cast
    ring
  have h₃ : (unitLo:ℝ) < 10^40 * unitFactor := by
    simpa only [unitLo,Trial.scriptLow,Trial.prec,Nat.cast_pow,Nat.cast_ofNat] using Trial.machin_normalizer.1
  have h₄ : (10:ℝ)^40 * unitFactor < unitHi := by
    simpa only [unitHi,Trial.scriptHigh,Trial.prec,Nat.cast_pow,Nat.cast_ofNat] using Trial.machin_normalizer.2
  rw [Geo.dens_exp hp,← neg_div,he]
  have hv := (exp_bounds y).1
  have hw := sharp_exp hy
  unfold readQ at *
  rw [div_le_iff₀ qpos] at hv
  rw [le_div_iff₀ qpos] at hw
  push_cast at hw
  rw [div_le_iff₀ qpos,le_div_iff₀ qpos]
  constructor
  · have hh := mul_le_mul hv h₃.le (Nat.cast_nonneg _) (mul_nonneg (Real.exp_pos _).le qpos.le)
    linarith only [hh,h₁]
  · have hh := mul_le_mul hw h₄.le (mul_nonneg (by positivity) norm_pos.le) (by positivity)
    linarith only [hh,h₂]

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
