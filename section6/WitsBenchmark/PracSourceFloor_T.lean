/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracFarGrid_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Numbers
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

def window : Finset ℤ := Finset.Icc (-500) 500

theorem safe_row (hs : p.σ=5) (i : ℤ) (hi : i ∈ window) :
    0 ≤ scaled i ∧ scaled i ≤ siteMass p i := by
  have he : i.natAbs ≤ 500 := by
    have hh := Finset.mem_Icc.mp hi
    omega
  have hu := source_exponent i he
  have hx := Real.exp_pos (site i ^ 2/50)
  refine ⟨by unfold scaled;positivity,(mass_floor _ (hx.trans_le hu)).trans ?_⟩
  rw [siteMass,source_factor,source_density hs]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (div_le_div_of_nonneg_left (div_nonneg normal_lower.1 (by norm_num)) hx hu).trans
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right normal_lower.2 (by norm_num)) hx.le)

theorem budget_row (ht : f ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04) :
    ∑ i ∈ window, scaled i*Remote.score p f (p.fit f) (site i) ≤
        p.optimum+0.04*0.04^2/6 ∧
    ∑ i ∈ window, scaled i ≤ 1 :=
  (site_budget ht hs hk window (safe_row hs)).symm

theorem debit_row (ht : f ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    {F : ℤ → ℝ → ℝ}
    (hF : ∀ i ∈ window, Quote (site i) (Remote.score p f (p.fit f) (site i)) (F i)) :
    Integrable (total window scaled F) uniform ∧
    (∫ t, total window scaled F t ∂uniform) ≤ p.optimum+1/37500 :=
  debit ht hs hk window (safe_row hs) hF

theorem cost_row (ht : f ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    {F : ℤ → ℝ → ℝ}
    (hF : ∀ i ∈ window, Quote (site i) (Remote.score p f (p.fit f) (site i)) (F i))
    (hmin : ∀ t ∈ Ico (0:ℝ) 1, 16579826864/10^11 ≤ total window scaled F t) :
    0.16577160197 < p.optimum := path_price ht hs hk window (safe_row hs) hF hmin

end Wits.Gaussian.Local.Numbers
