/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBothKnots
public import WitsBenchmark.PracActualFee

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Route
variable {s i : ℕ}

def frac (i : ℕ) (m n : ℝ) :=
  (65536*n-m*axis i)/(m*(axis (i+1)-axis i))

theorem frac_mem (hf : Fits i m (65536*n)) (hm : 0 < m) :
    frac i m n ∈ Icc (0:ℝ) 1 := by
  have hp := mul_pos hm (sub_pos.mpr (axis_step i))
  refine ⟨div_nonneg (sub_nonneg.mpr hf.2.2.2.1) hp.le,(div_le_iff₀ hp).mpr ?_⟩
  linarith only [hf.2.2.2.2]

theorem axis_ratio (i : ℕ) : ratio i = axis i / 65536 := by rw [axis,ratio];ring

theorem frac_balance (i : ℕ) (hm : 0 < m) (n : ℝ) :
    m*((1-frac i m n)*ratio i+frac i m n*ratio (i+1))=n := by
  have he := div_mul_cancel₀ (65536*n-m*axis i) (mul_pos hm (sub_pos.mpr (axis_step i))).ne'
  rw [axis_ratio,axis_ratio,frac]
  linarith only [he]

theorem frac_cost (Y : ℕ → ℝ) (i : ℕ) (hm : 0 < m) (n : ℝ) :
    fee Y i m (65536*n) = m*((1-frac i m n)*Y i+frac i m n*Y (i+1)) := by
  have hp := sub_pos.mpr (axis_step i)
  rw [fee_lower,frac,gradient]
  field_simp
  ring

theorem same_units (i : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hf : Fits i m (65536*n)) (h1 : m/10^11 ≤ a) (h2 : n/10^11 ≤ b) :
    VertexMix a b i (frac i m n) (m/10^11) := by
  have he : m/10^11*((1-frac i m n)*ratio i+frac i m n*ratio (i+1)) = n/10^11 := by
    rw [div_mul_eq_mul_div,frac_balance i hm]
  exact ⟨frac_mem hf hm,by positivity,h1,he.symm ▸ (by positivity : 0 < n/10^11),he.trans_le h2⟩

end Wits.Gaussian.Local.Table
