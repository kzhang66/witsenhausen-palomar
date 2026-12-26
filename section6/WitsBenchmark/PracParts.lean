/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracNice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

open Low TableBound

def fluxD (f g : ℝ → ℝ) (z : ℝ) := g z-z*f z
def edgeD (f g : ℝ → ℝ) (z : ℝ) :=
  fluxD f g z-(Ioo (-1) 1).indicator (fluxD f g) z

theorem flux_derivative {g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x) (x : ℝ) :
    HasDerivAt (fun z => f z*bell z) (fluxD f g x * bell x) x := by
  have hx : bell = fun t => unitFactor * Gaussian.W t 0 := funext (normalize 0)
  rw [hx]
  convert (hd x).mul ((WD x 0).const_mul unitFactor) using 1
  unfold fluxD
  ring

theorem avg_flux {g : ℝ → ℝ} (hf : Nice f) (hg : Nice g) (hd : ∀ x, HasDerivAt f (g x) x) :
    Avg (fluxD f g) 0 := by
  have hi : Integrable (fluxD f g) noise := (hg.sub (nice_id.mul hf)).int
  refine ⟨hi,?_⟩
  rw [(Resolution.unit_pdf _).2]
  exact integral_eq_zero_of_hasDerivAt_of_integrable (flux_derivative hd)
    ((Resolution.unit_pdf _).1.mp hi) ((Resolution.unit_pdf _).1.mp hf.int)

theorem avg_edge {g : ℝ → ℝ} (hf : Nice f) (hg : Nice g) (hd : ∀ x, HasDerivAt f (g x) x)
    (hl : f (-1)=0) (hr : f 1=0) : Avg (edgeD f g) 0 := by
  have hi := avg_flux hf hg hd
  have hu : Avg ((Ioo (-1) 1).indicator (fluxD f g)) 0 := by
    refine ⟨hi.1.indicator measurableSet_Ioo,?_⟩
    have hx := (Resolution.unit_pdf _).1.mp hi.1
    have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1:ℝ)) (b := 1)
      (fun x _ => flux_derivative hd x) (hx.intervalIntegrable)
    rw [hl,hr,zero_mul,zero_mul,sub_zero,intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo,← integral_indicator measurableSet_Ioo] at ht
    rw [(Resolution.unit_pdf _).2]
    refine Eq.trans ?_ ht
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : z ∈ Ioo (-1:ℝ) 1 <;> simp [h]
  exact (hi.minus hu).congr (fun _ => rfl) (sub_zero _)

theorem edge_inside {g : ℝ → ℝ} (hz : |z| < 1) : edgeD f g z = 0 := by
  rw [edgeD,indicator_of_mem (show z ∈ Ioo (-1:ℝ) 1 from abs_lt.mp hz),sub_self]

theorem edge_outside {g : ℝ → ℝ} (hz : 1 ≤ |z|) : edgeD f g z = g z-z*f z := by
  rw [edgeD,indicator_of_notMem (show z ∉ Ioo (-1:ℝ) 1 from fun h =>
    (not_lt.mpr hz) (abs_lt.mpr h)),sub_zero,fluxD]

end Wits.Gaussian.Local.Scatter
