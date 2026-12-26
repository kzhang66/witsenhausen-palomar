/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoWeights
public import WitsBenchmark.V14OuterExcess

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

variable {Q : ℝ}

def zone (p : Parameters) (a L q : ℝ) := ProbabilityTheory.cond p.source (Ioc (a-L) (a+q))
def window (p : Parameters) (a L q : ℝ) (f : ℝ → ℝ) := ∫ x, f (x-a) ∂zone p a L q
def pdf (p : Parameters) (a L q : ℝ) :=
  (Ioc (-L) q).indicator fun x => dens p (a+x)/p.source.real (Ioc (a-L) (a+q))

theorem zone_mass (p : Parameters) (a : ℝ) (hl : -L < q) :
    0 < p.source.real (Ioc (a-L) (a+q)) := Outer.interval_mass_pos p (by linarith)

theorem pdf_pos (p : Parameters) (a : ℝ) (hl : -L < q) (x : ℝ) :
    0 ≤ pdf p a L q x :=
  indicator_nonneg (fun _ _ => (div_pos (gaussianPDFReal_pos _ _ _ p.Vpos) (zone_mass p a hl)).le) x

theorem window_pdf (hp : p.σ = 5) (hf : Continuous f) (a L q : ℝ) :
    Integrable (fun x => f x*pdf p a L q x) ∧
    (∫ x, f x*pdf p a L q x) = window p a L q f := by
  let g (x : ℝ) := f x * dens p (a+x)
  have hg : Continuous g := hf.mul ((Outer.continuous_dens hp).comp (continuous_const.add continuous_id))
  have he : (fun x => f x*pdf p a L q x) =
      (Ioc (-L) q).indicator (fun x => g x/p.source.real (Ioc (a-L) (a+q))) := by
    ext x
    by_cases hx : x ∈ Ioc (-L) q <;> simp [pdf,indicator,hx,g,mul_div_assoc]
  rw [he]
  constructor
  · exact integrable_indicator_iff measurableSet_Ioc |>.mpr
      (((hg.div_const _).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
  rw [integral_indicator measurableSet_Ioc,integral_div,window,zone,ProbabilityTheory.cond,
    integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,mul_comm,← div_eq_mul_inv]
  congr 1
  rw [← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc,source,
      integral_gaussianReal_eq_integral_smul p.Vpos]
  symm
  rw [← integral_add_left_eq_self _ a]
  apply integral_congr_ae
  filter_upwards with z
  have hz : a+z ∈ Ioc (a-L) (a+q) ↔ z ∈ Ioc (-L) q := by simp [sub_eq_add_neg]
  by_cases h : z ∈ Ioc (-L) q <;> simp [indicator,hz,h,g,dens,mul_comm]

theorem pdf_cross (hp : p.σ = 5) (ha : a ≤ A) (hl : ℓ ≤ L) (hu : q ≤ Q)
    (hL : -L < q) (hℓ : -ℓ < Q) (hxy : x ≤ y) :
    pdf p a ℓ Q x * pdf p A L q y ≤ pdf p A L q x * pdf p a ℓ Q y := by
  have h := mul_nonneg (pdf_pos p A hL x) (pdf_pos p a hℓ y)
  by_cases hx : x ∈ Ioc (-ℓ) Q
  · by_cases hy : y ∈ Ioc (-L) q
    · have hx' : x ∈ Ioc (-L) q := ⟨lt_of_le_of_lt (neg_le_neg hl) hx.1,hxy.trans hy.2⟩
      have hy' : y ∈ Ioc (-ℓ) Q := ⟨hx.1.trans_le hxy,hy.2.trans hu⟩
      simp only [pdf,indicator_of_mem hx,indicator_of_mem hy,indicator_of_mem hx',
        indicator_of_mem hy',div_mul_div_comm,mul_comm (p.source.real (Ioc (a-ℓ) (a+Q)))]
      exact div_le_div_of_nonneg_right (Geo.product_order hp ha hxy)
        (mul_nonneg (zone_mass p A hL).le (zone_mass p a hℓ).le)
    rw [show pdf p A L q y=0 by simp [pdf,indicator,hy],mul_zero]
    exact h
  rw [show pdf p a ℓ Q x=0 by simp [pdf,indicator,hx],zero_mul]
  exact h
end Wits.Gaussian.V14.Adjacent
