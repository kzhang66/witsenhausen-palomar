/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoPressure
public import WitsBenchmark.PracFarGrid_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central
variable {A Q L U : ℝ}

def tail (p : Parameters) (x : ℝ) := p.source.real (Ioi x)

theorem tpos (p : Parameters) (x : ℝ) : 0 < tail p x := by
  have h := (source_halves p x).2
  rw [compl_Iic] at h
  exact ENNReal.toReal_pos h (measure_ne_top _ _)

theorem span (p : Parameters) (hx : x ≤ y) :
    p.source.real (Ioc x y) = tail p x - tail p y := by
  rw [← Ioi_diff_Ioi,measureReal_diff (Ioi_subset_Ioi hx) measurableSet_Ioi]
  rfl

theorem shift_density (hp : p.σ=5) (a x : ℝ) :
    dens p (a+x) = dens p a * exp (-a*x/25-x^2/50) := by
  rw [Numbers.source_density hp,Numbers.source_density hp]
  rw [div_eq_mul_inv (unitFactor/5),div_eq_mul_inv (unitFactor/5),← exp_neg,← exp_neg,
    mul_assoc,← exp_add]
  ring_nf

theorem density_int (p : Parameters) (a : ℝ) : Integrable (fun x => dens p (a+x)) := by
  have hi : Integrable (dens p) := integrable_gaussianPDFReal .. 
  exact ((measurePreserving_add_left volume a).integrable_comp hi.aestronglyMeasurable).mpr hi

theorem translate (p : Parameters) {S U : Set ℝ} (hs : MeasurableSet S) (hu : MeasurableSet U)
    (he : ∀ x, a+x ∈ S ↔ x ∈ U) :
    p.source.real S = ∫ x in U, dens p (a+x) := by
  rw [← integral_indicator_one hs,source,integral_gaussianReal_eq_integral_smul p.Vpos,
    ← integral_add_left_eq_self _ a,← integral_indicator hu]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z ∈ U <;> simp [indicator,he z,h,dens]

theorem tslide (p : Parameters) (a s : ℝ) :
    tail p (a+s) = ∫ x in Ioi s, dens p (a+x) :=
  translate p measurableSet_Ioi measurableSet_Ioi (by simp)

theorem bslide (p : Parameters) (a L U : ℝ) :
    p.source.real (Ioc (a+L) (a+U)) = ∫ x in Ioc L U, dens p (a+x) :=
  translate p measurableSet_Ioc measurableSet_Ioc (by simp)

theorem mills_ratio (hp : p.σ=5) (r : ℝ) :
    tail p r / dens p r = ∫ z in Ioi (0:ℝ), exp (-r*z/25-z^2/50) := by
  have hd : 0 < dens p r := gaussianPDFReal_pos _ _ _ p.Vpos
  rw [div_eq_iff hd.ne',mul_comm,← integral_const_mul,← add_zero r,
    tslide p r 0,add_zero]
  exact integral_congr_ae (.of_forall fun z => shift_density hp r z)

theorem product_order (hp : p.σ=5) (ha : a ≤ A) (hx : x ≤ y) :
    dens p (a+x)*dens p (A+y) ≤ dens p (A+x)*dens p (a+y) := by
  rw [shift_density hp,shift_density hp,shift_density hp,shift_density hp,
    mul_mul_mul_comm,mul_mul_mul_comm (dens p A),mul_comm (dens p A),← exp_add,← exp_add]
  have hs (z) : 0 ≤ dens p z := gaussianPDFReal_nonneg ..
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hs _) (hs _))
  rw [exp_le_exp]
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hx)]

theorem normalized (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q) (hx : x ≤ Q) :
    dens p (a+x) / tail p (a+q) ≤ dens p (A+x) / tail p (A+Q) := by
  rw [div_le_div_iff₀ (tpos p _) (tpos p _)]
  have hq' : tail p (a+Q) ≤ tail p (a+q) :=
    measureReal_mono (Ioi_subset_Ioi (by linarith))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq' (gaussianPDFReal_nonneg ..))
  rw [tslide p A Q,tslide p a Q,← integral_const_mul,← integral_const_mul]
  apply setIntegral_mono_on ((density_int p A).const_mul _).integrableOn
      ((density_int p a).const_mul _).integrableOn measurableSet_Ioi
  exact fun _ hy => product_order hp ha (hx.trans (le_of_lt hy))

theorem block_mono (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q) (hu : U ≤ Q) :
    p.source.real (Ioc (a+L) (a+U))/tail p (a+q) ≤
      p.source.real (Ioc (A+L) (A+U))/tail p (A+Q) := by
  rw [bslide,bslide,← integral_div,← integral_div]
  apply setIntegral_mono_on ((density_int p a).div_const _).integrableOn
      ((density_int p A).div_const _).integrableOn measurableSet_Ioc
  exact fun _ hy => normalized hp ha hq (hy.2.trans hu)

theorem excess_order (hp : p.σ=5) (ha : a ≤ A) (hs : 0 ≤ s) :
    tail p (A+s) / tail p A ≤ tail p (a+s) / tail p a := by
  have h := block_mono (L:=0) hp ha (q:=s) le_rfl le_rfl
  rw [add_zero,add_zero,span p (by linarith),span p (by linarith),
    div_le_div_iff₀ (tpos p _) (tpos p _)] at h
  rw [div_le_div_iff₀ (tpos p _) (tpos p _)]
  linarith only [h]

end Wits.Gaussian.V14.Geo
