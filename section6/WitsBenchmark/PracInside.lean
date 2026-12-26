/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTail
public import Wits.ResolutionScale

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

open TableBound
theorem inner_integral :
    (∫ z in Ioo 0 c, envelope z ∂noise) = prim c*bell c := by
  have he (x : ℝ) : HasDerivAt (fun z => prim z*bell z) (envelope x*bell x) x := by
    have hx : bell = fun t => unitFactor * W t 0 := funext (normalize 0)
    rw [hx]
    convert (prim_deriv x).mul ((WD x 0).const_mul unitFactor) using 1
    unfold envelope;ring
  have hc : Continuous (fun z => envelope z*bell z) := by
    unfold envelope rate prim
    have hh : Continuous bell := by
      rw [show bell = fun t => unitFactor*W t 0 from funext (normalize 0)]
      unfold W;fun_prop
    fun_prop
  rw [← integral_indicator measurableSet_Ioo,(Resolution.unit_pdf _).2]
  have h0 : prim 0 = 0 := by norm_num [prim]
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := c)
    (fun x _ => he x) (hc.intervalIntegrable _ _)
  rw [h0,zero_mul,sub_zero,intervalIntegral.integral_of_le cpos.le,integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo] at ht
  refine Eq.trans ?_ ht
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z ∈ Ioo 0 c <;> simp [h]

theorem interior_estimate (hi : Integrable (piece v) noise) :
    -(t^2*(prim c*bell c)) ≤ ∫ z in Ioo 0 c, piece v z ∂noise := by
  have hc : Continuous envelope := by unfold envelope rate prim;fun_prop
  have hg := (hc.integrableOn_Icc (μ := noise) (a := 0) (b := c)).mono_set Ioo_subset_Icc_self
  rw [← inner_integral,← neg_mul,← integral_const_mul]
  apply setIntegral_mono_on (hg.const_mul _) hi.integrableOn measurableSet_Ioo
  intro z hz
  have hw := wpos z
  have hp := mul_le_mul_of_nonneg_left (prim_bound hz.1.le hz.2.le) (sq_nonneg t)
  apply le_of_mul_le_mul_right _ hw
  unfold piece
  linarith only [hp,sq_nonneg (w z*v z-t*z)]

theorem one_side (hm : Monotone v) (hi : Integrable (piece v) noise) :
    -(t^2*(prim c*bell c)) - t*bell c*meanW ≤ ∫ z in Ioi 0, piece v z ∂noise := by
  have hd : Disjoint (Ioo (0:ℝ) c) (Ici c) :=
    disjoint_left.mpr (fun _ h k => (not_le.mpr h.2) k)
  have he : (Ioo (0:ℝ) c) ∪ Ici c = Ioi 0 := by
    ext z
    simp only [mem_union,mem_Ioo,mem_Ici,mem_Ioi]
    have := cpos
    constructor
    · rintro (⟨a,_⟩|b) <;> linarith
    intro hz
    exact (lt_or_ge z c).imp (fun h => ⟨hz,h⟩) id
  rw [← he,setIntegral_union hd measurableSet_Ici hi.integrableOn hi.integrableOn]
  linarith only [tail_estimate hm hi,interior_estimate hi]

theorem residual_const : (0.35040:ℝ) <
    t + 2 * (-(t^2*(prim c*bell c)) - t*bell c*meanW) := by
  obtain ⟨_,_,h1,h2⟩ := knot
  have h3 : 0 ≤ bell c := by linarith
  have h4 := mul_le_mul prim_value.2 h2 h3 (by norm_num)
  have h5 := mul_le_mul h2 mean_bounds.2 (by linarith [mean_bounds.1]) (by norm_num)
  unfold t
  linarith only [h4,h5]

end Wits.Gaussian.Local.Low
