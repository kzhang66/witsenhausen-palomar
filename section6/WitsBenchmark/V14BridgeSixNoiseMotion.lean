/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeSixClassicalCenter

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {u x y z : ℝ}

variable {v w : ℝ}
def move (T : ℝ → ℝ) (u v z : ℝ) := classical.fit T (u+z)-classical.fit T (v+z)

theorem fit_slope (ht : T ∈ classical.canonical) (hu : |u| ≤ 46) (hv : |v| ≤ 46) (z : ℝ)
    (hlt : v < u) :
    |move T u v z| ≤ (2258+24*z^2)*|u-v| := by
  have hd : Differentiable ℝ (classical.fit T) := by
    letI : IsProbabilityMeasure (classical.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
    exact fun x => (posterior_variance _ x).differentiableAt
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope (classical.fit T) (add_lt_add_left hlt z)
    (fit_cont ht).continuousOn hd.differentiableOn
  rw [show u+z-(v+z) = u-v by ring,eq_div_iff (sub_pos.mpr hlt).ne'] at he
  have hx' : |x| ≤ 46+|z| := abs_le.mpr
    ⟨by linarith [(abs_le.mp hv).1,neg_le_abs z,hx.1],by linarith [(abs_le.mp hu).2,le_abs_self z,hx.2]⟩
  have hh := pow_le_pow_left₀ (abs_nonneg _) hx' 2
  have h := posterior ht x
  unfold move
  rw [← he,abs_mul,abs_of_nonneg h.1]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  linarith only [h.2.1,hh,sq_abs x,sq_abs z,sq_nonneg (|z|-2)]

theorem move_bound (ht : T ∈ classical.canonical) (hu : |u| ≤ 46) (hv : |v| ≤ 46) :
    Bound noise (move T u v) (2400*|u-v|) := by
  have hm : Measurable (move T u v) := by
    have hh := (fit_cont ht).measurable
    unfold move;fun_prop
  have h (z) : |move T u v z| ≤ (2258+24*z^2)*|u-v| := by
    rcases lt_trichotomy v u with h|h|h
    · exact fit_slope ht hu hv z h
    · subst v;simp [move]
    have hh := fit_slope ht hv hu z h
    unfold move at *
    rwa [abs_sub_comm,abs_sub_comm u v]
  have i2 := (noise_int 2).const_mul (2*2258*24:ℝ)
  have i4 := (noise_int 4).const_mul (24^2:ℝ)
  have ii : Integrable (fun z => 2258^2+2*2258*24*z^2) noise := (integrable_const _).add i2
  let g := fun z : ℝ => 2258^2+2*2258*24*z^2+24^2*z^4
  have ig : Integrable g noise := ii.add i4
  have hg (z) : move T u v z ^ 2 ≤ g z * |u-v|^2 := by
    have hj := pow_le_pow_left₀ (abs_nonneg _) (h z) 2
    rw [sq_abs,mul_pow] at hj
    unfold g
    exact hj.trans (le_of_eq (by ring))
  have hi : Integrable (fun z => move T u v z ^ 2) noise := by
    apply (ig.mul_const (|u-v|^2)).mono' (hm.pow_const _).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hg z
  refine ⟨hm,hi,?_⟩
  apply (integral_mono hi (ig.mul_const (|u-v|^2)) hg).trans
  have h2 : (∫ z, z^2 ∂noise) = 1 := unit_second.2
  rw [integral_mul_const,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold g
  rw [integral_add ii i4,integral_add (integrable_const _) i2,integral_const,
    probReal_univ,one_smul,integral_const_mul,integral_const_mul,h2,noise_four]
  norm_num

theorem between_branches (ht : T ∈ classical.canonical) (hd : |u-v| ≤ 10)
    (hu : R (classical.fit T) u ≤ 1.5^2) (hv : R (classical.fit T) v ≤ 1.5^2) :
    Bound noise (move T u v) 13 := by
  let h := classical.fit T
  have hm : Measurable h := ht.1.recv
  have hi (x) : Integrable (fun z => (x-h (x+z))^2) noise :=
    R_integrable (fit_cont ht) (by norm_num : (0:ℝ) ≤ 8) (fun y => (posterior ht y).2.2.2) x
  have ha : Bound noise (fun z => h (u+z)-u) 1.5 := by
    refine ⟨by fun_prop,?_,?_⟩
    · simp_rw [sub_sq_comm _ u];exact hi u
    simp_rw [sub_sq_comm _ u];exact hu
  have hb : Bound noise (fun _ => u-v) 10 := by
    refine ⟨measurable_const,integrable_const _,?_⟩
    rw [integral_const,probReal_univ,one_smul,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hd _
  have hc : Bound noise (fun z => v-h (v+z)) 1.5 := ⟨by fun_prop,hi v,hv⟩
  have he := (ha.add hb (by norm_num) (by norm_num)).add hc (by norm_num) (by norm_num)
  rw [show (fun z => h (u+z)-u+(u-v)+(v-h (v+z))) = move T u v by
    funext z;unfold move h;ring,show (1.5:ℝ)+10+1.5=13 by norm_num] at he
  exact he

theorem joined (ht : T ∈ classical.canonical) (hi : |w| ≤ 46) (hv : |v| ≤ 46)
    (hd : |u-v| ≤ 10) (hr : R (classical.fit T) u ≤ 1.5^2)
    (hr' : R (classical.fit T) v ≤ 1.5^2) :
    Bound noise (move T u w) (2400*|w-v|+13) := by
  have h := between_branches ht hd hr hr'
  by_cases he : v = w
  · subst v;simpa using h
  have ha := move_bound ht hv hi
  rw [abs_sub_comm] at ha
  have hh := ha.add h (by have := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm he));positivity)
    (by norm_num)
  rwa [show (fun z => move T v w z + move T u v z) = move T u w by
    funext z;unfold move;ring] at hh
end Wits.Gaussian.V14.ClassicalBounds
