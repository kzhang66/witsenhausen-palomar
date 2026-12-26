/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14InlineTransferZEnvFifth

@[expose] public section

/-! ### V14InlineTransferZEnvSixth -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Envelope
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {V W : ℝ → ℝ}
variable {a b e l u r s m p q y z t : ℝ}

structure Valid (b e l u r s : ℝ) : Prop where
  check : row6Checks b e l u r s
  min : 44.59 ≤ l
  max : u ≤ 44.612
  error : (0.01704+e)^2 ≤ 2
  mean₁ : 36.5 ≤ r
  mean₂ : 36.5 ≤ s

theorem mesh :
    Valid 0 0.002748 44.6058 44.6115 44.6124 44.6431 ∧
    Valid 2.1503250588 0.000219 44.6083 44.6090 44.6097 44.6120 ∧
    Valid 2.1557988283 0.000161 44.6084 44.6089 44.6097 44.6119 := by
  refine ⟨⟨passes.1,?_,?_,?_,?_,?_⟩,⟨passes.2.1,?_,?_,?_,?_,?_⟩,
    ⟨passes.2.2,?_,?_,?_,?_,?_⟩⟩ <;> norm_num

def B (q e l z : ℝ) := q*unitFactor*Gaussian.W z l*(1+(0.01704+e)^2*allowance)
def D (p e l u a z : ℝ) :=
  p*(1-(0.01704+e)^2/2)*unitFactor*min (Gaussian.W a u) (Gaussian.W z l)

theorem minimum (ht : t ∈ Icc l u) (hy : y ∈ Icc a z) :
    min (Gaussian.W a u) (Gaussian.W z l) ≤ Gaussian.W y t := by
  unfold Gaussian.W
  rcases le_total y t with h|h
  · apply (min_le_left ..).trans
    rw [exp_le_exp]
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub ht.2 hy.1) 2]
  apply (min_le_right ..).trans
  rw [exp_le_exp]
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub hy.2 ht.1) 2]

theorem sixth_D (hv : MemLp V 2 ν) (hm : m ∈ Icc p q) (hp : 0 ≤ p)
    (hc : (0.01704+e)^2 ≤ 2) (hr : 44.609+(∫ x, V x ∂ν) ∈ Icc l u)
    (hs : (∫ x, V x^2 ∂ν) ≤ (0.01704+e)^2) (hy : y ∈ Icc a z) :
    D p e l u a z ≤ density ν (fun x => 44.609+V x) m y := by
  have hi : (∫ x, 44.609+V x ∂ν) = 44.609+∫ x, V x ∂ν := by
    rw [integral_add (integrable_const _) (hv.integrable (by norm_num))];simp
  refine le_trans ?_ (density_lower ((memLp_const 44.609).add hv) (hp.trans hm.1)
    hi ((variance_bound (α:=44.609) hv).trans hs) y)
  have hn : 0 ≤ 1-(0.01704+e)^2/2 := by linarith only [hc]
  have hh := mul_le_mul_of_nonneg_right hm.1 hn
  exact mul_le_mul (mul_le_mul_of_nonneg_right hh norm_pos.le) (minimum hr hy)
    (le_min (Wpos _ _).le (Wpos _ _).le)
    (mul_nonneg (mul_nonneg (hp.trans hm.1) hn) norm_pos.le)

theorem sixth_B (hv : MemLp V 2 ν) (hm : m ∈ Icc p q) (hp : 0 ≤ p)
    (hl : 44.59 ≤ l) (hu : u ≤ 44.612) (hr : 44.609+(∫ x, V x ∂ν) ∈ Icc l u)
    (hs : (∫ x, V x^2 ∂ν) ≤ (0.01704+e)^2) (hx : ∀ᵐ x ∂ν, -0.119 ≤ V x)
    (hy : 38 ≤ y) (hyz : y ≤ z) (hz : z < 44.59) :
    density ν (fun x => 44.609+V x) m y ≤ B q e l z := by
  have hi : (∫ x, 44.609+V x ∂ν) = 44.609+∫ x, V x ∂ν := by
    rw [integral_add (integrable_const _) (hv.integrable (by norm_num))];simp
  have h₁ : (∀ᵐ x ∂ν, -0.123 ≤ (44.609+V x)-(44.609+∫ x, V x ∂ν)) := by
    filter_upwards [hx] with x h
    linarith only [h,hr.2,hu]
  have h₂ : (44.609+∫ x, V x ∂ν)-y ∈ Icc (0:ℝ) 6.62 := by
    constructor <;> linarith only [hy,hyz,hz,hr.1,hl,hr.2,hu]
  refine le_trans (density_upper ((memLp_const 44.609).add hv) (hp.trans hm.1) hi
    ((variance_bound (α:=44.609) hv).trans hs) h₁ h₂) ?_
  have h₃ : Gaussian.W y (44.609+∫ x, V x ∂ν) ≤ Gaussian.W z l := by
    unfold Gaussian.W
    apply exp_le_exp.mpr
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr (hz.le.trans hl)) (sub_le_sub hr.1 hyz) 2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right hm.2 norm_pos.le) h₃ (Wpos _ _).le
    (mul_nonneg ((hp.trans hm.1).trans hm.2) norm_pos.le)) (by unfold allowance;positivity)

end Envelope
end Wits.Gaussian.V14.InlineTransfer
end
end

/-! ### V14InlineTransferZEnvSource -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
open Reference (classical)
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Envelope
variable {T : ℝ → ℝ} {A : Set ℝ} {a b y : ℝ}

def group (A : Set ℝ) := ProbabilityTheory.cond classical.source A
def estimate (A : Set ℝ) (T : ℝ → ℝ) := post ((group A).map T)
def weight (A : Set ℝ) (T : ℝ → ℝ) := density (group A) T (classical.source.real A)

theorem normal (hA : classical.source A ≠ 0) (f : ℝ → ℝ) :
    classical.source.real A*unitFactor*(∫ x, f x ∂group A) =
      ∫ x in A, unitFactor*f x ∂classical.source := by
  have hp := ENNReal.toReal_pos hA (measure_ne_top _ _)
  rw [group,ProbabilityTheory.cond,integral_smul_measure,smul_eq_mul,Measure.real,
    ENNReal.toReal_inv,integral_const_mul,mul_comm (classical.source A).toReal,
    ←mul_assoc,mul_assoc unitFactor,mul_inv_cancel₀ hp.ne',mul_one]

theorem weight_eq (hA : classical.source A ≠ 0) (T : ℝ → ℝ) (y : ℝ) :
    weight A T y = ∫ x in A, unitFactor*Gaussian.W y (T x) ∂classical.source :=
  normal hA _

theorem weighted (hA : classical.source A ≠ 0) (hm : Measurable T) (y : ℝ) :
    0 < weight A T y ∧ weight A T y*estimate A T y =
      ∫ x in A, unitFactor*(T x*Gaussian.W y (T x)) ∂classical.source := by
  letI : IsProbabilityMeasure (group A) := cond_isProbabilityMeasure hA
  letI : IsProbabilityMeasure ((group A).map T) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hv : Measurable (fun v => v*Gaussian.W y v) := measurable_id.mul (Wcont y).measurable
  have hh : weight A T y = classical.source.real A*unitFactor*Z ((group A).map T) y := by
    rw [Z,integral_map hm.aemeasurable (Wcont y).aestronglyMeasurable]
    rfl
  have hz := Zpos ((group A).map T) y
  rw [hh]
  refine ⟨mul_pos (mul_pos (ENNReal.toReal_pos hA (measure_ne_top _ _)) norm_pos) hz,?_⟩
  rw [estimate,post,mul_assoc,mul_div_cancel₀ _ hz.ne',M,
    integral_map hm.aemeasurable hv.aestronglyMeasurable]
  exact normal hA _

theorem sum_three (ha : -49.4 ≤ a) (hb : a ≤ b) (hc : b ≤ 49.4)
    {f : ℝ → ℝ} (hi : Integrable f classical.source) :
    (∫ x in Icc (-49.4) 49.4, f x ∂classical.source) =
      (∫ x in Ioc a b, f x ∂classical.source) +
      (∫ x in Ioc b 49.4, f x ∂classical.source) +
      ∫ x in Icc (-49.4) a, f x ∂classical.source := by
  have he : Icc (-49.4:ℝ) 49.4 = Icc (-49.4) a ∪ Ioc a 49.4 := by
    ext x
    simp only [mem_Icc,mem_Ioc,mem_union]
    constructor
    · intro h
      exact (le_or_gt x a).imp (fun h' => ⟨h.1,h'⟩) (fun h' => ⟨h',h.2⟩)
    rintro (⟨h,h'⟩|⟨h,h'⟩)
    · exact ⟨h,h'.trans (hb.trans hc)⟩
    exact ⟨ha.trans h.le,h'⟩
  have hd : Disjoint (Icc (-49.4) a) (Ioc a 49.4) :=
    disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx.2 hy.1
  rw [he,setIntegral_union hd measurableSet_Ioc hi.integrableOn hi.integrableOn,
    ←Ioc_union_Ioc_eq_Ioc hb hc,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc hi.integrableOn hi.integrableOn,add_comm]
end Envelope
end Wits.Gaussian.V14.InlineTransfer
end
end
