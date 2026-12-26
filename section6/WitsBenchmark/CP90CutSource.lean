/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP74CutWalk
public import WitsBenchmark.V14OuterRankAdvance_M
public import WitsBenchmark.CP85TallyTrialBins_M
public import WitsBenchmark.PracInChord_M
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

-- V14AdjacentOffset.lean
section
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

def imbalance (ℓ e : ℝ) := 0.958*(ℓ/2+e)^2-0.979*(ℓ/2-e)^2

theorem cost_offset {l r : ℝ} (hl : m = 0.04*(c-l)^2+A-F)
    (hr : m = 0.04*(c-r)^2+B-G) :
    0.08*(r-l)*(c-(l+r)/2) = B-A+F-G := by linarith only [hl,hr]

theorem lengths (l r c : ℝ) : c-l=(r-l)/2+(c-(l+r)/2) ∧ r-c=(r-l)/2-(c-(l+r)/2) :=
  ⟨by ring,by ring⟩

theorem next_center (hc : c ≤ 34.5) (hd : D ≤ 5.85) (he : a < c+D+0.08*D) :
    a < 40.818 ∧ (40.818:ℝ) < 41 := by constructor <;> linarith

theorem imbalance_mono (hℓ : 0 < ℓ) (_hx : 0 ≤ x) (hy : y ≤ ℓ/2) (hxy : x ≤ y) :
    imbalance ℓ x ≤ imbalance ℓ y := by
  have h : 0 < 1.937*ℓ-0.021*(x+y) := by linarith
  unfold imbalance
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) h.le]

theorem imbalance_min (hℓ : ℓ ∈ Icc 6.193 7.222) : 4.11 < imbalance ℓ 0.36 := by
  have hh := mul_nonneg (sub_nonneg.mpr hℓ.1) (sub_nonneg.mpr hℓ.2)
  unfold imbalance
  linarith only [hh,hℓ.1]

theorem center_boundaries (hℓ : ℓ ∈ Icc 6.193 7.222) (he : |e| ≤ ℓ/2)
    (h : imbalance ℓ |e| ≤ 4) : |e| < 0.36 := by
  by_contra! hh
  linarith only [imbalance_mono (by linarith [hℓ.1] : 0 < ℓ)
    (show (0:ℝ) ≤ 0.36 by norm_num) he hh,imbalance_min hℓ,h]

theorem center_test (hl : 0.04*0.958*(c-a)^2 ≤ m)
    (hr : 0.04*0.958*(b-c)^2 ≤ m)
    (hL : m ≤ 0.16+0.04*0.979*(c-a)^2) (hR : m ≤ 0.16+0.04*0.979*(b-c)^2) :
    imbalance (b-a) |c-(a+b)/2| ≤ 4 := by
  unfold imbalance
  rcases le_total 0 (c-(a+b)/2) with h|h
  · rw [abs_of_nonneg h]
    linarith only [hl,hR]
  rw [abs_of_nonpos h]
  linarith only [hr,hL]

theorem central_intervals (hl : b-a ∈ Icc 6.193 7.222)
    (he : |c-(a+b)/2| ≤ 0.36) (ha : |x-a| ≤ 0.175) (hb : |y-b| ≤ 0.175) :
    y-x ∈ Icc 5.843 7.572 ∧ c-(x+y)/2 ∈ Icc (-0.535) 0.535 ∧
    c-x ∈ Icc 2.52 4.325 ∧ y-c ∈ Icc 2.52 4.325 := by
  obtain ⟨h1,h2⟩ := abs_le.mp he
  obtain ⟨h3,h4⟩ := abs_le.mp ha
  obtain ⟨h5,h6⟩ := abs_le.mp hb
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [hl.1,hl.2]

theorem initial_widths (hq : q ∈ Icc 2.45 4.15) (hL : L ∈ Icc 2.7 4.15) :
    L+q ∈ Icc 5.15 8.30 :=
  ⟨by linarith [hq.1,hL.1],by linarith [hq.2,hL.2]⟩

theorem left_interval (hq : q ∈ Icc 2.30 5.75) (hL : L ≤ 6.1)
    (ht : x ∈ Icc (a-0.042*L) (a+0.042*q)) (hc : c=a+q) :
    c-x ∈ Icc ((1-0.042)*2.30) (5.75+0.042*6.1) :=
  ⟨by linarith [hq.1,ht.2],by linarith [hq.2,ht.1]⟩

theorem full_intervals (hl : c-x ∈ Icc ((1-0.042)*2.30) (5.75+0.042*6.1))
    (hD : D ∈ Icc 1.9 5.85) (hr : y-c ∈ Icc D (D+0.042*t)) (ht : t ≤ 4)
    (hg : 4.2 ≤ y-x) :
    y-x ∈ Icc 4.2 12.1 ∧ c-(x+y)/2 ∈ Icc (-2.2) 2.2 ∧
    c-x ∈ Icc 2.05 6.01 ∧ y-c ∈ Icc 1.9 6.32 := by
  refine ⟨⟨hg,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith [hl.1,hl.2,hD.1,hD.2,hr.1,hr.2]
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentSeries.lean
section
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

section
open TableBound

def hermite : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | 1 => fun z => z
  | n+2 => fun z => z*hermite (n+1) z-((n:ℝ)+1)*hermite n z

theorem hermite_deriv (n : ℕ) (z : ℝ) :
    HasDerivAt (hermite n) (z*hermite n z-hermite (n+1) z) z ∧
    HasDerivAt (hermite (n+1)) (((n:ℝ)+1)*hermite n z) z := by
  induction n with
  | zero =>
    constructor
    · simpa only [hermite,mul_one,sub_self] using hasDerivAt_const z (1:ℝ)
    simpa only [Nat.cast_zero,zero_add,hermite,mul_one] using hasDerivAt_id' z
  | succ n ih =>
    constructor
    · rw [show z*hermite (n+1) z-hermite (n+2) z=((n:ℝ)+1)*hermite n z by
        rw [hermite];ring]
      exact ih.2
    refine HasDerivAt.congr_deriv (((hasDerivAt_id' z).mul ih.2).sub (ih.1.const_mul ((n:ℝ)+1))) (Eq.symm ?_)
    push_cast
    ring

def translated (n : ℕ) (z v : ℝ) := hermite n (z-v)*exp (v*z-v^2/2)

theorem translated_deriv (n : ℕ) (z v : ℝ) :
    HasDerivAt (translated n z) (translated (n+1) z v) v := by
  have hi := hasDerivAt_id' v
  have hf := (hermite_deriv n (z-v)).1.comp v (hi.const_sub z)
  have hg := ((hi.mul_const z).sub ((hi.pow 2).div_const 2)).exp
  refine HasDerivAt.congr_deriv (f:=translated n z) (hf.mul hg) ?_
  unfold translated
  simp only [Function.comp_apply,Pi.pow_apply,Pi.sub_apply,Pi.div_apply,Pi.mul_apply]
  ring

theorem translated_cont (n : ℕ) (z : ℝ) : Continuous (translated n z) :=
  continuous_iff_continuousAt.mpr fun v => (translated_deriv n z v).continuousAt

theorem translated_kernel (n : ℕ) (z v : ℝ) :
    translated n z v = hermite n (z-v)*bell (z-v)/bell z := by
  have he : bell (z-v)=bell z*exp (v*z-v^2/2) := by
    rw [bell_eq,bell_eq,Quad.shape,Quad.shape,mul_assoc,←Real.exp_add];congr 2;ring
  rw [translated,he,eq_div_iff (show 0 < bell z from gaussianPDFReal_pos _ _ _ one_ne_zero).ne']
  ring

theorem hermite_poly (x y : ℝ) :
    poly x y = hermite 1 x*hermite 2 y+hermite 2 x*hermite 1 y := by
  norm_num [poly,hermite]
  ring
end

section
def expansion (n : ℕ) (z v t : ℝ) :=
  translated n z t+
  translated (n+1) z t*(v-t)+
  translated (n+2) z t*(v-t)^2/2+
  translated (n+3) z t*(v-t)^3/6+
  translated (n+4) z t*(v-t)^4/24+
  translated (n+5) z t*(v-t)^5/120

theorem expansion_deriv (n : ℕ) (z v t : ℝ) :
    HasDerivAt (expansion n z v) (translated (n+6) z t*(v-t)^5/120) t := by
  have hf := (hasDerivAt_id' t).const_sub v
  have ha := (translated_deriv n z t).add ((translated_deriv (n+1) z t).mul hf)
  have hb := ha.add (((translated_deriv (n+2) z t).mul (hf.pow 2)).div_const 2)
  have hc := hb.add (((translated_deriv (n+3) z t).mul (hf.pow 3)).div_const 6)
  have hd := hc.add (((translated_deriv (n+4) z t).mul (hf.pow 4)).div_const 24)
  convert hd.add (((translated_deriv (n+5) z t).mul (hf.pow 5)).div_const 120) using 1
  try any_goals (funext _; rfl)
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  ring

theorem endpoint_rise (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ g t) : f 0 ≤ f 1 := by
  have hd : Differentiable ℝ f := fun t => (hf t).differentiableAt
  have hm : MonotoneOn f (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd.continuous.continuousOn hd.differentiableOn
    intro y hy
    rw [(hf y).deriv]
    exact hg y (interior_subset hy)
  exact hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

theorem taylor6 (n : ℕ) (hm : ∀ t, |t| ≤ 0.5 → |translated (n+6) z t| ≤ M)
    (hv : |v| ≤ 0.5) :
    |translated n z v-expansion n z v 0| ≤ M*v^6/720 := by
  have hh (s : ℝ) (hs : |s| ≤ 1) :
      s*expansion n z v 0-M*v^6/720 ≤ s*translated n z v := by
    let F := fun t => s*expansion n z v (v*t)-M*v^6*(1-t)^6/720
    let G := fun t => (M+s*translated (n+6) z (v*t))*v^6*(1-t)^5/120
    have hd (t : ℝ) : HasDerivAt F (G t) t := by
      have h1 := hasDerivAt_id' t
      have h2 := (expansion_deriv n z v (v*t)).comp t (h1.const_mul v)
      refine HasDerivAt.congr_deriv ((h2.const_mul s).sub ((((h1.const_sub 1).pow 6).const_mul (M*v^6)).div_const 720)) (Eq.symm ?_)
      unfold G
      ring
    have hg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ G t := by
      have hu : |v*t| ≤ 0.5 := by rw [abs_mul,abs_of_nonneg ht.1];exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans hv
      have hj : |s*translated (n+6) z (v*t)| ≤ M := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (hm _ hu)
      have hp : 0 ≤ M+s*translated (n+6) z (v*t) := by linarith only [(abs_le.mp hj).1]
      have he := sub_nonneg.mpr ht.2
      unfold G
      positivity
    have hf := endpoint_rise hd hg
    simpa [F,expansion] using hf
  exact abs_le.mpr ⟨by linarith only [hh 1 (by norm_num)],by linarith only [hh (-1) (by norm_num)]⟩
end

section
def rawMoment (ν : Measure ℝ) (n : ℕ) := ∫ v, v^n ∂ν
def scaledMoment (ν : Measure ℝ) (n : ℕ) := rawMoment ν n / rawMoment ν 2
def seriesMean (ν : Measure ℝ) (n : ℕ) (z : ℝ) := ∫ v, translated n z v ∂ν

omit [IsProbabilityMeasure ν] in
theorem raw_pos (ν : Measure ℝ) : 0 ≤ rawMoment ν 2 :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem raw_bound (h : Narrow ν V) (n : ℕ) :
    |rawMoment ν (n+2)| ≤ 0.5^n*rawMoment ν 2 := by
  rw [rawMoment,rawMoment,←integral_const_mul,←Real.norm_eq_abs]
  have hi : Integrable (fun v : ℝ => v^2) ν := h.strip.int (by fun_prop)
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  filter_upwards [h.limit] with v hv
  rw [Real.norm_eq_abs,pow_add,abs_mul,abs_pow,abs_pow,sq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hv n) (sq_nonneg _)

theorem moment_bounds (h : Narrow ν V) (n : ℕ) :
    |scaledMoment ν (n+2)| ≤ 0.5^n ∧
    rawMoment ν (n+2) = scaledMoment ν (n+2)*rawMoment ν 2 := by
  have hh := raw_bound h n
  unfold scaledMoment
  rcases (raw_pos ν).eq_or_lt with he|he
  · rw [← he,mul_zero] at hh
    rw [abs_nonpos_iff.mp hh,zero_div,abs_zero,zero_mul]
    exact ⟨by positivity,rfl⟩
  rw [abs_div,abs_of_pos he,div_le_iff₀ he,div_mul_cancel₀ _ he.ne']
  exact ⟨hh,rfl⟩

theorem moment_box (h : Narrow ν V) :
    |scaledMoment ν 3| ≤ 0.5 ∧ scaledMoment ν 4 ∈ Icc 0 (0.5^2) ∧
    |scaledMoment ν 5| ≤ 0.5^3 := by
  have hp : 0 ≤ rawMoment ν 4 := integral_nonneg (fun v => by positivity)
  exact ⟨by simpa only [pow_one] using (moment_bounds h 1).1,
    ⟨div_nonneg hp (raw_pos _),(le_abs_self _).trans (moment_bounds h 2).1⟩,
    (moment_bounds h 3).1⟩

def coeffMean (ν : Measure ℝ) (n : ℕ) (z : ℝ) :=
  hermite (n+2) z/2 + scaledMoment ν 3*hermite (n+3) z/6 +
  scaledMoment ν 4*hermite (n+4) z/24 + scaledMoment ν 5*hermite (n+5) z/120

theorem integrated_expansion (h : Narrow ν V) (n : ℕ) (z : ℝ) :
    Integrable (fun v => expansion n z v 0) ν ∧ (∫ v, expansion n z v 0 ∂ν) =
      hermite n z+rawMoment ν 2 * coeffMean ν n z := by
  have hi (k : ℕ) : Integrable (fun v : ℝ => v^k) ν := h.strip.int (by fun_prop)
  have h1 := (integrable_const (μ:=ν) (hermite n z)).add ((hi 1).const_mul (hermite (n+1) z))
  have h2 := h1.add (((hi 2).const_mul (hermite (n+2) z)).div_const 2)
  have h3 := h2.add (((hi 3).const_mul (hermite (n+3) z)).div_const 6)
  have h4 := h3.add (((hi 4).const_mul (hermite (n+4) z)).div_const 24)
  have he (k : ℕ) : translated k z 0=hermite k z := by simp [translated]
  unfold expansion
  simp_rw [he,sub_zero]
  have hi' : Integrable (fun v : ℝ => v) ν := h.strip.int continuous_id'
  simp only [pow_one,Pi.add_def] at h1 h2 h3 h4
  refine ⟨h4.add (((hi 5).const_mul (hermite (n+5) z)).div_const 120),?_⟩
  rw [integral_add h4 (((hi 5).const_mul _).div_const _),
    integral_add h3 (((hi 4).const_mul _).div_const _),
    integral_add h2 (((hi 3).const_mul _).div_const _),
    integral_add h1 (((hi 2).const_mul _).div_const _),
    integral_add (integrable_const _) (hi'.const_mul _)]
  have hr (k : ℕ) : (∫ v, v^k ∂ν)=rawMoment ν k := rfl
  simp only [integral_div,integral_const_mul,integral_const,h.zero,probReal_univ,one_smul]
  simp only [hr]
  try rw [integral_const_mul,h.zero]
  rw [(moment_bounds h 1).2,(moment_bounds h 2).2,(moment_bounds h 3).2,coeffMean]
  ring
end

section
theorem expansion_error (h : Narrow ν V) (n : ℕ)
    (hm : ∀ t, |t| ≤ 0.5 → |translated (n+6) z t| ≤ M) :
    |seriesMean ν n z - (hermite n z+rawMoment ν 2*coeffMean ν n z)| ≤
      rawMoment ν 2*(0.5^4/720*M) := by
  have hi := h.strip.int (translated_cont n z)
  have hj := integrated_expansion h n z
  have hp := (abs_nonneg _).trans (hm 0 (by norm_num))
  rw [seriesMean,←hj.2,←integral_sub hi hj.1,←Real.norm_eq_abs,rawMoment,←integral_mul_const]
  have hx : Integrable (fun v : ℝ => v^2) ν := h.strip.int (by fun_prop)
  apply norm_integral_le_of_norm_le (hx.mul_const _)
  filter_upwards [h.limit] with v hv
  rw [Real.norm_eq_abs]
  refine (taylor6 n hm hv).trans ?_
  have ht := pow_le_pow_left₀ (abs_nonneg v) hv 4
  rw [show |v|^4=v^4 by rw [show 4=2*2 by rfl,pow_mul,sq_abs,pow_mul]] at ht
  linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg (sq_nonneg v) hp)]

def momentCoef (ν : Measure ℝ) (n : ℕ) (z : ℝ) :=
  if rawMoment ν 2 = 0 then coeffMean ν n z else
    (seriesMean ν n z-hermite n z)/rawMoment ν 2

theorem coefficient_interval (h : Narrow ν V) (n : ℕ)
    (hm : ∀ t, |t| ≤ 0.5 → |translated (n+6) z t| ≤ M) :
    seriesMean ν n z = hermite n z+rawMoment ν 2*momentCoef ν n z ∧
    |momentCoef ν n z-coeffMean ν n z| ≤ 0.5^4/720*M := by
  have he := expansion_error h n hm
  have hp := (abs_nonneg _).trans (hm 0 (by norm_num))
  unfold momentCoef
  rcases (raw_pos ν).eq_or_lt with hv|hv
  · rw [if_pos hv.symm,hv.symm,zero_mul,add_zero,sub_self,abs_zero]
    rw [hv.symm,zero_mul,zero_mul,add_zero] at he
    exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp he),by positivity⟩
  rw [if_neg hv.ne']
  constructor
  · rw [mul_div_cancel₀ _ hv.ne'];ring
  rw [show (seriesMean ν n z-hermite n z)/rawMoment ν 2-coeffMean ν n z =
      (seriesMean ν n z-(hermite n z+rawMoment ν 2*coeffMean ν n z))/rawMoment ν 2 by
        field_simp;ring, abs_div,abs_of_pos hv,div_le_iff₀ hv,mul_comm _ (rawMoment ν 2)]
  exact he

theorem zero_variance (h : Narrow ν V) (n : ℕ) (hv : rawMoment ν 2=0) (a z : ℝ)
    (hm : ∀ t, |t| ≤ 0.5 → |translated (n+6) z t| ≤ M) :
    seriesMean ν n z = hermite n z+rawMoment ν 2*a := by
  rw [(coefficient_interval h n hm).1,hv,zero_mul,zero_mul]
end

section
open TableBound

def leading (z θ d₀ d₁ d₂ α : ℝ) :=
  d₁*(θ^2-1)+d₂*θ - poly z θ*α*d₀

def crossTerm (d₁ d₂ e₁ e₂ : ℝ) := d₁*e₂+d₂*e₁

def divisor (α a b : ℝ) := α*a+(1-α)*b

theorem signed_identity (d₀ d₁ d₂ e₀ e₁ e₂ z θ V W α : ℝ)
    (hd : divisor α (1+V*d₀) (1+W*e₀) ≠ 0) :
    ((z+V*d₁)*(θ^2-1+W*e₂)+(z^2-1+V*d₂)*(θ+W*e₁)) /
      divisor α (1+V*d₀) (1+W*e₀) =
    poly z θ + (V*leading z θ d₀ d₁ d₂ α+W*leading θ z e₀ e₁ e₂ (1-α)+
      V*W*crossTerm d₁ d₂ e₁ e₂) / divisor α (1+V*d₀) (1+W*e₀) := by
  rw [div_eq_iff hd,add_mul (poly z θ),div_mul_cancel₀ _ hd]
  unfold divisor leading crossTerm poly
  ring

theorem combine_weight (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B)
    (E t : ℝ) :
    exp (t/2)*a*b*E/(exp t*a*A+b*B) =
      exp (t/2)*a*b/(exp t*a+b)*(E/divisor (exp t*a/(exp t*a+b)) A B) := by
  have he : divisor (exp t*a/(exp t*a+b)) A B=(exp t*a*A+b*B)/(exp t*a+b) := by
    unfold divisor
    field_simp; all_goals norm_num
  rw [he]
  field_simp

theorem mass_param (hb : 0 < b) (hj : 0 < j) (ha : 0 < a) (ht : 0 < t)
    (hA : 0 < A) (hB : 0 < B) (E : ℝ) :
    b*j*a*t*E/(b*a*A+j*t*B)/Real.sqrt (b*j) =
      exp (log (b/j)/2)*a*t*E/(exp (log (b/j))*a*A+t*B) := by
  have he : exp (log (b/j)/2)=Real.sqrt (b*j)/j := by
    have hh : exp (log (b/j)/2)^2 = b/j := by
      rw [sq,←Real.exp_add,show log (b/j)/2+log (b/j)/2=log (b/j) by ring,Real.exp_log (by positivity)]
    rw [eq_div_iff hj.ne',←Real.sqrt_sq (show 0 ≤ exp (log (b/j)/2)*j by positivity),mul_pow,hh]
    congr 1
    field_simp
  rw [he,Real.exp_log (by positivity),div_eq_iff (by positivity),div_eq_iff (by positivity)]
  have hs := Real.sq_sqrt (mul_pos hb hj).le
  field_simp
  rw [hs]
  ring

theorem cross_size (hv : V ∈ Icc (0:ℝ) 0.011) (hw : W ∈ Icc (0:ℝ) 0.011) :
    V*W ≤ 0.0055*(V+W) := by
  linarith only [mul_le_mul_of_nonneg_left hv.2 hw.1,mul_le_mul_of_nonneg_left hw.2 hv.1]

theorem cross_charge (hv : V ∈ Icc (0:ℝ) 0.011) (hw : W ∈ Icc (0:ℝ) 0.011)
    (A B U : ℝ) :
    V*A+W*B+V*W*U ∈ Icc
      (V*(A-0.0055*|U|)+W*(B-0.0055*|U|)) (V*(A+0.0055*|U|)+W*(B+0.0055*|U|)) := by
  have hh := mul_le_mul_of_nonneg_right (cross_size hv hw) (abs_nonneg U)
  have hp := mul_nonneg hv.1 hw.1
  constructor
  · linarith only [hh,mul_le_mul_of_nonneg_left (neg_le_abs U) hp]
  linarith only [hh,mul_le_mul_of_nonneg_left (le_abs_self U) hp]

theorem divisor_enclosure (ha : α ∈ Icc (0:ℝ) 1) (hl : Narrow μ 0.011) (hr : Narrow ν 0.011)
    (z θ : ℝ) :
    divisor α (ratioF μ z) (ratioF ν θ) ∈ Icc 0.9945
      (max (1+0.044*(exp (|z|/2)-1-|z|/2)) (1+0.044*(exp (|θ|/2)-1-|θ|/2))) := by
  have hd : 0 ≤ 1-α := sub_nonneg.mpr ha.2
  unfold divisor
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (hl.lower z) ha.1,mul_le_mul_of_nonneg_left (hr.lower θ) hd]
  let a := 1+0.044*(exp (|z|/2)-1-|z|/2)
  let b := 1+0.044*(exp (|θ|/2)-1-|θ|/2)
  have hx := (hl.outer_upper z).trans (le_max_left a b)
  have hy := (hr.outer_upper θ).trans (le_max_right a b)
  change _ ≤ max a b
  linarith only [mul_le_mul_of_nonneg_left hx ha.1,mul_le_mul_of_nonneg_left hy hd]
end

section
def splitDen (A B t : ℝ) := A*exp (t/2)+B*exp (-t/2)
def splitD (A B t : ℝ) := (A*exp (t/2)-B*exp (-t/2))/2
def factorW (A B C t : ℝ) := C / splitDen A B t
def factorD (A B C t : ℝ) := -C*splitD A B t / splitDen A B t^2
def factorDD (A B C t : ℝ) := factorW A B C t*(2*(splitD A B t/splitDen A B t)^2-1/4)

variable {C : ℝ}
theorem split_positive (ha : 0 < A) (hb : 0 < B) (t : ℝ) : 0 < splitDen A B t := by
  unfold splitDen
  positivity

theorem split_deriv (A B t : ℝ) :
    HasDerivAt (splitDen A B) (splitD A B t) t ∧
    HasDerivAt (splitD A B) (splitDen A B t/4) t := by
  have hl := (((hasDerivAt_id' t).div_const 2).exp).const_mul A
  have hr := (((hasDerivAt_id' t).neg.div_const 2).exp).const_mul B
  constructor
  · convert hl.add hr using 1
    try any_goals (funext _; rfl)
    try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
    unfold splitD;ring
  convert (hl.sub hr).div_const 2 using 1
  try any_goals (funext _; rfl)
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  unfold splitDen;ring

theorem factor_formula (A B C t : ℝ) :
    factorW A B C t = exp (t/2)*C/(exp t*A+B) := by
  have he : exp (t/2)*splitDen A B t = exp t*A+B := by
    rw [splitDen,mul_add,mul_left_comm _ A,mul_left_comm _ B,←Real.exp_add,←Real.exp_add,
      show t/2+t/2=t by ring,show t/2+-t/2=0 by ring,Real.exp_zero]
    ring
  rw [factorW,←he,mul_div_mul_left _ _ (Real.exp_pos _).ne']

theorem factor_deriv (ha : 0 < A) (hb : 0 < B) (C t : ℝ) :
    HasDerivAt (factorW A B C) (factorD A B C t) t ∧
    HasDerivAt (factorD A B C) (factorDD A B C t) t := by
  have hp := split_positive ha hb t
  obtain ⟨hl,hr⟩ := split_deriv A B t
  constructor
  · convert (hasDerivAt_const t C).div hl hp.ne' using 1
    try any_goals (funext _; rfl)
    try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
    unfold factorD
    ring
  convert (hr.const_mul (-C)).div (hl.pow 2) (pow_ne_zero 2 hp.ne') using 1
  try any_goals (funext _; rfl)
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  unfold factorDD factorW
  field_simp
  ring

theorem factor_bounds (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (t : ℝ) :
    |deriv (factorW A B C) t| ≤ factorW A B C t/2 ∧
    |deriv (deriv (factorW A B C)) t| ≤ factorW A B C t/4 := by
  have hp := split_positive ha hb t
  have hw : 0 ≤ factorW A B C t := div_nonneg hc.le hp.le
  have hr : |splitD A B t / splitDen A B t| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le,splitD,splitDen]
    constructor <;> linarith only [mul_pos ha (Real.exp_pos (t/2)),mul_pos hb (Real.exp_pos (-t/2))]
  rw [show deriv (factorW A B C) = factorD A B C from
    funext (fun x => (factor_deriv ha hb C x).1.deriv),(factor_deriv ha hb C t).2.deriv]
  constructor
  · rw [show factorD A B C t = -(factorW A B C t*(splitD A B t/splitDen A B t)) by
      unfold factorD factorW;ring,abs_neg,abs_mul,abs_of_nonneg hw]
    linarith only [mul_le_mul_of_nonneg_left hr hw]
  have he := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at he
  rw [factorDD,abs_mul,abs_of_nonneg hw]
  have ht : |2*(splitD A B t/splitDen A B t)^2-1/4| ≤ 1/4 := by
    rw [abs_le]
    constructor <;> linarith only [he,sq_nonneg (splitD A B t/splitDen A B t)]
  linarith only [mul_le_mul_of_nonneg_left ht hw]

theorem factor_local (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (ht : |t-s| ≤ 0.1) :
    factorW A B C t ≤ exp 0.05*factorW A B C s := by
  have he := abs_le.mp ht
  have hl : exp (s/2) ≤ exp 0.05*exp (t/2) := by rw [←Real.exp_add,Real.exp_le_exp];linarith
  have hr : exp (-s/2) ≤ exp 0.05*exp (-t/2) := by rw [←Real.exp_add,Real.exp_le_exp];linarith
  rw [factorW,factorW,←mul_div_assoc,div_le_div_iff₀ (split_positive ha hb _) (split_positive ha hb _)]
  unfold splitDen
  linarith only [mul_le_mul_of_nonneg_left hl (mul_pos hc ha).le,
    mul_le_mul_of_nonneg_left hr (mul_pos hc hb).le]
end

section
open TableBound

omit [IsProbabilityMeasure ν] in
theorem series_zero (ν : Measure ℝ) (z : ℝ) : seriesMean ν 0 z=ratioF ν z := by
  simp [seriesMean,translated,hermite,ratioF]

omit [IsProbabilityMeasure ν] in
theorem series_kernel (ν : Measure ℝ) (n : ℕ) (z : ℝ) :
    seriesMean ν n z=(∫ v, hermite n (z-v)*bell (z-v) ∂ν)/bell z := by
  unfold seriesMean
  simp_rw [translated_kernel,integral_div]

omit [IsProbabilityMeasure ν] in
theorem offset_density (ν : Measure ℝ) (z : ℝ) : (∫ v, bell (z-v) ∂ν) = bell z*ratioF ν z := by
  rw [←series_zero,series_kernel]
  simp only [hermite,one_mul]
  exact (mul_div_cancel₀ _ (show 0 < bell z from gaussianPDFReal_pos _ _ _ one_ne_zero).ne').symm

def mixedSeries (μ ν : Measure ℝ) (z θ : ℝ) :=
  seriesMean μ 1 z*seriesMean ν 2 θ+seriesMean μ 2 z*seriesMean ν 1 θ

theorem mixed_formula (hl : Narrow μ V) (hr : Narrow ν W) (z θ : ℝ) :
    (∫ v, ∫ u, bell (z-u)*bell (θ-v)*poly (z-u) (θ-v) ∂μ ∂ν) =
    bell z*bell θ*mixedSeries μ ν z θ := by
  have hp (t : ℝ) : 0 < bell t := gaussianPDFReal_pos _ _ _ one_ne_zero
  have he (u v : ℝ) :
      bell (z-u)*bell (θ-v)*poly (z-u) (θ-v) =
      bell z*bell θ*(translated 1 z u*translated 2 θ v+translated 2 z u*translated 1 θ v) := by
    simp_rw [translated_kernel,hermite_poly]
    field_simp [(hp z).ne',(hp θ).ne']
  have hi (n : ℕ) := hl.strip.int (translated_cont n z)
  have hj (n : ℕ) := hr.strip.int (translated_cont n θ)
  simp_rw [he,integral_const_mul,integral_add ((hi 1).mul_const _) ((hi 2).mul_const _),
    integral_mul_const]
  rw [integral_add ((hj 2).const_mul _) ((hj 1).const_mul _),integral_const_mul,
    integral_const_mul,mixedSeries]
  rfl

def pairDensity (μ ν : Measure ℝ) (z θ b j : ℝ) :=
  b*j*(∫ v, ∫ u, bell (z-u)*bell (θ-v)*poly (z-u) (θ-v) ∂μ ∂ν) /
    (b*(∫ u, bell (z-u) ∂μ)+j*(∫ v, bell (θ-v) ∂ν))

theorem weight_representation (hl : Narrow μ V) (hr : Narrow ν W) (hb : 0 < b)
    (hj : 0 < j) (z θ : ℝ) :
    pairDensity μ ν z θ b j / Real.sqrt (b*j) =
      factorW (bell z*ratioF μ z) (bell θ*ratioF ν θ) (bell z*bell θ) (log (b/j)) *
        mixedSeries μ ν z θ := by
  have hp (t : ℝ) : 0 < bell t := gaussianPDFReal_pos _ _ _ one_ne_zero
  rw [pairDensity,offset_density,offset_density,mixed_formula hl hr,factor_formula]
  have he := mass_param hb hj (hp z) (hp θ) (F_positive μ z) (F_positive ν θ) (mixedSeries μ ν z θ)
  simp only [mul_assoc, div_mul_eq_mul_div] at he ⊢
  exact he
end

section
open Local.Low.Incoming
variable {C : ℝ}

theorem mesh_multiplier : (0.1:ℝ)^2*exp 0.05/32 < 0.0004 := by
  have he := Real.add_one_le_exp (-0.05)
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at he
  linarith

theorem affine_blend (ht : t ∈ Icc (0:ℝ) 1)
    (ha : A ≤ (m*a+k)/D) (hb : B ≤ (m*b+k)/D) :
    blend t A B ≤ (m*blend t a b+k)/D :=
  (blend_le ht ha hb).trans_eq (by unfold blend;ring)

theorem divisor_range (ha : a ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc A B) (hy : y ∈ Icc A B) :
    a*x+(1-a)*y ∈ Icc A B := by
  have hl := blend_high ha hy.1 hx.1
  have hu := blend_le ha hy.2 hx.2
  unfold blend at *
  exact ⟨by linarith,by linarith⟩

theorem weighted_chord (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hx : x ∈ Icc a (a+0.1)) (hs : |s| ≤ 1) :
    blend (10*(x-a)) (s*factorW A B C a) (s*factorW A B C (a+0.1)) -
      (0.1^2*exp 0.05/32)*blend (10*(x-a)) (factorW A B C a) (factorW A B C (a+0.1)) ≤
      s*factorW A B C x := by
  let F := fun y => s*factorW A B C (a+4*y)
  let G := fun y => 4*s*factorD A B C (a+4*y)
  let J := fun y => 16*s*factorDD A B C (a+4*y)
  let w := blend (10*(x-a)) (factorW A B C a) (factorW A B C (a+0.1))
  have hw (t : ℝ) : 0 ≤ factorW A B C t := div_nonneg hc.le (split_positive ha hb t).le
  have ht : 10*(x-a) ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hp : 0 ≤ w := blend_pos ht (hw _) (hw _)
  have hd (y : ℝ) : HasDerivAt F (G y) y := by
    convert (((factor_deriv ha hb C (a+4*y)).1).comp y
      (((hasDerivAt_id' y).const_mul 4).const_add a)).const_mul s using 1
    try any_goals (funext _; rfl)
    try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
    unfold G;ring
  have hdd (y : ℝ) : HasDerivAt G (J y) y := by
    convert (((factor_deriv ha hb C (a+4*y)).2).comp y
      (((hasDerivAt_id' y).const_mul 4).const_add a)).const_mul (4*s) using 1
    try any_goals (funext _; rfl)
    try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
    unfold J;ring
  have hj (y : ℝ) (hy : y ∈ Icc (0:ℝ) (0+0.025)) : J y ≤ 4*exp 0.05*w := by
    let z := a+4*y
    have h1 := factor_local (s:=a) (t:=z) ha hb hc
      (abs_le.mpr (by unfold z;constructor <;> linarith [hy.1,hy.2]))
    have h2 := factor_local (s:=a+0.1) (t:=z) ha hb hc
      (abs_le.mpr (by unfold z;constructor <;> linarith [hy.1,hy.2]))
    have h3 : factorW A B C z ≤ exp 0.05*w :=
      (blend_high ht h1 h2).trans_eq (by unfold w blend;ring)
    have h4 := (factor_bounds ha hb hc z).2
    rw [show deriv (factorW A B C) = factorD A B C from
      funext (fun t => (factor_deriv ha hb C t).1.deriv),(factor_deriv ha hb C z).2.deriv] at h4
    have h5 : s*factorDD A B C z ≤ factorW A B C z/4 :=
      (le_abs_self _).trans ((abs_mul ..).le.trans ((mul_le_of_le_one_left (abs_nonneg _) hs).trans h4))
    change 16*s*factorDD A B C z ≤ _
    linarith only [h5,h3]
  have hh := Local.Low.Incoming.chord hd hdd (by positivity) hj
    (show (x-a)/4 ∈ Icc (0:ℝ) (0+0.025) from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  unfold F w at hh
  rw [show 40*((x-a)/4-0)=10*(x-a) by ring,show a+4*0=a by ring,
    show a+4*(0+0.025)=a+0.1 by ring,show a+4*((x-a)/4)=x by ring] at hh
  linarith only [hh]

theorem weight_interpolation (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hx : x ∈ Icc a (a+0.1)) :
    |factorW A B C x-blend (10*(x-a)) (factorW A B C a) (factorW A B C (a+0.1))| ≤
      0.0004*blend (10*(x-a)) (factorW A B C a) (factorW A B C (a+0.1)) := by
  have hw (t : ℝ) : 0 ≤ factorW A B C t := div_nonneg hc.le (split_positive ha hb t).le
  have ht : 10*(x-a) ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right mesh_multiplier.le
    (blend_pos ht (hw _) (hw _)))
  have hl := weighted_chord ha hb hc hx (s:=1) (by norm_num)
  have hu := weighted_chord ha hb hc hx (s:=-1) (by norm_num)
  unfold blend at *
  rw [abs_le]
  constructor <;> linarith only [hl,hu]
end
end Wits.Gaussian.V14.Adjacent

end
end
-- V14RankClose.lean
section
/-! E.17. The narrower initial box on the first 516 intervals follows
from the two center prices. It does not require a pressure-table iterate. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Local Local.Low Packet PacketEstimate
open Saving.Near Adjacent Adjacent.OneSided Geo.OuterTrial.FineGate Outer.Ranking
set_option maxRecDepth 50000
set_option maxHeartbeats 8300000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b c ℓ p q r z t u x y : ℝ}

def closeRange (v : Outer.Ranking.State) :=
  v.g ∈ Icc (5.843:ℝ) 7.572 ∧ v.e ∈ Icc (-0.535:ℝ) 0.535 ∧
  v.dl ∈ Icc (2.52:ℝ) 4.325 ∧ v.dr ∈ Icc (2.52:ℝ) 4.325 ∧
  v.L ∈ Icc (5.15:ℝ) 8.30 ∧ v.R ∈ Icc (5.15:ℝ) 8.30

theorem center_selected (ht : T ∈ classical.canonical)
    (ho : Opt 0.04 (R (classical.fit T)) a a) (hu : ¬Tie (R (classical.fit T)) a) : T a=a := by
  have h : Opt 0.04 (R (classical.fit T)) a (T a) := by
    rw [←show classical.k^2=0.04 by norm_num [classical]]
    exact (canonical_policy ht).opt _
  rcases lt_trichotomy (T a) a with hh|hh|hh
  · exact (hu ⟨_,_,hh,h,ho⟩).elim
  · exact hh
  exact (hu ⟨_,_,hh,ho,h⟩).elim

theorem Window.close_mean (w : Window T ℓ r) (h₁ : a-ℓ ∈ Ioo (2.45:ℝ) 4.15)
    (h₂ : r-a ∈ Ioo (2.45:ℝ) 4.15) (hf : T a=a) : |μ T ℓ r-a| ≤ 0.175 := by
  have hl : ℓ < a := by linarith only [h₁.1]
  have hr : a < r := by linarith only [h₂.1]
  have h₀ := w.branch.difference le_rfl hr.le hl.le
  have h₃ := w.branch.difference hl.le le_rfl hr.le
  rw [piece_inner w.order,piece_inner hr,hf] at h₀
  rw [piece_inner hr,piece_right,hf] at h₃
  unfold μ
  exact abs_le.mpr ⟨by linarith only [h₀.2,h₁.2,w.mean_limits.1],
    by linarith only [h₃.2,h₂.2,w.mean_limits.2.1]⟩

theorem close_box (ht : T ∈ classical.canonical)
    (hl : Junction (R (classical.fit T)) z a x)
    (hj : Junction (R (classical.fit T)) a b p)
    (hr : y-b ∈ Ioo (2.45:ℝ) 4.15) (hc : y ≤ c)
    (hu : ∀ u ∈ Icc b c, Tie (R (classical.fit T)) u ↔ u=y)
    (w : Window T ℓ p) (v : Window T p q)
    (hs : steeper T ℓ p) (hs' : steeper T p q)
    (hℓ : ℓ ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T ℓ p) (hm : MatrixProof.Next T p q) :
    closeRange (stats T ℓ p q) := by
  have ha : a<p := by linarith only [hj.left.1]
  have hb : p<b := by linarith only [hj.right.1]
  have hx : x<a := by linarith only [hl.right.1]
  have hy : b<y := by linarith only [hr.1]
  have jx := Stability.jump_of_tie ht ((hl.unique x hl.cut).mpr rfl)
  have jy := Stability.jump_of_tie ht ((hu y ⟨hy.le,hc⟩).mpr rfl)
  have hx₁ : x ≤ ℓ := le_of_not_gt fun hh => hn.2 _ ⟨hh,hx.trans ha⟩ jx
  have hx₂ : ℓ < a := by
    by_contra! hh
    exact hn.1.ne ((hj.unique ℓ ⟨hh,hn.1.le.trans hj.cut.2⟩).mp (positioned_tie ht hℓ))
  have hy₁ : q ≤ y := le_of_not_gt fun hh => hm.2 _ ⟨hb.trans hy,hh⟩ jy
  have hy₂ : b < q := by
    by_contra! hh
    exact hm.1.ne' ((hj.unique q ⟨ha.le.trans hm.1.le,hh⟩).mp (positioned_tie ht hq))
  have h₁ : ℓ=x := (hl.unique ℓ ⟨hl.cut.1.trans hx₁,hx₂.le⟩).mp (positioned_tie ht hℓ)
  have h₂ : q=y := (hu q ⟨hy₂.le,hy₁.trans hc⟩).mp (positioned_tie ht hq)
  subst x
  subst y
  have hf : T a=a := by
    have ho := (hj.lower a ⟨le_rfl,ha.le⟩).1
    rw [Adjacent.center_value ht hj.pair.1] at ho
    exact center_selected ht ho (fun h => ha.ne ((hj.unique a ⟨le_rfl,ha.le.trans hb.le⟩).mp h))
  have hg : T b=b := by
    have ho := (hj.higher b ⟨hb.le,le_rfl⟩).1
    rw [Adjacent.center_value ht hj.pair.2.1] at ho
    exact center_selected ht ho (fun h => hb.ne' ((hj.unique b ⟨ha.le.trans hb.le,le_rfl⟩).mp h))
  have hk : classical.k^2 = 0.04 := by norm_num [classical]
  have h₃ := center_price (canonical_policy ht) hk w.branch (piece_opt ht) hs
    ⟨hx.le,ha.le⟩ ⟨hn.1.le,le_rfl⟩ ((piece_inner ha).trans hf) hj.close.1.le
  have h₄ := center_price (canonical_policy ht) hk v.branch (piece_opt ht) hs'
    ⟨hb.le,hy.le⟩ ⟨le_rfl,hm.1.le⟩ ((piece_inner hy).trans hg) hj.close.2.1.le
  rw [show (p-b)^2=(b-p)^2 by ring] at h₄
  have h₅ : b-a ∈ Icc (6.193:ℝ) 7.222 := ⟨hj.close.2.2.1.le,hj.close.2.2.2.le⟩
  have he := center_boundaries h₅ (abs_le.mpr
    ⟨by linarith only [ha],by linarith only [hb]⟩) (center_test h₃.1 h₄.1 h₃.2 h₄.2)
  have hh := abs_lt.mp he
  have h₆ : a-ℓ ∈ Ioo (2.45:ℝ) 4.15 :=
    ⟨by linarith only [hl.right.1],by linarith only [hl.right.2]⟩
  have h₇ : p-a ∈ Ioo (2.45:ℝ) 4.15 :=
    ⟨by linarith only [hj.left.1],by linarith only [hj.left.2]⟩
  have h₈ : b-p ∈ Ioo (2.45:ℝ) 4.15 :=
    ⟨by linarith only [hj.right.1],by linarith only [hj.right.2]⟩
  obtain ⟨h₉,h₁₀,h₁₁,h₁₂⟩ := central_intervals h₅ he.le
    (w.close_mean h₆ h₇ hf) (v.close_mean h₈ hr hg)
  unfold closeRange stats atCut
  dsimp only
  rw [add_comm (μ T p q)]
  refine ⟨h₉,h₁₀,h₁₁,h₁₂,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals linarith only [h₅.1,hh.1,hh.2,h₆.1,h₆.2,h₇.2,h₈.2,hr.1,hr.2]

theorem close_stats (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    Actual (fun v => v.c ≤ 6.45 → closeRange v) := by
  intro T ht ℓ p q hw hℓ hp hq hn hm hp'
  change p ≤ 6.45 at hp'
  have h := (ho T ht).1
  obtain ⟨w,v⟩ := pair ht h (hc _ ht) (he _ ht) hw hℓ hp hq hn hm
  have hs := all_slopes ht h (hc _ ht) (he _ ht) hw.1 (hn.1.le.trans hw.2) hℓ hp hn
  have hs' := all_slopes ht h (hc _ ht) (he _ ht) (hw.1.trans hm.1.le) hw.2 hp hq hm
  obtain ⟨z,a,b,l,r,hz,hj,hr,_,_,hen,_⟩ := h
  obtain ⟨y,d,h₁⟩ := Stability.preceding (hc _ ht) hz hj
  have htp := positioned_tie ht hp
  have hpa : p < a := by
    by_contra! hh
    have her := (hr.unique p ⟨hh,by linarith only [hp',hr.spacing.1,hr.start.1]⟩).mp htp
    linarith only [her,hp',hr.start.1,hen.1.1]
  rcases le_total z p with hu|hu
  · have h₀ : p=l := (hj.unique p ⟨hu,hpa.le⟩).mp htp
    subst l
    exact close_box ht h₁ hj hen.1 (by linarith only [hr.spacing.1,hr.distance.2])
      hr.unique w v hs hs' hℓ hq hn hm
  have hy : y ≤ p := by linarith only [(abs_le.mp hz).2,h₁.close.2.2.1,hw.1]
  have h₀ : p=d := (h₁.unique p ⟨hy,hu⟩).mp htp
  subst d
  have hy' : |y| ≤ 4 := abs_le.mpr ⟨by linarith only [hw.1,h₁.left.2],
    by linarith only [hy,hp',h₁.left.1]⟩
  obtain ⟨t,s,h₂⟩ := Stability.preceding (hc _ ht) hy' h₁
  exact close_box ht h₂ h₁ ⟨by linarith only [hj.left.1],by linarith only [hj.left.2]⟩
    hj.cut.2 hj.unique w v hs hs' hℓ hq hn hm

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankRoute.lean
section
/-! A single scalar residual is shared by all applicable source identities.
Intervals at the next two cuts overlap, including when one of the next
cuts is outside the table. No information about a retained row is used. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate Outer.Ranking
set_option maxRecDepth 50000
set_option maxHeartbeats 9900000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b c d p q r s : ℝ}
variable {P : Outer.Ranking.State → Prop}

def massStep (x : Outer.Ranking.State) := ratioQ x.c (x.c+x.R)

def Route (P : Outer.Ranking.State → Prop) (u x v w : Outer.Ranking.State) :=
  P x ∧ EitherRay P u ∧ Forward P v ∧
  u.c=x.c-x.L ∧ v.c=x.c+x.R ∧ w.c=v.c+v.R ∧
  u.R=x.L ∧ v.L=x.R ∧ w.L=v.R ∧
  x.L=x.dl+u.dr ∧ x.R=x.dr+v.dl ∧ v.R=v.dr+w.dl ∧
  (x.c ≤ 22.65 → P v ∧ Forward P w) ∧
  (x.c ≤ 10.8 → P w)

def Balance (x v w : Outer.Ranking.State) (F : ℝ) :=
  let C := F-x.dr+τ x.c
  (8.4 ≤ v.c → ∃ K ∈ Icc (1.9:ℝ) 14.6, C = massStep x*(v.dl+K)) ∧
  (x.c ≤ 22.65 → ∃ K ∈ Icc (1.9:ℝ) 14.6,
    C = massStep x*(v.g+massStep v*(w.dl+K))) ∧
  (x.c ≤ 10.8 → ∃ K ∈ Icc (3.9:ℝ) 21,
    C = massStep x*(v.g+massStep v*(w.g+massStep w*K)))

theorem step_at (T : ℝ → ℝ) (a p q : ℝ) :
    massStep (stats T a p q) = ratioQ p q := by
  simp only [massStep,stats,atCut];congr 1;ring

theorem Actual.route (h : Actual P) (ht : T ∈ classical.canonical)
    (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    let b := leftN ht a
    let r := rightN ht q
    let s := rightN ht r
    let u := stats T b a p
    let x := stats T a p q
    let v := stats T p q r
    let w := stats T q r s
    Route P u x v w ∧ Balance x v w (averageForce classical T p) := by
  obtain ⟨h₀,h₁,h₂,hl,hr,_,_⟩ := h.neighbors ht ho hc he hw ha hp hq hn hm
  obtain ⟨hr',hr''⟩ := rightN_spec ht q
  obtain ⟨hs',hs''⟩ := rightN_spec ht (rightN ht q)
  have hq' := hw.1.trans hm.1.le
  have hᵣ := hq'.trans hr''.1.le
  have hₛ := hᵣ.trans hs''.1.le
  have hw₀ := located ht (ho _ ht).1 (hc _ ht) (he _ ht) hq' hw.2 hp hq hm
  have hu (hx : p ≤ 22.65) : q ≤ 34.5 := by linarith only [hx,hw₀.width]
  have hw₁ (hx : p ≤ 22.65) :=
    located ht (ho _ ht).1 (hc _ ht) (he _ ht) hᵣ (hu hx) hq hr' hr''
  have hv (hx : p ≤ 10.8) : rightN ht q ≤ 34.5 := by
    linarith only [hx,hw₀.width,(hw₁ (by linarith only [hx])).width]
  have hw₂ (hx : p ≤ 10.8) :=
    located ht (ho _ ht).1 (hc _ ht) (he _ ht) hₛ (hv hx) hr' hs' hs''
  refine ⟨⟨h₀,h₁,h₂,?_,?_,?_,rfl,rfl,rfl,hl,hr,?_,?_,?_⟩,?_⟩
  · simp only [stats,atCut];ring
  · simp only [stats,atCut];ring
  · simp only [stats,atCut];ring
  · simp only [stats,atCut];ring
  · intro hx
    exact ⟨h _ ht _ _ _ ⟨hq',hu hx⟩ hp hq hr' hm hr'',
      h.next ht ho hc he ⟨hq',hu hx⟩ hq hr' hs' hr'' hs''⟩
  · intro hx
    exact h _ ht _ _ _ ⟨hᵣ,hv hx⟩ hq hr' hs' hr'' hs''
  dsimp only [Balance]
  rw [step_at,step_at,step_at]
  simp only [stats,atCut]
  refine ⟨?_,?_,?_⟩
  · intro hx
    obtain ⟨K,hK,e⟩ := first_expansion ht hw₀ hx
    exact ⟨K,hK,by linarith only [e]⟩
  · intro hx
    obtain ⟨K,hK,e⟩ := second_expansion ht hw₀ (hw₁ hx) hw.1
    exact ⟨K,hK,by linarith only [e]⟩
  intro hx
  obtain ⟨K,hK,e⟩ := third_expansion ht hw₀ (hw₁ (by linarith only [hx])) (hw₂ hx) hw.1
  exact ⟨K,hK,by linarith only [e]⟩

theorem Balance.offset {x v w : Outer.Ranking.State} {F L H : ℝ}
    (h : Balance x v w F) (he : x.dr = x.g/2-x.e) (hf : F ∈ Icc L H) :
    ∃ C : ℝ, x.e ∈ Icc (x.g/2+C-τ x.c-H) (x.g/2+C-τ x.c-L) ∧
      (8.4 ≤ v.c → ∃ K ∈ Icc (1.9:ℝ) 14.6, C = massStep x*(v.dl+K)) ∧
      (x.c ≤ 22.65 → ∃ K ∈ Icc (1.9:ℝ) 14.6,
        C = massStep x*(v.g+massStep v*(w.dl+K))) ∧
      (x.c ≤ 10.8 → ∃ K ∈ Icc (3.9:ℝ) 21,
        C = massStep x*(v.g+massStep v*(w.g+massStep w*K))) :=
  ⟨F-x.dr+τ x.c,⟨by linarith only [he,hf.2],by linarith only [he,hf.1]⟩,h⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankChord.lean
section
/-! Conversion of the actual finite incident force to the Hermite
representation. One interpolation cell in log(b/j) suffices for all
noise ordinates, with the signed and absolute sums kept separate. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open V13.Discrete Local.Low.Incoming
set_option maxRecDepth 50000
set_option maxHeartbeats 11000000
set_option Elab.async false
set_option autoImplicit false
variable {ρ ξ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
variable {b j g a t z s U V : ℝ}

theorem bell_line (y u : ℝ) : bell (y-u) = unitFactor*Wits.Gaussian.W y u := by
  rw [←translated_bell,Wits.Gaussian.normalize]

theorem converted_num (ρ ξ : Measure ℝ) [IsProbabilityMeasure ρ] (y g : ℝ) :
    (∫ v, ∫ u, bell (y-u)*bell (g-y-v)*Adjacent.poly (y-u) (g-y-v) ∂ρ ∂ξ) =
      unitFactor^2*numerator ρ (Adjacent.turn ξ g) y := by
  let F := fun w : ℝ × ℝ =>
    Wits.Gaussian.W y w.2*Wits.Gaussian.W y w.1*Adjacent.poly (y-w.2) (w.1-y)
  have hf : Continuous F := by unfold F Wits.Gaussian.W Adjacent.poly;fun_prop
  have hi : StronglyMeasurable (fun v => ∫ u, F (v,u) ∂ρ) :=
    hf.stronglyMeasurable.integral_prod_right'
  unfold numerator
  dsimp only [F] at hi
  rw [show Adjacent.turn ξ g=ξ.map (fun v => g-v) from rfl,integral_map (by fun_prop) hi.aestronglyMeasurable,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  have hw : Wits.Gaussian.W (g-y) v = Wits.Gaussian.W y (g-v) := by
    unfold Wits.Gaussian.W
    congr 2; ring
  rw [bell_line,bell_line,hw,show g-y-v=g-v-y by ring]
  ring

theorem converted_force (ρ ξ : Measure ℝ) [IsProbabilityMeasure ρ] (g y b j : ℝ) :
    realForce ρ (Adjacent.turn ξ g) b j y = pairDensity ρ ξ y (g-y) b j / 0.08 := by
  have hh (ν : Measure ℝ) (z : ℝ) : (∫ u, bell (z-u) ∂ν) = unitFactor*Z ν z := by
    simp_rw [bell_line,integral_const_mul]
    rfl
  have he : Z (Adjacent.turn ξ g) y = Z ξ (g-y) := by
    simpa only [sub_sub_cancel] using turn_Z ξ (g-y) g
  rw [realForce,pairDensity,converted_num,hh,hh,he,
    show b*(unitFactor*Z ρ y)+j*(unitFactor*Z ξ (g-y)) =
      unitFactor*(b*Z ρ y+j*Z ξ (g-y)) by ring]
  rw [←div_div,show b*j*(unitFactor^2*numerator ρ (Adjacent.turn ξ g) y) =
    b*j*unitFactor*numerator ρ (Adjacent.turn ξ g) y*unitFactor by ring,
    mul_div_cancel_right₀ _ norm_pos.ne']
  ring

def chordWeight (ρ ξ : Measure ℝ) (g t y : ℝ) :=
  factorW (bell y*ratioF ρ y) (bell (g-y)*ratioF ξ (g-y)) (bell y*bell (g-y)) t

def chordPrice (ρ ξ : Measure ℝ) (g t y : ℝ) :=
  chordWeight ρ ξ g t y*mixedSeries ρ ξ y (g-y)

def chordSum (ρ ξ : Measure ℝ) (g t : ℝ) :=
  ∑ n ∈ indexList g, chordPrice ρ ξ g t (n/50)

def chordAbs (ρ ξ : Measure ℝ) (g t : ℝ) :=
  ∑ n ∈ indexList g, |chordPrice ρ ξ g t (n/50)|

theorem chord_exact (hl : Narrow ρ U) (hr : Narrow ξ V) (hb : 0 < b) (hj : 0 < j) (g : ℝ) :
    finiteMesh g (realForce ρ (Adjacent.turn ξ g) b j) =
      Real.sqrt (b*j)/4*chordSum ρ ξ g (Real.log (b/j)) := by
  have hs : 0 < Real.sqrt (b*j) := by positivity
  unfold finiteMesh chordSum
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [converted_force,chordPrice,chordWeight,←weight_representation hl hr hb hj]
  field_simp
  ring

theorem chord_point (ρ ξ : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    (ht : t ∈ Icc a (a+0.1)) (g z : ℝ) :
    |chordPrice ρ ξ g t z-Local.Low.Incoming.blend (10*(t-a)) (chordPrice ρ ξ g a z) (chordPrice ρ ξ g (a+0.1) z)| ≤
      0.0004*Local.Low.Incoming.blend (10*(t-a)) |chordPrice ρ ξ g a z| |chordPrice ρ ξ g (a+0.1) z| := by
  have hp (y : ℝ) : 0 < bell y := gaussianPDFReal_pos _ _ _ one_ne_zero
  have hl := mul_pos (hp z) (F_positive ρ z)
  have hr := mul_pos (hp (g-z)) (F_positive ξ (g-z))
  have hc := mul_pos (hp z) (hp (g-z))
  have hw (u : ℝ) : 0 ≤ chordWeight ρ ξ g u z :=
    div_nonneg hc.le (split_positive hl hr u).le
  have hh : |chordWeight ρ ξ g t z-Local.Low.Incoming.blend (10*(t-a)) (chordWeight ρ ξ g a z)
         (chordWeight ρ ξ g (a+0.1) z)| ≤ 0.0004*Local.Low.Incoming.blend (10*(t-a)) (chordWeight ρ ξ g a z)
         (chordWeight ρ ξ g (a+0.1) z) := weight_interpolation hl hr hc ht
  have he := mul_le_mul_of_nonneg_right hh (abs_nonneg (mixedSeries ρ ξ z (g-z)))
  unfold chordPrice
  rw [abs_mul (chordWeight ρ ξ g a z),abs_mul (chordWeight ρ ξ g (a+0.1) z),
    abs_of_nonneg (hw a),abs_of_nonneg (hw (a+0.1))]
  rw [←abs_mul] at he
  unfold Local.Low.Incoming.blend at he ⊢
  convert he using 1
  · congr 1; ring
  ring

theorem interpolation (ρ ξ : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    (ht : t ∈ Icc a (a+0.1)) (g : ℝ) :
    |chordSum ρ ξ g t-Local.Low.Incoming.blend (10*(t-a)) (chordSum ρ ξ g a) (chordSum ρ ξ g (a+0.1))| ≤
      0.0004*Local.Low.Incoming.blend (10*(t-a)) (chordAbs ρ ξ g a) (chordAbs ρ ξ g (a+0.1)) := by
  unfold chordSum chordAbs Local.Low.Incoming.blend
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    (fun i _ => chord_point ρ ξ ht g (i/50)))

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankSeries.lean
section
/-! Exact packet-variance decomposition of the interpolated price.
The two variance coefficients incorporate one shared cross correction.
It vanishes at zero total variance and is bounded by 0.0055 in all cases. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open V13.Discrete
open Real (exp)
set_option maxRecDepth 50000
set_option maxHeartbeats 10900000
set_option Elab.async false
set_option autoImplicit false
variable {ρ ξ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
variable {a b u v V W z t : ℝ}

def chargeRate (V W : ℝ) := V*W/(V+W)

theorem charge_rate (hV : V ∈ Icc (0:ℝ) 0.011) (hW : W ∈ Icc (0:ℝ) 0.011) :
    chargeRate V W ∈ Icc (0:ℝ) 0.0055 ∧ (V+W)*chargeRate V W=V*W := by
  rcases (add_nonneg hV.1 hW.1).eq_or_lt with hs|hs
  · have hv : V=0 := by linarith only [hs,hV.1,hW.1]
    norm_num [chargeRate,hv]
  exact ⟨⟨div_nonneg (mul_nonneg hV.1 hW.1) hs.le,(div_le_iff₀ hs).mpr
    (cross_size hV hW)⟩,mul_div_cancel₀ _ hs.ne'⟩

theorem packet_coefficient (h : Narrow ρ V) (n : ℕ) (y : ℝ) :
    seriesMean ρ n y = hermite n y+rawMoment ρ 2*momentCoef ρ n y := by
  have hu : BddAbove ((fun x => |Adjacent.translated (n+6) y x|) '' Icc (-0.5:ℝ) 0.5) :=
    isCompact_Icc.bddAbove_image (Adjacent.translated_cont (n+6) y).abs.continuousOn
  obtain ⟨M,hM⟩ := hu
  exact (coefficient_interval (z:=y) (M:=M) h n (fun t ht => hM ⟨t,abs_le.mp ht,rfl⟩)).1

theorem packet_zero (h : Narrow ρ V) (y : ℝ) :
    ratioF ρ y=1+rawMoment ρ 2*momentCoef ρ 0 y := by
  rw [←series_zero,packet_coefficient h]
  rfl

def centerMass (z s t : ℝ) := exp t*bell z/(exp t*bell z+bell s)

def centerScale (z s t : ℝ) :=
  exp (t/2)*bell z*bell s/(exp t*bell z+bell s)

theorem center_mass (z s t : ℝ) :
    centerMass z s t ∈ Icc (0:ℝ) 1 ∧ 0 < centerScale z s t := by
  have hp (y : ℝ) : 0 < bell y := gaussianPDFReal_pos _ _ _ one_ne_zero
  have ha := hp z
  have hb := hp s
  exact ⟨⟨div_nonneg (by positivity) (by positivity),
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_right hb.le)⟩,by unfold centerScale;positivity⟩

def principal (ρ : Measure ℝ) (z s α : ℝ) :=
  leading z s (momentCoef ρ 0 z) (momentCoef ρ 1 z) (momentCoef ρ 2 z) α

def correction (ρ ξ : Measure ℝ) (z s : ℝ) :=
  chargeRate (rawMoment ρ 2) (rawMoment ξ 2) *
    crossTerm (momentCoef ρ 1 z) (momentCoef ρ 2 z) (momentCoef ξ 1 s) (momentCoef ξ 2 s)

def normalizer (ρ ξ : Measure ℝ) (z s t : ℝ) :=
  divisor (centerMass z s t) (ratioF ρ z) (ratioF ξ s)

def leftFactor (ρ ξ : Measure ℝ) (z s t : ℝ) :=
  (principal ρ z s (centerMass z s t)+correction ρ ξ z s)/normalizer ρ ξ z s t

def rightFactor (ρ ξ : Measure ℝ) (z s t : ℝ) :=
  (principal ξ s z (1-centerMass z s t)+correction ρ ξ z s)/normalizer ρ ξ z s t

theorem normalizer_range (h : Narrow ρ 0.011) (k : Narrow ξ 0.011) (z s t : ℝ) :
    normalizer ρ ξ z s t ∈ Icc 0.9945
      (max (1+0.044*(exp (|z|/2)-1-|z|/2)) (1+0.044*(exp (|s|/2)-1-|s|/2))) :=
  divisor_enclosure (center_mass z s t).1 h k z s

theorem mixed_decomposition (h : Narrow ρ 0.011) (k : Narrow ξ 0.011) (z s t : ℝ) :
    mixedSeries ρ ξ z s/normalizer ρ ξ z s t =
      Adjacent.poly z s+rawMoment ρ 2*leftFactor ρ ξ z s t+
        rawMoment ξ 2*rightFactor ρ ξ z s t := by
  have hd : normalizer ρ ξ z s t ≠ 0 := ne_of_gt
    ((by norm_num : (0:ℝ) < 0.9945).trans_le (normalizer_range h k z s t).1)
  have hs := (charge_rate (V:=rawMoment ρ 2) (W:=rawMoment ξ 2)
    ⟨raw_pos ρ,h.variance⟩ ⟨raw_pos ξ,k.variance⟩).2
  unfold normalizer at hd
  rw [packet_zero h,packet_zero k] at hd
  have he := signed_identity (momentCoef ρ 0 z) (momentCoef ρ 1 z) (momentCoef ρ 2 z)
    (momentCoef ξ 0 s) (momentCoef ξ 1 s) (momentCoef ξ 2 s)
    z s (rawMoment ρ 2) (rawMoment ξ 2) (centerMass z s t) hd
  have h₂ (x : ℝ) : hermite 2 x = x^2-1 := by simp [hermite,sq]
  unfold mixedSeries leftFactor rightFactor principal correction normalizer
  rw [packet_coefficient h,packet_coefficient k,packet_coefficient h,packet_coefficient k,
    h₂,h₂,show hermite 1 z = z from rfl,show hermite 1 s = s from rfl,
    packet_zero h,packet_zero k,he]
  have hh : ∀ X Y U D : ℝ,
      (rawMoment ρ 2*X+rawMoment ξ 2*Y+rawMoment ρ 2*rawMoment ξ 2*U)/D =
      rawMoment ρ 2*((X+chargeRate (rawMoment ρ 2) (rawMoment ξ 2)*U)/D)+
      rawMoment ξ 2*((Y+chargeRate (rawMoment ρ 2) (rawMoment ξ 2)*U)/D) := by
    intro X Y U D
    rw [←hs]
    ring
  rw [hh,add_assoc]

theorem price_decomposition (h : Narrow ρ 0.011) (k : Narrow ξ 0.011) (g t z : ℝ) :
    chordPrice ρ ξ g t z =
      centerScale z (g-z) t*(Adjacent.poly z (g-z)+rawMoment ρ 2*leftFactor ρ ξ z (g-z) t+
        rawMoment ξ 2*rightFactor ρ ξ z (g-z) t) := by
  have hp (y : ℝ) : 0 < bell y := gaussianPDFReal_pos _ _ _ one_ne_zero
  rw [←mixed_decomposition h k,chordPrice,chordWeight,factor_formula]
  unfold centerScale normalizer centerMass
  rw [←combine_weight (hp z) (hp (g-z)) (F_positive ρ z) (F_positive ξ (g-z))]
  ring

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankLedger.lean
section
/-! The pressure grid stores three signed sums and one absolute sum.
The same two variances apply to every observation index. Interpolating
the signed bounds with their absolute allowances yields an enclosure at
the actual mass ratio. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open V13.Discrete Local.Low.Incoming
set_option maxRecDepth 50000
set_option maxHeartbeats 10900000
set_option Elab.async false
set_option autoImplicit false
variable {ρ ξ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
variable {b j t a g L H U V W : ℝ}

def staticSum (g t : ℝ) :=
  ∑ n ∈ indexList g, centerScale (n/50) (g-n/50) t * Adjacent.poly (n/50) (g-n/50)

def leftSum (ρ ξ : Measure ℝ) (g t : ℝ) :=
  ∑ n ∈ indexList g, centerScale (n/50) (g-n/50) t * leftFactor ρ ξ (n/50) (g-n/50) t

def rightSum (ρ ξ : Measure ℝ) (g t : ℝ) :=
  ∑ n ∈ indexList g, centerScale (n/50) (g-n/50) t * rightFactor ρ ξ (n/50) (g-n/50) t

theorem variance_sums (h : Narrow ρ 0.011) (k : Narrow ξ 0.011) (g t : ℝ) :
    chordSum ρ ξ g t = staticSum g t + rawMoment ρ 2*leftSum ρ ξ g t +
      rawMoment ξ 2*rightSum ρ ξ g t := by
  unfold chordSum staticSum leftSum rightSum
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [price_decomposition h k]
  ring

structure Column where
  low : ℝ
  high : ℝ
  lowL : ℝ
  highL : ℝ
  lowR : ℝ
  highR : ℝ
  cost : ℝ

def Column.holds (c : Column) (ρ ξ : Measure ℝ) (g t : ℝ) :=
  staticSum g t ∈ Icc c.low c.high ∧
  leftSum ρ ξ g t ∈ Icc c.lowL c.highL ∧
  rightSum ρ ξ g t ∈ Icc c.lowR c.highR ∧ chordAbs ρ ξ g t ≤ c.cost

def Column.floor (c : Column) (vl vh wl wh : ℝ) :=
  c.low + min (vl*c.lowL) (vh*c.lowL) + min (wl*c.lowR) (wh*c.lowR) - 0.0004*c.cost

def Column.roof (c : Column) (vl vh wl wh : ℝ) :=
  c.high + max (vl*c.highL) (vh*c.highL) + max (wl*c.highR) (wh*c.highR) + 0.0004*c.cost

variable {vl vh wl wh : ℝ} {c d : Column}

theorem variance_product (hv : V ∈ Icc vl vh) (hp : 0 ≤ V) (hu : U ∈ Icc L H) :
    V*U ∈ Icc (min (vl*L) (vh*L)) (max (vl*H) (vh*H)) := by
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hu.1 hp)
    rcases le_total 0 L with h|h
    · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_right hv.1 h)
    exact (min_le_right ..).trans (mul_le_mul_of_nonpos_right hv.2 h)
  refine (mul_le_mul_of_nonneg_left hu.2 hp).trans ?_
  rcases le_total 0 H with h|h
  · exact (mul_le_mul_of_nonneg_right hv.2 h).trans (le_max_right ..)
  exact (mul_le_mul_of_nonpos_right hv.1 h).trans (le_max_left ..)

theorem Column.paid (hc : c.holds ρ ξ g t) (h : Narrow ρ 0.011) (k : Narrow ξ 0.011)
    (hv : rawMoment ρ 2 ∈ Icc vl vh) (hw : rawMoment ξ 2 ∈ Icc wl wh) :
    c.floor vl vh wl wh ≤ chordSum ρ ξ g t - 0.0004*chordAbs ρ ξ g t ∧
    chordSum ρ ξ g t + 0.0004*chordAbs ρ ξ g t ≤ c.roof vl vh wl wh := by
  obtain ⟨hs,h₁,h₂,h₃⟩ := hc
  obtain ⟨hl,hu⟩ := variance_product hv (raw_pos ρ) h₁
  obtain ⟨hl',hu'⟩ := variance_product hw (raw_pos ξ) h₂
  rw [variance_sums h k,Column.floor,Column.roof]
  constructor <;> linarith only [hs.1,hs.2,hl,hu,hl',hu',h₃]

theorem interpolate_paid (h : Narrow ρ 0.011) (k : Narrow ξ 0.011)
    (ht : t ∈ Icc a (a+0.1))
    (hc : c.holds ρ ξ g a) (hd : d.holds ρ ξ g (a+0.1))
    (hv : rawMoment ρ 2 ∈ Icc vl vh) (hw : rawMoment ξ 2 ∈ Icc wl wh) :
    chordSum ρ ξ g t ∈ Icc
      (Local.Low.Incoming.blend (10*(t-a)) (c.floor vl vh wl wh) (d.floor vl vh wl wh))
      (Local.Low.Incoming.blend (10*(t-a)) (c.roof vl vh wl wh) (d.roof vl vh wl wh)) := by
  obtain ⟨hc₁,hc₂⟩ := Column.paid hc h k hv hw
  obtain ⟨hd₁,hd₂⟩ := Column.paid hd h k hv hw
  have ht' : 10*(t-a) ∈ Icc (0:ℝ) 1 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hl := blend_le ht' hc₁ hd₁
  have hu := blend_le ht' hc₂ hd₂
  obtain ⟨ha,hb⟩ := abs_le.mp (interpolation ρ ξ ht g)
  unfold Local.Low.Incoming.blend at *
  constructor <;> linarith only [hl,hu,ha,hb]

def lowMesh (c d : Column) (t a b j vl vh wl wh : ℝ) :=
  Real.sqrt (b*j)/4*Local.Low.Incoming.blend (10*(t-a)) (c.floor vl vh wl wh) (d.floor vl vh wl wh)

def highMesh (c d : Column) (t a b j vl vh wl wh : ℝ) :=
  Real.sqrt (b*j)/4*Local.Low.Incoming.blend (10*(t-a)) (c.roof vl vh wl wh) (d.roof vl vh wl wh)

theorem interpolated_force (h : Narrow ρ 0.011) (k : Narrow ξ 0.011)
    (hb : 0 < b) (hj : 0 < j) (ht : Real.log (b/j) ∈ Icc a (a+0.1))
    (hc : c.holds ρ ξ g a) (hd : d.holds ρ ξ g (a+0.1))
    (hv : rawMoment ρ 2 ∈ Icc vl vh) (hw : rawMoment ξ 2 ∈ Icc wl wh) :
    finiteMesh g (realForce ρ (Adjacent.turn ξ g) b j) ∈ Icc
      (lowMesh c d (Real.log (b/j)) a b j vl vh wl wh)
      (highMesh c d (Real.log (b/j)) a b j vl vh wl wh) := by
  rw [chord_exact h k hb hj]
  obtain ⟨hl,hu⟩ := interpolate_paid h k ht hc hd hv hw
  have hp : 0 ≤ Real.sqrt (b*j)/4 := by positivity
  exact ⟨mul_le_mul_of_nonneg_left hl hp,mul_le_mul_of_nonneg_left hu hp⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankBarrier.lean
section
/-! A polynomial screen for incoming widths and gaps. The observation
at the right trace bounds the mass ratio. Strict growth of the normal
hazard converts this ratio to a quadratic condition on the two cuts. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate Outer.Ranking
set_option maxRecDepth 50000
set_option maxHeartbeats 9500000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a p q g D x y : ℝ}

theorem prior_exponent (ha : a < p) :
    Real.exp ((p^2-a^2)/50) < 1+priorRatio a p := by
  have h₁ : 0 < Q₀ p := Geo.tpos _ _
  have h₂ : 0 < Q₀ a := Geo.tpos _ _
  have h₃ : 0 < dens classical p := by
    rw [Geo.dens_exp (p:=classical) rfl]
    have := norm_pos
    positivity
  have hh := Geo.hazard_mono (p:=classical) rfl ha
  change dens classical a / Q₀ a < dens classical p / Q₀ p at hh
  have hm : dens classical a = Real.exp ((p^2-a^2)/50)*dens classical p := by
    rw [Geo.dens_exp (p:=classical) rfl,Geo.dens_exp (p:=classical) rfl,
      mul_left_comm (Real.exp _),←Real.exp_add]
    ring_nf
  rw [div_lt_div_iff₀ h₂ h₁,hm] at hh
  rw [priorRatio,add_comm 1,←sub_lt_iff_lt_add,lt_div_iff₀ h₁]
  apply lt_of_mul_lt_mul_left _ h₃.le
  linarith only [hh]

theorem exponential16 (hx : -1 ≤ x) : (1+x/16)^16 ≤ Real.exp x := by
  have hu : 0 ≤ 1+x/16 := by linarith only [hx]
  have h := pow_le_pow_left₀ hu (show 1+x/16 ≤ Real.exp (x/16) by
    linarith only [Real.add_one_le_exp (x/16)]) 16
  rwa [←Real.exp_nat_mul,show (16:ℕ)*(x/16)=x by push_cast; ring] at h

theorem trace_polynomial (ha : a < p) (h : priorRatio a p < traceCap D g)
    (hd : 4.2 ≤ D) (hg : D ≤ g) (hy : -1 ≤ y)
    (hh : 1/(1+(D^2/2-1.65*D)/16)^16 + 2.41/(0.99449*(D-2.91)) ≤ (1+y/16)^16) :
    (p^2-a^2)/50 < y+g^2/2-1.65*g := by
  have hv : 0 ≤ D^2/2-1.65*D :=
    by
      linarith only [mul_nonneg (show 0 ≤ D by linarith only [hd])
        (show 0 ≤ D-3.3 by linarith only [hd])]
  have h₁ : D^2/2-1.65*D ≤ g^2/2-1.65*g := by
    linarith only [mul_nonneg (sub_nonneg.mpr hg)
      (show 0 ≤ g+D-3.3 by linarith only [hd,hg])]
  have h₂ := (exponential16 (show -1 ≤ D^2/2-1.65*D by linarith only [hv])).trans
    (Real.exp_le_exp.mpr h₁)
  have hb : 0 < 1+(D^2/2-1.65*D)/16 := by linarith only [hv]
  have h₃ := one_div_le_one_div_of_le (pow_pos hb _) h₂
  have h₄ : 1/Real.exp (g^2/2-1.65*g) + 2.41/(0.99449*(D-2.91)) ≤ Real.exp y :=
    (add_le_add h₃ le_rfl).trans (hh.trans (exponential16 hy))
  apply Real.exp_lt_exp.mp
  refine (prior_exponent ha).trans_le ((show 1+priorRatio a p ≤ 1+traceCap D g from add_le_add le_rfl h.le).trans ?_)
  rw [traceCap,show y+g^2/2-1.65*g=y+(g^2/2-1.65*g) by ring,Real.exp_add]
  rw [←div_le_iff₀ (Real.exp_pos _),add_div,mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  exact h₄

def traceAllowance (d : ℝ) : ℝ :=
  if 7 ≤ d then -0.49 else if 6 ≤ d then -0.22 else if 5.4 ≤ d then 0 else
    if 5 ≤ d then 0.18 else if 4.6 ≤ d then 0.42 else 0.74

theorem gap_screen (ht : T ∈ classical.canonical)
    (w : Window T a p) (hp : p ≤ 34.5) (hR : R (classical.fit T) (T p) < 0.283)
    (hD : 4.2 ≤ D) (hd : D ≤ T p-μ T a p) (hg : T p-μ T a p ≤ g) :
    (p^2-a^2)/50 < traceAllowance D+g^2/2-1.65*g := by
  have hi (u : ℝ) (hu : 4.2 ≤ u) (hv : u ≤ D) :=
    prior_trace_bound ht w hp hR hu (hv.trans hd) hg
  have hf := hd.trans hg
  unfold traceAllowance
  split_ifs with h₇ h₆ h₅ h₄ h₃
  · exact trace_polynomial w.order (hi 7 (by norm_num) h₇) (by norm_num)
      (h₇.trans hf) (by norm_num) (by norm_num)
  · exact trace_polynomial w.order (hi 6 (by norm_num) h₆) (by norm_num)
      (h₆.trans hf) (by norm_num) (by norm_num)
  · exact trace_polynomial w.order (hi 5.4 (by norm_num) h₅) (by norm_num)
      (h₅.trans hf) (by norm_num) (by norm_num)
  · exact trace_polynomial w.order (hi 5 (by norm_num) h₄) (by norm_num)
      (h₄.trans hf) (by norm_num) (by norm_num)
  · exact trace_polynomial w.order (hi 4.6 (by norm_num) h₃) (by norm_num)
      (h₃.trans hf) (by norm_num) (by norm_num)
  · exact trace_polynomial w.order (hi 4.2 le_rfl hD) le_rfl
      (hD.trans hf) (by norm_num) (by norm_num)

def incomingDepth (p g : ℝ) :=
  max (if 15.5 ≤ p then 4.6 else 4.2) (g - if 6.45 ≤ p then 0.11 else 0.5)

def incidentBarrier (x : Outer.Ranking.State) :=
  (2*x.c*x.L-x.L^2)/50 < traceAllowance (incomingDepth x.c x.g)+x.g^2/2-1.65*x.g

theorem barrier_stats (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    Actual incidentBarrier := by
  intro T ht a p q hw ha hp hq hn hm
  have h := (ho _ ht).1
  obtain ⟨w,z⟩ := pair ht h (hc _ ht) (he _ ht) hw ha hp hq hn hm
  have hu := (quantitative ht h (hc _ ht) (he _ ht) (hw.1.trans hm.1.le) hw.2 hp hq hm).1 p
    (left_mem_Icc.mpr hm.1.le)
  rw [piece_inner hm.1] at hu
  let g := μ T p q-μ T a p
  have hd : 4.2 ≤ incomingDepth p g := by
    apply le_max_of_le_left
    split <;> norm_num
  have hs : incomingDepth p g ≤ T p-μ T a p := by
    have h₁ : μ T a p ≤ leftSignal T p := w.mean_limits.2.1
    unfold incomingDepth g
    apply max_le
    · split_ifs with hv
      · have hj := ((quantitative ht h (hc _ ht) (he _ ht) hw.1
          (hn.1.le.trans hw.2) ha hp hn).2 hv).2
        linarith only [h₁,hj]
      linarith only [h₁,w.jump]
    split_ifs with hv
    · linarith only [z.tight_mean hv]
    linarith only [z.deviation.1]
  have hg : T p-μ T a p ≤ g := sub_le_sub_right z.mean_limits.1 _
  have hh := gap_screen ht w hw.2 hu hd hs hg
  change (2*p*(p-a)-(p-a)^2)/50 < traceAllowance (incomingDepth p g)+g^2/2-1.65*g
  rw [show 2*p*(p-a)-(p-a)^2 = p^2-a^2 by ring]
  exact hh

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankLattice.lean
section
/-! Coarse physical source and gap bins. Both closed endpoints may be
assigned to either incident bin. This initial exclusion is distinct
from the iterative propagator and from the final retained table. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate Outer.Ranking
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false
variable {x : Outer.Ranking.State} {p g L : ℝ} {i j m : ℕ}

def lateBand (x : Outer.Ranking.State) :=
  4.6 < x.g ∧ 3.4464+0.0515*x.c < x.g ∧ (32.13 ≤ x.c → 3.7+0.046*x.c < x.g)

theorem barrier_affine (hx : x.c ∈ Icc (15.5:ℝ) 34.5)
    (hL : x.L ∈ Icc (4.2:ℝ) 11.86) (hg : 4.6 < x.g) (h : incidentBarrier x) :
    lateBand x := by
  have hl : 0.168*x.c-0.3528 ≤ (2*x.c*x.L-x.L^2)/50 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hL.1)
      (show 0 ≤ 2*x.c-x.L-4.2 by linarith only [hx.1,hL.2])]
  have hd : 4.6 ≤ incomingDepth x.c x.g := by
    rw [incomingDepth,if_pos hx.1]
    exact le_max_left _ _
  have hu : traceAllowance (incomingDepth x.c x.g) ≤ 0.42 := by
    unfold traceAllowance
    split_ifs <;> linarith
  unfold incidentBarrier at h
  refine ⟨hg,?_,?_⟩
  · rcases le_total x.c 22.4 with h₁|h₁
    · linarith only [hg,h₁]
    apply lt_of_not_ge;intro hv
    have hr := mul_nonneg (sub_nonneg.mpr hv)
      (show 0 ≤ 3.4464+0.0515*x.c+x.g-3.3 by linarith only [hg,h₁])
    have ht := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hx.2)
    linarith only [hl,h,hu,hr,ht,h₁,hx.2]
  intro hp
  have h₁ : 5.11 < x.g := by
    apply lt_of_not_ge;intro hv
    have hr := mul_nonneg (sub_nonneg.mpr hv)
      (show 0 ≤ 5.11+x.g-3.3 by linarith only [hg])
    linarith only [hl,h,hu,hr,hp]
  have hd' : 5 ≤ incomingDepth x.c x.g := by
    rw [incomingDepth,if_pos (show 6.45 ≤ x.c by linarith only [hp])]
    exact le_max_of_le_right (by linarith only [h₁])
  have hu' : traceAllowance (incomingDepth x.c x.g) ≤ 0.18 := by
    unfold traceAllowance
    split_ifs <;> linarith
  apply lt_of_not_ge;intro hv
  have hr := mul_nonneg (sub_nonneg.mpr hv)
    (show 0 ≤ 3.7+0.046*x.c+x.g-3.3 by linarith only [hg,hp])
  have ht := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hx.2)
  linarith only [hl,h,hu',hr,ht,hp,hx.2]

theorem late_stats (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    Actual (fun x => 15.5 ≤ x.c → lateBand x) := by
  intro T ht a p q hw ha hp hq hn hm hv
  change 15.5 ≤ p at hv
  obtain ⟨w,z⟩ := pair ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  have hj := ((quantitative ht (ho T ht).1 (hc _ ht) (he _ ht) hw.1
    (hn.1.le.trans hw.2) ha hp hn).2 hv).2
  have hg : 4.6 < μ T p q-μ T a p := by
    linarith only [w.mean_limits.2.1,hj,z.mean_limits.1]
  have hs := initial_stats ho hc he _ ht _ _ _ hw ha hp hq hn hm
  exact barrier_affine ⟨hv,hw.2⟩ hs.2.2.2.2.1 hg
    (barrier_stats ho hc he _ ht _ _ _ hw ha hp hq hn hm)

theorem gated_gap (hl : (i:ℝ) ≤ 80*x.c) (hr : 80*x.c ≤ (i:ℝ)+1)
    (hj : j < 3950) (hg : 2100+(j:ℝ) ≤ 500*x.g) (hg' : 500*x.g ≤ 2101+(j:ℝ))
    (hc : x.c ≤ 6.45 → closeRange x) (he : 15.5 ≤ x.c → lateBand x) :
    j ∈ Icc (firstCandidate i) (lastCandidate i) := by
  by_cases hi : i < 516
  · have hm : (i:ℝ)+1 ≤ 516 := by exact_mod_cast hi
    have hx := (hc (by linarith only [hr,hm])).1
    rw [firstCandidate,lastCandidate,if_pos hi,if_pos hi]
    have h₁ : 820 < (j:ℝ) := by linarith only [hg',hx.1]
    have h₂ : (j:ℝ) ≤ 1686 := by linarith only [hg,hx.2]
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  rw [firstCandidate,lastCandidate,if_neg hi,if_neg hi]
  refine ⟨?_,by omega⟩
  split_ifs with hu hv
  · omega
  all_goals
    have hm : 1240 ≤ (i:ℝ) := by exact_mod_cast le_of_not_gt hu
    obtain ⟨hj₁,hj₂,hj₃⟩ := he (by linarith only [hl,hm])
    have h₁ : 199 < (j:ℝ) := by linarith only [hg',hj₁]
    have h₂ : 103*(i:ℝ) < 320*j+120896 := by linarith only [hl,hg',hj₂]
    have h₁' : 199 < j := by exact_mod_cast h₁
    have h₂' : 103*i < 320*j+120896 := by exact_mod_cast h₂
  · omega
  have hm' : 2571 ≤ (i:ℝ) := by exact_mod_cast le_of_not_gt hv
  have h₃ : 23*(i:ℝ) < 80*j+20080 := by
    linarith only [hl,hg',hj₃ (by linarith only [hm',hl])]
  have h₃' : 23*i < 80*j+20080 := by exact_mod_cast h₃
  omega

def coarseBin (x : Outer.Ranking.State) (i m j : ℕ) :=
  i < 2760 ∧ m < 5 ∧ 5*(i:ℝ)+m ≤ 400*x.c ∧ 400*x.c ≤ 5*(i:ℝ)+m+1 ∧
  j < 3950 ∧ 2100+(j:ℝ) ≤ 500*x.g ∧ 500*x.g ≤ 2101+(j:ℝ) ∧
  j ∈ Icc (firstCandidate i) (lastCandidate i)

theorem gated_bins (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    Actual (fun x => ∃ i m j, coarseBin x i m j) := by
  intro T ht a p q hw ha hp hq hn hm
  let x := stats T a p q
  have hs := initial_stats ho hc he _ ht _ _ _ hw ha hp hq hn hm
  obtain ⟨i,m,hi,h₀,h₁,h₂⟩ := source_bin (show x.c ∈ Icc (0:ℝ) 34.5 from hw)
  obtain ⟨j,hj,h₃,h₄⟩ := gap_bin hs.1
  have h₅ : (m:ℝ)+1 ≤ 5 := by exact_mod_cast h₀
  refine ⟨i,m,j,hi,h₀,h₁,h₂,hj,h₃,h₄,gated_gap (x:=x) ?_ ?_ hj h₃ h₄
    (close_stats ho hc he _ ht _ _ _ hw ha hp hq hn hm)
    (late_stats ho hc he _ ht _ _ _ hw ha hp hq hn hm)⟩
  · linarith only [h₁,Nat.cast_nonneg (α:=ℝ) m]
  linarith only [h₂,h₅]

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
