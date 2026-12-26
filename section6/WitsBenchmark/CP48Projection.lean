/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP48Shift
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

-- V14AdjacentFactor e85616b3321e9d8040c484769e00d2d9fa2d1020c1591da289897920c793faf4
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

structure Narrow (ν : Measure ℝ) (V : ℝ) : Prop where
  strip : Strip ν 0.5 0.5
  zero : (∫ x, x ∂ν) = 0
  variance : (∫ x, x^2 ∂ν) ≤ V

def ratioF (ν : Measure ℝ) (x : ℝ) := ∫ v, exp (v*x-v^2/2) ∂ν
def ratioD (ν : Measure ℝ) (x : ℝ) := ∫ v, v*exp (v*x-v^2/2) ∂ν
def ratioDD (ν : Measure ℝ) (x : ℝ) := ∫ v, v^2*exp (v*x-v^2/2) ∂ν

theorem likelihood_split (x v : ℝ) :
    exp (v*x-v^2/2) = Wits.Gaussian.W x v * exp (x^2/2) := by
  rw [Wits.Gaussian.W,← Real.exp_add]
  ring_nf

omit [IsProbabilityMeasure ν] in
theorem F_eq (ν : Measure ℝ) (x : ℝ) : ratioF ν x = Z ν x * exp (x^2/2) := by
  unfold ratioF
  simp_rw [likelihood_split x,integral_mul_const]
  rfl

omit [IsProbabilityMeasure ν] in
theorem D_eq (ν : Measure ℝ) (x : ℝ) : ratioD ν x = Wits.Gaussian.M ν x * exp (x^2/2) := by
  unfold ratioD
  simp_rw [likelihood_split x,← mul_assoc,integral_mul_const]
  rfl

omit [IsProbabilityMeasure ν] in
theorem DD_eq (ν : Measure ℝ) (x : ℝ) : ratioDD ν x = Q ν x * exp (x^2/2) := by
  unfold ratioDD
  simp_rw [likelihood_split x,← mul_assoc,integral_mul_const]
  rfl

theorem F_deriv (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    HasDerivAt (ratioF ν) (ratioD ν x) x := by
  rw [funext (F_eq ν),D_eq]
  refine HasDerivAt.congr_deriv ((Zderiv ν x).fun_mul ((((hasDerivAt_id' x).fun_pow 2).div_const 2).exp)) (Eq.symm ?_)
  ring

theorem D_deriv (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    HasDerivAt (ratioD ν) (ratioDD ν x) x := by
  rw [funext (D_eq ν),DD_eq]
  refine HasDerivAt.congr_deriv ((Mderiv ν x).fun_mul ((((hasDerivAt_id' x).fun_pow 2).div_const 2).exp)) (Eq.symm ?_)
  ring

theorem F_positive (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) : 0 < ratioF ν x := by
  rw [F_eq]
  exact mul_pos (Zpos _ _) (Real.exp_pos _)

theorem logarithmic (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    deriv (ratioF ν) x / ratioF ν x = post ν x := by
  rw [(F_deriv ν x).deriv,D_eq,F_eq,mul_div_mul_right _ _ (Real.exp_pos _).ne']
  rfl

omit [IsProbabilityMeasure ν] in
theorem Narrow.limit (h : Narrow ν V) : ∀ᵐ v ∂ν, |v| ≤ 0.5 := by
  filter_upwards [h.strip.span] with v hv
  exact abs_le.mpr ⟨hv.1,by linarith only [hv.2]⟩

omit [IsProbabilityMeasure ν] in
theorem Narrow.pos (h : Narrow ν V) : 0 ≤ V :=
  le_trans (integral_nonneg (fun _ => sq_nonneg _)) h.variance

theorem Narrow.lower (h : Narrow ν V) (x : ℝ) : 1-V/2 ≤ ratioF ν x := by
  have hh := h.strip.density h.zero.symm (by simpa using h.variance :
    (∫ v, (v-(0:ℝ))^2 ∂ν) ≤ V) x
  rw [F_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)
  rw [mul_assoc,Wits.Gaussian.W,← Real.exp_add,show -((0-x)^2)/2+x^2/2=0 by ring,
    Real.exp_zero,mul_one]
  linarith only [Real.add_one_le_exp (-V/2)]

theorem Narrow.d2 (h : Narrow ν V) (x : ℝ) :
    0 ≤ ratioDD ν x ∧ ratioDD ν x ≤ V*exp (0.5*|x|) := by
  have hi := h.strip.int (f:=fun v => v^2*exp (v*x-v^2/2)) (by fun_prop)
  have hj := h.strip.int (f:=fun v => v^2) (by fun_prop)
  refine ⟨integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.variance (Real.exp_pos _).le)
  rw [← integral_mul_const]
  apply integral_mono_ae hi (hj.mul_const _)
  filter_upwards [h.limit] with v hv
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  have h₀ := le_abs_self (v*x)
  rw [abs_mul] at h₀
  linarith only [h₀,mul_le_mul_of_nonneg_right hv (abs_nonneg x),sq_nonneg v]

theorem Narrow.d0 (h : Narrow ν V) : |ratioD ν 0| ≤ 0.5*V/2 := by
  let g := fun v : ℝ => v*exp (v*0-v^2/2)
  have hi : Integrable g ν := h.strip.int (by unfold g; fun_prop)
  have hj : Integrable (fun v => v^2) ν := h.strip.int (by fun_prop)
  have hx : |ratioD ν 0| = |∫ v, g v-v ∂ν| := by
    rw [integral_sub hi (h.strip.int continuous_id'),h.zero,sub_zero]; rfl
  rw [hx,show (0.5:ℝ)*V/2=0.25*V by ring]
  refine abs_integral_le_integral_abs.trans (le_trans ?_
    (mul_le_mul_of_nonneg_left h.variance (by norm_num)))
  rw [← integral_const_mul]
  apply integral_mono_ae (hi.sub (h.strip.int continuous_id')).abs (hj.const_mul _)
  filter_upwards [h.limit] with v hv
  change |g v-v| ≤ 0.25*v^2
  unfold g
  have h1 : exp (v*0-v^2/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [← mul_sub_one,abs_mul,abs_of_nonpos (sub_nonpos.mpr h1)]
  exact (mul_le_mul hv (show -(exp (v*0-v^2/2)-1) ≤ v^2/2 by
    linarith [Real.add_one_le_exp (v*0-v^2/2)]) (by linarith) (by norm_num)).trans_eq (by ring)
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentMass 5f4181e0f792dba8cef760a63899888e5ff081eb6d8f9eca7bba1eb53ba4b05d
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

open Local.Low Local.Scatter
variable {ρ ξ τ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ] [IsProbabilityMeasure τ]
variable {n e G₁ G₂ D₁ D₂ : ℝ}

structure Blend (μ ν ρ τ : Measure ℝ) (a m n : ℝ) : Prop where
  mass : 0 < a
  pos : 0 ≤ m
  neg : 0 ≤ n
  eq : μ = ENNReal.ofReal a • ν+ENNReal.ofReal m • ρ+ENNReal.ofReal n • τ

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
  [IsProbabilityMeasure τ] in
theorem Blend.split (hs : Blend μ ν ρ τ a m n) (h1 : Integrable f ν)
    (h2 : Integrable f ρ) (h3 : Integrable f τ) :
    (∫ u, f u ∂μ) = a*(∫ u, f u ∂ν)+m*(∫ u, f u ∂ρ)+n*(∫ u, f u ∂τ) := by
  have ha := h1.smul_measure (ENNReal.ofReal_ne_top (r := a))
  have hm := h2.smul_measure (ENNReal.ofReal_ne_top (r := m))
  have hn := h3.smul_measure (ENNReal.ofReal_ne_top (r := n))
  rw [hs.eq,integral_add_measure (ha.add_measure hm) hn,integral_add_measure ha hm]
  simp only [integral_smul_measure,ENNReal.toReal_ofReal (by linarith [hs.mass] : 0 ≤ a),
    ENNReal.toReal_ofReal hs.pos,ENNReal.toReal_ofReal hs.neg,smul_eq_mul]

omit [IsProbabilityMeasure μ] in
theorem Blend.normal (hs : Blend μ ν ρ τ a m n) (z : ℝ) :
    Z μ z=a*Z ν z+m*Z ρ z+n*Z τ z := hs.split (Zint _ z) (Zint _ z) (Zint _ z)

omit [IsProbabilityMeasure μ] in
theorem Blend.first (hs : Blend μ ν ρ τ a m n) (z : ℝ) :
    Wits.Gaussian.M μ z=a*Wits.Gaussian.M ν z+m*Wits.Gaussian.M ρ z+n*Wits.Gaussian.M τ z := hs.split (Mint _ z) (Mint _ z) (Mint _ z)

omit [IsProbabilityMeasure μ] in
theorem Blend.error (hs : Blend μ ν ρ τ a m n) (z t : ℝ) :
    loss μ z t=a*loss ν z t+m*loss ρ z t+n*loss τ z t :=
  hs.split (loss_int _ z t) (loss_int _ z t) (loss_int _ z t)

omit [IsProbabilityMeasure μ] in
theorem Blend.major (hs : Blend μ ν ρ τ a m n) (z : ℝ) :
    a*Z ν z ≤ Z μ z ∧ m*Z ρ z ≤ Z μ z ∧ n*Z τ z ≤ Z μ z ∧
    m*loss ρ z z ≤ loss μ z z ∧ n*loss τ z z ≤ loss μ z z := by
  have h1 := hs.normal z
  have h2 := hs.error z z
  have ha : 0 ≤ a := by linarith [hs.mass]
  have h3 := mul_nonneg ha (Zpos ν z).le
  have h4 := mul_nonneg hs.pos (Zpos ρ z).le
  have h5 := mul_nonneg hs.neg (Zpos τ z).le
  have h6 := mul_nonneg hs.pos (loss_nonneg ρ z z)
  have h7 := mul_nonneg hs.neg (loss_nonneg τ z z)
  have h8 := mul_nonneg ha (loss_nonneg ν z z)
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith


theorem Blend.delta (hs : Blend μ ν ρ τ a m n) (z : ℝ) :
    post μ z-post ν z = pull μ ν ρ m 1 z-pull μ ν τ n (-1) z := by
  have hz := Zpos μ z
  have hn := Zpos ν z
  have he : post μ z * Z μ z = Wits.Gaussian.M μ z := div_mul_cancel₀ _ hz.ne'
  have he' : post ν z * Z ν z = Wits.Gaussian.M ν z := div_mul_cancel₀ _ hn.ne'
  apply (mul_right_cancel₀ hz.ne')
  rw [sub_mul,sub_mul,he,pull,pull,div_mul_cancel₀ _ hz.ne',div_mul_cancel₀ _ hz.ne',
    hs.first,hs.normal,← he',distance,distance]
  ring
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentTall 21a2dbcf3e6ee18292412cbd0e655e7ddea966e1da76be9f31d73770f2cd4b76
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

open Local.Low Local.Scatter
variable {ρ ξ τ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ] [IsProbabilityMeasure τ]
variable {n e G₁ G₂ D₁ D₂ : ℝ}

theorem Strip.floor (hs : Strip ν w b) (z : ℝ) :
    exp (-((|z|+2*w)^2)/2) ≤ Z ν z := by
  have he : (∫ _ : ℝ, exp (-((|z|+2*w)^2)/2) ∂ν)=exp (-((|z|+2*w)^2)/2) := by simp
  rw [← he]
  apply integral_mono_ae (integrable_const _) (Zint ν z)
  filter_upwards [hs.size] with u hu
  apply Real.exp_le_exp.mpr
  have ht := pow_le_pow_left₀ (abs_nonneg (u-z)) (by linarith [abs_sub u z] : |u-z| ≤ |z|+2*w) 2
  rw [sq_abs] at ht
  linarith only [ht]

theorem strip_jensen (hs : Strip ν w b) (ha : exp (-40) ≤ a) (hn : a*Z ν z ≤ Z μ z) :
    loss μ z z / Z μ z ≤ (|z|+2*w)^2+80 := by
  have hp : exp (-40)*exp (-((|z|+2*w)^2)/2) ≤ Z μ z :=
    le_trans (mul_le_mul ha (hs.floor z) (Real.exp_pos _).le ((Real.exp_pos _).le.trans ha)) hn
  rw [←Real.exp_add,← Real.le_log_iff_exp_le (Zpos μ z)] at hp
  exact (jensen_posterior μ z).trans (by linarith)

theorem strip_loss (hs : Strip ν w b) (hw : 2*w ≤ 2) (ha : exp (-40) ≤ a)
    (hn : a*Z ν z ≤ Z μ z) : loss μ z z ≤ (|z|+12)^2*Z μ z := by
  apply (div_le_iff₀ (Zpos μ z)).mp
  refine (strip_jensen hs ha hn).trans ?_
  have hh := pow_le_pow_left₀ (add_nonneg (abs_nonneg z) (mul_nonneg (by norm_num) hs.pos.le))
    (add_le_add le_rfl hw) 2
  linarith [abs_nonneg z]

theorem tall_dist (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (z t : ℝ)
    (he : |e|=1) : 2*(|z|+12)*distance ρ e z t ≤
      loss ρ z z + ((|z|+12)^2+2*(|z|+12)*e*(z-t))*Z ρ z := by
  rw [distance_id,← integral_const_mul,loss,Z,← integral_const_mul,
    ← integral_add (loss_int _ _ _) ((Zint _ _).const_mul _)]
  apply integral_mono ((distance_int ρ e z t).const_mul _)
    ((loss_int ρ z z).add ((Zint ρ z).const_mul _))
  intro u
  simp only [Pi.add_apply]
  rw [← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Wpos z u).le
  have h1 := sq_nonneg (u-z-(|z|+12)*e)
  have h2 : ((|z|+12)*e)^2 = (|z|+12)^2 := by rw [mul_pow,← sq_abs e,he,one_pow,mul_one]
  linarith only [h1,h2]

theorem tall_pull (hs : Strip ν w b) (hw : 2*w ≤ 2) (ha : exp (-40) ≤ a) (hn : a*Z ν z ≤ Z μ z)
    (hm : 0 ≤ m) (hl : m*loss ρ z z ≤ loss μ z z) (hz : m*Z ρ z ≤ Z μ z)
    (he : |e|=1) : pull μ ν ρ m e z ≤ 2*|z|+14 := by
  have h1 := mul_le_mul_of_nonneg_left (tall_dist ρ z (post ν z) he) hm
  have h2 : e*(z-post ν z) ≤ |z|+2 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,he,one_mul]
    linarith [hs.abs_mean z,hw,abs_sub z (post ν z)]
  have h3 := mul_le_mul_of_nonneg_left h2
    (by have := Zpos ρ z; positivity : 0 ≤ 2*(|z|+12)*(m*Z ρ z))
  have h4 := mul_le_mul_of_nonneg_left hz
    (by positivity : 0 ≤ (|z|+12)^2+2*(|z|+12)*(|z|+2))
  rw [pull,div_le_iff₀ (Zpos μ z)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(|z|+12))
  linarith only [h1,h3,h4,hl,strip_loss hs hw ha hn]
end Wits.Gaussian.V14.Adjacent

end
end

-- V14OuterE22Bennett 29e8b252ddecdb6fede5742ba842690c4bcd79c3681e46a51866bf6eae367b86
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Late
variable {x v : ℝ}

theorem increasing {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t ≥ 0, 0 ≤ g t) (h : 0 ≤ f 0) (hx : 0 ≤ x) : 0 ≤ f x := by
  have hd : Differentiable ℝ f := fun t => (hf t).differentiableAt
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuous.continuousOn hd.differentiableOn
    intro y hy
    rw [(hf y).deriv]
    exact hg y (interior_subset hy)
  exact h.trans (hm (mem_Ici.mpr le_rfl) hx hx)

def diff (v x : ℝ) :=
  v^2*(Real.exp (0.42*x)-1-0.42*x)-0.42^2*(Real.exp (v*x)-1-v*x)

def slopeDiff (v x : ℝ) :=
  v^2*(0.42*Real.exp (0.42*x)-0.42)-0.42^2*(v*Real.exp (v*x)-v)

theorem slopeDerivative (v x : ℝ) : HasDerivAt (slopeDiff v)
    (v^2*0.42^2*(Real.exp (0.42*x)-Real.exp (v*x))) x := by
  have h (a : ℝ) := (((hasDerivAt_id' x).const_mul a).exp.const_mul a).sub_const a
  refine HasDerivAt.congr_deriv (((h 0.42).const_mul (v^2)).sub ((h v).const_mul (0.42^2))) (Eq.symm ?_)
  ring

theorem firstDerivative (v x : ℝ) : HasDerivAt (diff v) (slopeDiff v x) x := by
  have h (a : ℝ) := (((hasDerivAt_id' x).const_mul a).exp.sub_const 1).sub
    ((hasDerivAt_id' x).const_mul a)
  refine HasDerivAt.congr_deriv (((h 0.42).const_mul (v^2)).sub ((h v).const_mul (0.42^2))) (Eq.symm ?_)
  unfold slopeDiff
  ring

theorem bennett (hv : v ≤ 0.42) (hx : 0 ≤ x) :
    0.42^2*(Real.exp (v*x)-1-v*x) ≤ v^2*(Real.exp (0.42*x)-1-0.42*x) := by
  have h₁ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ slopeDiff v t :=
    increasing (slopeDerivative v)
      (fun y hy => mul_nonneg (by positivity)
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hv hy))))
      (by simp [slopeDiff]) ht
  exact sub_nonneg.mp (increasing (f:=diff v) (firstDerivative v) h₁ (by simp [diff]) hx)

def coeff (x : ℝ) := (Real.exp (0.42*|x|)-1-0.42*|x|)/0.42^2

theorem exponential (hv : |v| ≤ 0.42) (x : ℝ) :
    Real.exp (v*x-v^2/2) ≤ 1+v*x+coeff x*v^2 := by
  have ht : 0.42^2*(Real.exp (v*x)-1-v*x) ≤ v^2*(Real.exp (0.42*|x|)-1-0.42*|x|) := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
      exact bennett ((le_abs_self v).trans hv) hx
    rw [abs_of_nonpos hx]
    have hh := bennett ((neg_le_abs v).trans hv) (neg_nonneg.mpr hx)
    rw [neg_mul_neg,neg_sq] at hh
    exact hh
  refine le_trans (Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg (sq_nonneg _) (by norm_num)))) ?_
  unfold coeff
  rw [div_mul_eq_mul_div,←sub_le_iff_le_add',le_div_iff₀ (by norm_num)]
  linarith only [ht]
end Debit.Late

end Wits.Gaussian.V14.Outer

end
end

-- V14AdjacentBennett b24be695f10a646fba6be1ee4d9d9e178a3c01f32db2e9cfa10b1e37af558043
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

open Outer.Debit.Late
def capA (x : ℝ) := 1+0.0102*(exp (0.5*x)-1-0.5*x)/0.5^2
def capD (x : ℝ) := 0.0102*(0.5/2+(exp (0.5*x)-1)/0.5)
def capB (x : ℝ) := min 0.5 (capD (max x 0)/0.9949)

theorem half_bennett (hv : v ≤ 0.5) (hx : 0 ≤ x) :
    0.5^2*(exp (v*x)-1-v*x) ≤ v^2*(exp (0.5*x)-1-0.5*x) := by
  have hh := bennett (v:=v*0.84) (x:=x/0.84) (by linarith only [hv]) (by positivity)
  rw [show v*0.84*(x/0.84)=v*x by ring,show (0.42:ℝ)*(x/0.84)=0.5*x by ring] at hh
  linarith only [hh]

theorem half_exp (hv : |v| ≤ 0.5) (x : ℝ) :
    exp (v*x-v^2/2) ≤ 1+v*x+((exp (0.5*|x|)-1-0.5*|x|)/0.5^2)*v^2 := by
  have ht : 0.5^2*(exp (v*x)-1-v*x) ≤ v^2*(exp (0.5*|x|)-1-0.5*|x|) := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
      exact half_bennett ((le_abs_self v).trans hv) hx
    rw [abs_of_nonpos hx]
    have hh := half_bennett ((neg_le_abs v).trans hv) (neg_nonneg.mpr hx)
    rw [neg_mul_neg,neg_sq] at hh
    exact hh
  refine le_trans (Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg (sq_nonneg _) (by norm_num)))) ?_
  rw [div_mul_eq_mul_div,←sub_le_iff_le_add',le_div_iff₀ (by norm_num)]
  linarith only [ht]

theorem Narrow.upper (h : Narrow ν 0.0102) (x : ℝ) : ratioF ν x ≤ capA |x| := by
  let c := (exp (0.5*|x|)-1-0.5*|x|)/0.5^2
  have hc : 0 ≤ c := div_nonneg (by linarith only [Real.add_one_le_exp (0.5*|x|)]) (sq_nonneg _)
  have hv : Integrable (fun v : ℝ => v) ν := h.strip.int continuous_id'
  have hs : Integrable (fun v : ℝ => v^2) ν := h.strip.int (by fun_prop)
  have hm : Integrable (fun v : ℝ => 1+v*x) ν := h.strip.int (by fun_prop)
  refine le_trans (b:=∫ v, 1+v*x+c*v^2 ∂ν) ?_ ?_
  · refine integral_mono_ae (h.strip.int (by fun_prop)) (hm.add (hs.const_mul _)) ?_
    filter_upwards [h.limit] with v hv' using half_exp hv' x
  rw [integral_add hm (hs.const_mul _),integral_add (integrable_const _) (hv.mul_const _),
    integral_mul_const,integral_const_mul,h.zero,integral_const,probReal_univ,one_smul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h.variance hc)).trans_eq ?_
  unfold c capA
  ring

theorem capD_pos (hx : 0 ≤ x) : 0 ≤ capD x := by
  have hh : 0 ≤ exp (0.5*x)-1 := by linarith only [Real.add_one_le_exp (0.5*x),hx]
  unfold capD
  positivity

theorem capB_pos (x : ℝ) : 0 ≤ capB x :=
  le_min (by norm_num) (div_nonneg (capD_pos (le_max_right _ _)) (by norm_num))

theorem capD_bound (hf : ∀ t, HasDerivAt f (g t) t) (h0 : f 0 ≤ 0.5*0.0102/2)
    (hg : ∀ t, 0 ≤ g t ∧ g t ≤ 0.0102*exp (0.5*|t|)) (x : ℝ) : f x ≤ capD (max x 0) := by
  have hd : Differentiable ℝ f := fun t => (hf t).differentiableAt
  rcases le_total x 0 with hx|hx
  · rw [max_eq_right hx]
    have hm := monotone_of_deriv_nonneg hd (fun t => by rw [(hf t).deriv];exact (hg t).1)
    refine le_trans (hm hx) (h0.trans_eq ?_)
    norm_num [capD]
  rw [max_eq_left hx,← sub_nonneg]
  apply increasing (f:=fun t => capD t-f t) (g:=fun t => 0.0102*exp (0.5*t)-g t) _ _ _ hx
  · intro t
    have he := (((((hasDerivAt_id' t).const_mul 0.5).exp.sub_const 1).div_const 0.5).const_add
      (0.5/2)).const_mul 0.0102
    refine HasDerivAt.congr_deriv (he.sub (hf t)) (Eq.symm ?_)
    ring
  · intro t ht
    exact sub_nonneg.mpr (by simpa only [abs_of_nonneg ht] using (hg t).2)
  norm_num [capD]
  linarith

theorem Narrow.d1 (h : Narrow ν 0.0102) (x : ℝ) :
    -ratioD ν x ≤ capD (max (-x) 0) ∧ ratioD ν x ≤ capD (max x 0) := by
  have hc (t : ℝ) : HasDerivAt (fun z => -ratioD ν (-z)) (ratioDD ν (-t)) t := by
    refine HasDerivAt.congr_deriv (((D_deriv ν (-t)).comp t (hasDerivAt_id' t).neg).neg) (Eq.symm ?_)
    ring
  refine ⟨?_,capD_bound (D_deriv ν) ((le_abs_self _).trans h.d0) h.d2 x⟩
  simpa only [neg_neg] using capD_bound hc (by simpa using (neg_le_abs _).trans h.d0)
    (fun t => by simpa only [abs_neg] using h.d2 (-t)) (-x)

theorem Narrow.log_bound (h : Narrow ν 0.0102) (x : ℝ) :
    -capB (-x) ≤ post ν x ∧ post ν x ≤ capB x := by
  have hl : 0.9949 ≤ ratioF ν x := by linarith only [h.lower x]
  have he := logarithmic ν x
  rw [(F_deriv ν x).deriv] at he
  have hb (t a : ℝ) (ha : a ≤ capD (max t 0)) : a / ratioF ν x ≤ capD (max t 0)/0.9949 :=
    (div_le_div_of_nonneg_right ha (F_positive _ _).le).trans
      (div_le_div_of_nonneg_left (capD_pos (le_max_right _ _)) (by norm_num) hl)
  have hn := hb (-x) _ (h.d1 x).1
  have hp := hb x _ (h.d1 x).2
  rw [neg_div,he] at hn
  rw [he] at hp
  have hm := h.strip.mean x
  exact ⟨neg_le.mp (le_min (by linarith only [hm.1]) hn),le_min (by linarith only [hm.2]) hp⟩

theorem Narrow.global (h : Narrow ν 0.0102) (ha : exp (-40) ≤ a) (hn : a*Z ν z ≤ Z μ z) :
    |post μ z| ≤ 2*|z|+11 := by
  have h1 : |post μ z-z|^2 ≤ loss μ z z/Z μ z := by
    rw [sq_abs,le_div_iff₀ (Zpos μ z),projection]
    linarith [loss_nonneg μ z (post μ z)]
  have h2 : |post μ z-z|^2 ≤ (|z|+10)^2 :=
    h1.trans ((strip_jensen h.strip ha hn).trans (by linarith [abs_nonneg z]))
  have h3 : |post μ z-z| ≤ |z|+10 := by nlinarith [abs_nonneg (post μ z-z),abs_nonneg z]
  linarith [abs_sub_abs_le_abs_sub (post μ z) z]
end Wits.Gaussian.V14.Adjacent

end
end

-- V14NewActionsBennett 42faaf0d8e6da7929267cbd05516c180a23f445e86481798ba59fc0761457b2e
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Packet
open Reference ClassicalBounds Central InlineTransfer Trace Reach Parameters
open Reach.Joint.Transfer23 Reach.Joint.Transfer23.Nominal Rebase Outer.Debit
set_option maxHeartbeats 12500000
set_option maxRecDepth 36000
set_option Elab.async false

/- Reuse the rational mass and exponential inequalities from
   V14PrefixMass and V14PrefixTerm. -/
theorem prefix_density :
    5.0727e-23 ≤ dens classical 49.4 ∧
    dens classical 40.34 ≤ 5.8514e-16 ∧ dens classical 40.368 ≤ 5.593e-16 := by
  refine ⟨le_trans ?_ (strip_floor (n:=12201800) (m:=50214069)
    (by norm_num) (by decide +kernel)),?_,?_⟩
  · norm_num
  · exact strip_upper (n:=32546312) (m:=13635878333404148327794)
      (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  exact strip_upper (n:=32591508) (m:=14266304300444536207678)
      (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)

theorem suffix_floor :
    2.5416e-23 ≤ classical.source.real (Ici 49.4) := by
  rw [state_noise]
  apply le_trans _ (mills67 (by norm_num : (0:ℝ) < 49.4/5)).1
  unfold series7 series6 series4
  rw [state_bell]
  have h := prefix_density.1
  norm_num at h ⊢
  linarith only [h]

theorem prefix_caps :
    classical.source.real (Ici 40.34) ≤ 3.574e-16 ∧
    classical.source.real (Ici 40.368) ≤ 3.414e-16 := by
  rw [state_noise,state_noise]
  constructor
  · apply le_trans (mills4 (by norm_num : (0:ℝ) < 40.34/5))
    unfold series4
    rw [state_bell]
    have h := prefix_density.2.1
    norm_num at h ⊢
    linarith only [h]
  apply le_trans (mills4 (by norm_num : (0:ℝ) < 40.368/5))
  unfold series4
  rw [state_bell]
  have h := prefix_density.2.2
  norm_num at h ⊢
  linarith only [h]

theorem packet_mass_coarse {c : ℝ} (hc : 40.34 ≤ c) :
    classical.source.real (Ico c 49.4) ≤ 1.407e7 * classical.source.real (Ici 49.4) := by
  refine (measureReal_mono (μ:=classical.source)
    (show Ico c 49.4 ⊆ Ici 40.34 from fun _ hx => hc.trans hx.1)).trans ?_
  linarith only [prefix_caps.1,suffix_floor]

variable {v t r w x c : ℝ}

theorem term_decay (hr : 8 ≤ r) (hw : 0 ≤ w) (hd : r-w ≤ v-t) :
    term v (-1.5) 0 t ≤ r * Real.exp (-(r*(r/2-1.5))) * Real.exp ((r-1.5)*w) := by
  let a := -(v-t)*(-1.5)-(v-t)^2/2
  let b := -(r*(r/2-1.5)) + (r-1.5)*w
  have hh : 0 ≤ v-t-r+w := by linarith only [hd]
  have he : v-t-r+w ≤ b-a := by
    unfold b a
    linarith only [sq_nonneg (v-t-r),mul_nonneg (show 0 ≤ r-2.5 by linarith only [hr]) hh]
  have hp : v-t ≤ r * Real.exp (b-a) := by
    have hk : v-t-r+w+1 ≤ Real.exp (b-a) := le_trans (by linarith only [he]) (Real.add_one_le_exp _)
    linarith only [hw,mul_le_mul_of_nonneg_left hk (show 0 ≤ r by linarith only [hr]),
      mul_nonneg (show 0 ≤ r-1 by linarith only [hr]) hh]
  rw [term_exp,sub_zero,mul_assoc,←Real.exp_add]
  change (v-t)*Real.exp a ≤ r * Real.exp b
  refine (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,←Real.exp_add,sub_add_cancel]

theorem exp_below {z a b : ℝ} (n : ℕ) (hb : 0 < b)
    (hn : (n:ℝ)/1000000 ≤ z) (hm : InlineE6.scale * (a:ℝ) ≤ (payPlus n:ℝ)*b) :
    a*Real.exp (-z) ≤ b := by
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm b]
  have hp := (payPlus_le n).trans (Real.exp_le_exp.mpr hn)
  have hs := mul_le_mul_of_nonneg_right ((div_le_iff₀ InlineE6.scale_pos).mp hp) hb.le
  apply le_of_mul_le_mul_left _ InlineE6.scale_pos
  linarith only [hs,hm]

theorem exp_small (n m k : ℕ) (hk : 0 < k) (hx : (n:ℝ)/1000000 ≤ x)
    (hm : InlineE6.scale*m ≤ payPlus n*k) : (m:ℝ)*Real.exp (-x) ≤ (k:ℝ) :=
  exp_below n (by positivity) hx (by exact_mod_cast hm)

theorem three_rates :
    17 * Real.exp (-(17*(17/2-1.5))) ≤ 1e-49 ∧
    8.89 * Real.exp (-(8.89*(8.89/2-1.5))) ≤ 3.8e-11 ∧
    8.39 * Real.exp (-(8.39*(8.39/2-1.5))) ≤ 1.3e-9 := by
  have h₁ := exp_small (x:=17*(17/2-1.5)) 119000000 (17*10^49) 1 (by decide)
    (by norm_num) (by decide +kernel)
  have h₂ := exp_small (x:=8.89*(8.89/2-1.5)) 26181050 (889*10^10) 38 (by decide)
    (by norm_num) (by decide +kernel)
  have h₃ := exp_small (x:=8.39*(8.39/2-1.5)) 22611050 (839*10^8) 13 (by decide)
    (by norm_num) (by decide +kernel)
  norm_num at h₁ h₂ h₃ ⊢
  exact ⟨by linarith only [h₁],by linarith only [h₂],by linarith only [h₃]⟩

theorem earlier_term (hd : 17 ≤ v-t) : term v (-1.5) 0 t ≤ 1e-49 := by
  have hh := term_decay (r:=17) (by norm_num) (le_refl 0) (by simpa only [sub_zero] using hd : 17-0 ≤ v-t)
  simpa only [mul_zero,Real.exp_zero,mul_one] using hh.trans
    (mul_le_mul_of_nonneg_right three_rates.1 (Real.exp_pos _).le)


/-- A right bound alone suffices for this one-sided Bennett estimate.
    The left tail is allowed to extend arbitrarily far. -/
theorem exp_moment (hw : w ≤ 0.61) :
    Real.exp (7.39*w) ≤ 1+7.39*w+480*w^2 := by
  have he : Real.exp (0.5*(7.39*1.22)) ≤ 173 := by
    calc
      _ ≤ Real.exp (5*1) := Real.exp_le_exp.mpr (by norm_num)
      _ = Real.exp 1 ^ 5 := by rw [←Real.exp_nat_mul]; norm_num
      _ ≤ (2.8:ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_pos _).le
        (by linarith only [Real.exp_one_lt_d9]) _
      _ ≤ _ := by norm_num
  have hb := Adjacent.half_bennett (v:=w*50/61) (x:=7.39*1.22)
    (by linarith only [hw]) (by norm_num)
  rw [show w*50/61*(7.39*1.22) = 7.39*w by ring] at hb
  linarith only [hb,sq_nonneg w,mul_le_mul_of_nonneg_left he (sq_nonneg (w*50/61))]

/-- Tangency at 8.89 plus the quadratic Bennett envelope. This removes
    the need for pointwise slope estimates on the terminal packet. -/
theorem envelope {m : ℝ} (hv : v ∈ Icc (53.55:ℝ) 54.15)
    (ht : t ∈ Icc (44.49:ℝ) 45.16) (hm : m ∈ Icc (44.598:ℝ) 44.621) :
    term v (-1.5) 0 t ≤ 4.3e-11 * (1 + 7.39*(t-m) + 480*(t-m)^2) := by
  rw [term_exp,sub_zero]
  have he : -(v-t)*(-1.5)-(v-t)^2/2 ≤ -(8.89*(8.89/2-1.5))+7.39*(t-m) := by
    linarith only [sq_nonneg (v-t-8.89),hv.1,hm.2]
  have hw : (10:ℝ)*Real.exp (-(8.89*(8.89/2-1.5))) ≤ 4.3e-11 := by
    linarith only [three_rates.2.1]
  refine (mul_le_mul (show v-t ≤ 10 by linarith only [hv.2,ht.1])
    (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by norm_num)).trans ?_
  rw [Real.exp_add,←mul_assoc]
  exact mul_le_mul hw (exp_moment (by linarith only [ht.2,hm.1]))
    (Real.exp_pos _).le (by norm_num)

theorem segment_price {T : ℝ → ℝ} (hv : v ∈ Icc (53.55:ℝ) 54.15)
    (hp : Positive c 49.4) (ht : MemLp T 2 (segment c 49.4))
    (hbox : ∀ x ∈ Ioo c 49.4, T x ∈ Icc (44.49:ℝ) 45.16)
    (hm : meanOf (segment c 49.4) T ∈ Icc (44.598:ℝ) 44.621)
    (hs : varOf (segment c 49.4) T ≤ 0.0008) :
    (∫ x in Ioc c (49.4:ℝ), term v (-1.5) 0 (T x) ∂classical.source) ≤
      6e-11 * classical.source.real (Ico c 49.4) := by
  haveI := hp.prob
  let m := meanOf (segment c 49.4) T
  let Δ := fun x => T x-m
  have hl : MemLp Δ 2 (segment c 49.4) := ht.sub (memLp_const m)
  have hd := hl.integrable (by norm_num)
  have h0 : (∫ x, Δ x ∂segment c 49.4) = 0 := by
    rw [show Δ = fun x => T x-m from rfl,integral_sub (ht.integrable (by norm_num))
      (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_self _
  have h2 : (∫ x, Δ x^2 ∂segment c 49.4) ≤ 0.0008 := hs
  have hb : (∫ x, term v (-1.5) 0 (T x) ∂segment c 49.4) ≤ 6e-11 := by
    have hu : Integrable (fun x => 1+7.39*Δ x) (segment c 49.4) :=
      (integrable_const (μ:=segment c 49.4) (1:ℝ)).add (hd.const_mul 7.39)
    have hw := hl.integrable_sq.const_mul 480
    refine (integral_mono_of_nonneg ?_ ((hu.add hw).const_mul (4.3e-11:ℝ)) ?_).trans ?_
    · filter_upwards [ae_cond_mem (μ:=classical.source) (show MeasurableSet (Ioo c 49.4)
        from measurableSet_Ioo)] with x hx
      rw [term_exp,sub_zero]
      exact mul_nonneg (by linarith only [(hbox x hx).2,hv.1]) (Real.exp_pos _).le
    · filter_upwards [ae_cond_mem (μ:=classical.source) (show MeasurableSet (Ioo c 49.4)
        from measurableSet_Ioo)] with x hx using envelope hv (hbox x hx) hm
    rw [integral_const_mul]
    change 4.3e-11 * (∫ x, 1+7.39*Δ x+480*Δ x^2 ∂segment c 49.4) ≤ 6e-11
    rw [integral_add hu hw,integral_add (integrable_const _) (hd.const_mul _),
        integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul,h0]
    linarith only [h2]
  rw [segment_integral] at hb
  exact (div_le_iff₀ hp).mp hb

end Wits.Gaussian.V14.Inward.Jumps.Packet

end
end

-- V14NewActionsMiddle 5ce0e5f4154d33cfd145a9c835b4fc03b9e97588a0e3c5c9f5a362ac2ed304a3
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Packet
open Reference ClassicalBounds Central InlineTransfer Reach Remote Parameters Trace ClosedGrid
open TableBound Local.Low.Incoming
set_option maxHeartbeats 17000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {T h : ℝ → ℝ} {x c u z v w t : ℝ}

/- Only the Gaussian estimates and inequalities in V14SuffixMass,
   V14FourteenSuffix, V14FourteenPosterior, V14FourteenFade and
   V14FourteenPrecise are needed here. No dependency on BranchData.
   The closed endpoint is the one in Jumps.ClosedGrid. -/
theorem density_494_496 :
    1.48563 * dens classical 49.6 ≤ dens classical 49.4 := by
  have h := (exp_window (z:=0.396) 0 (x:=0.396) (y:=1)
    (by norm_num) le_rfl (by norm_num) (by norm_num)).1
  have ha : (1.48563:ℝ) ≤ Real.exp 0.396 := le_trans (by norm_num [lowExp]) h
  refine (mul_le_mul_of_nonneg_right ha (show 0 ≤ dens classical 49.6 from gaussianPDFReal_nonneg ..)).trans ?_
  rw [density_identity,density_identity,show classical.σ=5 by rfl,mul_left_comm,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
  norm_num

theorem tail_494_496 :
    classical.source.real (Ici 49.6) ≤ 0.6705 * classical.source.real (Ici 49.4) := by
  rw [state_noise,state_noise]
  refine (mills67 (show (0:ℝ) < 49.6 / 5 by norm_num)).2.trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (mills67 (by norm_num)).1 (by norm_num : (0:ℝ) ≤ 0.6705)))
  unfold series7 series6 series4
  rw [state_bell,state_bell]
  have hn : 0 ≤ dens classical 49.6 := gaussianPDFReal_nonneg ..
  norm_num
  linarith only [density_494_496,hn]

theorem mass_494_496 :
    0.3295 * classical.source.real (Ici 49.4) ≤ classical.source.real (Ioc 49.4 49.6) := by
  have h : classical.source.real (Ioi 49.6) ≤ 0.6705 * classical.source.real (Ioi 49.4) := by
    rw [measureReal_congr Ioi_ae_eq_Ici,measureReal_congr Ioi_ae_eq_Ici]
    exact tail_494_496
  rw [←measureReal_congr Ioi_ae_eq_Ici (μ:=classical.source),← Ioi_diff_Ioi,measureReal_diff (Ioi_subset_Ioi (by norm_num : (49.4:ℝ) ≤ 49.6)) measurableSet_Ioi]
  change 0.3295 * classical.source.real (Ioi 49.4) ≤
    classical.source.real (Ioi 49.4) - classical.source.real (Ioi 49.6)
  linarith only [h]

theorem suffix_width (hb : Best T h) (hv : 53.55 ≤ v) (hi : Incumbent h)
    (e : ClosedExit T h c u 49.4 v) (hx : x ∈ Ioc (49.4:ℝ) 49.6) :
    T x ∈ Icc v (v+0.8) := by
  have hcost : row 0.04 (R h) 49.4 v < 0.9408 := (e.best 44.864).trans_lt hi
  have hopt := hb.selected x v
  have h₀ : 0 ≤ R h (T x) := integral_nonneg fun _ => sq_nonneg _
  refine ⟨e.after _ hx.1,?_⟩
  by_contra! hx'
  have hn : 0 ≤ (T x-v-0.8)*(T x+v-2*x+0.8) :=
    mul_nonneg (by linarith only [hx']) (by linarith only [hv,hx.2,hx'])
  unfold row at hcost hopt
  linarith only [hn,hv,hx.2,hcost,hopt,h₀,sq_nonneg (v-53.55)]

theorem exp_floor : (0.21:ℝ) ≤ Real.exp (-1.52) := by
  have hb := (exp_window 1 (x:=0) (y:=0.52) (z:=1.52)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  exact hb.trans (by norm_num [highExp,Finset.sum_range_succ,Nat.factorial])

theorem suffix_negative (hx : t ∈ Icc v (v+0.8)) (hz : -1.5 ≤ z) (hw : 0 ≤ w) :
    term v z w t ≤ -w*0.21 := by
  rw [term_exp]
  have ha : -1.52 ≤ -(v-t)*z-(v-t)^2/2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hz),
      mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2),hx.2]
  have hh := exp_floor.trans (Real.exp_le_exp.mpr ha)
  exact (mul_le_mul_of_nonneg_right (by linarith only [hx.1] : v-w-t ≤ -w)
    (Real.exp_pos _).le).trans (mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr hw))

def fade (z : ℝ) := Real.exp (-8*(z+1.5))

theorem prefix_term (ha : t ≤ 45.16) (hv : 53.55 ≤ v) (hz : -1.5 ≤ z) (hw : 0 ≤ w) :
    term v z w t ≤ fade z * term v (-1.5) 0 t := by
  rw [term_exp,term_exp,sub_zero,fade,mul_left_comm,←Real.exp_add]
  apply (mul_le_mul_of_nonneg_right (show v-w-t ≤ v-t by linarith) (Real.exp_pos _).le).trans
  apply mul_le_mul_of_nonneg_left _ (by linarith only [hv,ha])
  exact Real.exp_le_exp.mpr (by linarith only [mul_nonneg (show 0 ≤ v-t-8 by linarith only [hv,ha]) (sub_nonneg.mpr hz)])

def PrefixCharge (T : ℝ → ℝ) (v : ℝ) : Prop :=
    (∫ x in Iio (49.4:ℝ), term v (-1.5) 0 (T x) ∂classical.source)
      ≤ 0.0009 * classical.source.real (Ici 49.4)

theorem noise_ceiling (z : ℝ) : gaussianPDFReal 0 1 z ≤ 0.4 := by
  change bell z ≤ 0.4
  rw [bell_eq,Quad.shape]
  have ha : Real.exp (-(z^2/2)) ≤ 1 := Real.exp_le_one_iff.mpr (by have := sq_nonneg z;linarith)
  exact (mul_le_mul (factor_both.2.trans (by norm_num : (0.39895:ℝ) ≤ 0.4))
    ha (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

theorem fade_volume :
    IntegrableOn fade (Ioi (-1.5:ℝ)) ∧ (∫ z in Ioi (-1.5:ℝ), fade z) = 1/8 := by
  have hn : (-8:ℝ) < 0 := by norm_num
  have he : fade = fun z => Real.exp (-12)*Real.exp (-8*z) := by
    funext z
    rw [fade,←Real.exp_add]
    congr 1
    ring
  rw [he]
  refine ⟨(integrableOn_exp_mul_Ioi hn _).const_mul _,?_⟩
  rw [integral_const_mul,integral_exp_mul_Ioi hn,←mul_div_assoc,mul_neg,←Real.exp_add]
  norm_num

theorem fade_noise : (∫ z in Ioc (-1.5:ℝ) 7, fade z ∂noise) ≤ 0.05 := by
  let S := Ioc (-1.5:ℝ) 7
  let B := Ioi (-1.5:ℝ)
  have h : Integrable (B.indicator (fun z => 0.4 * fade z)) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (fade_volume.1.const_mul _)
  rw [← integral_indicator measurableSet_Ioc,noise,integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine (integral_mono_of_nonneg ?_ h ?_).trans ?_
  · filter_upwards with z
    rw [smul_eq_mul]
    apply mul_nonneg (gaussianPDFReal_nonneg ..)
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      exact (Real.exp_pos _).le
    rw [indicator_of_notMem hz]
  · filter_upwards with z
    rw [smul_eq_mul]
    by_cases hz : z ∈ S
    · have hb : z ∈ B := hz.1
      rw [indicator_of_mem hz,indicator_of_mem hb]
      exact mul_le_mul_of_nonneg_right (noise_ceiling z) (Real.exp_pos _).le
    rw [indicator_of_notMem hz,mul_zero]
    by_cases hb : z ∈ B
    · rw [indicator_of_mem hb]
      exact mul_nonneg (by norm_num) (Real.exp_pos _).le
    rw [indicator_of_notMem hb]
  rw [integral_indicator measurableSet_Ioi,integral_const_mul,fade_volume.2]
  norm_num

theorem posterior_precise (hm : Measurable T) (hs : Start T c u)
    (hb : Best T (classical.fit T)) (hv : 53.55 ≤ v) (hi : Incumbent (classical.fit T))
    (e : ClosedExit T (classical.fit T) c u 49.4 v)
    (hsuf : 0.3295 * classical.source.real (Ici 49.4) ≤ classical.source.real (Ioc 49.4 49.6))
    (hpre : PrefixCharge T v) (hz : -1.5 ≤ z) :
    v-classical.fit T (v+z) ≤ 0.0131 * fade z := by
  let w := 0.0131 * fade z
  have hf : 0 < fade z := Real.exp_pos _
  have hw : 0 ≤ w := by unfold w;positivity
  have ht := term_formula (μ:=classical.source) hm v z w
  let f := fun x => term v (-1.5) 0 (T x)
  have hfi : Integrable f classical.source := (term_formula hm v (-1.5) 0).1
  have h₁ := (hfi.const_mul (fade z)).indicator (measurableSet_Iio (a:=(49.4:ℝ)))
  have h₂ : Integrable ((Ioc (49.4:ℝ) 49.6).indicator (fun _ => -w*0.21)) classical.source :=
    (integrable_const _).indicator measurableSet_Ioc
  have hav : ∀ᵐ x ∂classical.source, x ≠ (49.4:ℝ) := by simp [ae_iff]
  have hp : (∫ x, term v z w (T x) ∂classical.source) ≤ 0 := by
    refine (integral_mono_ae ht.1 (h₁.add h₂) ?_).trans ?_
    · filter_upwards [hav] with x hx
      rw [Pi.add_apply]
      rcases lt_or_gt_of_ne hx with h|h
      · rw [indicator_of_mem (mem_Iio.mpr h),indicator_of_notMem (show x ∉ Ioc (49.4:ℝ) 49.6
            from fun a => (not_lt.mpr h.le) a.1),add_zero]
        exact prefix_term (packet_closed hs hb e h).1 hv hz hw
      rw [indicator_of_notMem (show x ∉ Iio (49.4:ℝ) from not_lt.mpr h.le),zero_add]
      by_cases h' : x ≤ 49.6
      · have hx' : x ∈ Ioc (49.4:ℝ) 49.6 := ⟨h,h'⟩
        rw [indicator_of_mem hx']
        exact suffix_negative (suffix_width hb hv hi e hx') hz hw
      rw [indicator_of_notMem (show x ∉ Ioc (49.4:ℝ) 49.6 from fun a => h' a.2),term_exp]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hw,e.after x h]) (Real.exp_pos _).le
    · rw [integral_add' h₁ h₂,integral_indicator measurableSet_Iio,integral_indicator measurableSet_Ioc,
        integral_const_mul,setIntegral_const,smul_eq_mul]
      change fade z * (∫ x in Iio (49.4:ℝ), term v (-1.5) 0 (T x) ∂classical.source) +
        classical.source.real (Ioc 49.4 49.6) * (-(0.0131 * fade z)*0.21) ≤ 0
      unfold PrefixCharge at hpre
      linarith only [mul_le_mul_of_nonneg_left hpre hf.le,mul_le_mul_of_nonneg_left hsuf hf.le,
        mul_nonneg hf.le (measureReal_nonneg (μ:=classical.source) (s:=Ici 49.4))]
  rw [ht.2] at hp
  letI : IsProbabilityMeasure (classical.source.map T) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have ha := nonpos_of_mul_nonpos_left ((div_le_iff₀ (Wpos z 0)).mp hp |>.trans
    (by rw [zero_mul])) (Zpos (classical.source.map T) (v+z))
  change v-w-classical.fit T (v+z) ≤ 0 at ha
  exact sub_le_comm.mp (sub_nonpos.mp ha)


theorem middle_precise (hm : Measurable T) (hs : Start T c u)
    (hb : Best T (classical.fit T)) (hv : 53.55 ≤ v) (hi : Incumbent (classical.fit T))
    (e : ClosedExit T (classical.fit T) c u 49.4 v)
    (hpre : PrefixCharge T v) :
    -0.00016375 ≤ ∫ z in Ioc (-1.5:ℝ) 7, tilted (classical.fit T) v 0.125 z ∂noise := by
  have hfi : IntegrableOn (fun z => (-0.003275:ℝ) * fade z) (Ioc (-1.5:ℝ) 7) noise := by
    apply Continuous.integrableOn_Icc (μ:=noise) (f:=fun z => (-0.003275:ℝ) * fade z) (by unfold fade;fun_prop)
      |>.mono_set Ioc_subset_Icc_self
  apply le_trans _ (setIntegral_mono_on hfi (hb.tilted_formula _ _).1.integrableOn measurableSet_Ioc ?_)
  · rw [integral_const_mul]
    linarith only [fade_noise]
  intro z hz
  have hx := posterior_precise hm hs hb hv hi e mass_494_496 hpre hz.1.le
  have hn : 0 ≤ 1 - 0.125*z := by linarith only [hz.2]
  unfold tilted
  linarith only [hx,mul_nonneg hn (sq_nonneg (v-classical.fit T (v+z)))]


end Wits.Gaussian.V14.Inward.Jumps.Packet

end
end

-- V14NewReachProbe 5dbeb0839a2d4881b287517fc48e91c6b6588ae864436dedcd2ce12f7bc353ae
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23
open V13.FixedPath Central Reference
set_option maxHeartbeats 7700000
set_option maxRecDepth 24000
set_option Elab.async false
variable {T : ℝ → ℝ} {a b x θ : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

theorem strip_mass (ha : -31.974 ≤ a) (hb : b ≤ 31.974) (hw : b-a = 0.01) :
    1.051e-12 ≤ classical.source.real (Icc a b) := by
  have hi : Integrable ((Icc a b).indicator (fun _ => (1:ℝ))) classical.source :=
    (integrable_const _).indicator measurableSet_Icc
  obtain ⟨hf,he⟩ := Gain.to_density (p:=classical) hi
  have h : (fun x => dens classical x * (Icc a b).indicator (fun _ => (1:ℝ)) x) =
      (Icc a b).indicator (dens classical) := by
    funext y;by_cases hy : y ∈ Icc a b <;> simp [hy]
  rw [h] at hf he
  rw [integral_indicator measurableSet_Icc,integral_indicator measurableSet_Icc,
    setIntegral_const,smul_eq_mul,mul_one] at he
  rw [←he]
  have hk : IntegrableOn (fun _ => (1.051e-10:ℝ)) (Icc a b) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  refine le_trans ?_ (setIntegral_mono_on hk ((integrable_indicator_iff measurableSet_Icc).mp hf)
    measurableSet_Icc ?_)
  · rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc,hw];norm_num
  intro y hy
  exact lower_density inside_density (abs_le.mpr ⟨ha.trans hy.1,hy.2.trans hb⟩)

theorem strip_probe (ht : T ∈ classical.canonical) (hinner : Inner i) (hh : Internal T θ v)
    (ha : -31.974 ≤ a) (hb : b ≤ 31.974) (hw : b-a = 0.01)
    (hs : Icc a b ⊆ Ioo (lo θ v i) (hi θ v i)) :
    ∃ y ∈ Icc a b, |T y-realSignal θ i y| < 0.0009 := by
  have hp : Continuous (realSignal θ i) := by
    have h := real_continuous θ (0:Fin 14 → ℝ) i
    have e : raised θ (0:Fin 14 → ℝ) i = realSignal θ i := by funext z;simp [raised,lifted]
    rwa [e] at h
  have hy := cell_integrable (a:=lo θ v i) (b:=hi θ v i) ht hp
  have hsub := hs.trans Ioo_subset_Ioc_self
  by_contra! hn
  have h₀ : IntegrableOn (fun _ => (0.0009:ℝ)^2) (Icc a b) classical.source :=
    (integrable_const _).integrableOn
  have h₁ := setIntegral_mono_on h₀ (hy.mono_set hsub) measurableSet_Icc
    (fun y hy => by simpa only [sq_abs] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.0009) (hn y hy) 2)
  have h₂ := integral_mono_measure (Measure.restrict_mono hsub le_rfl)
    (Eventually.of_forall fun y => sq_nonneg _) hy
  rw [setIntegral_const,smul_eq_mul] at h₁
  have he := energy_cell hh hinner
  unfold cellError at he
  linarith only [h₁,h₂,he,strip_mass ha hb hw]

theorem fourth_profile (g : Box θ v) (hk : i = 2 ∨ i = 10) (hz : |x| ≤ 1) :
    |cellSeries θ i x| < 28.045 := by
  have hc : |phaseCenter θ i| ≤ 27.91907 := by
    have hd := center_drift g.small i
    rcases hk with rfl|rfl
    · rw [centerRef,show centerN 2 = 17664744769850996535200 by decide +kernel] at hd
      norm_num [arcScale,abs_le] at hd ⊢
      constructor <;> linarith only [hd.1,hd.2]
    rw [centerRef,show centerN 10 = 62335255230149127859200 by decide +kernel] at hd
    norm_num [arcScale,abs_le] at hd ⊢
    constructor <;> linarith only [hd.1,hd.2]
  have hb : others i * 10000 ≤ 1257 * arcScale := by
    rcases hk with rfl|rfl <;> decide +kernel
  have ha : (others i:ℝ)*10000 ≤ 1257*(arcScale:ℝ) := by exact_mod_cast hb
  have hp := arith_scale
  have hs : |phaseVar θ| ≤ 1 := (normalized_phase g.small).trans (by norm_num)
  have h₁ : |cellSeries θ i x-phaseCenter θ i| ≤ (others i:ℝ)/arcScale := by
    rw [V13.FixedPath.residual,others,Nat.cast_sum,Finset.sum_div]
    refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun k : Fin 10 => arcSeries (coeffRow i k.succ) (phaseVar θ)*V13.FixedPath.cheb k.succ.val x)) ?_
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cheb_bounded _ hz)).trans (real_coeff _ hs)
  have hh : (others i:ℝ)/arcScale ≤ 0.1257 := by
    rw [div_le_iff₀ hp]
    linarith only [ha]
  linarith only [hh,h₁,hc,abs_sub_abs_le_abs_sub (cellSeries θ i x) (phaseCenter θ i)]
end Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23

end
end

-- V14NewReachTraces e4bedf60110f565611a0d17f436d457330307cf608fd3ca63c48eaf830a4c786
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23
open V13.FixedPath Central Reference Outer.Debit Outer.Rows.Thirteen Trace Parameters
set_option maxHeartbeats 9200000
set_option maxRecDepth 24000
set_option Elab.async false
variable {θ : ℝ} {c : Cut → ℝ} {T : ℝ → ℝ} {u : Bool → ℝ}
variable {a b x : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

theorem fourth_probe (ht : T ∈ classical.canonical) (g : Box θ v) (hh : Internal T θ v)
    (hk : i = 2 ∨ i = 10) (ha : -31.974 ≤ a) (hb : b ≤ 31.974) (hw : b-a = 0.01)
    (hl : lo θ v i + 0.002 ≤ a) (hr : b + 0.002 ≤ hi θ v i) :
    ∃ y ∈ Icc a b, |T y-realSignal θ i y| < 0.0009 ∧ |T y| < 28.0459 := by
  have hh' : Inner i := by rcases hk with rfl|rfl <;> unfold Inner <;> decide
  have hs : Icc a b ⊆ Ioo (lo θ v i) (hi θ v i) := fun _ hx =>
    ⟨by linarith only [hl,hx.1],by linarith only [hr,hx.2]⟩
  obtain ⟨y,hy,hp⟩ := strip_probe ht hh' hh ha hb hw hs
  have hz : |localZ θ i y| ≤ 1 := by
    have hn : 0 < phaseLength θ i := lt_trans (by norm_num) (lengths g.small i).1
    rw [localZ,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hn,div_le_iff₀ hn]
    unfold lo displaced at hl
    unfold hi displaced at hr
    unfold phaseLength
    constructor
    · linarith only [hl,hy.1,(abs_le.mp (g.smallV i.castSucc)).1]
    linarith only [hr,hy.2,(abs_le.mp (g.smallV i.succ)).2]
  have h : |realSignal θ i y| < 28.045 := fourth_profile g hk hz
  exact ⟨y,hy,hp,by linarith only [h,hp,abs_sub_abs_le_abs_sub (T y) (realSignal θ i y)]⟩

theorem Compared.fifth_probes (d : Compared T θ c u) (ht : T ∈ classical.canonical) :
    (∃ y ∈ Icc (-31.91:ℝ) (-31.90), |T y-realSignal θ 2 y| < 0.0009 ∧ |T y| < 28.0459) ∧
    (∃ y ∈ Icc (31.90:ℝ) 31.91, |T y-realSignal θ 10 y| < 0.0009 ∧ |T y| < 28.0459) := by
  have hn : -c 2 ∈ Icc (31.972085:ℝ) 31.972109 := (d.geography false).2.2.1
  have hp : c 11 ∈ Icc (31.972085:ℝ) 31.972109 := (d.geography true).2.2.1
  have hl := (d.valid 3).1
  have hr := (d.valid 10).2
  rw [show bottom 3 = -24470 by decide, Outer.Rows.coord] at hl
  rw [show top 10 = 24470 by decide, Outer.Rows.coord] at hr
  norm_num at hl hr
  constructor
  · apply fourth_probe ht d.box (d.internal ht) (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num)
    · rw [lo,reroute]
      change c 2 + 0.002 ≤ _
      linarith only [hn.1]
    rw [hi,reroute]
    change _ ≤ c 3
    linarith only [hl]
  apply fourth_probe ht d.box (d.internal ht) (Or.inr rfl) (by norm_num) (by norm_num) (by norm_num)
  · rw [lo,reroute]
    change c 10 + 0.002 ≤ _
    linarith only [hr]
  rw [hi,reroute]
  change _ ≤ c 11
  linarith only [hp.1]

theorem side_mono (ht : T ∈ classical.canonical) (s : Bool) : Monotone (orient s T) := by
  have hm := (Remote.canonical_policy ht).opt
  have hn : Monotone T := monotone_iff_forall_lt.mpr (fun x y hx => ordered classical.Kpos hx (hm x) (hm y))
  cases s
  · exact fun _ _ hx => neg_le_neg (hn (neg_le_neg hx))
  exact hn

theorem Compared.fifth_trace (d : Compared T θ c u) (ht : T ∈ classical.canonical) (s : Bool) :
    leftSignal (orient s T) (previous s c) ≤ 28.05 := by
  have hs := (d.geography s).2.2.1
  have hf : ∃ y ∈ Icc (31.90:ℝ) 31.91, |orient s T y| < 28.0459 := by
    cases s
    · obtain ⟨y,hy,_,he⟩ := (d.fifth_probes ht).1
      refine ⟨-y,⟨by linarith only [hy.2],by linarith only [hy.1]⟩,?_⟩
      change |-T (- -y)| < _
      rwa [neg_neg,abs_neg]
    obtain ⟨y,hy,_,he⟩ := (d.fifth_probes ht).2
    exact ⟨y,hy,he⟩
  obtain ⟨y,hy,he⟩ := hf
  have h : slope (orient s T) (fourth s c) (previous s c) := by
    cases s
    · have h := d.smooth 2 (by unfold Inner; decide)
      rw [lo,hi,reroute] at h
      apply turn
      change slope (Remote.flipLaw (Remote.flipLaw T)) (- -c 2) (- -c 3)
      rw [neg_neg,neg_neg,show Remote.flipLaw (Remote.flipLaw T) = T by funext z;simp [Remote.flipLaw]]
      exact h
    have h := d.smooth 10 (by unfold Inner; decide)
    rw [lo,hi,reroute] at h
    exact h
  have hd : fourth s c ≤ 24.47 := by
    cases s
    · have hl := (d.valid 3).1
      rw [show bottom 3 = -24470 by decide, Outer.Rows.coord] at hl
      norm_num at hl
      change -c 3 ≤ _
      linarith only [hl]
    have hr := (d.valid 10).2
    rw [show top 10 = 24470 by decide, Outer.Rows.coord] at hr
    norm_num at hr
    change c 10 ≤ _
    linarith only [hr]
  apply csSup_le (nonempty_Iio.image _)
  rintro _ ⟨x,hx,rfl⟩
  change x < previous s c at hx
  rcases le_or_gt x y with hxy|hxy
  · exact ((side_mono ht s hxy).trans (le_abs_self _)).trans (he.le.trans (by norm_num))
  have hl : fourth s c < y := by linarith only [hy.1,hd]
  have hu := h.diff ⟨hl.trans hxy,hx⟩ ⟨hl,hxy.trans hx⟩
  rw [abs_of_pos (sub_pos.mpr hxy)] at hu
  linarith only [hs.2,hy.1,hx,(abs_lt.mp he).2,(abs_le.mp hu).2]

theorem Compared.sixth_trace (d : Compared T θ c u) (ht : T ∈ classical.canonical) (s : Bool) :
    leftSignal (orient s T) (Outer.Debit.position s c) ≤ 36.5 := by
  have hh : ∀ i : Fin 13, i = 1 ∨ i = 11 → |phaseCenter θ i| ≤ 36.01 := by
    intro i hi'
    have hd := center_drift d.box.small i
    rcases hi' with rfl|rfl
    · rw [centerRef,show centerN 1 = 11195405088009994233600 by decide +kernel] at hd
      norm_num [arcScale,abs_le] at hd ⊢
      constructor <;> linarith only [hd.1,hd.2]
    rw [centerRef,show centerN 11 = 68804594911990157811200 by decide +kernel] at hd
    norm_num [arcScale,abs_le] at hd ⊢
    constructor <;> linarith only [hd.1,hd.2]
  have hb (i : Fin 13) (hi' : i = 1 ∨ i = 11) (x : ℝ) (hx : x ∈ Ioo (c i.castSucc) (c i.succ)) :
      |T x| ≤ 36.5 := by
    have e := (d.interior ht i (by rcases hi' with rfl|rfl <;> unfold Inner <;> decide) x hx).1
    linarith only [e,hh i hi',abs_sub_abs_le_abs_sub (T x) (phaseCenter θ i)]
  obtain ⟨hf,hg⟩ := (d.geography s).2.2
  apply csSup_le (nonempty_Iio.image _)
  rintro _ ⟨x,hx,rfl⟩
  change x < Outer.Debit.position s c at hx
  obtain ⟨y,hy,hy'⟩ := exists_between (max_lt hx (show previous s c < Outer.Debit.position s c by
      linarith only [hf.2,hg.1]))
  refine (side_mono ht s (le_max_left _ _ |>.trans hy.le)).trans ((le_abs_self _).trans ?_)
  have hk := (le_max_right _ _).trans_lt hy
  cases s
  · change |-T (-y)| ≤ _
    rw [abs_neg]
    change y < -c 1 at hy'
    change -c 2 < y at hk
    exact hb 1 (Or.inl rfl) _ ⟨show c 1 < -y by linarith only [hy'],show -y < c 2 by linarith only [hk]⟩
  exact hb 11 (Or.inr rfl) _ ⟨hk,hy'⟩
end Wits.Gaussian.V14.Inward.Reach.Joint.Transfer23

end
end

-- V14NewActionsLikelihood 0bba9035190d7ef78a21c8cf991d9d5d331e4c6fdec5b4a91b45864ab6270b5c
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Packet
open Remote Reference Parameters InlineTransfer Adjacent
open Reach.Joint.Window Reach.Joint.Window.EndpointGrid Reach.Joint.Window.EndpointGrid.NoiseMesh
set_option maxHeartbeats 15000000
set_option maxRecDepth 51000
set_option Elab.async false

/- Original V14IncumbentMoments, Likelihood, Packet, Query and
   V14FifteenDiscard. The observed range is enlarged to 8.151, the
   departure interval now covers all 52.63 through 54.25. -/

structure Moment (ν : Measure ℝ) (T : ℝ → ℝ) (μ l u v : ℝ) : Prop where
  sig : Measurable T
  support : ∀ᵐ x ∂ν, T x-μ ∈ Icc l u
  mean : (∫ x, T x-μ ∂ν) = 0
  variance : (∫ x, (T x-μ)^2 ∂ν) ≤ v


section
variable {t w c : ℝ}

def rate (c w : ℝ) := (Real.exp (c*w)-1-c*w)/c^2

theorem rate_nonneg (c w : ℝ) : 0 ≤ rate c w :=
  div_nonneg (by linarith only [Real.add_one_le_exp (c*w)]) (sq_nonneg _)

theorem likelihood_upper (ht : t ≤ c) (hc : 0 < c) (hw : 0 ≤ w) :
    A w t ≤ 1+w*t+rate c w*t^2 := by
  have hh := Outer.Debit.Late.bennett (v:=t*0.42/c) (x:=c*w/0.42)
    ((div_le_iff₀ hc).mpr (by linarith only [ht])) (by positivity)
  rw [show t*0.42/c*(c*w/0.42) = w*t by field_simp;try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply];ring,
      show (0.42:ℝ)*(c*w/0.42) = c*w by ring] at hh
  refine le_trans (Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg (sq_nonneg _) (by norm_num)))) ?_
  unfold rate
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hh
  rw [div_mul_eq_mul_div,←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [hh]

def testRatio (w t : ℝ) := (1+w*t)*Real.exp (-(w*t-t^2/2))

theorem testRatio_deriv (w t : ℝ) : HasDerivAt (testRatio w)
    (t*(1-w*(w-t))*Real.exp (-(w*t-t^2/2))) t := by
  have h := (hasDerivAt_id' t).const_mul w
  refine HasDerivAt.congr_deriv ((h.const_add 1).mul ((h.sub (((hasDerivAt_id' t).pow 2).div_const 2)).neg.exp)) (Eq.symm ?_)
  norm_num
  ring

theorem likelihood_lower (ht : t ≤ 0.61) (hw : 2.2 ≤ w) : 1+w*t ≤ A w t := by
  have hd : Differentiable ℝ (testRatio w) := fun x => (testRatio_deriv w x).differentiableAt
  have hk (x : ℝ) (hx : x ≤ 0.61) : 1-w*(w-x) ≤ 0 := by
    have hh := mul_le_mul hw (show 1.59 ≤ w-x by linarith only [hw,hx])
      (by norm_num) (by linarith only [hw])
    linarith only [hh]
  have hh : testRatio w t ≤ testRatio w 0 := by
    rcases le_total t 0 with h|h
    · have hm : MonotoneOn (testRatio w) (Iic 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Iic _) hd.continuous.continuousOn hd.differentiableOn
        intro x hx
        have hx' : x ≤ 0 := mem_Iic.mp (interior_subset hx)
        rw [(testRatio_deriv w x).deriv]
        exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hx'
          (hk x (by linarith only [hx']))) (Real.exp_pos _).le
      exact hm (mem_Iic.mpr h) (mem_Iic.mpr le_rfl) h
    have hm : AntitoneOn (testRatio w) (Icc 0 0.61) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hd.continuous.continuousOn hd.differentiableOn
      intro x hx
      have hx' : x ∈ Icc (0:ℝ) 0.61 := interior_subset hx
      rw [(testRatio_deriv w x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hx'.1 (hk x hx'.2)) (Real.exp_pos _).le
    exact hm ⟨le_rfl,by norm_num⟩ ⟨h,ht⟩ h
  rw [show testRatio w 0 = 1 by simp [testRatio],testRatio,Real.exp_neg,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul] at hh
  exact hh

theorem weighted_lower (ht : t ≤ c) (hc : c ≤ 0.61) (hw : 2.2 ≤ w) :
    N w t ≤ t+w*t^2+c*(A w t-(1+w*t)) := by
  have hm := mul_le_mul_of_nonneg_right ht
    (sub_nonneg.mpr (likelihood_lower (ht.trans hc) hw))
  unfold N
  linarith only [hm]


end

section
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {T : ℝ → ℝ} {μ l u v c w : ℝ}

theorem Moment.int (h : Moment ν T μ l u v) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun x => f (T x-μ)) ν :=
  (compose_sq hf (h.sig.sub measurable_const) h.support).integrable (by norm_num)

theorem Moment.A_int (h : Moment ν T μ l u v) (w : ℝ) :
    Integrable (fun x => A w (T x-μ)) ν :=
  h.int (f:=A w) (by unfold A;fun_prop)

theorem Moment.N_int (h : Moment ν T μ l u v) (w : ℝ) :
    Integrable (fun x => N w (T x-μ)) ν :=
  h.int (f:=N w) (by unfold N A;fun_prop)

theorem Moment.affine (h : Moment ν T μ l u v) (w : ℝ) :
    (∫ x, 1+w*(T x-μ) ∂ν) = 1 := by
  have hi := h.int (f:=fun t => t) continuous_id'
  rw [integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,h.mean]
  simp

theorem Moment.floor (h : Moment ν T μ l u v) (hu : u ≤ 0.61) (hw : 2.2 ≤ w) :
    1 ≤ ∫ x, A w (T x-μ) ∂ν := by
  rw [← h.affine w]
  refine integral_mono_ae (h.int (f:=fun t => 1+w*t) (by fun_prop)) (h.A_int w) ?_
  filter_upwards [h.support] with x hx using likelihood_lower (hx.2.trans hu) hw

theorem Moment.ceiling (h : Moment ν T μ l u v) (hu : u ≤ c) (hc : 0 < c) (hw : 0 ≤ w) :
    (∫ x, A w (T x-μ) ∂ν) ≤ 1+rate c w*v := by
  have h₁ := h.int (f:=fun t => 1+w*t) (by fun_prop)
  have h₂ := h.int (f:=fun t => t^2) (by fun_prop)
  refine le_trans (b:=∫ x, 1+w*(T x-μ)+rate c w*(T x-μ)^2 ∂ν) ?_ ?_
  · refine integral_mono_ae (h.A_int w) (h₁.add (h₂.const_mul _)) ?_
    filter_upwards [h.support] with x hx using likelihood_upper (hx.2.trans hu) hc hw
  rw [integral_add h₁ (h₂.const_mul _),h.affine w,integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h.variance (rate_nonneg _ _))

theorem Moment.weighted (h : Moment ν T μ l u v) (hu : u ≤ c) (hc : c ≤ 0.61)
    (hw : 2.2 ≤ w) :
    (∫ x, N w (T x-μ) ∂ν) ≤ w*v+c*((∫ x, A w (T x-μ) ∂ν)-1) := by
  have h₁ := h.int (f:=fun t => 1+w*t) (by fun_prop)
  have h₂ := h.int (f:=fun t => t^2) (by fun_prop)
  have h₃ := h.int (f:=fun t => t) continuous_id'
  have h₄ : Integrable (fun x => A w (T x-μ)-(1+w*(T x-μ))) ν := (h.A_int w).sub h₁
  have h₅ : Integrable (fun x => T x-μ+w*(T x-μ)^2) ν := h₃.add (h₂.const_mul w)
  refine le_trans (b:=∫ x, T x-μ+w*(T x-μ)^2+c*(A w (T x-μ)-(1+w*(T x-μ))) ∂ν) ?_ ?_
  · refine integral_mono_ae (h.N_int w) (h₅.add (h₄.const_mul _)) ?_
    filter_upwards [h.support] with x hx using weighted_lower (hx.2.trans hu) hc hw
  rw [integral_add h₅ (h₄.const_mul _),integral_add h₃ (h₂.const_mul _),integral_const_mul,
    integral_const_mul,integral_sub (h.A_int w) h₁,h.mean,h.affine w,zero_add]
  exact add_le_add (mul_le_mul_of_nonneg_left h.variance (by linarith only [hw])) le_rfl

theorem endpoint_rate (hw : w ∈ Icc (2.2:ℝ) 8.151) : 1+rate 0.601 w*0.000692 ≤ 1.26 := by
  have he : Real.exp 5 ≤ 149 := by
    have he := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 5
    rw [← Real.exp_nat_mul] at he
    norm_num at he
    linarith only [he]
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (5-0.601*w)) (Real.exp_pos (0.601*w)).le
  rw [←Real.exp_add,add_sub_cancel] at hh
  have hm := mul_le_mul_of_nonneg_left hw.2 (Real.exp_pos (0.601*w)).le
  have hg : rate 0.601 w*0.000692 ≤ 0.26 := by
    unfold rate
    rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num)]
    linarith only [hm,hh,he,hw.1]
  linarith only [hg]

theorem Moment.sixth_bounds (h : Moment ν T μ (-0.128) 0.6007 0.000692)
    (hw : w ∈ Icc (2.2:ℝ) 8.151) :
    1 ≤ (∫ x, A w (T x-μ) ∂ν) ∧ (∫ x, A w (T x-μ) ∂ν) ≤ 1.26 ∧
    (∫ x, N w (T x-μ) ∂ν) ≤ 0.006 + 0.601*((∫ x, A w (T x-μ) ∂ν)-1) := by
  exact ⟨h.floor (by norm_num) hw.1,
    (h.ceiling (c:=0.601) (by norm_num) (by norm_num)
      (by linarith only [hw.1])).trans (endpoint_rate hw),
    (h.weighted (c:=0.601) (by norm_num) (by norm_num) hw.1).trans
      (add_le_add (by linarith only [hw.2]) le_rfl)⟩


end

section
variable {T : ℝ → ℝ} {μ l u v : ℝ} {S : Set ℝ}

theorem kernel_split (y t μ : ℝ) : W y t = W y μ * A (y-μ) (t-μ) := by
  rw [W,W,A,←Real.exp_add]
  congr 1
  ring

theorem uncondition (hs : classical.source S ≠ 0) (f : ℝ → ℝ) :
    (∫ x in S, f x ∂classical.source) =
      classical.source.real S * (∫ x, f x ∂Envelope.group S) := by
  have hp := ENNReal.toReal_pos hs (measure_ne_top _ _)
  rw [Envelope.group,ProbabilityTheory.cond,integral_smul_measure,smul_eq_mul,Measure.real,
    ENNReal.toReal_inv,←mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

theorem set_likelihood (hs : classical.source S ≠ 0) (T : ℝ → ℝ) (μ y : ℝ) :
    (∫ x in S, W y (T x) ∂classical.source) =
      classical.source.real S * W y μ * (∫ x, A (y-μ) (T x-μ) ∂Envelope.group S) := by
  rw [uncondition hs,mul_assoc,←integral_const_mul (W y μ)]
  exact congrArg (fun a => classical.source.real S*a)
    (integral_congr_ae (.of_forall fun x => kernel_split y (T x) μ))

theorem Moment.set_query (h : Moment (Envelope.group S) T μ l u v)
    (hs : classical.source S ≠ 0) (y r : ℝ) :
    (∫ x in S, (r-T x)*W y (T x) ∂classical.source) =
      classical.source.real S * W y μ *
        ((r-μ)*(∫ x, A (y-μ) (T x-μ) ∂Envelope.group S) -
          (∫ x, N (y-μ) (T x-μ) ∂Envelope.group S)) := by
  letI : IsProbabilityMeasure (Envelope.group S) := cond_isProbabilityMeasure hs
  rw [uncondition hs,mul_assoc,←integral_const_mul (r-μ),
    ←integral_sub ((h.A_int (y-μ)).const_mul _) (h.N_int (y-μ)),←integral_const_mul (W y μ)]
  congr 1
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [kernel_split y (T x) μ,N]
  ring


end

section
variable {T : ℝ → ℝ} {p s g L a b X μ z R : ℝ}

theorem discard (hs : 0 < s) (ha : 1 ≤ a) (hx : 0 ≤ X)
    (hm : s*X*a ≤ p) (hu : L*a-b ≤ 10*a)
    (hg : s*X*(L*a-b) + 10*(p-s*X*a) ≤ g) :
    signalF L a b X ≤ g/(s+p) := by
  have ha0 := le_trans (by norm_num : (0:ℝ) ≤ 1) ha
  have hd : 0 < 1+X*a := by positivity
  have hr : 0 ≤ p := le_trans (by positivity) hm
  have he : signalF L a b X * (1+X*a) = X*(L*a-b) := div_mul_cancel₀ _ hd.ne'
  have hv : signalF L a b X ≤ 10 := by
    apply (div_le_iff₀ hd).mpr
    linarith only [mul_le_mul_of_nonneg_left hu hx]
  apply (le_div_iff₀ (by positivity)).mpr
  have hz : s*(signalF L a b X * (1+X*a)) = s*(X*(L*a-b)) := congrArg (s*·) he
  linarith only [hz,hg,mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hm)]

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

def mass6 (ν : Measure ℝ) (T : ℝ → ℝ) (μ w : ℝ) :=
  ∫ x, A w (T x-μ) ∂ν
def gap6 (ν : Measure ℝ) (T : ℝ → ℝ) (μ w : ℝ) :=
  ∫ x, N w (T x-μ) ∂ν

theorem score6 (h : Moment ν T μ (-0.128) 0.6007 0.000692) (w : ℝ) (hl : L ≤ 9.651) :
    L * mass6 ν T μ w - gap6 ν T μ w ≤ 10 * mass6 ν T μ w := by
  have hu : (-0.128) * mass6 ν T μ w ≤ gap6 ν T μ w := by
    unfold mass6 gap6
    rw [← integral_const_mul]
    refine integral_mono_ae ((h.A_int w).const_mul _) (h.N_int w) ?_
    filter_upwards [h.support] with x hx
    exact mul_le_mul_of_nonneg_right hx.1 (Real.exp_pos _).le
  have hp : 0 ≤ mass6 ν T μ w := integral_nonneg fun x => (Real.exp_pos _).le
  linarith only [hu,mul_le_mul_of_nonneg_right hl hp,hp]

def factors (v μ z R : ℝ) :=
  R * Real.exp (-(v-μ)*(z+(v-μ)/2))

def Retained (T : ℝ → ℝ) (ν : Measure ℝ) (μ R z : ℝ) : Prop :=
  let law := classical.source.map T
  let v := T 49.4
  let L := v-μ
  let P := prefixMass law v (-z)
  let t := suffixUnit law v (-z)*factors v μ z R
  let a := mass6 ν T μ (L+z)
  let b := gap6 ν T μ (L+z)
  t*a ≤ P ∧ t*(L*a-b) + 10*(P-t*a) ≤ prefixGap law v (-z)

theorem retained_packet (ht : T ∈ classical.canonical)
    (hv : T 49.4 ∈ Icc (52.63:ℝ) 54.25)
    (hm : μ ∈ Icc (44.599:ℝ) 44.618) (hr : 13290000 ≤ R)
    (h : Moment ν T μ (-0.128) 0.6007 0.000692) (hz : z ∈ Icc (-5.8:ℝ) (-1.5))
    (hret : Retained T ν μ R z) : PacketAt T μ z := by
  have hw : T 49.4-μ+z ∈ Icc (2.2:ℝ) 8.151 :=
    ⟨by linarith only [hv.1,hm.2,hz.1],by linarith only [hv.2,hm.1,hz.2]⟩
  obtain ⟨ha,hu,hb⟩ := h.sixth_bounds hw
  refine ⟨R,_,_,hr,⟨ha,hu⟩,hb,?_⟩
  have hs : 0 < suffixUnit (classical.source.map T) (T 49.4) (-z) :=
    mul_pos (right_mass ht _) (Wpos _ _)
  exact discard hs ha (mul_nonneg (by linarith only [hr]) (Real.exp_pos _).le)
    hret.1 (score6 h _ (by linarith only [hv.2,hm.1])) hret.2

end

end Wits.Gaussian.V14.Inward.Jumps.Packet

end
end

-- V14NewActionsRay f48933001c091dc8776721c5bc14ffb15915f579ab1eb7a2a0aa83d4dc7f75fd
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Packet
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid
open Joint.Transfer23 Joint.Transfer23.Nominal InlineTransfer Rebase
set_option maxHeartbeats 13000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {T U : ℝ → ℝ} {θ q w r v z : ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}

/-- The sign-reflected representative is allowed to be left-continuous.
    In particular the trace v need not be T r. -/
structure Ray (T : ℝ → ℝ) (q w r v : ℝ) : Prop where
  meas : Measurable T
  selected : Best T (classical.fit T)
  start : Start T q w
  step : ClosedExit T (classical.fit T) q w r v
  early : ∀ x < q, T x ≤ 36.5
  mass : 3.378e-16 ≤ classical.source.real (Ico q r)
  lp : MemLp T 2 (segment q r)
  mean : meanOf (segment q r) T ∈ Icc (44.599316:ℝ) 44.617993
  variance : varOf (segment q r) T ≤ 0.000692

theorem ray (ht : T ∈ classical.canonical) (a : Earlier T θ c u)
    (m : Middle T c) (s : Bool) (e : Exit (orient s T) (classical.fit (orient s T))
      (Outer.Debit.position s c) (u s) r v) : Ray (orient s T) (Outer.Debit.position s c) (u s) r v := by
  have hg := pre_exit ht a m
  let b := a.region ht
  have hs := seeds b a.bound47 s
  obtain ⟨hl,hu',_⟩ := (b.reach a.bound47 a.bound485).2.2.2 s
  have hs' : Start (orient s T) (Outer.Debit.position s c) (u s) :=
    ⟨⟨by linarith only [hl.1],by linarith only [hl.2]⟩,Ioo_subset_Icc_self hu',
      hs.lower,hs.gap,hs.early⟩
  have hb : Best (orient s T) (classical.fit (orient s T)) := by
    cases s
    · have hf' := (best_of_canonical ht).flip
      rw [←reflect_fit classical ht.1.sig] at hf'
      exact hf'
    exact best_of_canonical ht
  have ha : Measurable (orient s T) := by
    cases s
    · exact (ht.1.sig.comp measurable_neg).neg
    exact ht.1.sig
  have hm := (hg.packet_masses s e.where_at.1).2
  have hp : Positive (Outer.Debit.position s c) r := lt_of_lt_of_le (by norm_num) hm
  have hh := hg.packet_six ht s ⟨e.where_at.1,e.where_at.2.le⟩ (fun x hx =>
    Icc_subset_Icc hs'.anchor.1 (by linarith only [hs'.anchor.2])
      (e.before x ⟨by linarith only [hx.1,hs'.near.2],hx.2⟩))
  refine ⟨ha,hb,hs',⟨⟨e.where_at.1,e.where_at.2.le⟩,e.high,e.best,e.before,e.after⟩,?_,
    hm,hp.signal ht s,hh.1,hh.2⟩
  intro x hx
  apply le_trans _ (hg.sixth_trace ht s)
  apply le_csSup _ (mem_image_of_mem _ (show x ∈ Iio (Outer.Debit.position s c) from hx))
  refine ⟨orient s T (Outer.Debit.position s c),?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact side_mono ht s (le_of_lt hy)

theorem Ray.box (d : Ray T q w r v) (x : ℝ) (hx : x ∈ Ioo q r) :
    T x ∈ Icc (44.49:ℝ) 45.16 :=
  Icc_subset_Icc d.start.anchor.1 (by linarith only [d.start.anchor.2]) (d.step.before x hx)

theorem Ray.positive (d : Ray T q w r v) : Positive q r := lt_of_lt_of_le (by norm_num) d.mass

theorem Ray.moment (d : Ray T q w r v) :
    Moment (Envelope.group (Ico q r)) T (meanOf (segment q r) T) (-0.128) 0.6007 0.000692 := by
  letI : NullSingletonClass classical.source := ⟨fun z => gaussianReal_absolutelyContinuous 0
    classical.Vpos (measure_singleton z)⟩
  have h : Ioo q r =ᵐ[classical.source] Ico q r := Ioo_ae_eq_Ico
  have hg : Envelope.group (Ico q r) = segment q r := by
    rw [Envelope.group,Joint.Transfer23.segment,ProbabilityTheory.cond,ProbabilityTheory.cond,
      measure_congr h,Measure.restrict_congr_set h]
  rw [hg]
  haveI := d.positive.prob
  refine ⟨d.meas,?_,?_,d.variance⟩
  · have hb : ∀ᵐ x ∂segment q r, x ∈ Ioo q r := ae_cond_mem measurableSet_Ioo
    filter_upwards [hb] with x hx
    constructor
    · linarith only [d.mean.2,(d.box x hx).1]
    linarith only [d.mean.1,(d.box x hx).2]
  rw [integral_sub (d.lp.integrable (by norm_num)) (integrable_const _),
    integral_const,probReal_univ,one_smul]
  exact sub_self _

end Wits.Gaussian.V14.Inward.Jumps.Packet

end
end

-- V14NewActionsMobile b613d28dc1d2d7c4e312d5524a837fe2b4436a468c0c484ecdf8e5dea2eda538
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Packet.Mobile
open Remote Reference Parameters InlineTransfer Adjacent ClassicalBounds Central
open Reach.Joint.Window Reach.Joint.Window.EndpointGrid Reach.Joint.Window.EndpointGrid.NoiseMesh
open Reach.Joint.Transfer23 Reach.Joint.Transfer23.Nominal ClosedGrid
set_option maxHeartbeats 14000000
set_option maxRecDepth 41000
set_option Elab.async false
variable {T : ℝ → ℝ} {c w r v z μ : ℝ}

/-- Right at a first exit, the representative may choose either trace.
    The exceptional singleton has no effect on the pushforward. -/
theorem preimage_cut (d : Ray T c w r v) (hv : 52.63 ≤ v) :
    T ⁻¹' Iio v =ᵐ[classical.source] Iio r := by
  letI : NullSingletonClass classical.source := ⟨fun z => gaussianReal_absolutelyContinuous 0
    classical.Vpos (measure_singleton z)⟩
  have he : ∀ᵐ x ∂classical.source, x ≠ r := by simp [ae_iff]
  filter_upwards [he] with x hx
  change T x < v ↔ x < r
  constructor
  · exact fun h => lt_of_not_ge fun hy => not_le_of_gt h (d.step.after x (lt_of_le_of_ne hy hx.symm))
  exact fun h => (packet_closed d.start d.selected d.step h).1.trans_lt
    (lt_of_lt_of_le (by norm_num) hv)

theorem tail_identity (d : Ray T c w r v) (hv : 52.63 ≤ v) :
    (classical.source.map T).real (Ici v) = classical.source.real (Ici r) := by
  unfold Measure.real
  rw [Measure.map_apply d.meas measurableSet_Ici,←compl_Iio,Set.preimage_compl,
    ←compl_Iio]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [preimage_cut d hv] with x hx
  exact not_congr hx

theorem tail_pos (d : Ray T c w r v) (hv : 52.63 ≤ v) :
    0 < (classical.source.map T).real (Ici v) := by
  rw [tail_identity d hv]
  exact lt_of_lt_of_le (by norm_num) (suffix_floor.trans (measureReal_mono
    (Ici_subset_Ici.mpr d.step.where_at.2)))

theorem split_integral (d : Ray T c w r v) (hv : 52.63 ≤ v)
    (hc : c ≤ r) {f : ℝ → ℝ} (hm : Measurable f)
    (hf : Integrable f (classical.source.map T)) :
    (∫ x in Iio v, f x ∂classical.source.map T) =
      (∫ x in Iio c, f (T x) ∂classical.source) +
      ∫ x in Ico c r, f (T x) ∂classical.source := by
  rw [setIntegral_map measurableSet_Iio hm.aestronglyMeasurable d.meas.aemeasurable,setIntegral_congr_set (preimage_cut d hv)]
  have hi : Integrable (fun x => f (T x)) classical.source :=
    hf.comp_measurable d.meas
  have hd : Disjoint (Iio c) (Ico c r) := disjoint_left.mpr fun _ hx hy => not_le.mpr hx hy.1
  have hu : Iio (r:ℝ) = Iio c ∪ Ico c r := by
    ext x
    simp only [mem_Iio,mem_Ico,mem_union]
    constructor
    · intro hx
      exact (lt_or_ge x c).imp_right fun g => ⟨g,hx⟩
    rintro (h|h)
    · exact h.trans_le hc
    exact h.2
  rw [hu,setIntegral_union hd measurableSet_Ico hi.integrableOn hi.integrableOn]

theorem discard_early (d : Ray T c w r v) (hv : 52.63 ≤ v)
    (hc : c ≤ r) (he : ∀ x < c, T x ≤ v-10) (z : ℝ) :
    let law := classical.source.map T
    let m := ∫ x in Ico c r, W (v+z) (T x) ∂classical.source
    let g := ∫ x in Ico c r, (v-T x)*W (v+z) (T x) ∂classical.source
    m ≤ prefixMass law v (-z) ∧
    g + 10*(prefixMass law v (-z)-m) ≤ prefixGap law v (-z) := by
  letI : IsProbabilityMeasure (classical.source.map T) := (Measure.isProbabilityMeasure_map_iff d.meas.aemeasurable).mpr inferInstance
  let y := v+z
  have hw := Zint (classical.source.map T) y
  have hg := gap_integrable (classical.source.map T) v y
  have hp : 0 ≤ ∫ x in Iio c, W y (T x) ∂classical.source :=
    integral_nonneg (fun x => (Wpos ..).le)
  have ha : 10 * (∫ x in Iio c, W y (T x) ∂classical.source) ≤
      ∫ x in Iio c, (v-T x)*W y (T x) ∂classical.source := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((hw.comp_measurable d.meas).const_mul _).integrableOn
      (hg.comp_measurable d.meas).integrableOn measurableSet_Iio
    intro x hx
    exact mul_le_mul_of_nonneg_right (by change (10:ℝ) ≤ v-T x; linarith only [he x hx])
      (Wpos ..).le
  dsimp only
  unfold prefixMass prefixGap
  rw [sub_neg_eq_add,split_integral d hv hc (Wcont y).measurable hw,
    split_integral d hv hc (show Measurable (fun t => (v-t)*W y t) from
      (measurable_const.sub measurable_id).mul (Wcont y).measurable) hg]
  exact ⟨le_add_of_nonneg_left hp,by rw [add_sub_cancel_right,add_comm];exact add_le_add ha le_rfl⟩

def relative (c r : ℝ) := classical.source.real (Ico c r) / classical.source.real (Ici r)

def Kept (T : ℝ → ℝ) (ν : Measure ℝ) (v μ R z : ℝ) : Prop :=
  let law := classical.source.map T
  let L := v-μ
  let P := prefixMass law v (-z)
  let t := suffixUnit law v (-z)*factors v μ z R
  let a := mass6 ν T μ (L+z)
  let b := gap6 ν T μ (L+z)
  t*a ≤ P ∧ t*(L*a-b) + 10*(P-t*a) ≤ prefixGap law v (-z)

theorem split_scale (d : Ray T c w r v) (hv : 52.63 ≤ v) (μ z : ℝ) :
    suffixUnit (classical.source.map T) v (-z) *
      factors v μ z (relative c r) =
      classical.source.real (Ico c r) * W (v+z) μ := by
  have h₀ : 0 < classical.source.real (Ici r) := by
    rw [←tail_identity d hv]
    exact tail_pos d hv
  have he : W (v+z) μ =
      W (v+z) v * Real.exp (-(v-μ)*(z+(v-μ)/2)) := by
    unfold W
    rw [←Real.exp_add]
    congr 1
    ring
  unfold suffixUnit factors relative
  rw [tail_identity d hv,sub_neg_eq_add,he]
  field_simp

theorem packet_keep (d : Ray T c w r v) (hv : 52.63 ≤ v)
    (hc : c ≤ r) (he : ∀ x < c, T x ≤ v-10)
    (hs : classical.source (Ico c r) ≠ 0)
    (h : Moment (Envelope.group (Ico c r)) T μ (-0.128) 0.6007 0.000692) (z : ℝ) :
    Kept T (Envelope.group (Ico c r)) v μ (relative c r) z := by
  have hg := discard_early d hv hc he z
  dsimp only at hg
  rw [set_likelihood hs T μ (v+z),h.set_query hs (v+z) v,
    show v + z - μ = v - μ + z by ring] at hg
  unfold Kept
  dsimp only
  rw [split_scale d hv]
  exact hg


theorem retained (d : Ray T c w r v) (hv : v ∈ Icc (52.63:ℝ) 54.25)
    (hz : z ∈ Icc (-5.8:ℝ) (-1.5)) :
    let μ := meanOf (segment c r) T
    ∃ A B : ℝ, A ∈ Icc (1:ℝ) 1.26 ∧ B ≤ 0.006+0.601*(A-1) ∧
      signalF (v-μ) A B ((classical.source.real (Ico c r) / classical.source.real (Ici r)) *
        Real.exp (-(v-μ)*(z+(v-μ)/2))) ≤ traceAverage (classical.source.map T) v (-z) := by
  let μ := meanOf (segment c r) T
  have hm : μ ∈ Icc (44.599:ℝ) 44.618 := Icc_subset_Icc (by norm_num) (by norm_num) d.mean
  have hw : v-μ+z ∈ Icc (2.2:ℝ) 8.151 :=
    ⟨by linarith only [hv.1,hm.2,hz.1],by linarith only [hv.2,hm.1,hz.2]⟩
  have hn : classical.source (Ico c r) ≠ 0 := by
    intro h
    have hm := d.mass
    rw [Measure.real,h,ENNReal.toReal_zero] at hm
    norm_num at hm
  haveI : IsProbabilityMeasure (Envelope.group (Ico c r)) := cond_isProbabilityMeasure hn
  obtain ⟨ha,hu,hb⟩ := d.moment.sixth_bounds hw
  have hr : 0 ≤ relative c r := div_nonneg measureReal_nonneg measureReal_nonneg
  have hp : 0 < suffixUnit (classical.source.map T) v (-z) :=
    mul_pos (tail_pos d hv.1) (Wpos _ _)
  have hret := packet_keep d hv.1 (by linarith only [d.start.near.2,d.step.where_at.1])
    (fun x hx => by linarith only [d.early x hx,hv.1]) hn d.moment z
  refine ⟨_,_,⟨ha,hu⟩,hb,?_⟩
  exact discard hp ha (mul_nonneg hr (Real.exp_pos _).le)
    hret.1 (score6 d.moment _ (by linarith only [hv.2,hm.1])) hret.2

end Wits.Gaussian.V14.Inward.Jumps.Packet.Mobile

end
end

-- V14NewActionsMobileOff 66d832c59f83d5777669d617547b25bcd7c6d161cf1242f7d40e2b9a20b8a7cf
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Packet.Mobile
open Parameters Reference Trace Reach Remote MatrixProof ClosedGrid ClassicalBounds
open Joint.Transfer23 Joint.Transfer23.Nominal InlineTransfer Central Rebase Outer.Debit
set_option maxHeartbeats 16000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {T : ℝ → ℝ} {q w r v z δ t x : ℝ}

/-- Tangency in the trial action transports the terminal packet charge
    from the closed endpoint by a factor affine in the shortfall δ. -/
theorem shift_exp (hd : δ ∈ Icc (0:ℝ) 0.2) : Real.exp (8.16*δ) ≤ 1+35*δ := by
  have h : Real.exp (0.5*3.264) ≤ 8 := by
    have hh := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 2
    rw [← Real.exp_nat_mul] at hh
    refine (Real.exp_le_exp.mpr (show 0.5*3.264 ≤ ((2:ℕ):ℝ)*1 by norm_num)).trans ?_
    norm_num at hh ⊢
    linarith only [hh]
  have hb := Adjacent.half_bennett (v:=2.5*δ) (x:=3.264)
    (by linarith only [hd.2]) (by norm_num)
  rw [show 2.5*δ*3.264 = 8.16*δ by ring] at hb
  linarith only [hb,mul_le_mul_of_nonneg_left h (sq_nonneg (2.5*δ)),
    mul_le_mul_of_nonneg_left hd.2 hd.1]

theorem shifted_term (hd : δ ∈ Icc (0:ℝ) 0.2) (hv : v+δ ∈ Icc (53.55:ℝ) 54.15)
    (ht : t ∈ Icc (44.49:ℝ) 45.16) :
    term v (-1.5) 0 t ≤ (1+35*δ)*term (v+δ) (-1.5) 0 t := by
  have he : -(v-t)*(-1.5)-(v-t)^2/2 ≤
      8.16*δ + (-(v+δ-t)*(-1.5)-(v+δ-t)^2/2) := by
    linarith only [mul_le_mul_of_nonneg_left hv.2 hd.1,
      mul_le_mul_of_nonneg_left ht.1 hd.1,sq_nonneg δ]
  rw [term_exp,term_exp,sub_zero,sub_zero,mul_left_comm (1+35*δ)]
  apply mul_le_mul (by linarith only [hd.1]) _ (Real.exp_pos _).le
    (by linarith only [hv.1,ht.2])
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_right (shift_exp hd) (Real.exp_pos _).le

theorem earlier_term_shift (hv : 53.35 ≤ v) (ht : t ≤ 36.5) : term v (-1.5) 0 t ≤ 3e-48 := by
  have he : Real.exp ((17-1.5)*0.15) ≤ 30 := by
    have hh := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 3
    rw [← Real.exp_nat_mul] at hh
    refine (Real.exp_le_exp.mpr (show (17-1.5)*0.15 ≤ ((3:ℕ):ℝ)*1 by norm_num)).trans ?_
    norm_num at hh ⊢
    linarith only [hh]
  refine (term_decay (v:=v) (t:=t) (r:=17) (w:=0.15) (by norm_num) (by norm_num)
    (by linarith only [hv,ht])).trans ?_
  exact (mul_le_mul three_rates.1 he (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

theorem moving_price {c : ℝ} (hv : v ∈ Icc (53.55:ℝ) 54.15)
    (hp : Positive c r) (ht : MemLp T 2 (segment c r))
    (hbox : ∀ x ∈ Ioo c r, T x ∈ Icc (44.49:ℝ) 45.16)
    (hm : meanOf (segment c r) T ∈ Icc (44.598:ℝ) 44.621)
    (hs : varOf (segment c r) T ≤ 0.0008) :
    (∫ x in Ioc c (r:ℝ), term v (-1.5) 0 (T x) ∂classical.source) ≤
      6e-11 * classical.source.real (Ico c r) := by
  haveI := hp.prob
  let m := meanOf (segment c r) T
  let Δ := fun x => T x-m
  have hl : MemLp Δ 2 (segment c r) := ht.sub (memLp_const m)
  have hd := hl.integrable (by norm_num)
  have h0 : (∫ x, Δ x ∂segment c r) = 0 := by
    rw [show Δ = fun x => T x-m from rfl,integral_sub (ht.integrable (by norm_num))
      (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_self _
  have h2 : (∫ x, Δ x^2 ∂segment c r) ≤ 0.0008 := hs
  have hb : (∫ x, term v (-1.5) 0 (T x) ∂segment c r) ≤ 6e-11 := by
    have hu : Integrable (fun x => 1+7.39*Δ x) (segment c r) :=
      (integrable_const (μ:=segment c r) (1:ℝ)).add (hd.const_mul 7.39)
    have hw := hl.integrable_sq.const_mul 480
    refine (integral_mono_of_nonneg ?_ ((hu.add hw).const_mul (4.3e-11:ℝ)) ?_).trans ?_
    · filter_upwards [ae_cond_mem (μ:=classical.source) (show MeasurableSet (Ioo c r)
        from measurableSet_Ioo)] with x hx
      rw [term_exp,sub_zero]
      exact mul_nonneg (by linarith only [(hbox x hx).2,hv.1]) (Real.exp_pos _).le
    · filter_upwards [ae_cond_mem (μ:=classical.source) (show MeasurableSet (Ioo c r)
        from measurableSet_Ioo)] with x hx using envelope hv (hbox x hx) hm
    rw [integral_const_mul]
    change 4.3e-11 * (∫ x, 1+7.39*Δ x+480*Δ x^2 ∂segment c r) ≤ 6e-11
    rw [integral_add hu hw,integral_add (integrable_const _) (hd.const_mul _),
        integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul,h0]
    linarith only [h2]
  rw [segment_integral] at hb
  exact (div_le_iff₀ hp).mp hb

theorem prefix_price (d : Ray T q w r v) (hd : δ ∈ Icc (0:ℝ) 0.2)
    (hv : v+δ ∈ Icc (53.55:ℝ) 54.15) :
    (∫ x in Iio r, term v (-1.5) 0 (T x) ∂classical.source) ≤
      0.00085*(1+35*δ)*classical.source.real (Ici r) := by
  letI : NullSingletonClass classical.source := ⟨fun z => gaussianReal_absolutelyContinuous 0
    classical.Vpos (measure_singleton z)⟩
  have hp : 0 ≤ 1+35*δ := by linarith only [hd.1]
  have hq : q ≤ r := by linarith only [d.start.near.2,d.step.where_at.1]
  have hi := (term_formula (μ:=classical.source) d.meas v (-1.5) 0).1
  have hj := (term_formula (μ:=classical.source) d.meas (v+δ) (-1.5) 0).1
  have h₀ : (∫ x in Iio q, term v (-1.5) 0 (T x) ∂classical.source) ≤
      ∫ _x in Iio q, (3e-48:ℝ) ∂classical.source := by
    apply setIntegral_mono_on hi.integrableOn (integrable_const _) measurableSet_Iio
    intro x hx
    exact earlier_term_shift (by linarith only [hv.1,hd.2]) (d.early x hx)
  rw [setIntegral_const,smul_eq_mul] at h₀
  have hm : classical.source.real (Iio q) ≤ 1 := by
    simpa only [probReal_univ] using
      (measureReal_mono (μ:=classical.source) (subset_univ (Iio q)))
  have h₁ := moving_price hv d.positive d.lp d.box
    (Icc_subset_Icc (by norm_num) (by norm_num) d.mean) (d.variance.trans (by norm_num))
  rw [integral_Ioc_eq_integral_Ioo] at h₁
  have h₂ : (∫ x in Ioo q r, term v (-1.5) 0 (T x) ∂classical.source) ≤
      ∫ x in Ioo q r, (1+35*δ)*term (v+δ) (-1.5) 0 (T x) ∂classical.source :=
    setIntegral_mono_on hi.integrableOn (hj.const_mul _).integrableOn measurableSet_Ioo
      (fun x hx => shifted_term hd hv (d.box x hx))
  rw [integral_const_mul] at h₂
  have h₃ : classical.source.real (Ico q r) ≤ 1.407e7 * classical.source.real (Ici r) :=
    (measureReal_mono (Ico_subset_Ico le_rfl d.step.where_at.2)).trans
      ((packet_mass_coarse d.start.near.1).trans (mul_le_mul_of_nonneg_left
        (measureReal_mono (Ici_subset_Ici.mpr d.step.where_at.2)) (by norm_num)))
  have h₄ : 2.5416e-23 ≤ classical.source.real (Ici r) := suffix_floor.trans
    (measureReal_mono (Ici_subset_Ici.mpr d.step.where_at.2))
  have h₅ := mul_le_mul_of_nonneg_left h₄ hp
  have hn : Disjoint (Iio q) (Ico q r) := disjoint_left.mpr fun _ hx hy => not_le.mpr hx hy.1
  have ha : Iio r = Iio q ∪ Ico q r := by
    ext x
    simp only [mem_Iio,mem_Ico,mem_union]
    constructor
    · intro hx
      exact (lt_or_ge x q).imp_right fun g => ⟨g,hx⟩
    rintro (h|h)
    · exact h.trans_le hq
    exact h.2
  rw [ha,setIntegral_union hn measurableSet_Ico hi.integrableOn hi.integrableOn,
    ←setIntegral_congr_set (Ioo_ae_eq_Ico (μ:=classical.source))]
  linarith only [h₀,hm,h₂,mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left h₃ hp,h₅,hd.1]

end Wits.Gaussian.V14.Inward.Jumps.Packet.Mobile
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Packet.Mobile
open Parameters Reference Trace Reach Remote MatrixProof ClosedGrid
open Joint.Transfer23 Joint.Transfer23.Nominal InlineTransfer Central ClassicalBounds
open TableBound Local.Low.Incoming
set_option maxHeartbeats 16000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {T : ℝ → ℝ} {c u r v z δ t x w : ℝ}

theorem tail_formula (r : ℝ) :
    Integrable ((Ici r).indicator (dens classical)) ∧
    (∫ x, (Ici r).indicator (dens classical) x) = classical.source.real (Ici r) := by
  have hi : Integrable ((Ici r).indicator (fun _ => (1:ℝ))) classical.source :=
    (integrable_const _).indicator measurableSet_Ici
  obtain ⟨ha,he⟩ := Gain.to_density (p:=classical) hi
  have hh : (fun x => dens classical x*(Ici r).indicator (fun _ => (1:ℝ)) x) =
      (Ici r).indicator (dens classical) := by
    funext x
    by_cases hx : x ∈ Ici r
    · simp only [indicator_of_mem hx,mul_one]
    simp only [indicator_of_notMem hx,mul_zero]
  rw [hh] at ha he
  exact ⟨ha,he.trans (by rw [integral_indicator measurableSet_Ici,setIntegral_const,smul_eq_mul,mul_one])⟩

theorem tail_step (hr : 49.2 ≤ r) :
    classical.source.real (Ici (r+0.2)) ≤ 0.68 * classical.source.real (Ici r) := by
  have hh : (1:ℝ) ≤ 0.68 * Real.exp 0.3944 := by
    have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.3944) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at he
    linarith only [he]
  have hb (x : ℝ) (hx : r ≤ x) : dens classical (x+0.2) ≤ 0.68 * dens classical x := by
    have hn : 0 ≤ dens classical (x+0.2) := gaussianPDFReal_nonneg ..
    refine le_trans (le_mul_of_one_le_left hn hh) ?_
    rw [mul_assoc,density_identity,density_identity,show classical.σ=5 by rfl,
      mul_left_comm (Real.exp 0.3944),←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    linarith only [hx,hr]
  obtain ⟨hi,he⟩ := tail_formula r
  rw [←he,←(tail_formula (r+0.2)).2,
    ←integral_add_right_eq_self ((Ici (r+0.2)).indicator (dens classical)) (0.2:ℝ),
    ←integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hi.const_mul _) ?_
  · filter_upwards with x
    exact indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg ..) _
  filter_upwards with x
  by_cases hx : r ≤ x
  · rw [indicator_of_mem (show x+0.2 ∈ Ici (r+0.2) from add_le_add hx le_rfl),
      indicator_of_mem (show x ∈ Ici r from hx)]
    exact hb x hx
  rw [indicator_of_notMem (show x+0.2 ∉ Ici (r+0.2) from fun h =>
      hx (by change r+0.2 ≤ x+0.2 at h;linarith only [h])),
    indicator_of_notMem (show x ∉ Ici r from hx),mul_zero]

theorem mass_step (hr : 49.2 ≤ r) :
    0.32 * classical.source.real (Ici r) ≤ classical.source.real (Ioc r (r+0.2)) := by
  letI : NullSingletonClass classical.source := ⟨fun z => gaussianReal_absolutelyContinuous 0
    classical.Vpos (measure_singleton z)⟩
  have h : classical.source.real (Ioi (r+0.2)) ≤ 0.68 * classical.source.real (Ioi r) := by
    rw [measureReal_congr Ioi_ae_eq_Ici,measureReal_congr Ioi_ae_eq_Ici]
    exact tail_step hr
  rw [←measureReal_congr Ioi_ae_eq_Ici (μ:=classical.source),← Ioi_diff_Ioi,
    measureReal_diff (Ioi_subset_Ioi (by linarith only [] : r ≤ r+0.2)) measurableSet_Ioi]
  linarith only [h]

theorem suffix_width (hb : Best T (classical.fit T)) (hv : 4.15 ≤ v-r)
    (hi : Incumbent (classical.fit T)) (e : ClosedExit T (classical.fit T) c u r v)
    (hx : x ∈ Ioc r (r+0.2)) : T x ∈ Icc v (v+0.8) := by
  have hcost : row 0.04 (R (classical.fit T)) r v < 0.9408 := by
    linarith only [row_ceiling_closed e hi e.where_at.2]
  have hopt := hb.selected x v
  have h₀ : 0 ≤ R (classical.fit T) (T x) := integral_nonneg fun _ => sq_nonneg _
  refine ⟨e.after _ hx.1,?_⟩
  by_contra! hx'
  have hn : 0 ≤ (T x-v-0.8)*(T x+v-2*x+0.8) :=
    mul_nonneg (by linarith only [hx']) (by linarith only [hv,hx.2,hx'])
  unfold row at hcost hopt
  linarith only [hn,hv,hx.2,hcost,hopt,h₀,sq_nonneg (v-r-4.15)]

theorem prefix_term (ha : t ≤ 45.16) (hv : 53.35 ≤ v) (hz : -1.5 ≤ z) (hw : 0 ≤ w) :
    term v z w t ≤ fade z * term v (-1.5) 0 t := by
  rw [term_exp,term_exp,sub_zero,fade,mul_left_comm,←Real.exp_add]
  apply (mul_le_mul_of_nonneg_right (show v-w-t ≤ v-t by linarith) (Real.exp_pos _).le).trans
  apply mul_le_mul_of_nonneg_left _ (by linarith only [hv,ha])
  exact Real.exp_le_exp.mpr (by linarith only [mul_nonneg (show 0 ≤ v-t-8 by linarith only [hv,ha]) (sub_nonneg.mpr hz)])

theorem posterior_precise (hm : Measurable T) (hs : Start T c u)
    (hb : Best T (classical.fit T)) (hv : 53.35 ≤ v) (hD : 4.15 ≤ v-r) (hi : Incumbent (classical.fit T))
    (e : ClosedExit T (classical.fit T) c u r v)
    (hsuf : 0.32 * classical.source.real (Ici r) ≤ classical.source.real (Ioc r (r+0.2)))
    (hδ : 0 ≤ δ)
    (hpre : (∫ x in Iio r, term v (-1.5) 0 (T x) ∂classical.source) ≤
      0.00085*(1+35*δ)*classical.source.real (Ici r)) (hz : -1.5 ≤ z) :
    v-classical.fit T (v+z) ≤ 0.0131 * (1+35*δ) * fade z := by
  let w := 0.0131 * (1+35*δ) * fade z
  have hf : 0 < fade z := Real.exp_pos _
  have hw : 0 ≤ w := by unfold w;positivity
  have ht := term_formula (μ:=classical.source) hm v z w
  let f := fun x => term v (-1.5) 0 (T x)
  have hfi : Integrable f classical.source := (term_formula hm v (-1.5) 0).1
  have h₁ := (hfi.const_mul (fade z)).indicator (measurableSet_Iio (a:=(r:ℝ)))
  have h₂ : Integrable ((Ioc (r:ℝ) (r+0.2)).indicator (fun _ => -w*0.21)) classical.source :=
    (integrable_const _).indicator measurableSet_Ioc
  have hav : ∀ᵐ x ∂classical.source, x ≠ (r:ℝ) := by simp [ae_iff]
  have hp : (∫ x, term v z w (T x) ∂classical.source) ≤ 0 := by
    refine (integral_mono_ae ht.1 (h₁.add h₂) ?_).trans ?_
    · filter_upwards [hav] with x hx
      rw [Pi.add_apply]
      rcases lt_or_gt_of_ne hx with h|h
      · rw [indicator_of_mem (mem_Iio.mpr h),indicator_of_notMem (show x ∉ Ioc (r:ℝ) (r+0.2)
            from fun a => (not_lt.mpr h.le) a.1),add_zero]
        exact prefix_term (packet_closed hs hb e h).1 hv hz hw
      rw [indicator_of_notMem (show x ∉ Iio (r:ℝ) from not_lt.mpr h.le),zero_add]
      by_cases h' : x ≤ (r+0.2)
      · have hx' : x ∈ Ioc (r:ℝ) (r+0.2) := ⟨h,h'⟩
        rw [indicator_of_mem hx']
        exact suffix_negative (suffix_width hb hD hi e hx') hz hw
      rw [indicator_of_notMem (show x ∉ Ioc (r:ℝ) (r+0.2) from fun a => h' a.2),term_exp]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hw,e.after x h]) (Real.exp_pos _).le
    · rw [integral_add' h₁ h₂,integral_indicator measurableSet_Iio,integral_indicator measurableSet_Ioc,
        integral_const_mul,setIntegral_const,smul_eq_mul]
      change fade z * (∫ x in Iio (r:ℝ), term v (-1.5) 0 (T x) ∂classical.source) +
        classical.source.real (Ioc r (r+0.2)) * (-(0.0131 * (1+35*δ) * fade z)*0.21) ≤ 0
      linarith only [mul_le_mul_of_nonneg_left hpre hf.le,mul_le_mul_of_nonneg_left hsuf (show 0 ≤ (1+35*δ)*fade z by positivity),
        mul_nonneg (show 0 ≤ (1+35*δ)*fade z by positivity) (measureReal_nonneg (μ:=classical.source) (s:=Ici r))]
  rw [ht.2] at hp
  letI : IsProbabilityMeasure (classical.source.map T) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have ha := nonpos_of_mul_nonpos_left ((div_le_iff₀ (Wpos z 0)).mp hp |>.trans
    (by rw [zero_mul])) (Zpos (classical.source.map T) (v+z))
  change v-w-classical.fit T (v+z) ≤ 0 at ha
  exact sub_le_comm.mp (sub_nonpos.mp ha)


theorem middle_precise (d : Ray T c u r v) (hi : Incumbent (classical.fit T))
    (hr : 49.2 ≤ r) (hd : δ = 49.4-r) (hv : v+δ ∈ Icc (53.55:ℝ) 54.15) :
    -0.00016375*(1+35*δ) ≤ ∫ z in Ioc (-1.5:ℝ) 7, tilted (classical.fit T) v 0.125 z ∂noise := by
  have hδ : δ ∈ Icc (0:ℝ) 0.2 :=
    ⟨by linarith only [hd,d.step.where_at.2],by linarith only [hd,hr]⟩
  have hb := d.selected
  have hfi : IntegrableOn (fun z => ((-0.003275:ℝ)*(1+35*δ)) * fade z) (Ioc (-1.5:ℝ) 7) noise := by
    apply Continuous.integrableOn_Icc (μ:=noise) (f:=fun z => ((-0.003275:ℝ)*(1+35*δ)) * fade z) (by unfold fade;fun_prop)
      |>.mono_set Ioc_subset_Icc_self
  apply le_trans _ (setIntegral_mono_on hfi (hb.tilted_formula _ _).1.integrableOn measurableSet_Ioc ?_)
  · rw [integral_const_mul]
    linarith only [mul_le_mul_of_nonneg_left fade_noise (show 0 ≤ 1+35*δ by linarith only [hδ.1])]
  intro z hz
  have hx := posterior_precise d.meas d.start hb (by linarith only [hv.1,hδ.2])
    (by linarith only [hv.1,hd]) hi d.step (mass_step hr) hδ.1 (prefix_price d hδ hv) hz.1.le
  have hn : 0 ≤ 1 - 0.125*z := by linarith only [hz.2]
  unfold tilted
  linarith only [hx,mul_nonneg hn (sq_nonneg (v-classical.fit T (v+z)))]



end Wits.Gaussian.V14.Inward.Jumps.Packet.Mobile
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Packet.Mobile
open Parameters Reference Trace Reach Remote MatrixProof ClosedGrid
open TableBound Local.Low.Incoming InlineTransfer Central
set_option maxHeartbeats 12000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {T U h : ℝ → ℝ} {c u r v z : ℝ}

theorem far_noise : noise.real (Ioc (2.5:ℝ) 7) ≤ 0.01 := by
  have hm : 2.5 * TableBound.Q 2.5 ≤ bell 2.5 := by
    rw [←moment_tail,TableBound.Q,mul_comm,←smul_eq_mul,←setIntegral_const]
    exact setIntegral_mono_on (integrable_const _) Remote.centered_noise.1.integrableOn
      measurableSet_Ici (fun _ hx => hx)
  have hr : bell 2.5 ≤ 0.025 := by
    have he : 16 ≤ Real.exp (2.5^2/2) := by
      calc
        _ ≤ (2.7:ℝ)^3 := by norm_num
        _ ≤ Real.exp 1^3 := pow_le_pow_left₀ (by norm_num)
          (by linarith only [Real.exp_one_gt_d9]) _
        _ ≤ _ := by rw [←Real.exp_nat_mul,Real.exp_le_exp];norm_num
    rw [bell_eq,Quad.shape,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [factor_both.2,he]
  have hs : Ioc (2.5:ℝ) 7 ⊆ Ici 2.5 := fun _ hx => hx.1.le
  exact (measureReal_mono hs).trans (show TableBound.Q 2.5 ≤ 0.01 by linarith only [hm,hr])

theorem crude_middle (hb : Best T h) (v : ℝ) :
    -0.02425 ≤ ∫ z in Ioc (-1.5:ℝ) 7, tilted h v 0.125 z ∂noise := by
  have hi := (hb.tilted_formula v 0.125).1
  have hl : (∫ _z in Ioc (-1.5:ℝ) 2.5, (-0.023:ℝ) ∂noise) ≤
      ∫ z in Ioc (-1.5:ℝ) 2.5, tilted h v 0.125 z ∂noise := by
    apply setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Ioc
    intro z hz
    unfold tilted
    linarith only [mul_le_mul_of_nonneg_right hz.2 (sq_nonneg (v-h (v+z))),
      sq_nonneg (11*(v-h (v+z))-2)]
  have hu : (∫ _z in Ioc (2.5:ℝ) 7, (-0.125:ℝ) ∂noise) ≤
      ∫ z in Ioc (2.5:ℝ) 7, tilted h v 0.125 z ∂noise := by
    apply setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Ioc
    intro z hz
    unfold tilted
    linarith only [mul_le_mul_of_nonneg_right hz.2 (sq_nonneg (v-h (v+z))),
      sq_nonneg (v-h (v+z)-1)]
  rw [setIntegral_const,smul_eq_mul] at hl hu
  have hm : noise.real (Ioc (-1.5:ℝ) 2.5) ≤ 1 := by
    simpa only [probReal_univ] using (measureReal_mono (μ:=noise)
      (subset_univ (Ioc (-1.5:ℝ) 2.5)))
  rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (-1.5:ℝ) ≤ 2.5) (by norm_num : (2.5:ℝ) ≤ 7),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hi.integrableOn hi.integrableOn]
  linarith only [hm,hl,hu,far_noise]

theorem off_shift (d : Ray T c u r v) (hu : U ∈ classical.canonical)
    (he : classical.fit T = classical.fit U) (hi : Incumbent (classical.fit T))
    (hv : v+(49.4-r) ∈ Icc (53.55:ℝ) 54.15) :
    -0.000163764-0.137*(49.4-r) ≤ offBand (classical.fit U) v 0.125 := by
  have ha : |v| ≤ 54.3 := abs_le.mpr
    ⟨by linarith only [hv.1,d.step.where_at.1],by linarith only [hv.2,d.step.where_at.2]⟩
  apply le_trans _ (sharp_outside hu ha).le
  rw [←he]
  rcases le_total r 49.2 with hr|hr
  · linarith only [crude_middle d.selected v,hr]
  linarith only [middle_precise d hi hr rfl hv,d.step.where_at.2]

end Wits.Gaussian.V14.Inward.Jumps.Packet.Mobile
end

end

-- V14NewActionsProjection 99c30f9d29d6c3bb1d2eb6473117372bf2a3955a46a258660e04a450ac2b8de5
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Packet.Mobile
open Parameters Reference Trace Reach Remote MatrixProof ClosedGrid Adjacent
open Reach.Joint.Window Reach.Joint.Window.EndpointGrid Reach.Joint.Window.EndpointGrid.NoiseMesh
open Joint.Transfer23 Joint.Transfer23.Nominal InlineTransfer Central
set_option maxHeartbeats 18000000
set_option maxRecDepth 56000
set_option Elab.async false
variable {T U : ℝ → ℝ} {q w r v z x y h l c : ℝ}

def bill (T : ℝ → ℝ) (r v l : ℝ) :=
  onBand (classical.fit T) r v l + 0.88*(49.4-r)*0.071 + 0.5*(49.4-r)*R (classical.fit T) v

theorem projected (d : Ray T q w r v) (hu : U ∈ classical.canonical)
    (he : T =ᵐ[classical.source] U) (hv : v ∈ Icc (52.63:ℝ) 54.25)
    (hx : 52.63 ≤ x) (hr : v+(49.4-r) ∈ Icc x y) (hl : l ∈ Icc (0:ℝ) 0.125) :
    bandTable x y l ≤ bill T r v l := by
  have hmap : classical.source.map U = classical.source.map T := Measure.map_congr he.symm
  have hp : 0 < (classical.source.map U).real (Ici v) := by
    rw [hmap]
    exact tail_pos d hv.1
  unfold bill
  rw [show classical.fit T = classical.fit U from congrArg post hmap.symm]
  refine coarsePrice_shift hu d.step.where_at hl (by linarith only [hl.2,hx]) hr.1 hp (packetFloor x y) ?_
  intro j hj
  have hz : edge (j+1) ∈ Icc (-5.8:ℝ) (-1.5) :=
    ⟨le_trans (by norm_num [edge] : -5.8 ≤ edge 0) (edge_mono (Nat.zero_le _)),
      (edge_mono (show j+1 ≤ 860 from hj)).trans (by norm_num [edge])⟩
  let μ := meanOf (segment q r) T
  have hm : μ ∈ Icc (44.599:ℝ) 44.618 := Icc_subset_Icc (by norm_num) (by norm_num) d.mean
  obtain ⟨A,B,ha,hb,hg⟩ := retained d hv hz
  have hX := shift_mass d.step.where_at d.mass hr.2 hm hv.1 hz
  have hd : 0 ≤ 49.4-r := sub_nonneg.mpr d.step.where_at.2
  have hc : 0 < cellMass y (edge (j+1)) := by unfold cellMass;positivity
  rw [hmap]
  exact (shift_floor (d:=x-44.618) (L:=v-μ) hd (by linarith only [hx])
    (by linarith only [hv.1,hm.2]) (by linarith only [hr.1,hm.2]) ha hb hc hX).trans
      (mul_le_mul_of_nonneg_left hg (by positivity))

theorem grid {n : ℕ} (hgrid : GridPrices (n+1) x h l c)
    (d : Ray T q w r v) (hu : U ∈ classical.canonical)
    (he : T =ᵐ[classical.source] U) (hv : v ∈ Icc (52.63:ℝ) 54.25)
    (hx : 52.63 ≤ x) (hl : l ∈ Icc (0:ℝ) 0.125) (hh : 0 < h)
    (ha : x ≤ v+(49.4-r)) (hb : v+(49.4-r) ≤ x+((n:ℝ)+1)*h) :
    c ≤ bill T r v l := by
  by_cases hy : v+(49.4-r) ≤ x+n*h
  · obtain ⟨i,hi,hv'⟩ := band_cover n hh ha hy
    have hc := hx.trans (le_add_of_nonneg_right (show 0 ≤ i*h by positivity))
    exact (hgrid i hi).trans (projected d hu he hv hc hv' hl)
  have hc := hx.trans (le_add_of_nonneg_right (show 0 ≤ n*h by positivity))
  exact (hgrid n n.lt_succ_self).trans (projected d hu he hv hc ⟨le_of_not_ge hy,hb⟩ hl)

theorem alternatives (d : Ray T q w r v) (hu : U ∈ classical.canonical)
    (he : T =ᵐ[classical.source] U) (hv : 52.63 ≤ v) (hb : v+(49.4-r) ≤ 54.25) :
    0.9408 ≤ bill T r v 0 ∨
      (v+(49.4-r) ∈ Icc (53.55:ℝ) 54.15 ∧ 0.9409638302 ≤ bill T r v 0.125) := by
  have hd := d.step.where_at.2
  have h₀ : v ∈ Icc (52.63:ℝ) 54.25 := ⟨hv,by linarith only [hb,hd]⟩
  rcases le_total (v+(49.4-r)) 53.14 with h|h
  · exact .inl (grid (n:=1) low_grid d hu he h₀ le_rfl (by norm_num) (by norm_num)
      (by linarith only [hv,hd]) (by norm_num;linarith only [h]))
  rcases le_total (v+(49.4-r)) 53.55 with h'|h'
  · exact .inl (grid (n:=81) EndBand.band_tables.1 d hu he h₀ (by norm_num) (by norm_num)
      (by norm_num) h (by norm_num;linarith only [h']))
  rcases le_total (v+(49.4-r)) 54.15 with h''|h''
  · exact .inr ⟨⟨h',h''⟩,grid (n:=239) EndBand.band_tables.2 d hu he h₀ (by norm_num)
      (by norm_num) (by norm_num) h' (by norm_num;linarith only [h''])⟩
  exact .inl (grid (n:=0) high_grid d hu he h₀ (by norm_num) (by norm_num) (by norm_num)
    h'' (by norm_num;linarith only [hb]))

theorem deny (d : Ray T q w r v) (hu : U ∈ classical.canonical)
    (he : T =ᵐ[classical.source] U) (hi : Incumbent (classical.fit T))
    (hv : 52.63 ≤ v) : False := by
  have hd := sub_nonneg.mpr d.step.where_at.2
  have hc : row 0.04 (R (classical.fit T)) r v < 0.9408-0.326*(49.4-r) := by
    have hh := d.step.best 44.864
    unfold Incumbent row at hi
    unfold row at hh ⊢
    linarith only [hh,hi,mul_nonneg hd (sub_nonneg.mpr d.step.where_at.1),hd]
  have hr : 0 ≤ R (classical.fit T) v := integral_nonneg fun _ => sq_nonneg _
  have hb : v+(49.4-r) ≤ 54.25 := by
    apply le_of_not_gt
    intro h
    unfold row at hc
    linarith only [hr,hd,hc,sq_nonneg (v-r-4.85),h]
  rcases alternatives d hu he hv hb with h|⟨hv',h⟩
  · have hh : R (classical.fit T) v ≤ 0.524 := by
      unfold row at hc
      linarith only [hc,hd,hv,sq_nonneg (v-r-3.23)]
    have ho := off_nonneg (classical.fit T) v
    rw [d.selected.band_identity d.step.best 0] at hc
    unfold bill at h
    linarith only [hc,ho,h,mul_le_mul_of_nonneg_left hh hd,hd]
  have hh : R (classical.fit T) v ≤ 0.252 := by
    unfold row at hc
    linarith only [hc,hd,hv'.1,sq_nonneg (v-r-4.15)]
  have hf : classical.fit T = classical.fit U := congrArg post (Measure.map_congr he)
  have ho := off_shift d hu hf hi hv'
  rw [←hf] at ho
  rw [d.selected.band_identity d.step.best 0.125] at hc
  unfold bill at h
  linarith only [hc,ho,h,mul_le_mul_of_nonneg_left hh hd,hd]

end Wits.Gaussian.V14.Inward.Jumps.Packet.Mobile

end
end
