/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14AdjacentStripDeriv
public import WitsBenchmark.V14AdjacentWindow
public import WitsBenchmark.V14SavingLeft
public import WitsBenchmark.CP55Projection_T
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

-- V14AdjacentSpread ce05ecafed968393ff887fb35538b88d65f8e7b721ae196cba5eb344c97495a8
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

structure Separated (ρ ν : Measure ℝ) (e D G : ℝ) : Prop where
  unit : |e|=1
  gap : 0 < G
  outside : ∀ᵐ u ∂ρ, D ≤ e*u ∧ ∀ y, G ≤ e*(u-post ν y)

omit [IsProbabilityMeasure ρ] in
theorem Strip.right_gap (hs : Strip ν w b) (hg : 0 < G)
    (h : ∀ᵐ u ∂ρ, D ≤ u ∧ G+(2*w-b) ≤ u) : Separated ρ ν 1 D G := by
  refine ⟨abs_one,hg,?_⟩
  filter_upwards [h] with u hu
  exact ⟨by linarith [hu.1],fun y => by linarith [hu.2,(hs.mean y).2]⟩

omit [IsProbabilityMeasure ρ] in
theorem Strip.left_gap (hs : Strip ν w b) (hg : 0 < G)
    (h : ∀ᵐ u ∂ρ, u ≤ -D ∧ u ≤ -G-b) : Separated ρ ν (-1) D G := by
  refine ⟨by norm_num,hg,?_⟩
  filter_upwards [h] with u hu
  exact ⟨by linarith [hu.1],fun y => by linarith [hu.2,(hs.mean y).1]⟩

omit [IsProbabilityMeasure ν] in
theorem Separated.lower (he : Separated ρ ν e D G) (z : ℝ) :
    G*Z ρ z ≤ distance ρ e z (post ν z) := by
  rw [distance_id,Z,← integral_const_mul]
  apply integral_mono_ae ((Zint ρ z).const_mul _) (distance_int ρ e z (post ν z))
  filter_upwards [he.outside] with u hu using
    mul_le_mul_of_nonneg_right (hu.2 z) (Wpos z u).le

omit [IsProbabilityMeasure ν] in
theorem Separated.pull_nn (he : Separated ρ ν e D G) (hm : 0 ≤ m) (z : ℝ) :
    0 ≤ pull μ ν ρ m e z :=
  div_nonneg (mul_nonneg hm ((mul_nonneg he.gap.le (Zpos ρ z).le).trans (he.lower z))) (Zpos μ z).le

omit [IsProbabilityMeasure ν] in
theorem Separated.squared (he : Separated ρ ν e D G) (z : ℝ) :
    (D-e*post ν z)*distance ρ e z (post ν z) ≤ loss ρ z (post ν z) := by
  rw [distance_id,← integral_const_mul]
  apply integral_mono_ae ((distance_int _ _ _ _).const_mul _) (loss_int _ _ _)
  filter_upwards [he.outside] with u hu
  have h3 : D-e*post ν z ≤ e*(u-post ν z) := by linarith [hu.1]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Wpos _ _).le
  refine le_trans (mul_le_mul_of_nonneg_right h3 (he.gap.le.trans (hu.2 z))) (le_of_eq ?_)
  rw [← sq,mul_pow,← sq_abs e,he.unit,one_pow,one_mul]

theorem Separated.debit (he : Separated ρ ν e D G) (hs : Strip ν w b) (z : ℝ) :
    (D-e*post ν z-w^2/G)*distance ρ e z (post ν z) ≤
      loss ρ z (post ν z)-deriv (post ν) z*Z ρ z := by
  have ht := mul_le_mul_of_nonneg_left (he.lower z) (div_nonneg (sq_nonneg w) he.gap.le)
  rw [← mul_assoc,div_mul_cancel₀ _ he.gap.ne'] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right (hs.var_bounds z).2.2 (Zpos ρ z).le,he.squared z]

theorem Blend.variance (h : Blend μ ν ρ ξ a m n) (hs : Strip ν w b)
    (hf : Separated ρ ν 1 D₁ G₁) (hr : Separated ξ ν (-1) D₂ G₂) (z : ℝ) :
    (D₁-post ν z-w^2/G₁)*pull μ ν ρ m 1 z +
    (D₂+post ν z-w^2/G₂)*pull μ ν ξ n (-1) z ≤
    (post μ z-post ν z)^2 + (deriv (post μ) z-deriv (post ν) z) := by
  have h1 := hf.debit hs z
  have h2 := hr.debit hs z
  have hz := Zpos μ z
  have hv : deriv (post ν) z*Z ν z = loss ν z (post ν z) := by
    rw [(posterior_variance ν z).deriv,div_mul_cancel₀ _ (Zpos _ _).ne']
  have hd := post_mismatch μ z (post ν z)
  rw [h.error,← hv] at hd
  have he := congrArg (fun y => deriv (post ν) z*y) (h.normal z)
  try dsimp only at he
  apply le_of_mul_le_mul_right _ hz
  unfold pull
  rw [add_mul,mul_assoc _ (_ / _),mul_assoc _ (_ / _),
    div_mul_cancel₀ _ hz.ne',div_mul_cancel₀ _ hz.ne']
  linarith only [hd,he,mul_le_mul_of_nonneg_left h1 h.pos,
    mul_le_mul_of_nonneg_left h2 h.neg]
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentEnvelope cf5b9a15f73e4ccda3394b92a028893b970575bef73d8a060d598923123ddf70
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

def foot (B z : ℝ) := exp (min 0 (B*(z-B/2)))

theorem Strip.foot (hs : Strip ν w 0) (z : ℝ) :
    Adjacent.foot (2*w) z*Wits.Gaussian.W z 0 ≤ Z ν z := by
  let B := 2*w
  have he : (∫ _ : ℝ, Adjacent.foot B z*Wits.Gaussian.W z 0 ∂ν)=
      Adjacent.foot B z*Wits.Gaussian.W z 0 := by simp
  rw [← show (∫ _ : ℝ, Adjacent.foot (2*w) z*Wits.Gaussian.W z 0 ∂ν) =
    Adjacent.foot (2*w) z*Wits.Gaussian.W z 0 from he]
  apply integral_mono_ae (integrable_const _) (Zint ν z)
  filter_upwards [hs.span] with u hu
  have h1 : 0 ≤ u := by simpa using hu.1
  have h2 : u ≤ B := by simpa [B] using hu.2
  rw [Adjacent.foot,Wits.Gaussian.W,Wits.Gaussian.W,← Real.exp_add,Real.exp_le_exp]
  have hh : min 0 (B*(z-B/2)) ≤ u*(z-B/2) := by
    rcases le_total 0 (z-B/2) with h|h
    · exact min_le_of_left_le (mul_nonneg h1 h)
    exact min_le_of_right_le (mul_le_mul_of_nonpos_right h2 h)
  linarith only [hh,mul_nonneg h1 (sub_nonneg.mpr h2)]

theorem excess_point (he : |e| = 1) (hG : G ≤ e*u) (hH : -e*H ≤ b)
    (hm : 0 ≤ m) (ha : 0 ≤ a) (hr : m ≤ M*a)
    (h : ∀ j ≥ G, M*max (j+b-c) 0*exp (j*(e*z)-j^2/2) ≤ c*foot B z) :
    m*(e*(u-H)-c)*Wits.Gaussian.W z u ≤ c*a*(foot B z*Wits.Gaussian.W z 0) := by
  have hw : Wits.Gaussian.W z u = exp ((e*u)*(e*z)-(e*u)^2/2)*Wits.Gaussian.W z 0 := by
    rw [Wits.Gaussian.W,Wits.Gaussian.W,← Real.exp_add,mul_mul_mul_comm e u e z,← sq e,
      mul_pow,← sq_abs e,he]
    ring_nf
  rw [hw,← mul_assoc,← mul_assoc (c*a)]
  apply mul_le_mul_of_nonneg_right _ (Wpos _ _).le
  have h1 : m*(e*(u-H)-c) ≤ m*max (e*u+b-c) 0 :=
    mul_le_mul_of_nonneg_left (le_max_of_le_left (by linarith)) hm
  refine (mul_le_mul_of_nonneg_right
    (h1.trans (mul_le_mul_of_nonneg_right hr (le_max_right _ _))) (Real.exp_pos _).le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (h (e*u) hG) ha]

theorem Separated.excess (he : Separated ρ ν e G D) (hs : Strip ν w 0)
    (hH : -e*post ν z ≤ b) (hm : 0 ≤ m) (ha : 0 ≤ a) (hr : m ≤ M*a) (hc : 0 ≤ c)
    (h : ∀ j ≥ G, M*max (j+b-c) 0*exp (j*(e*z)-j^2/2) ≤ c*Adjacent.foot (2*w) z) :
    m*distance ρ e z (post ν z) ≤ c*(a*Z ν z+m*Z ρ z) := by
  have h1 : m*distance ρ e z (post ν z)-c*m*Z ρ z ≤
      c*a*(Adjacent.foot (2*w) z*Wits.Gaussian.W z 0) := by
    rw [distance_id,Z,← integral_const_mul,← integral_const_mul,
      ← integral_sub ((distance_int _ _ _ _).const_mul _) ((Zint _ _).const_mul _)]
    refine le_trans (integral_mono_ae ((distance_int _ _ _ _).const_mul _ |>.sub
      ((Zint _ _).const_mul _)) (integrable_const (c*a*(Adjacent.foot (2*w) z*Wits.Gaussian.W z 0))) ?_)
      (le_of_eq (by simp))
    filter_upwards [he.outside] with u hu
    linarith only [excess_point he.unit hu.1 hH hm ha hr h]
  linarith only [h1,mul_le_mul_of_nonneg_left (hs.foot z) (mul_nonneg hc ha)]

theorem Blend.ceiling (h : Blend μ ν ρ ξ a m n) (hs : Strip ν w 0)
    (hf : Separated ρ ν 1 D₁ G₁) (hr : Separated ξ ν (-1) D₂ G₂)
    (hm : m ≤ M*a) (hc : 0 ≤ c)
    (he : ∀ j ≥ D₁, M*max (j-c) 0*exp (j*z-j^2/2) ≤ c*foot (2*w) z) :
    post μ z - post ν z ≤ c := by
  have h1 := hf.excess hs (b:=0) (z:=z) (by linarith [(hs.mean z).1]) h.pos h.mass.le hm hc
    (by simpa using he)
  rw [h.delta]
  refine le_trans (sub_le_self _ (hr.pull_nn h.neg z)) ?_
  rw [pull,div_le_iff₀ (Zpos μ z),h.normal]
  exact h1.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg h.neg (Zpos ξ _).le)) hc)

theorem Blend.floor (h : Blend μ ν ρ ξ a m n) (hs : Strip ν w 0)
    (hf : Separated ρ ν 1 D₁ G₁) (hr : Separated ξ ν (-1) D₂ G₂)
    (hn : n ≤ M*a) (hc : 0 ≤ c)
    (he : ∀ j ≥ D₂, M*max (j+2*w-c) 0*exp (j*(-z)-j^2/2) ≤ c*foot (2*w) z) :
    -(post μ z - post ν z) ≤ c := by
  have h1 := hr.excess hs (b:=2*w) (z:=z) (by linarith [(hs.mean z).2]) h.neg h.mass.le hn hc
    (by simpa using he)
  rw [h.delta,neg_sub]
  refine le_trans (sub_le_self _ (hf.pull_nn h.pos z)) ?_
  rw [pull,div_le_iff₀ (Zpos μ z),h.normal]
  exact h1.trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_add_of_nonneg_right (mul_nonneg h.pos (Zpos ρ _).le)) le_rfl) hc)
end Wits.Gaussian.V14.Adjacent

end
end

-- V14NewFeesSpec ff758307e1209179566267bb7e7677fe871f0c939d4768cdfd278175dae9181f
section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided

/-- Six parameter sets in the upper-curvature estimate. The final
coordinate is the negative exponent of the mass lower bound. -/
inductive UpperRow : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop
| first : UpperRow 2.8 0.36 0.135 0.24 0.11 11
| second : UpperRow 3.5 0.39 0.098 0.24 0.11 11
| third : UpperRow 4 0.41 0.075 0.24 0.11 11
| fourth : UpperRow 4.78 0.443 0.065 0.24 0.11 11
| fifth : UpperRow 4.8 0.498 0.029 0.22 0.075 40
| sixth : UpperRow 5.85 0.498 0.004 0.22 0.075 40

def odds (m : ℝ) : ℝ := m/(1-m)

/-- Pointwise envelopes for the upper correction. No policy, measure or
    covariance enters the definition. -/
structure BandBound (f g : ℝ → ℝ) (B m H k : ℝ) : Prop where
  branch : ∀ z, f z ∈ Icc 0 B
  left : ∀ z ≤ 0, f z ≤ H
  tall : ∀ z, -(g z-f z) ≤ max (B-z) 0 + Real.sqrt ((|z|+B)^2+2*k)
  trace : ∀ z ≥ -1.9, -(g z-f z) ≤
    2.3*(1+B/4.2)*(1+odds m)*Real.exp (-4.2*(z+1.9)+H*max (B/2-z) 0)
  right : ∀ z c, 0 ≤ c →
    (∀ u ≥ 4.6, odds m*max (u-c) 0*Real.exp (u*z-u^2/2) ≤ c*Adjacent.foot B z) →
      g z-f z ≤ c

/-- Scalar integral tests, independent of the underlying strategy. -/
def SixIntegrals : Prop :=
  ∀ {D B m V H k θ} (f g : ℝ → ℝ), UpperRow D B m V H k →
    θ ∈ Icc 0 B → BandBound f g B m H k →
    ∃ η β : ℝ, 0 ≤ η ∧ 0 ≤ β ∧
      1+0.08*η*D+β*V+
        (∫ z, Adjacent.diff θ η β z (f z) (g z-f z) ∂noise) < 979/525

end Wits.Gaussian.V14.Adjacent.OneSided

end
end

-- V14AdjacentDiffBound 78334d4ad9e030347746aa9325d347f451993e8024d2ca703dc6ea0229bb73c5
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

theorem deviation_linear (hs : Strip ν w b) (hw : 2*w ≤ 2) (ha : exp (-40) ≤ a)
    (hn : a*Z ν z ≤ Z μ z) : |post μ z-post ν z| ≤ 2*|z|+14 := by
  have ht : (z-post μ z)^2*Z μ z ≤ loss μ z z := by
    rw [projection]
    exact le_add_of_nonneg_left (loss_nonneg _ _ _)
  have hh := le_of_mul_le_mul_right (ht.trans (strip_loss hs hw ha hn)) (Zpos μ z)
  have he : |z-post μ z| ≤ |z|+12 := by
    exact le_of_sq_le_sq (by rw [sq_abs]; exact hh) (by positivity)
  have hu := abs_sub_le (post μ z) z (post ν z)
  rw [abs_sub_comm (post μ z) z] at hu
  linarith only [hu,he,abs_sub z (post ν z),hs.abs_mean z,hw]

theorem weight_abs (ht : |θ| ≤ 0.5) (he : |η| ≤ 2) (hb : |β| ≤ 3) (z : ℝ) :
    |weight θ η β z| ≤ 5*(1+likelihood θ z)*(1+|z|)^2 ∧
    |cross θ η z| ≤ 4*(1+likelihood θ z)*(1+|z|)^2 := by
  let R := 1+|z|
  have hr : 1 ≤ R := le_add_of_nonneg_right (abs_nonneg _)
  have hh : R ≤ R^2 := by nlinarith
  have ha : |z-θ| ≤ R := by unfold R; linarith only [abs_sub z θ,ht]
  have hd : |(z-θ)^2-1| ≤ 2*R^2 := by
    have hg := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at hg
    exact abs_le.mpr ⟨by linarith only [hr,hh,sq_nonneg (z-θ)],by linarith only [hg,sq_nonneg R]⟩
  have hl : 0 < likelihood θ z := Real.exp_pos _
  constructor
  · unfold weight
    refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_mul,abs_of_pos hl]
    change _ ≤ 5*(1+likelihood θ z)*R^2
    have hz : |z| ≤ R := by unfold R; linarith
    unfold R at *
    linarith! only [mul_le_mul_of_nonneg_left hd hl.le,
      mul_le_mul_of_nonneg_right he (abs_nonneg z),hb,hz,hr,hh,mul_nonneg hl.le (sq_nonneg (1+|z|))]
  unfold cross
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*likelihood θ z),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hw : |z-θ+θ*((z-θ)^2-1)/2| ≤ 2*R^2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul]
    unfold R at *
    linarith! only [ha,hh,mul_le_mul ht hd (abs_nonneg _) (by norm_num),sq_nonneg (1+|z|)]
  change _ ≤ 4*(1+likelihood θ z)*R^2
  unfold R at *
  linarith! only [he,hr,hh,mul_le_mul_of_nonneg_left hw hl.le]

theorem diff_abs (ht : |θ| ≤ 0.5) (he : |η| ≤ 2) (hb : |β| ≤ 3)
    (hh : |H| ≤ 1) (hd : |δ| ≤ 2*|z|+14) :
    |diff θ η β z H δ| ≤ 10^5*(1+|z|)^4*(1+likelihood θ z) := by
  let R := 1+|z|
  let K := (1+likelihood θ z)*R^2
  have hk : 0 < K := by
    have : 0 < likelihood θ z := Real.exp_pos _
    unfold K R;positivity
  have hr : 1 ≤ R := le_add_of_nonneg_right (abs_nonneg _)
  have hu : |δ| ≤ 14*R := by unfold R;linarith only [hd,abs_nonneg z]
  have hv : δ^2 ≤ (14*R)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2
  obtain ⟨hw,hc⟩ := weight_abs ht he hb z
  rw [mul_assoc] at hw hc
  have hp : |2*weight θ η β z*H-cross θ η z| ≤ 14*K := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    unfold K R at *
    linarith! only [mul_le_mul hw hh (abs_nonneg _) (by positivity),hc]
  unfold diff
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_pow,sq_abs]
  have h1 := mul_le_mul hw hv (sq_nonneg _) (by positivity)
  have h2 := mul_le_mul hp hu (abs_nonneg _) (by positivity)
  have h3 : K*R ≤ K*R^2 := mul_le_mul_of_nonneg_left (by nlinarith) hk.le
  have h4 : 0 ≤ K*R^2 := mul_nonneg hk.le (sq_nonneg _)
  change _ ≤ 10^5*R^4*(1+likelihood θ z)
  unfold K R at *
  linarith! only [h1,h2,h3,h4]
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentOrder 9dbc01e7a9aed155e85602d06058509ccc57642d7f8c0d5f754d781f880a0ec4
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

variable {Q : ℝ}

theorem pdf_order (hp : p.σ = 5) (ha : a ≤ A) (hl : ℓ ≤ L) (hu : q ≤ Q)
    (hL : -L < q) (hℓ : -ℓ < Q) (hm : Monotone f) :
    ∃ c : ℝ, ∀ x, (f x-c)*pdf p A L q x ≤ (f x-c)*pdf p a ℓ Q x := by
  let U := insert (f (-L)) (f '' {x | pdf p A L q x > pdf p a ℓ Q x})
  have hn : U.Nonempty := ⟨f (-L),mem_insert _ _⟩
  have hneg (x : ℝ) (hx : pdf p A L q x > pdf p a ℓ Q x) : x ∈ Ioc (-L) q := by
    by_cases h : x ∈ Ioc (-L) q
    · exact h
    rw [show pdf p A L q x = 0 by simp [pdf,indicator,h]] at hx
    exact False.elim <| not_lt_of_ge (pdf_pos p a hℓ x) hx
  have hb : BddAbove U := by
    refine ⟨f q,?_⟩
    rintro v (rfl | ⟨x,hx,rfl⟩)
    · exact hm hL.le
    exact hm (hneg x hx).2
  refine ⟨sSup U, fun x => ?_⟩
  rcases lt_trichotomy (pdf p a ℓ Q x) (pdf p A L q x) with hx|hx|hx
  · exact mul_le_mul_of_nonpos_left hx.le (sub_nonpos.mpr
      (le_csSup hb (mem_insert_of_mem _ ⟨x,hx,rfl⟩)))
  · rw [hx]
  have hpos : x ∈ Ioc (-ℓ) Q := by
    by_cases h : x ∈ Ioc (-ℓ) Q
    · exact h
    rw [show pdf p a ℓ Q x = 0 by simp [pdf,indicator,h]] at hx
    exact False.elim <| not_lt_of_ge (pdf_pos p A hL x) hx
  apply mul_le_mul_of_nonneg_left hx.le
  apply sub_nonneg.mpr
  apply csSup_le hn
  rintro v (rfl | ⟨z,hz,rfl⟩)
  · exact hm ((neg_le_neg hl).trans hpos.1.le)
  apply hm
  rcases le_or_gt z x with he|he
  · exact he
  have hz' : pdf p a ℓ Q z < pdf p A L q z := hz
  have h₁ := mul_lt_mul_of_pos_right hx ((pdf_pos p a hℓ z).trans_lt hz')
  have h₂ := mul_le_mul_of_nonneg_left hz'.le (pdf_pos p A hL x)
  exact False.elim <| not_lt_of_ge (pdf_cross hp ha hl hu hL hℓ he.le) (h₂.trans_lt h₁)

theorem window_one (p : Parameters) (a : ℝ) (hl : -L < q) (c : ℝ) :
    window p a L q (fun _ => c) = c := by
  rw [window,zone,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    setIntegral_const,smul_eq_mul,← mul_assoc,← measureReal_def,inv_mul_cancel₀
      (zone_mass p a hl).ne',one_mul]

theorem stochastic (hp : p.σ = 5) (ha : a ≤ A) (hl : ℓ ≤ L) (hu : q ≤ Q)
    (hL : -L < q) (hℓ : -ℓ < Q) (hm : Monotone f) (hc : Continuous f) :
    window p A L q f ≤ window p a ℓ Q f := by
  obtain ⟨c,h⟩ := pdf_order hp ha hl hu hL hℓ hm
  have he (b R t : ℝ) (ht : -R < t) :
      (∫ x, (f x-c)*pdf p b R t x) = window p b R t f - c := by
    simp_rw [sub_mul]
    rw [integral_sub (window_pdf hp hc b R t).1 (window_pdf hp continuous_const b R t).1,
        (window_pdf hp hc b R t).2,(window_pdf hp continuous_const b R t).2,window_one p b ht]
  have hs := integral_mono (window_pdf hp (hc.sub (continuous_const (y:=c))) A L q).1
    (window_pdf hp (hc.sub continuous_const) a ℓ Q).1 h
  change (∫ x, (f x-c)*pdf p A L q x) ≤ (∫ x, (f x-c)*pdf p a ℓ Q x) at hs
  rwa [he A L q hL,he a ℓ Q hℓ,sub_le_sub_iff_right] at hs
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentEndpoint 9ee7585fb10d5891800a301a246741d859bb801fb536a95768d5288796b5f629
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

open Outer

theorem secant (hf : Branch f a b) (hl : ∀ x ∈ Ioo a b, 0.021 ≤ deriv f x)
    (hx : a ≤ x) (hy : y ≤ b) (h : x ≤ y) :
    0.021*(y-x) ≤ f y-f x ∧ f y-f x ≤ 0.042*(y-x) := by
  refine ⟨?_,(hf.difference hx hy h).2⟩
  rcases h.eq_or_lt with rfl|hh
  · simp
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) hh
    (hf.continuous.mono (Icc_subset_Icc hx hy))
    (fun z hz => (hf.derivs z (Ioo_subset_Ioo hx hy hz)).1.hasDerivAt)
  have h3 := hl t (Ioo_subset_Ioo hx hy ht)
  rwa [he,le_div_iff₀ (sub_pos.mpr hh)] at h3

def lossCredit (f : ℝ → ℝ) (θ c : ℝ) := 0.08*∫ x in θ..c, f x-f θ

theorem oriented_integral (hc : ContinuousOn f (Icc a b)) (hi : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x)
    (ht : θ ∈ Icc a b) (hr : c ∈ Icc a b) :
    (∫ x in θ..c, g x) = f c - f θ := by
  have he (x y : ℝ) (hx : a ≤ x) (hy : y ≤ b) (hxy : x ≤ y) :
      (∫ t in x..y, g t) = f y - f x := by
    have hs := Icc_subset_Icc hx hy
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy (hc.mono hs)
      (fun t ht => hd t (Ioo_subset_Ioo hx hy ht))
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hxy]; exact hi.mono hs))
  rcases le_total θ c with h|h
  · exact he _ _ ht.1 hr.2 h
  rw [intervalIntegral.integral_symm,he _ _ hr.1 ht.2 h,neg_sub]

theorem endpoint (ht : Remote.Policy p T h) (hk : p.k^2=0.04) (hf : Branch f a b)
    (ho : ∀ x ∈ Icc a b, Opt (p.k^2) (R h) x (f x))
    (hθ : θ ∈ Icc a b) (hc : c ∈ Icc a b) :
    Outer.minimum (p.k^2) (R h) c = 0.04*(c-f θ)^2 + R h (f θ)-lossCredit f θ c := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.adm.sig.aemeasurable).mpr inferInstance
  have hh : Continuous h := by rw [ht.fit];exact post_cont _
  have hr := R_cont hh (show 0 ≤ 2*p.σ by linarith [p.hs]) ht.recv
  let G := fun x => row (p.k^2) (R h) x (f θ) - Outer.minimum (p.k^2) (R h) x
  have hG : ContinuousOn G (Icc a b) := by
    have h1 : ContinuousOn (Outer.minimum (p.k^2) (R h)) (Icc a b) := by
      apply ContinuousOn.congr (f:=fun x => row (p.k^2) (R h) x (f x))
      · have hi := hf.continuous
        unfold row
        fun_prop
      exact fun x hx => minimum_achieved (ho x hx)
    exact ContinuousOn.sub (by unfold row; fun_prop) h1
  have hD (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt G (0.08*(f x-f θ)) x := by
    let U := fun y => if y ∈ Icc a b then f y else T y
    have hu (y : ℝ) : Opt (p.k^2) (R h) y (U y) := by
      unfold U
      split
      · exact ho y (by assumption)
      exact ht.opt _
    have he : U =ᶠ[𝓝 x] f := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using if_pos (Ioo_subset_Icc_self hy)
    have hs := minimum_derivative hu (((hf.derivs _ hx).1.continuousAt).congr he.symm)
    rw [he.eq_of_nhds] at hs
    refine HasDerivAt.congr_deriv ((((((hasDerivAt_id' x).const_sub (f θ)).pow 2).const_mul (p.k^2)).add_const
      (R h (f θ))).sub hs) (Eq.symm ?_)
    rw [hk]
    ring
  have he := oriented_integral (g:=fun x => 0.08*(f x-f θ)) hG
    (continuousOn_const.mul (hf.continuous.sub continuousOn_const)) hD hθ hc
  rw [intervalIntegral.integral_const_mul] at he
  unfold G at he
  rw [minimum_achieved (ho θ hθ),sub_self,sub_zero,row] at he
  rw [hk] at he ⊢
  unfold lossCredit
  linarith only [he]
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentProfile d50a72ad0113eb9f05bc41c114fd9056c2d0caf91e619d1c16ae50de1dec92e5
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

open Outer

theorem profile_integral (p : Parameters) (h : a < b) (hf : Branch f a b)
    (h1 : ∀ x ∈ Icc a b, A+B*x ≤ f x)
    (h2 : ∀ x ∈ Icc a b, f x ≤ D+G*x) :
    intervalMean p f a b ∈ Icc (A+B*intervalMean p id a b) (D+G*intervalMean p id a b) := by
  have hi : IntegrableOn (fun x : ℝ => x) (Ioc a b) p.source :=
    continuous_id'.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hh (x y : ℝ) :
      IntegrableOn (fun t => x+y*t) (Ioc a b) p.source :=
    (integrable_const _).add (hi.const_mul _)
  have he (x y : ℝ) : intervalMean p (fun t => x+y*t) a b = x+y*intervalMean p id a b := by
    rw [intervalMean,integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,
      setIntegral_const,smul_eq_mul,mul_comm (p.source.real _),add_div,mul_div_cancel_right₀ _
        (interval_mass_pos p h).ne',mul_div_assoc]
    rfl
  rw [← he A B,← he D G]
  exact ⟨div_le_div_of_nonneg_right (setIntegral_mono_on (hh A B) (hf.integrable p) measurableSet_Ioc
    (fun x hx => h1 x (Ioc_subset_Icc_self hx))) measureReal_nonneg,
    div_le_div_of_nonneg_right (setIntegral_mono_on (hf.integrable p) (hh D G) measurableSet_Ioc
    (fun x hx => h2 x (Ioc_subset_Icc_self hx))) measureReal_nonneg⟩

theorem constant_profile (p : Parameters) (h : a < b) (hf : Branch f a b)
    (hx : x ∈ Icc a b) :
    f x ∈ Icc (intervalMean p f a b-0.042*(intervalMean p id a b-a))
      (intervalMean p f a b+0.042*(b-intervalMean p id a b)) := by
  have h0 := profile_integral (A:=f b-0.042*b) (B:=0.042)
    (D:=f a-0.042*a) (G:=0.042) p h hf
    (fun y hy => by linarith only [(hf.difference hy.1 le_rfl hy.2).2])
    (fun y hy => by linarith only [(hf.difference le_rfl hy.2 hy.1).2])
  constructor
  · linarith only [h0.2,(hf.difference le_rfl hx.2 hx.1).1]
  linarith only [h0.1,(hf.difference hx.1 le_rfl hx.2).1]

theorem residual_lipschitz (hf : Branch f a b) (hl : ∀ x ∈ Ioo a b, 0.021 ≤ deriv f x)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x-0.0315*x-(f y-0.0315*y)| ≤ 0.0105*|x-y| := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_le]
    obtain ⟨h1,h2⟩ := secant hf hl hy.1 hx.2 h
    constructor <;> linarith only [h1,h2]
  rw [abs_of_nonpos (sub_nonpos.mpr h),abs_le]
  obtain ⟨h1,h2⟩ := secant hf hl hx.1 hy.2 h
  constructor <;> linarith only [h1,h2]

theorem chord (hy : y ∈ Icc a b) (ht : t ∈ Icc 0 1) (hx : x = (1-t)*a+t*b) :
    |x-y| ≤ (1-t)*(y-a)+t*(b-y) := by
  apply abs_le.mpr
  constructor
  · linarith only [hx,mul_nonneg ht.1 (sub_nonneg.mpr hy.2)]
  linarith only [hx,mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hy.1)]

theorem profile (p : Parameters) (h : a < b) (hf : Branch f a b)
    (hl : ∀ x ∈ Ioo a b, 0.021 ≤ deriv f x) (hx : x ∈ Icc a b) :
    |f x-intervalMean p f a b-0.0315*(x-intervalMean p id a b)| ≤
      0.0105*max (intervalMean p id a b-a) (b-intervalMean p id a b) := by
  let t := (x-a)/(b-a)
  have ht : t ∈ Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr h.le),
    (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right hx.2 _)⟩
  have he : x=(1-t)*a+t*b := by unfold t;field_simp [(sub_pos.mpr h).ne'];ring
  have h1 (y : ℝ) (hy : y ∈ Icc a b) :=
    abs_le.mp ((residual_lipschitz hf hl hx hy).trans (mul_le_mul_of_nonneg_left (chord hy ht he)
      (by norm_num : (0:ℝ) ≤ 0.0105)))
  let C := 0.0105*(-(1-t)*a+t*b)
  let E := 0.0105*(1-t-t)
  have h2 := profile_integral (A:=f x-0.0315*x-C) (B:=0.0315-E)
    (D:=f x-0.0315*x+C) (G:=0.0315+E) p h hf
    (fun y hy => by unfold C E; linarith only [(h1 y hy).2])
    (fun y hy => by unfold C E; linarith only [(h1 y hy).1])
  have h3 (u : ℝ) : C+E*u ≤ 0.0105*max (u-a) (b-u) := by
    unfold C E
    linarith only [mul_le_mul_of_nonneg_left (le_max_left (u-a) (b-u)) (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left (le_max_right (u-a) (b-u)) ht.1]
  rw [abs_le]
  constructor <;> linarith only [h2.1,h2.2,h3 (intervalMean p id a b)]
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentMoments e48019768f39fd9134a8addf9a8fb70a94aa269f23500845fda27eb4c3731ce4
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

open Outer Outer.Debit
def meanX (p : Parameters) (a b : ℝ) := intervalMean p id a b

theorem raw_int (p : Parameters) : Integrable (fun x : ℝ => x) p.source :=
  (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mpr p.source_moment.1 |>.integrable
    (by norm_num)

theorem mean_eq (p : Parameters) (h : a < b) : meanX p a b = a+Source.mean p a b := by
  rw [meanX,intervalMean,Source.mean,integral_sub (raw_int p).integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul,Source.mass,mul_comm (p.source.real _),sub_div,
    mul_div_cancel_right₀ _ (interval_mass_pos p h).ne',add_sub_cancel]
  rfl

theorem mean_inside (hp : p.σ=5) (h : a < b) : meanX p a b ∈ Ioo a b := by
  rw [mean_eq p h,centre_density p h]
  exact centre_in (continuous_dens hp) (fun _ => gaussianPDFReal_pos _ _ _ p.Vpos) h

theorem mean_formula (hp : p.σ=5) (h : a < b) :
    meanX p a b = 25*(dens p a-dens p b)/(Geo.tail p a-Geo.tail p b) := by
  rw [← Geo.span p h.le,meanX,intervalMean,mul_sub,← Geo.revenue hp,← Geo.revenue hp]
  congr 1
  rw [eq_sub_iff_add_eq]
  change (∫ x in Ioc a b, x ∂p.source)+(∫ x in Ioi b, x ∂p.source) = _
  rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (raw_int p).integrableOn (raw_int p).integrableOn,Ioc_union_Ioi_eq_Ioi h.le]

theorem variance_formula (hp : p.σ=5) (h : a < b) :
    Source.variance p a b = 25+25*(a*dens p a-b*dens p b)/(Geo.tail p a-Geo.tail p b)-
      meanX p a b ^ 2 := by
  have hv := Source.relation hp h
  have hm := mean_formula hp h
  rw [← Geo.span p h.le] at hm ⊢
  rw [mean_eq p h] at hm ⊢
  rw [Source.variance_formula p h]
  unfold Source.mass at hv
  have hn : 25*(a*dens p a-b*dens p b)/p.source.real (Ioc a b) =
      a*(25*(dens p a-dens p b)/p.source.real (Ioc a b)) -
      25*(b-a)*dens p b/p.source.real (Ioc a b) := by ring
  rw [hn,← hm]
  linarith only [hv]

theorem mean_at_end (p : Parameters) (h : a < b) :
    window p b (b-a) 0 id = meanX p a b-b := by
  rw [window,zone,sub_sub_cancel,add_zero,ProbabilityTheory.cond,integral_smul_measure,
    ENNReal.toReal_inv,smul_eq_mul,← measureReal_def,← div_eq_inv_mul]
  simp only [id_eq]
  rw [integral_sub (raw_int p).integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul,mul_comm (p.source.real _),sub_div,
    mul_div_cancel_right₀ _ (interval_mass_pos p h).ne']
  rfl

theorem mean_moves (hp : p.σ=5) (hab : a < b) (hst : s < t) (h1 : b ≤ t)
    (h2 : b-a ≤ t-s) : b-meanX p a b ≤ t-meanX p s t := by
  have hw := stochastic hp h1 h2 (le_refl 0) (by linarith) (by linarith)
    monotone_id continuous_id
  rw [mean_at_end p hst,mean_at_end p hab] at hw
  linarith only [hw]

theorem mass_sums (p : Parameters) (hx : x ∈ Icc a b) :
    Source.mass p a x + Source.mass p x b=Source.mass p a b := by
  rw [Source.mass,Source.mass,Source.mass,Geo.span p hx.1,Geo.span p hx.2,
    Geo.span p (hx.1.trans hx.2)]
  ring

theorem residual_life (hp : p.σ=5) (hx : x ∈ Icc a b) :
    (x-meanX p a b)*Source.mass p a b ≤ (b-meanX p a b)*Source.mass p a x := by
  rcases hx.1.eq_or_lt with rfl|ha
  · rcases hx.2.eq_or_lt with he|he
    · rw [he]
    have h0 : Source.mass p a a=0 := by simp [Source.mass]
    rw [h0,mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (mean_inside hp he).1.le)
      (Source.pos p he).le
  have hab := ha.trans_le hx.2
  have h1 := mean_moves hp ha hab hx.2 (sub_le_sub_right hx.2 _)
  have h2 := mul_le_mul_of_nonneg_right h1 (Source.pos p ha).le
  have h3 : meanX p a b * Source.mass p a b ≥
      meanX p a x * Source.mass p a x + x*Source.mass p x b := by
    have hu := setIntegral_mono_on (integrable_const x) (raw_int p).integrableOn
      (μ:=p.source) (s:=Ioc x b) measurableSet_Ioc (fun _ hz => hz.1.le)
    rw [setIntegral_const,smul_eq_mul,mul_comm] at hu
    unfold meanX intervalMean Source.mass
    rw [div_mul_cancel₀ _ (interval_mass_pos p hab).ne',div_mul_cancel₀ _ (interval_mass_pos p ha).ne']
    simp only [id_eq]
    rw [← Ioc_union_Ioc_eq_Ioc ha.le hx.2,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc (raw_int p).integrableOn (raw_int p).integrableOn]
    exact add_le_add le_rfl hu
  linarith only [h2,h3,congrArg (fun v => x*v) (mass_sums p hx)]
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentSuffix 4ec6e65c9e1e4e73b4cf2fca2a66ccd171f9f908e2bf0edd04984fd29a7241ce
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

open Outer Outer.Debit

def extension (p : Parameters) (T : ℝ → ℝ) (a m : ℝ) :=
  (∫ x, T x-m ∂ProbabilityTheory.cond p.source (Ioi a))
def averageForce (p : Parameters) (T : ℝ → ℝ) (a : ℝ) :=
  (∫ x, T x-x ∂ProbabilityTheory.cond p.source (Ioi a))
def nextRatio (p : Parameters) (a b : ℝ) := Geo.tail p b/Geo.tail p a

theorem integrable_policy (ht : Remote.Policy p T h) : Integrable T p.source :=
  ((memLp_two_iff_integrable_sq ht.adm.sig.aestronglyMeasurable).mpr
    (signal_moment p.source_moment.1 ht.adm).1).integrable (by norm_num)

theorem excess_upper (hp : p.σ=5) (ha : 0 < a) : excess p a ≤ 25/a := by
  rw [← excess_exact hp,Geo.conditional_formula]
  exact (Source.limits hp ha).2.1

theorem excess_int (hp : p.σ=5) (a : ℝ) :
    (∫ x in Ioi a, x-a ∂p.source)=excess p a*Geo.tail p a := by
  rw [← excess_exact hp,Geo.conditional_formula,div_mul_cancel₀ _ (Geo.tpos p a).ne']

theorem extension_int (p : Parameters) (T : ℝ → ℝ) (a m : ℝ) :
    (∫ x in Ioi a, T x-m ∂p.source)=extension p T a m*Geo.tail p a := by
  rw [extension,Geo.conditional_formula,div_mul_cancel₀ _ (Geo.tpos p a).ne']

theorem extension_shift (hi : Integrable T p.source) (a m n : ℝ) :
    extension p T a m = n-m+extension p T a n := by
  rw [extension,extension,Geo.conditional_formula,Geo.conditional_formula,
    integral_sub hi.integrableOn (integrable_const _),
    integral_sub hi.integrableOn (integrable_const _),
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
    show p.source.real (Ioi a)=Geo.tail p a by rfl]
  have hn := Geo.tpos p a
  field_simp
  ring

theorem extension_split (hi : Integrable T p.source) (hab : a < b) (m : ℝ) :
    extension p T a m = intervalMean p T a b-m+
      nextRatio p a b*extension p T b (intervalMean p T a b) := by
  let u := intervalMean p T a b
  have hi' : Integrable (fun x => T x-u) p.source := hi.sub (integrable_const _)
  have he : (∫ x in Ioc a b, T x-u ∂p.source)=0 := by
    rw [integral_sub hi.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul,mul_comm]
    unfold u intervalMean
    rw [div_mul_cancel₀ _ (interval_mass_pos _ hab).ne',sub_self]
  have hh : (∫ x in Ioi a, T x-u ∂p.source) = (∫ x in Ioi b, T x-u ∂p.source) := by
    rw [← Ioc_union_Ioi_eq_Ioi hab.le, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi hi'.integrableOn hi'.integrableOn,he,zero_add]
  rw [extension_shift hi a m u]
  congr 1
  rw [extension,Geo.conditional_formula,hh,extension_int,nextRatio]
  unfold u
  ring

theorem force_offset (hp : p.σ=5) (hi : Integrable T p.source) (a : ℝ) :
    averageForce p T a = extension p T a a - excess p a := by
  rw [averageForce,extension,← excess_exact hp,Geo.conditional_formula,Geo.conditional_formula,
    Geo.conditional_formula,integral_sub hi.integrableOn (raw_int p).integrableOn,
    integral_sub hi.integrableOn (integrable_const _),
    integral_sub (raw_int p).integrableOn (integrable_const _)]
  ring

theorem source_formula (hp : p.σ=5) (ht : Remote.Policy p T h) (hab : a < b) :
    averageForce p T a = intervalMean p T a b-a-excess p a+
      nextRatio p a b*extension p T b (intervalMean p T a b) := by
  have hi := integrable_policy ht
  rw [force_offset hp hi,extension_split hi hab a]
  ring
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentStein c50f17662323920bb8b87c23d164ebd75ff8e447113d3b6a91ef88cd0d7f7566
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

open Local.Low Local.Scatter Observe

def residual (μ : Measure ℝ) (v z : ℝ) := sc μ (v+z)
def residualD (μ : Measure ℝ) (v z : ℝ) := deriv (post μ) (v+z)-1
def tiltForce (μ : Measure ℝ) (v y : ℝ) :=
  (v-y)*(deriv (post μ) y-1+(sc μ y)^2)-sc μ y*((v-y)^2-1)

theorem residual_deriv (μ : Measure ℝ) [IsProbabilityMeasure μ] (v z : ℝ) :
    HasDerivAt (residual μ v) (residualD μ v z) z := by
  refine HasDerivAt.congr_deriv ((sc_D μ (v+z)).comp z ((hasDerivAt_id' z).const_add v)) (Eq.symm ?_)
  rw [mul_one]
  rfl

theorem residual_nice (hi : Integrable (fun u => u^2) μ) (v : ℝ) :
    Nice (residual μ v) ∧ Nice (residualD μ v) := by
  have hp := (post_cont μ).measurable
  have hd := measurable_deriv (post μ)
  let b := Real.sqrt (∫ u, u^2 ∂μ)
  have h1 := ((nice_const v).add nice_id).abs.add (nice_const b)
  have hs (y : ℝ) := score_cap (μ:=μ) (B:=b) ⟨hi,le_rfl⟩ y
  refine ⟨h1.le (by unfold residual sc;fun_prop) (fun z => (hs (v+z)).1),?_⟩
  refine (h1.sq.add (nice_const 1)).le (by unfold residualD;fun_prop) ?_
  intro z
  apply abs_le.mpr
  unfold residualD
  constructor <;> linarith only [(hs (v+z)).2.1,(hs (v+z)).2.2,sq_nonneg (|v+z|+b)]

theorem stein_R (hi : Integrable (fun u => u^2) μ) (v : ℝ) :
    R (post μ) v = 1+∫ z, Observe.L μ (v+z) ∂noise := by
  obtain ⟨hs,hd⟩ := residual_nice hi v
  have hf := avg_flux hs hd (residual_deriv μ v)
  have hr : Avg (fun z => (v-post μ (v+z))^2) (R (post μ) v) :=
    ⟨R_integrable (post_cont μ) (Real.sqrt_nonneg _) (post_growth hi) v,rfl⟩
  have hh : Avg (fun z => Observe.L μ (v+z)) (R (post μ) v - 1) := by
    refine ((hr.minus avg_base.rec_power).plus (hf.scale 2)).congr (fun z => ?_) (by norm_num)
    unfold Observe.L Stability.scoreL fluxD residual residualD sc
    ring
  linarith only [hh.2]

theorem avg_shifted (hc : Continuous f) (hb : 0 ≤ B) (hg : ∀ y, |f y| ≤ 2*|y|+B) (v : ℝ) :
    Avg (fun z => 2*(v-f (v+z))+z*(v-f (v+z))^2) (deriv (R f) v) := by
  let g := fun y => 2*(v-f y)+(y-v)*(v-f y)^2
  have hm : Measurable g := by unfold g;fun_prop
  have he (y : ℝ) : g y*gaussianPDFReal v 1 y=unitFactor*riskD f v y := by
    rw [normalize,show Wits.Gaussian.W y v=Wits.Gaussian.W v y by
      unfold Wits.Gaussian.W;rw [sub_sq_comm]]
    unfold g riskD;ring
  have hi : Avg (fun z => g (v+z)) (deriv (R f) v) := by
    rw [Avg,Transfer.shift_iff v hm,Transfer.shift v hm,(risk_derivative hc hb hg v).deriv]
    simp_rw [he]
    rw [integral_const_mul]
    refine ⟨Integrable.const_mul ?_ _,rfl⟩
    apply (riskMaj_int B v).mono' (by apply Continuous.aestronglyMeasurable
                                      unfold riskD Wits.Gaussian.W;fun_prop)
    exact .of_forall fun y => riskD_bound hb hg (by simp)
  exact hi.congr (fun z => by unfold g;ring) rfl

theorem avg_zflux (hi : Integrable (fun u => u^2) μ) (v : ℝ) :
    Avg (fun z => z*residualD μ v z-(z^2-1)*residual μ v z) 0 := by
  obtain ⟨hs,hd⟩ := residual_nice hi v
  have hh (x : ℝ) : HasDerivAt (fun z => z*residual μ v z)
      (residual μ v x+x*residualD μ v x) x := by
    convert (hasDerivAt_id' x).mul (residual_deriv μ v x) using 1
    ring
  exact (avg_flux (nice_id.mul hs) (hs.add (nice_id.mul hd)) hh).congr
    (fun z => by unfold fluxD;ring) rfl

theorem avg_force (hi : Integrable (fun u => u^2) μ) (v : ℝ) :
    Avg (fun z => tiltForce μ v (v+z)) (-deriv (R (post μ)) v) ∧
    Avg (fun z => -z*Observe.L μ (v+z)) (-deriv (R (post μ)) v) := by
  have ha := avg_shifted (post_cont μ) (Real.sqrt_nonneg _) (post_growth hi) v
  have hb := avg_one.rec_power.minus (avg_one.scale 2)
  have hd := avg_zflux hi v
  have hh := hb.minus ha
  constructor
  · refine (hh.minus hd).congr (fun z => ?_) (by norm_num)
    unfold residual residualD tiltForce sc
    ring
  refine (hh.minus (hd.scale 2)).congr (fun z => ?_) (by norm_num)
  unfold residual residualD Observe.L Stability.scoreL sc
  ring
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentPolynomials ea43360c83c58efb829a18bf96c8961aba486c44c6c075790562f6920b5f8aa2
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

open Local.Scatter Observe

def poly (x y : ℝ) := (x+y)*(x*y-1)
def overlap (μ : Measure ℝ) (u v y : ℝ) :=
  gaussianPDFReal u 1 y*gaussianPDFReal v 1 y/density μ y
def interaction (μ : Measure ℝ) (u v y : ℝ) := overlap μ u v y * poly (y-u) (v-y)
def energy (μ : Measure ℝ) (u v : ℝ) := ∫ y, interaction μ u v y
def panel (z : ℝ) := 4+4*z^4

theorem poly_hermite (x y : ℝ) :
    poly x y = x*(y^2-1)+(x^2-1)*y := by unfold poly;ring

theorem panel_pos (t : ℝ) : 0 ≤ panel t := by unfold panel;positivity

theorem poly_bound (x y : ℝ) : |poly x y| ≤ panel x + panel y := by
  rw [poly_hermite,abs_le]
  unfold panel
  constructor
  · linarith only [sq_nonneg (x+y^2-1),sq_nonneg (x^2-1+y),sq_nonneg (x^2-1),sq_nonneg (y^2-1),
      sq_nonneg x,sq_nonneg y]
  linarith only [sq_nonneg (x-(y^2-1)),sq_nonneg (x^2-1-y),sq_nonneg (x^2-1),sq_nonneg (y^2-1),
    sq_nonneg x,sq_nonneg y]

theorem overlap_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (u v y : ℝ) :
    0 ≤ overlap μ u v y :=
  div_nonneg (mul_nonneg (gaussianPDFReal_nonneg ..) (gaussianPDFReal_nonneg ..))
    (density_pos _ _).le

theorem interaction_flip (μ : Measure ℝ) (u v y : ℝ) :
    interaction μ v u y= -interaction μ u v y := by unfold interaction overlap poly;ring

theorem energy_flip (μ : Measure ℝ) (u v : ℝ) : energy μ v u= -energy μ u v := by
  rw [energy,energy,← integral_neg]
  exact integral_congr_ae (.of_forall (interaction_flip μ u v))

theorem interaction_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (u v y : ℝ) :
    |interaction μ u v y| ≤ (panel (y-u)+panel (y-v))*overlap μ u v y := by
  rw [interaction,abs_mul,abs_of_nonneg (overlap_pos _ _ _ _),mul_comm]
  refine mul_le_mul_of_nonneg_right ((poly_bound _ _).trans_eq ?_) (overlap_pos _ _ _ _)
  unfold panel; ring

theorem gaussian_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    Integrable (fun u => gaussianPDFReal u 1 y) μ := by
  simp_rw [normalize]
  exact (Zint _ _).const_mul _

theorem interaction_average (μ : Measure ℝ) [IsProbabilityMeasure μ] (v y : ℝ) :
    Integrable (fun u => interaction μ u v y) μ ∧
    (∫ u, interaction μ u v y ∂μ) = tiltForce μ v y*gaussianPDFReal v 1 y := by
  let F := fun u => ((u-y)^2-1)*Wits.Gaussian.W y u
  let G := fun u => (u-y)*Wits.Gaussian.W y u
  let c := unitFactor*gaussianPDFReal v 1 y/density μ y
  have hF : Integrable F μ := by
    unfold F
    simp_rw [sub_mul,one_mul]
    exact (loss_int _ _ _).sub (Zint _ _)
  have hG : Integrable G μ := by
    unfold G
    simp_rw [sub_mul]
    exact (Mint _ _).sub ((Zint _ _).const_mul _)
  have he (u : ℝ) : interaction μ u v y =
      c*((v-y)*F u-((v-y)^2-1)*G u) := by
    rw [interaction,overlap,normalize u]
    unfold c F G poly
    ring
  have hf : (∫ u, F u ∂μ) = (deriv (post μ) y-1+(sc μ y)^2)*Z μ y := by
    unfold F
    simp_rw [sub_mul,one_mul]
    rw [integral_sub (loss_int _ _ _) (Zint _ _),← loss,← Z,← post_mismatch]
    unfold sc;ring
  have hg : (∫ u, G u ∂μ) = sc μ y*Z μ y := by
    unfold G
    simp_rw [sub_mul]
    rw [integral_sub (Mint _ _) ((Zint _ _).const_mul _),integral_const_mul,← Wits.Gaussian.M,← Z,
      sc,post,sub_mul,div_mul_cancel₀ _ (Zpos μ y).ne']
  simp_rw [he]
  refine ⟨((hF.const_mul _).sub (hG.const_mul _)).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub (hF.const_mul _) (hG.const_mul _),integral_const_mul,
    integral_const_mul,hf,hg]
  have hz := Zpos μ y
  have hu := norm_pos
  unfold c tiltForce
  rw [density_eq]
  field_simp
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentAbsolute 726799d8931e18d75110753730fd79cd703bc1367169a389436427cfb0dd92cd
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

open Local.Low V11.RMS TableBound

theorem left_mirror_power (n : ℕ) (hn : n ≠ 0) :
    Avg (fun z => |z|^n) (2*(∫ z in Ici 0, z^n ∂noise)) := by
  let F := (Ici (0:ℝ)).indicator (fun z => z^n)
  have hi : Integrable F noise := (noise_int n).indicator measurableSet_Ici
  have hm : Measurable F := Measurable.indicator (by fun_prop) measurableSet_Ici
  have hh : Avg (duo F) (2*(∫ z, F z ∂noise)) := duo_int hm hi
  refine hh.congr (fun z => ?_) (by unfold F;rw [integral_indicator measurableSet_Ici])
  unfold duo F
  rcases lt_trichotomy z 0 with h|h|h
  · simp [not_le.mpr h,abs_of_neg h,neg_nonneg.mpr h.le]
  · simp [h,hn]
  simp [h.le,abs_of_pos h,not_le.mpr h]

theorem odd_power :
    Avg (fun z => |z|) (2*unitFactor) ∧ Avg (fun z => |z|^3) (4*unitFactor) := by
  have he : bell 0=unitFactor := by norm_num [bell_eq,Quad.shape]
  constructor
  · simpa only [pow_one, moment_tail,he] using left_mirror_power 1 (by decide)
  refine (left_mirror_power 3 (by decide)).congr (fun _ => rfl) ?_
  rw [tail_three,he]
  ring

def shapeFar (B z : ℝ) := (B+2*|Real.sqrt 2*z|)^3

theorem far_average (B : ℝ) :
    Avg (shapeFar B) (B^3+12*Real.sqrt 2*unitFactor*B^2+24*B+64*Real.sqrt 2*unitFactor) := by
  have h2 : Avg (fun z => z^2) 1 := unit_second
  have ha := (avg_const (B^3)).plus (odd_power.1.scale (6*Real.sqrt 2*B^2))
  have hb := (h2.scale (24*B)).plus (odd_power.2.scale (16*Real.sqrt 2))
  refine (ha.plus hb).congr (fun z => ?_) (by ring)
  rw [shapeFar,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  have he : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  linear_combination
    -(12*B*|z|^2+8*Real.sqrt 2*|z|^3)*he-24*B*sq_abs z

theorem far_constants :
    Real.sqrt 2/0.16 ≤ 8.84 ∧
    12*Real.sqrt 2*unitFactor=12/Real.sqrt π ∧
    64*Real.sqrt 2*unitFactor=64/Real.sqrt π ∧
    12*Real.sqrt 2*unitFactor ≤ 7 ∧ 64*Real.sqrt 2*unitFactor ≤ 37 := by
  have hs : Real.sqrt 2 ≤ 1.4144 := (Real.sqrt_le_iff).mpr (by norm_num)
  have hu : Real.sqrt 2*unitFactor ≤ 1.4144*0.39895 :=
    mul_le_mul hs GridBound.unit_upper norm_pos.le (by norm_num)
  have he : Real.sqrt 2*unitFactor=1/Real.sqrt π := by
    rw [unitFactor,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
  exact ⟨by rw [div_le_iff₀ (by norm_num)];linarith only [hs],by rw [mul_assoc,he];ring,
    by rw [mul_assoc,he];ring,by linarith only [hu],by linarith only [hu]⟩
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentTrapezoid 2854e6384bb36085ad50aeff95c6e6b5b5a93b4780b35d4cb94d2e7c146ac6fa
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

open TableBound Local.Low V13.Discrete

theorem strip_angle (hx : |x| ≤ 1.31) : 0.25 < Real.cos x := by
  have he := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at he
  have ha : 0.94637 ≤ Real.cos (x/4) := by
    linarith only [he,Real.one_sub_sq_div_two_le_cos (x:=x/4)]
  have hb : 0.7912 ≤ Real.cos (x/2) := by
    rw [show x/2=2*(x/4) by ring,Real.cos_two_mul]
    linarith only [pow_le_pow_left₀ (by norm_num) ha 2]
  rw [← show 2*(x/2)=x by ring,Real.cos_two_mul]
  linarith only [pow_le_pow_left₀ (by norm_num) hb 2]

def relativePhase (m u : ℝ) (z : ℂ) :=
  -(↑(u-m):ℂ)^2/2+↑(u-m)*(z-m)
def relativeKernel (m u : ℝ) (z : ℂ) := Complex.exp (relativePhase m u z)

theorem relative_split (m u : ℝ) (z : ℂ) :
    Complex.exp (-(z-u)^2/2)=Complex.exp (-(z-m)^2/2)*relativeKernel m u z := by
  rw [relativeKernel,relativePhase,←Complex.exp_add,Complex.ofReal_sub]
  congr 1;ring

theorem relative_sector {z : ℂ} (hu : |u-m| ≤ 13.1/2) (hz : |z.im| ≤ 0.2) :
    0.25*‖relativeKernel m u z‖ ≤ (relativeKernel m u z).re := by
  have he : (relativePhase m u z).im=(u-m)*z.im := by
    simp [relativePhase,pow_two,Complex.div_im]
  have hp : |(relativePhase m u z).im| ≤ 1.31 := by
    rw [he,abs_mul]
    exact (mul_le_mul hu hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [relativeKernel,Complex.norm_exp,Complex.exp_re,mul_comm]
  exact mul_le_mul_of_nonneg_left (strip_angle hp).le (Real.exp_pos _).le

theorem sector_denom {ρ : Measure ℝ} {z : ℂ}
    (hs : ∀ᵐ u ∂ρ, |u-m| ≤ 13.1/2) (hz : |z.im| ≤ 0.2)
    (hi : Integrable (fun u => relativeKernel m u z) ρ) :
    0.25*(∫ u, ‖Complex.exp (-(z-u)^2/2)‖ ∂ρ) ≤ ‖∫ u : ℝ, Complex.exp (-(z-u)^2/2) ∂ρ‖ := by
  have hh : 0.25*(∫ u, ‖relativeKernel m u z‖ ∂ρ) ≤ ‖∫ u, relativeKernel m u z ∂ρ‖ := by
    refine le_trans (b:=(∫ u, relativeKernel m u z ∂ρ).re) ?_
      ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have e : (∫ u, (relativeKernel m u z).re ∂ρ) = (∫ u, relativeKernel m u z ∂ρ).re := integral_re hi
    rw [← e,← integral_const_mul]
    apply integral_mono_ae (hi.norm.const_mul _) hi.re
    filter_upwards [hs] with u hu using relative_sector hu hz
  have he (u : ℝ) := congrArg norm (relative_split m u z)
  simp only [norm_mul] at he
  rw [integral_congr_ae (.of_forall he),
    integral_congr_ae (.of_forall (fun u => relative_split m u z)),integral_const_mul,
    integral_const_mul,norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)

theorem edge_upper (x : ℝ) : (16+2*|x|)^3 ≤ 18^3*(1+x^4) := by
  rcases le_total |x| 1 with hx|hx
  · refine le_trans (b:=(18:ℝ)^3) (pow_le_pow_left₀ (by positivity) (by linarith) _) ?_
    exact le_mul_of_one_le_right (by norm_num) (by linarith only [show 0 ≤ x^4 by positivity])
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ 16+2*|x|) (by linarith : 16+2*|x| ≤ 18*|x|) 3
  rw [mul_pow] at ht
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have he := pow_le_pow_right₀ hx (show 3 ≤ 4 by decide)
  rw [show |x|^4=x^4 by rw [show 4=2*2 by rfl,pow_mul,sq_abs,pow_mul]] at he
  linarith only [he]

theorem edge_magnitude :
    4*exp 0.02/0.08*(∫ x, (16+2*|x|)^3 ∂noise) < 10^13 := by
  have hh : Avg (fun z => z^4) 3 := by
    have hh := avg_base.rec_power.rec_power
    norm_num at hh
    exact hh
  have hj := ((avg_const 1).plus hh).scale (18^3)
  have hu := integral_mono_of_nonneg (f:=fun x : ℝ => (16+2*|x|)^3)
    (.of_forall fun _ => by positivity) hj.1 (.of_forall edge_upper)
  rw [hj.2] at hu
  have he : exp 0.02 ≤ 3 := by
    linarith only [Real.exp_one_lt_d9,Real.exp_le_exp.mpr (show (0.02:ℝ) ≤ 1 by norm_num)]
  refine lt_of_le_of_lt (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by norm_num)) (by norm_num)) hu
    (integral_nonneg fun _ => by positivity) (by norm_num)) ?_
  norm_num

theorem exp_lower_nat (n : ℕ) (hx : (n:ℝ) ≤ x) : (2.7:ℝ)^n ≤ exp x := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (show 2.7 ≤ exp 1 by linarith only [Real.exp_one_gt_d9]) n
  rw [←Real.exp_nat_mul,mul_one] at he
  exact he.trans (Real.exp_le_exp.mpr hx)

theorem infinite_trapezoid {F : ℂ → ℂ} (h : Band F 5 (10^13) D)
    (he : ∀ x : ℝ, F x = (f x:ℂ)) :
    |mesh 50 f - ∫ x, f x| < 10^(-12:ℤ) := by
  have hu := exp_lower_nat 62 (show ((62:ℕ):ℝ) ≤ 20*π by
    norm_num;linarith only [Real.pi_gt_d20])
  have hd : 0 < exp (20*π)-1 := by linarith only [hu]
  have hh := mesh_bound h he
  rw [show (10:ℝ)*5=50 by norm_num] at hh
  refine lt_of_le_of_lt hh ?_
  rw [div_lt_iff₀ hd]
  norm_num at hu ⊢
  linarith only [hu]

theorem distant_mesh :
    (7*10^6)/0.08*(∫ z in Ici 13.46, (16+2*|z|)^3 ∂noise) < 10^(-21:ℤ) := by
  have hh : (∫ z in Ici 13.46, (16+2*|z|)^3 ∂noise) ≤
      ∫ z in Ici 13.46, 64*z^3 ∂noise := by
    apply integral_mono_of_nonneg (.of_forall fun _ => by positivity)
      ((noise_int 3).integrableOn.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz
    change 13.46 ≤ z at hz
    rw [abs_of_nonneg (by linarith : 0 ≤ z)]
    exact (pow_le_pow_left₀ (by linarith) (by linarith : 16+2*z ≤ 4*z) 3).trans_eq (by ring)
  rw [integral_const_mul,V11.RMS.tail_three,bell_eq,Quad.shape,Real.exp_neg] at hh
  have he := exp_lower_nat 90 (show ((90:ℕ):ℝ) ≤ 13.46^2/2 by norm_num)
  have hp : 0 < exp (13.46^2/2) := Real.exp_pos _
  have ht : unitFactor*(exp (13.46^2/2))⁻¹ ≤ 0.39895*(2.7^90)⁻¹ :=
    mul_le_mul GridBound.unit_upper (inv_anti₀ (by positivity) he)
      (inv_nonneg.mpr hp.le) (by norm_num)
  norm_num at ht hh ⊢
  linarith only [ht,hh]
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentCutTail 4291ab57d402bede765b90e5ed37e0083d6aa7ab30ed02811013fdec2c760f1e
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

open V11.Swap Local.Low TableBound

theorem fourth_small :
    (∫ z, high 9.5 z ∂noise) < 10^(-15:ℤ) := by
  refine lt_of_le_of_lt (fourth_tail (by norm_num : (0:ℝ)<9.5)) ?_
  rw [bell_eq,Quad.shape,Real.exp_neg]
  have he := exp_lower_nat 45 (show ((45:ℕ):ℝ) ≤ 9.5^2/2 by norm_num)
  have hh := mul_le_mul GridBound.unit_upper (inv_anti₀ (by positivity) he)
    (inv_nonneg.mpr (Real.exp_pos _).le) (by norm_num)
  norm_num at hh ⊢
  linarith only [hh]

theorem lower_debit_point (hz : 10 ≤ z) :
    2*(2*z+14)*(z+(z^2/2)*(z+3)) ≤ 8*high 9.5 z := by
  have hp : 0 < z := by linarith
  rw [V11.Swap.high,indicator_of_mem (show z ∈ outside 9.5 from
    lt_of_lt_of_le (by linarith : (9.5:ℝ)<z) (le_abs_self _))]
  have hh : z+z^2/2*(z+3) ≤ z^3 := by
    have ht : 0 ≤ z^2*(z-10) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hz)
    nlinarith only [ht,hz,mul_nonneg hp.le (sub_nonneg.mpr hz)]
  refine le_trans (mul_le_mul (by linarith : 2*(2*z+14) ≤ 8*z) hh
    (by positivity) (by positivity)) ?_
  exact le_of_eq (by ring)

theorem lower_debit_tail :
    (∫ z in Ici 10, 2*(2*z+14)*(z+(z^2/2)*(z+3)) ∂noise) < 10^(-12:ℤ) := by
  rw [←integral_indicator measurableSet_Ici]
  refine lt_of_le_of_lt (integral_mono_of_nonneg ?_ ((high_int 9.5).const_mul 8) ?_) ?_
  · filter_upwards with z
    refine indicator_nonneg (fun t ht => ?_) z
    have hp : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ)<10) ht
    positivity
  · filter_upwards with z
    by_cases hz : z ∈ Ici (10:ℝ)
    · rw [indicator_of_mem hz]
      exact lower_debit_point hz
    rw [indicator_of_notMem hz]
    exact mul_nonneg (by norm_num) (high_nn _ _)
  rw [integral_const_mul]
  norm_num at *
  linarith only [fourth_small]

theorem high_tilt (θ : ℝ) :
    Avg (fun z => high 9.5 (z-θ)*likelihood θ z) (∫ z, high 9.5 z ∂noise) := by
  apply Avg.tilt ((high_meas _).comp (measurable_id.fun_sub measurable_const))
  simpa only [Function.comp_apply,id_eq,add_sub_cancel_left] using
    (show Avg (high 9.5) (∫ z, high 9.5 z ∂noise) from ⟨high_int _,rfl⟩)

theorem displaced_fourth (ht : |θ| ≤ 0.5) (hz : 10 < |z|) :
    10^5*(1+|z|)^4 ≤ 2*10^5*high 9.5 (z-θ) := by
  have hh := abs_add_le (z-θ) θ
  rw [sub_add_cancel] at hh
  have hi : 9.5 < |z-θ| := by linarith only [ht,hz,hh]
  rw [V11.Swap.high,indicator_of_mem (show z-θ ∈ outside 9.5 from hi)]
  have ha := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|z|)
    (by linarith only [hz,ht,hh] : 1+|z| ≤ 1.16*|z-θ|) 4
  rw [mul_pow,Even.pow_abs (by decide : Even 4)] at ha
  linarith only [ha,show 0 ≤ (z-θ)^4 by positivity]

theorem upper_debit_tail (ht : |θ| ≤ 0.5) :
    (∫ z in outside 10, 10^5*(1+|z|)^4*(1+likelihood θ z) ∂noise) < 10^(-9:ℤ) := by
  have hh : Avg (high 9.5) (∫ z, high 9.5 z ∂noise) := ⟨high_int _,rfl⟩
  have hj := (hh.plus (high_tilt θ)).scale (2*10^5)
  rw [←integral_indicator (show MeasurableSet (outside 10) from
    measurableSet_lt measurable_const measurable_id.abs)]
  refine lt_of_le_of_lt (integral_mono_of_nonneg
    (.of_forall (indicator_nonneg (fun _ _ => by unfold likelihood;positivity))) hj.1 ?_) ?_
  · filter_upwards with z
    by_cases hz : z ∈ outside 10
    · rw [indicator_of_mem hz,mul_add,mul_one,mul_add]
      exact add_le_add (by simpa using displaced_fourth (by norm_num : |(0:ℝ)| ≤ 0.5) hz)
        ((mul_le_mul_of_nonneg_right (displaced_fourth ht hz) (Real.exp_pos _).le).trans_eq
          (by unfold likelihood;ring))
    rw [indicator_of_notMem hz]
    exact mul_nonneg (by norm_num) (add_nonneg (high_nn _ _)
      (mul_nonneg (high_nn _ _) (Real.exp_pos _).le))
  rw [hj.2]
  linarith only [fourth_small]
end Wits.Gaussian.V14.Adjacent

end
end

-- V14NewFeesBase 17f0b7822bce15ae0d7be015459da4992d4622f5912c6f8213b7660f656d4fb5
section
/- Isolated analytic component of the upper curvature proof.
   It is in the namespace Fees, so that the six scalar estimates do not import
   the geometric continuation tables. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees
open Parameters Transfer Central Local Local.Low 

set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {T h f : ℝ → ℝ}
variable {x y t s r a b ℓ q c : ℝ}


/-- Six parameter sets in the upper-curvature estimate. The final
coordinate is the negative exponent of the mass lower bound. -/
inductive UpperRow : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop
| first : UpperRow 2.8 0.36 0.135 0.24 0.11 11
| second : UpperRow 3.5 0.39 0.098 0.24 0.11 11
| third : UpperRow 4 0.41 0.075 0.24 0.11 11
| fourth : UpperRow 4.78 0.443 0.065 0.24 0.11 11
| fifth : UpperRow 4.8 0.498 0.029 0.22 0.075 40
| sixth : UpperRow 5.85 0.498 0.004 0.22 0.075 40

variable {D B m V H k : ℝ}

theorem UpperRow.bounds (h : UpperRow D B m V H k) :
    0 < D ∧ 0 < B ∧ B ≤ 0.498 ∧ 0 < m ∧ m < 1 ∧ 0 < V ∧ 0 < H ∧ 0 < k := by
  cases h <;> norm_num

def odds (m : ℝ) : ℝ := m/(1-m)

/-- Pointwise envelopes for the upper correction. No policy, measure or
    covariance enters the definition. -/
structure BandBound (f g : ℝ → ℝ) (B m H k : ℝ) : Prop where
  branch : ∀ z, f z ∈ Icc 0 B
  left : ∀ z ≤ 0, f z ≤ H
  tall : ∀ z, -(g z-f z) ≤ max (B-z) 0 + Real.sqrt ((|z|+B)^2+2*k)
  trace : ∀ z ≥ -1.9, -(g z-f z) ≤
    2.3*(1+B/4.2)*(1+odds m)*Real.exp (-4.2*(z+1.9)+H*max (B/2-z) 0)
  right : ∀ z c, 0 ≤ c →
    (∀ u ≥ 4.6, odds m*max (u-c) 0*Real.exp (u*z-u^2/2) ≤ c*Adjacent.foot B z) →
      g z-f z ≤ c

/-- Scalar integral tests, independent of the underlying strategy. -/
def SixIntegrals : Prop :=
  ∀ {D B m V H k θ} (f g : ℝ → ℝ), UpperRow D B m V H k →
    θ ∈ Icc 0 B → BandBound f g B m H k →
    ∃ η β : ℝ, 0 ≤ η ∧ 0 ≤ β ∧
      1+0.08*η*D+β*V+
        (∫ z, Adjacent.diff θ η β z (f z) (g z-f z) ∂noise) < 979/525

end Wits.Gaussian.V14.Adjacent.OneSided.Fees

end

/- V14SlopeTruncate -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees
open Parameters Transfer Central Local Local.Low 

set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {T h f : ℝ → ℝ}
variable {x y t s r a b ℓ q c : ℝ}

open V11.Swap
open Real (exp)
variable {g : ℝ → ℝ} {D B m V H k θ η z : ℝ}

theorem BandBound.linear (hd : UpperRow D B m V H k) (h : BandBound f g B m H k) (z : ℝ) :
    |g z - f z| ≤ 2*|z|+14 := by
  have hb : 0 ≤ B := hd.bounds.2.1.le
  have hb' : B ≤ 1 := by linarith only [hd.bounds.2.2.1]
  have hk : k ≤ 40 := by cases hd <;> norm_num
  have ht : 0 ≤ 2*|z|+14 := by positivity
  rw [abs_le]
  constructor
  · have hh : Real.sqrt ((|z|+B)^2+2*k) ≤ |z|+10 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      have h₁ : (|z|+B)^2 ≤ (|z|+1)^2 :=
        pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hb') 2
      linarith only [h₁,hk,abs_nonneg z]
    have hm : max (B-z) 0 ≤ 1+|z| := max_le
      (by linarith only [hb',neg_le_abs z]) (by positivity)
    linarith only [hh,hm,h.tall z]
  refine h.right z _ ht ?_
  intro u hu
  rcases le_or_gt u (2*|z|+14) with he|he
  · rw [max_eq_right (sub_nonpos.mpr he),mul_zero,zero_mul]
    exact mul_nonneg ht (Real.exp_pos _).le
  have hm : odds m ≤ 1 := by cases hd <;> norm_num [odds]
  have h₁ : max (u-(2*|z|+14)) 0 ≤ exp u := by
    rw [max_eq_left (sub_nonneg.mpr he.le)]
    linarith only [Real.add_one_le_exp u,ht]
  have h₂ : u+ (u*z-u^2/2) ≤ min 0 (B*(z-B/2)) := by
    have h₃ : u+(u*z-u^2/2) ≤ -u := by
      linarith only [mul_le_mul_of_nonneg_left
        (show 2*z+4 ≤ u by linarith only [le_abs_self z,he]) (by linarith only [hu] : 0 ≤ u)]
    refine h₃.trans (le_min (by linarith only [hu]) ?_)
    linarith only [mul_le_mul_of_nonneg_left (neg_le_abs z) hb,
      mul_le_mul_of_nonneg_right hb' (abs_nonneg z),mul_le_mul_of_nonneg_right hb' hb,
      hb',he,abs_nonneg z]
  have h₃ := mul_le_mul hm h₁ (le_max_right _ _) zero_le_one
  rw [one_mul] at h₃
  refine (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add]
  exact (Real.exp_le_exp.mpr h₂).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith only [abs_nonneg z]))

theorem outside_bound {F : ℝ → ℝ} (hi : Integrable F noise) (ht : |θ| ≤ 0.5)
    (h : ∀ z, |F z| ≤ 10^5*(1+|z|)^4*(1+likelihood θ z)) :
    (∫ z in outside 10, F z ∂noise) < 10^(-9:ℤ) := by
  have hh : Avg (high 9.5) (∫ z, high 9.5 z ∂noise) := ⟨high_int _,rfl⟩
  have hj := (hh.plus (high_tilt θ)).scale (2*10^5)
  have hs : MeasurableSet (outside 10) := measurableSet_lt measurable_const measurable_id.abs
  rw [←integral_indicator hs]
  refine lt_of_le_of_lt (integral_mono (hi.indicator hs) hj.1 ?_) ?_
  · intro z
    by_cases hz : z ∈ outside 10
    · rw [indicator_of_mem hz]
      refine ((le_abs_self _).trans (h z)).trans ?_
      dsimp only
      rw [mul_add,mul_one,mul_add]
      exact add_le_add (by simpa using displaced_fourth (by norm_num : |(0:ℝ)| ≤ 0.5) hz)
        ((mul_le_mul_of_nonneg_right (displaced_fourth ht hz) (Real.exp_pos _).le).trans_eq
          (by unfold Local.Low.likelihood;ring))
    rw [indicator_of_notMem hz]
    exact mul_nonneg (by norm_num) (add_nonneg (high_nn _ _)
      (mul_nonneg (high_nn _ _) (Real.exp_pos _).le))
  rw [hj.2]
  norm_num at *
  linarith only [fourth_small]

def CompactSix : Prop :=
  ∀ {D B m V H k θ} (f g : ℝ → ℝ), UpperRow D B m V H k →
    θ ∈ Icc 0 B → BandBound f g B m H k →
    ∃ η ∈ Icc (0:ℝ) 1.5,
      1+0.08*η*D+
        (∫ z in Icc (-10) 10, Adjacent.diff θ η 0 z (f z) (g z-f z) ∂noise) +
          10^(-9:ℤ) < 979/525

theorem compact_sufficient (hc : CompactSix) : SixIntegrals := by
  intro D B m V H k θ f g hd ht he
  obtain ⟨η,hη,hh⟩ := hc f g hd ht he
  let F := fun z => Adjacent.diff θ η 0 z (f z) (g z-f z)
  have hu : |θ| ≤ 0.5 := by
    rw [abs_of_nonneg ht.1]
    linarith only [ht.2,hd.bounds.2.2.1]
  have hj : |η| ≤ 2 := by rw [abs_of_nonneg hη.1];linarith only [hη.2]
  refine ⟨η,0,hη.1,le_rfl,?_⟩
  change 1+0.08*η*D+0*V+(∫ z, F z ∂noise) < 979/525
  by_cases hi : Integrable F noise
  · have ho := outside_bound hi hu (fun z =>
      diff_abs hu hj (by norm_num : |(0:ℝ)| ≤ 3) (show |f z| ≤ 1 by
        rw [abs_of_nonneg (he.branch z).1]
        linarith only [(he.branch z).2,hd.bounds.2.2.1]) (he.linear hd z))
    have hd' : outside 10 = (Icc (-10:ℝ) 10)ᶜ := by
      ext z
      simp only [outside,mem_setOf_eq,mem_compl_iff,mem_Icc,←abs_le,not_le]
    rw [hd'] at ho
    rw [←integral_add_compl (s:=Icc (-10) 10) measurableSet_Icc hi]
    change 1+0.08*η*D+(∫ z in Icc (-10) 10, F z ∂noise)+10^(-9:ℤ) < 979/525 at hh
    rw [zero_mul,add_zero,←add_assoc]
    exact (add_lt_add_of_le_of_lt le_rfl ho).trans hh
  rw [integral_undef hi,zero_mul,add_zero,add_zero,mul_assoc]
  have hD : D ≤ 5.85 := by cases hd <;> norm_num
  exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul hη.2 hD hd.bounds.1.le (by norm_num)) (by norm_num))) (by norm_num)

end Wits.Gaussian.V14.Adjacent.OneSided.Fees

end

/- V14SlopeTangent -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees
open Parameters Transfer Central Local Local.Low 

set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {T h f : ℝ → ℝ}
variable {x y t s r a b ℓ q c : ℝ}

open Real (exp)
variable {D B m V H k A j d z u M : ℝ}

/-- At a right-hand grid endpoint z one rational tangent q suffices
    to dominate the complete exterior u ≥ 4.6. -/
theorem tangent (hu : 4.6 ≤ u) (hc : c ≤ q)
    (hq : (q-c)*(q-z) = 1 ∨ q = 4.6 ∧ 1 ≤ (q-c)*(q-z)) :
    max (u-c) 0 * exp (u*z-u^2/2) ≤ (q-c)*exp (q*z-q^2/2) := by
  have h₁ : u-c ≤ (q-c)*(1+(q-z)*(u-q)) := by
    rcases hq with he|⟨rfl,hg⟩
    · linarith only [congrArg (fun t => t*(u-q)) he]
    linarith only [mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hu)]
  have h₂ : max (u-c) 0 ≤ (q-c)*exp ((q-z)*(u-q)) := by
    refine max_le (h₁.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hc)))
      (mul_nonneg (sub_nonneg.mpr hc) (Real.exp_pos _).le)
    rw [add_comm]
    exact Real.add_one_le_exp _
  refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [sq_nonneg (u-q)]))
    (sub_nonneg.mpr hc)

theorem down_cell (hu : 4.6 ≤ u) (hB : B ≤ 0.498) (hy : y ≤ z) :
    exp (u*y-u^2/2)/Adjacent.foot B y ≤ exp (u*z-u^2/2)/Adjacent.foot B z := by
  rw [Adjacent.foot,Adjacent.foot,←Real.exp_sub,←Real.exp_sub,Real.exp_le_exp]
  have h₁ := mul_nonneg (show 0 ≤ u-B by linarith only [hu,hB]) (sub_nonneg.mpr hy)
  have h₂ := mul_nonneg (show 0 ≤ u by linarith only [hu]) (sub_nonneg.mpr hy)
  rcases le_total 0 (B*(y-B/2)) with he|he
  · rw [min_eq_left he]
    linarith only [h₂,min_le_left (0:ℝ) (B*(z-B/2))]
  rw [min_eq_right he]
  linarith only [h₁,min_le_right (0:ℝ) (B*(z-B/2))]

theorem BandBound.ceiling {g : ℝ → ℝ} (h : BandBound f g B m H k)
    (hd : UpperRow D B m V H k) (hy : y ≤ z) (hc : 0 ≤ c) (hq : c ≤ q)
    (he : (q-c)*(q-z) = 1 ∨ q = 4.6 ∧ 1 ≤ (q-c)*(q-z))
    (hr : odds m*((q-c)*exp (q*z-q^2/2)) ≤ c*Adjacent.foot B z) : g y-f y ≤ c := by
  have hm : 0 ≤ odds m := div_nonneg hd.bounds.2.2.2.1.le (sub_nonneg.mpr hd.bounds.2.2.2.2.1.le)
  have hp (x : ℝ) : 0 < Adjacent.foot B x := Real.exp_pos _
  refine h.right y c hc ?_
  intro v hv
  rw [←div_le_iff₀ (hp _),mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (down_cell hv hd.bounds.2.2.1 hy)
    (mul_nonneg hm (le_max_right _ 0))).trans ?_
  rw [←mul_div_assoc,div_le_iff₀ (hp _),mul_assoc]
  exact (mul_le_mul_of_nonneg_left (tangent hv hq he) hm).trans hr
end Wits.Gaussian.V14.Adjacent.OneSided.Fees

end

/- V14SlopeParam -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees
open Parameters Transfer Central Local Local.Low 

set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {T h f : ℝ → ℝ}
variable {x y t s r a b ℓ q c : ℝ}

open Real (exp)
variable {C D E F A B J K Y U θ η z u v : ℝ}

def tilt (t z : ℝ) := t*z-t^2/2

theorem tilt_band (ht : θ ∈ Icc t u) (hn : 0 ≤ θ) (hz : z ∈ Icc ℓ r) :
    min (tilt t ℓ) (tilt u ℓ) ≤ tilt θ z ∧
    tilt θ z ≤ max (tilt t r) (tilt u r)+(u-t)^2/8 := by
  have ha : tilt θ ℓ ≤ tilt θ z := sub_le_sub (mul_le_mul_of_nonneg_left hz.1 hn) le_rfl
  have hb : tilt θ z ≤ tilt θ r := sub_le_sub (mul_le_mul_of_nonneg_left hz.2 hn) le_rfl
  refine ⟨le_trans ?_ ha,hb.trans ?_⟩
  · unfold tilt
    rcases le_total (2*ℓ) (u+t) with h|h
    · exact le_trans (min_le_right _ _) (by
        linarith only [mul_nonneg (sub_nonneg.mpr ht.2)
          (show 0 ≤ u+θ-2*ℓ by linarith only [h,ht.1])])
    exact le_trans (min_le_left _ _) (by
      linarith only [mul_nonneg (sub_nonneg.mpr ht.1)
        (show 0 ≤ 2*ℓ-t-θ by linarith only [h,ht.2])])
  unfold tilt
  rcases le_total (2*r) (u+t) with h|h
  · refine le_trans ?_ (add_le_add (le_max_left _ _) le_rfl)
    linarith only [sq_nonneg (2*θ-u-t),mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ht.1)]
  refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
  linarith only [sq_nonneg (2*θ-u-t),mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ht.2)]

theorem kernel_band (ht : θ ∈ Icc t u) (hz : z ∈ Icc ℓ r)
    (hl : C ≤ ((max (ℓ-u) 0)^2 + (min (r-t) 0)^2-1)/2)
    (hr : (max ((ℓ-u)^2) ((r-t)^2)-1)/2 ≤ D) :
    ((z-θ)^2-1)/2 ∈ Icc C D := by
  have ha := sub_le_sub hz.1 ht.2
  have hb := sub_le_sub hz.2 ht.1
  rcases le_total 0 (z-θ) with hh|hh
  · rw [min_eq_right (hh.trans hb)] at hl
    have h₁ := pow_le_pow_left₀ (le_max_right (ℓ-u) _) (max_le ha hh) 2
    have h₂ := (pow_le_pow_left₀ hh hb 2).trans (le_max_right ((ℓ-u)^2) _)
    constructor <;> linarith only [hl,h₁,h₂,hr]
  rw [max_eq_right (ha.trans hh)] at hl
  have h₁ := pow_le_pow_left₀ (neg_nonneg.mpr (min_le_right (r-t) 0))
    (neg_le_neg (le_min hb hh)) 2
  have h₂ := pow_le_pow_left₀ (neg_nonneg.mpr hh) (neg_le_neg ha) 2
  rw [neg_sq,neg_sq] at h₁ h₂
  constructor <;> linarith only [hl,h₁,h₂,hr,le_max_left ((ℓ-u)^2) ((r-t)^2)]

theorem scalar_ends (ht : θ ∈ Icc t u) (x : ℝ) :
    min (x*t) (x*u) ≤ x*θ ∧ x*θ ≤ max (x*t) (x*u) := by
  rcases le_total 0 x with hx|hx
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left ht.1 hx),
      (mul_le_mul_of_nonneg_left ht.2 hx).trans (le_max_right _ _)⟩
  exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left ht.2 hx),
    (mul_le_mul_of_nonpos_left ht.1 hx).trans (le_max_left _ _)⟩

structure ParamBox (t u ℓ r η C D E F A B Y U K J : ℝ) : Prop where
  c₀ : C ≤ ((max (ℓ-u) 0)^2 + (min (r-t) 0)^2-1)/2
  c₁ : (max ((ℓ-u)^2) ((r-t)^2)-1)/2 ≤ D
  e₀ : E ≤ exp (min (tilt t ℓ) (tilt u ℓ))
  e₁ : exp (max (tilt t r) (tilt u r)+(u-t)^2/8) ≤ F
  a₀ : A ≤ min (C*E) (C*F)+η*ℓ
  a₁ : max (D*E) (D*F)+η*r ≤ B
  y₀ : Y ≤ ℓ-u+min (C*t) (C*u)
  y₁ : r-t+max (D*t) (D*u) ≤ U
  j₀ : K ≤ 2*min (Y*E) (Y*F)+2*η
  j₁ : 2*max (U*E) (U*F)+2*η ≤ J

theorem ParamBox.coeff (h : ParamBox t u ℓ r η C D E F A B Y U K J)
    (ht : θ ∈ Icc t u) (hn : 0 ≤ θ) (hz : z ∈ Icc ℓ r) (he : 0 ≤ η) :
    weight θ η 0 z ∈ Icc A B ∧ cross θ η z ∈ Icc K J := by
  obtain ⟨hl,hr⟩ := tilt_band ht hn hz
  have hx : likelihood θ z ∈ Icc E F := ⟨h.e₀.trans (Real.exp_le_exp.mpr hl),
    (Real.exp_le_exp.mpr hr).trans h.e₁⟩
  have hp : 0 ≤ likelihood θ z := (Real.exp_pos _).le
  obtain ⟨h₀,h₁⟩ := kernel_band ht hz h.c₀ h.c₁
  have h₂ : Y ≤ z-θ+θ*((z-θ)^2-1)/2 := by
    linarith only [h.y₀,(scalar_ends ht C).1,mul_le_mul_of_nonneg_left h₀ hn,ht.2,hz.1]
  have h₃ : z-θ+θ*((z-θ)^2-1)/2 ≤ U := by
    linarith only [h.y₁,(scalar_ends ht D).2,mul_le_mul_of_nonneg_left h₁ hn,ht.1,hz.2]
  unfold weight cross
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [h.a₀,(scalar_ends hx C).1,mul_le_mul_of_nonneg_left h₀ hp,
      mul_le_mul_of_nonneg_left hz.1 he]
  · linarith only [h.a₁,(scalar_ends hx D).2,mul_le_mul_of_nonneg_left h₁ hp,
      mul_le_mul_of_nonneg_left hz.2 he]
  · linarith only [h.j₀,(scalar_ends hx Y).1,mul_le_mul_of_nonneg_left h₂ hp]
  linarith only [h.j₁,(scalar_ends hx U).2,mul_le_mul_of_nonneg_left h₃ hp]
end Wits.Gaussian.V14.Adjacent.OneSided.Fees

end

/- V14SlopeVertex -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees
open Parameters Transfer Central Local Local.Low 

set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {T h f : ℝ → ℝ}
variable {x y t s r a b ℓ q c : ℝ}

variable {A K X Q u Z U J Y B D H θ δ η z : ℝ}

/-- Endpoint and vertex certificate for a one-sided quadratic. -/
def Vertex (A K X Q : ℝ) : Prop :=
  0 ≤ Q ∧ A*X^2+K*X ≤ Q ∧
  (0 ≤ A ∨ K ≤ 0 ∨ 0 ≤ 2*A*X+K ∨ K^2 ≤ -4*A*Q)

theorem Vertex.sound (h : Vertex A K X Q) (hu : u ∈ Icc 0 X) :
    A*u^2+K*u ≤ Q := by
  rcases le_or_gt 0 A with ha|ha
  · have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 ha) hu.1
    rcases le_total (A*X+K) 0 with hk|hk
    · linarith only [h.1,hh,mul_nonpos_of_nonpos_of_nonneg hk hu.1]
    linarith only [h.2.1,hh,mul_le_mul_of_nonneg_left hu.2 hk]
  rcases h.2.2 with hh|hk|hs|hv
  · exact (not_lt_of_ge hh ha).elim
  · linarith only [h.1,mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg u),
      mul_nonpos_of_nonpos_of_nonneg hk hu.1]
  · have h₀ : 0 ≤ A*(X+u)+K := by
      linarith only [hs,mul_le_mul_of_nonpos_left hu.2 ha.le]
    linarith only [h.2.1,mul_nonneg (sub_nonneg.mpr hu.2) h₀]
  apply le_of_mul_le_mul_left _ (neg_pos.mpr ha)
  linarith only [hv,sq_nonneg (2*A*u+K)]

theorem Vertex.enlarged (h : Vertex A K X Q) (ha : Z ≤ A) (hk : J ≤ K)
    (hu : u ∈ Icc 0 X) :
    Z*u^2+J*u ≤ Q :=
  (add_le_add (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hk hu.1)).trans (h.sound hu)

theorem signed_price (hw : weight θ η 0 z ∈ Icc A B) (hj : cross θ η z ∈ Icc K J)
    (hh : H ∈ Icc 0 X) (hd : δ ∈ Icc (-Y) U)
    (hn : Vertex B (J-2*min A 0*X) Y Q)
    (hp : Vertex B (2*max B 0*X-K) U Q) :
    Adjacent.diff θ η 0 z H δ ≤ Q := by
  unfold Adjacent.diff
  rcases le_total δ 0 with h|h
  · have h₁ : min A 0*X ≤ weight θ η 0 z*H :=
      (mul_le_mul_of_nonpos_left hh.2 (min_le_right _ _)).trans
        (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hw.1) hh.1)
    have h₂ := hn.enlarged hw.2
      (show cross θ η z-2*weight θ η 0 z*H ≤ J-2*min A 0*X by linarith only [h₁,hj.2])
      (show -δ ∈ Icc 0 Y from ⟨neg_nonneg.mpr h,by linarith only [hd.1]⟩)
    linarith only [h₂]
  have h₁ := mul_le_mul (hw.2.trans (le_max_left B 0)) hh.2 hh.1 (le_max_right B 0)
  exact hp.enlarged hw.2 (by linarith only [h₁,hj.1]) ⟨h,hd.2⟩
end Wits.Gaussian.V14.Adjacent.OneSided.Fees

end

/- V14SlopeEnvelope -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees
open Parameters Transfer Central Local Local.Low 

set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {T h f : ℝ → ℝ}
variable {x y t s r a b ℓ q c : ℝ}

open Real (exp)
open TableBound
variable {g : ℝ → ℝ} {D B m V H k z X L U P : ℝ}

structure EnvelopeBox (B m H k ℓ r X L U P : ℝ) : Prop where
  order : ℓ ≤ r
  normal : 0.398944*exp (-min (ℓ^2) (r^2)/2) ≤ P
  sign : r ≤ 0 ∨ 0 ≤ ℓ
  mid : B ≤ X ∨ r ≤ 0 ∧ H ≤ X
  down : max (B-ℓ) 0 + Real.sqrt ((max |ℓ| |r|+B)^2+2*k) ≤ L ∨
    -1.9 ≤ ℓ ∧ 2.3*(1+B/4.2)*(1+odds m)*exp (-4.2*(ℓ+1.9)+H*max (B/2-ℓ) 0) ≤ L
  up : ∃ c q, 0 ≤ c ∧ c ≤ U ∧ c ≤ q ∧
    ((q-c)*(q-r) = 1 ∨ q = 4.6 ∧ 1 ≤ (q-c)*(q-r)) ∧
    odds m*((q-c)*exp (q*r-q^2/2)) ≤ c*Adjacent.foot B r

theorem EnvelopeBox.values (h : EnvelopeBox B m H k ℓ r X L U P)
    (hd : UpperRow D B m V H k) (hb : BandBound f g B m H k) (hz : z ∈ Icc ℓ r) :
    f z ∈ Icc 0 X ∧ g z-f z ∈ Icc (-L) U := by
  have hp : 0 < B := hd.bounds.2.1
  have hH : 0 < H := hd.bounds.2.2.2.2.2.2.1
  have hm : 0 ≤ odds m := div_nonneg hd.bounds.2.2.2.1.le (sub_nonneg.mpr hd.bounds.2.2.2.2.1.le)
  refine ⟨⟨(hb.branch z).1,?_⟩,?_,?_⟩
  · rcases h.mid with h₀|h₀
    · exact (hb.branch z).2.trans h₀
    exact (hb.left z (hz.2.trans h₀.1)).trans h₀.2
  · apply neg_le.mp
    rcases h.down with h₀|h₀
    · have ha : |z| ≤ max |ℓ| |r| := abs_le.mpr ⟨by
        linarith only [hz.1,neg_le_abs ℓ,le_max_left |ℓ| |r|],hz.2.trans ((le_abs_self r).trans
        (le_max_right _ _))⟩
      exact (hb.tall z).trans ((add_le_add
        (max_le_max (sub_le_sub_left hz.1 _) le_rfl)
        (Real.sqrt_le_sqrt (add_le_add
          (pow_le_pow_left₀ (by positivity) (add_le_add ha le_rfl) 2) le_rfl))).trans h₀)
    refine (hb.trace z (h₀.1.trans hz.1)).trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (by positivity)).trans h₀.2)
    exact add_le_add (by linarith only [hz.1]) (mul_le_mul_of_nonneg_left
      (max_le_max (sub_le_sub_left hz.1 _) le_rfl) hH.le)
  obtain ⟨c,q,hc,hU,hq,he,hr⟩ := h.up
  exact (hb.ceiling hd hz.2 hc hq he hr).trans hU

theorem normal_density : unitFactor ≤ 0.398944 := by
  have h := TableBound.normal_box.2
  norm_num [TableBound.prec,TableBound.cHigh] at h
  linarith only [h]

theorem EnvelopeBox.measure (h : EnvelopeBox B m H k ℓ r X L U P) :
    noise.real (Ioc ℓ r) ≤ (r-ℓ)*P := by
  have he : noise.real (Ioc ℓ r) = ∫ z in Ioc ℓ r, bell z := by
    have hh : noise.real (Ioc ℓ r) = ∫ _ in Ioc ℓ r, (1:ℝ) ∂noise := by
      rw [setIntegral_const,smul_eq_mul,mul_one]
    rw [hh,←integral_indicator measurableSet_Ioc,noise,integral_gaussianReal_eq_integral_smul one_ne_zero,
      ←integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ Ioc ℓ r <;> simp [hz,bell]
  have hm : ∀ z ∈ Ioc ℓ r, bell z ≤ P := by
    intro z hz
    have hh : min (ℓ^2) (r^2) ≤ z^2 := by
      rcases h.sign with ha|ha
      · have hv := pow_le_pow_left₀ (neg_nonneg.mpr ha) (neg_le_neg hz.2) 2
        rw [neg_sq,neg_sq] at hv
        exact (min_le_right _ _).trans hv
      exact (min_le_left _ _).trans (pow_le_pow_left₀ ha hz.1.le 2)
    rw [bell_eq,Quad.shape]
    exact (mul_le_mul normal_density (Real.exp_le_exp.mpr (by linarith only [hh]))
      (Real.exp_pos _).le (by norm_num)).trans h.normal
  have hv := setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
    (show IntegrableOn (fun _ : ℝ => P) (Ioc ℓ r) volume from
      (continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self) measurableSet_Ioc hm
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le h.order] at hv
  exact he.trans_le hv
end Wits.Gaussian.V14.Adjacent.OneSided.Fees

end

/- V14SlopeBoxes -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees
open Parameters Transfer Central Local Local.Low 

set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {T h f : ℝ → ℝ}
variable {x y t s r a b ℓ q c : ℝ}

variable {g : ℝ → ℝ} {D B m V H k z u v θ η : ℝ}

/-- A sum can be formed in any binary-tree order. Each leaf stores
    three independent sets of elementary checks. -/
inductive Report (B m H k t u η : ℝ) : ℝ → ℝ → ℝ → Prop
| cell {l r X L U P C D E F A A' Y Y' K J Q W : ℝ}
    (env : EnvelopeBox B m H k l r X L U P)
    (box : ParamBox t u l r η C D E F A A' Y Y' K J)
    (neg : Vertex A' (J-2*min A 0*X) L Q)
    (pos : Vertex A' (2*max A' 0*X-K) U Q)
    (pay : ((r-l)*P)*Q ≤ W) :
    Report B m H k t u η l r W
| merge {l a r s b w : ℝ} (hl : l ≤ a) (hr : a ≤ r)
    (left : Report B m H k t u η l a s) (right : Report B m H k t u η a r b)
    (sum : s+b ≤ w) : Report B m H k t u η l r w

def priceAt (θ η : ℝ) (f g : ℝ → ℝ) (z : ℝ) :=
  Adjacent.diff θ η 0 z (f z) (g z-f z)

theorem Report.price {l r w : ℝ} (h : Report B m H k t u η l r w)
    (hd : UpperRow D B m V H k) (hb : BandBound f g B m H k)
    (ht : θ ∈ Icc t u) (hn : 0 ≤ θ) (he : 0 ≤ η)
    (hi : IntegrableOn (priceAt θ η f g) (Ioc l r) noise) :
    (∫ z in Ioc l r, priceAt θ η f g z ∂noise) ≤ w := by
  induction h with
  | @cell l r X L U P C D E F A A' Y Y' K J Q W env box neg pos pay =>
    have hh : ∀ z ∈ Ioc l r, priceAt θ η f g z ≤ Q := by
      intro z hz
      have hz' := Ioc_subset_Icc_self hz
      obtain ⟨h₁,h₂⟩ := env.values hd hb hz'
      obtain ⟨h₃,h₄⟩ := box.coeff ht hn hz' he
      exact signed_price h₃ h₄ h₁ h₂ neg pos
    have hm := setIntegral_mono_on hi (integrable_const Q) measurableSet_Ioc hh
    rw [setIntegral_const,smul_eq_mul] at hm
    exact hm.trans ((mul_le_mul_of_nonneg_right env.measure neg.1).trans pay)
  | @merge l a r s b w hl hr _ _ hp hs hb' =>
    have h₁ := hi.mono_set (Ioc_subset_Ioc (le_refl l) hr)
    have h₂ := hi.mono_set (Ioc_subset_Ioc hl (le_refl r))
    rw [←Ioc_union_Ioc_eq_Ioc hl hr,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc h₁ h₂]
    exact (add_le_add (hs h₁) (hb' h₂)).trans hp

def BoundedRows : Prop :=
  ∀ {D B m V H k θ}, UpperRow D B m V H k → θ ∈ Icc 0 B →
    ∃ t u η w, θ ∈ Icc t u ∧ η ∈ Icc 0 1.5 ∧ Report B m H k t u η (-10) 10 w ∧
      1+0.08*η*D+w+10^(-9:ℤ) < 979/525

theorem boxes_compact (h : BoundedRows) : CompactSix := by
  intro D B m V H k θ f g hd ht he
  obtain ⟨t,u,η,w,ht',hη,hr,hw⟩ := h hd ht
  letI : NullSingletonClass noise := ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton y)⟩
  refine ⟨η,hη,?_⟩
  change 1+0.08*η*D+(∫ z in Icc (-10) 10, priceAt θ η f g z ∂noise)+10^(-9:ℤ) < 979/525
  rw [integral_Icc_eq_integral_Ioc]
  by_cases hi : IntegrableOn (priceAt θ η f g) (Ioc (-10) 10) noise
  · exact lt_of_le_of_lt (add_le_add (add_le_add le_rfl
      (hr.price hd he ht' ht.1 hη.1 hi)) le_rfl) hw
  rw [integral_undef hi,add_zero,mul_assoc]
  have hD : D ≤ 5.85 := by cases hd <;> norm_num
  exact lt_of_le_of_lt (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul hη.2 hD hd.bounds.1.le (by norm_num)) (by norm_num))) le_rfl) (by norm_num)

end Wits.Gaussian.V14.Adjacent.OneSided.Fees

end

end

-- V14NewFeesGrid a8b226b436c9d4f5b70d76b8689ddf8c62a6ddf17140af45d6081234285f3627
section

/- V14SlopeExp -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees
open Parameters Transfer Central Local Local.Low 

set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {T h f : ℝ → ℝ}
variable {x y t s r a b ℓ q c : ℝ}

namespace Fixed
open Real (exp)

/-- Natural lower exponential with downward rounding after each square. -/
def scale : ℕ := 10^18
def repeats : ℕ := 22

def raise (n : ℕ) : ℕ → ℕ
| 0 => n
| j+1 => let y := raise n j; y*y/scale

def value (n : ℕ) : ℝ := (n:ℝ)/scale
def coeff (m : ℤ) : ℝ := (m:ℝ)/scale
def scatter (n : ℕ) : ℤ := ((n:ℤ)-scale)*(2^repeats:ℕ)
def scaledExp (n : ℕ) := raise n repeats

theorem scale_pos : 0 < scale := by decide
theorem real_pos : (0:ℝ) < scale := by exact_mod_cast scale_pos

theorem repeated (n j : ℕ) : value (raise n j) ≤ (value n)^(2^j:ℕ) := by
  induction j with
  | zero => simp [raise]
  | succ j ih =>
    rw [pow_succ,pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by unfold value;positivity) ih 2)
    rw [raise,value,value,div_le_iff₀ real_pos]
    refine (Geo.down_ratio _ _ scale_pos).trans ?_
    rw [Nat.cast_mul]
    exact le_of_eq (by field_simp [real_pos.ne'])

theorem lower (n : ℕ) (hn : coeff (scatter n) ≤ x) :
    value (scaledExp n) ≤ exp x := by
  have h : value n ≤ 1+x/(2^repeats:ℕ) := by
    norm_num [value,coeff,scatter,scale,repeats] at hn ⊢
    linarith only [hn]
  have he : value n ≤ exp (x/(2^repeats:ℕ)) :=
    h.trans (by rw [add_comm];exact Real.add_one_le_exp _)
  have hu := pow_le_pow_left₀ (by unfold value;positivity) he (2^repeats:ℕ)
  rw [←Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity : ((2^repeats:ℕ):ℝ) ≠ 0)] at hu
  exact (repeated n repeats).trans hu

theorem lower_of (n m : ℕ) (hn : coeff (scatter n) ≤ x) (hm : m ≤ scaledExp n) :
    value m ≤ exp x :=
  (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) real_pos.le).trans (lower n hn)

theorem upper_of (n m : ℕ) (hn : coeff (scatter n) ≤ -x)
    (hm : scale*scale ≤ m*scaledExp n) : exp x ≤ value m := by
  have h₀ : (scale:ℝ)*scale ≤ (m:ℝ)*scaledExp n := by exact_mod_cast hm
  have h₁ : 1 ≤ value m*value (scaledExp n) := by
    rw [value,value,div_mul_div_comm,le_div_iff₀ (mul_pos real_pos real_pos),one_mul]
    exact h₀
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (lower n hn)
    (by unfold value;positivity : 0 ≤ value m))
  rw [Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),one_mul] at h₂
  exact h₂
end Fixed
end Wits.Gaussian.V14.Adjacent.OneSided.Fees

end

/- V14SlopeScale -/
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option Elab.async false

def quad (u : ℤ) : ℝ := (u:ℝ)/((scale:ℝ)*scale)
def cube (u : ℤ) : ℝ := (u:ℝ)/((scale:ℝ)*scale*scale)
def fourth (u : ℤ) : ℝ := (u:ℝ)/(((scale:ℝ)*scale)*(scale*scale))

variable {u v : ℤ}

theorem co_le (h : u ≤ v) : coeff u ≤ coeff v :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) real_pos.le
theorem qu_le (h : u ≤ v) : quad u ≤ quad v :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) (mul_pos real_pos real_pos).le
theorem cu_le (h : u ≤ v) : cube u ≤ cube v :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) (mul_pos (mul_pos real_pos real_pos) real_pos).le
theorem fo_le (h : u ≤ v) : fourth u ≤ fourth v :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h)
    (mul_pos (mul_pos real_pos real_pos) (mul_pos real_pos real_pos)).le

theorem co_add (u v : ℤ) : coeff (u+v) = coeff u+coeff v := by
  rw [coeff,coeff,coeff,Int.cast_add,add_div]
theorem co_sub (u v : ℤ) : coeff (u-v) = coeff u-coeff v := by
  rw [coeff,coeff,coeff,Int.cast_sub,sub_div]
theorem co_mul (u v : ℤ) : quad (u*v) = coeff u*coeff v := by
  rw [quad,coeff,coeff,Int.cast_mul,div_mul_div_comm]
theorem co_sq (u : ℤ) : quad (u^2) = (coeff u)^2 := by
  rw [sq,sq,co_mul]
theorem co_zero : coeff 0 = 0 := by simp [coeff]
theorem co_val (n : ℕ) : coeff n = value n := by simp [coeff,value]
theorem co_s : coeff scale = 1 := by
  rw [co_val,value,div_self real_pos.ne']
theorem co_min (u v : ℤ) : coeff (min u v) = min (coeff u) (coeff v) :=
  by
    rcases le_total u v with h|h
    · rw [min_eq_left h,min_eq_left (co_le h)]
    rw [min_eq_right h,min_eq_right (co_le h)]
theorem co_max (u v : ℤ) : coeff (max u v) = max (coeff u) (coeff v) :=
  by
    rcases le_total u v with h|h
    · rw [max_eq_right h,max_eq_right (co_le h)]
    rw [max_eq_left h,max_eq_left (co_le h)]
theorem co_abs (u : ℤ) : coeff |u| = |coeff u| := by
  simp only [coeff,Int.cast_abs,abs_div,abs_of_pos real_pos]

theorem qu_add (u v : ℤ) : quad (u+v) = quad u+quad v := by
  rw [quad,quad,quad,Int.cast_add,add_div]
theorem qu_sub (u v : ℤ) : quad (u-v) = quad u-quad v := by
  rw [quad,quad,quad,Int.cast_sub,sub_div]
theorem qu_neg (u : ℤ) : quad (-u) = -quad u := by
  rw [quad,quad,Int.cast_neg,neg_div]
theorem qu_zero : quad 0 = 0 := by simp [quad]
theorem qu_mul (u v : ℤ) : cube (u*v) = quad u*coeff v := by
  rw [cube,quad,coeff,Int.cast_mul,div_mul_div_comm]
theorem qu_pair (u v : ℤ) : fourth (u*v) = quad u*quad v := by
  rw [fourth,quad,quad,Int.cast_mul,div_mul_div_comm]
theorem qu_sq (u : ℤ) : fourth (u^2) = (quad u)^2 := by
  rw [sq,sq,qu_pair]
theorem qu_min (u v : ℤ) : quad (min u v) = min (quad u) (quad v) :=
  by
    rcases le_total u v with h|h
    · rw [min_eq_left h,min_eq_left (qu_le h)]
    rw [min_eq_right h,min_eq_right (qu_le h)]
theorem qu_max (u v : ℤ) : quad (max u v) = max (quad u) (quad v) :=
  by
    rcases le_total u v with h|h
    · rw [max_eq_right h,max_eq_right (qu_le h)]
    rw [max_eq_left h,max_eq_left (qu_le h)]
theorem cu_add (u v : ℤ) : cube (u+v) = cube u+cube v := by
  rw [cube,cube,cube,Int.cast_add,add_div]

end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed

end

/- V14SlopeCheck -/
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option Elab.async false

def s : ℤ := scale
def twice (x : ℤ) := x+x
def four (x : ℤ) := twice (twice x)
def eight (x : ℤ) := twice (four x)
def zz (t z : ℤ) := (t+t)*z-t^2

theorem co_ss : coeff s = 1 := co_s
theorem qu_twice (x : ℤ) : quad (twice x) = 2*quad x := by rw [twice,qu_add,two_mul]
theorem qu_four (x : ℤ) : quad (four x) = 4*quad x := by rw [four,qu_twice,qu_twice];ring
theorem qu_eight (x : ℤ) : quad (eight x) = 8*quad x := by rw [eight,qu_twice,qu_four];ring
theorem qu_zz (t z : ℤ) : quad (zz t z) = 2*tilt (coeff t) (coeff z) := by
  rw [zz,qu_sub,co_mul,co_add,co_sq,tilt]
  ring

structure Limits (t u l r e C D : ℤ) (E F n m : ℕ) (A B Y U K J : ℤ) : Prop where
  c₀ : (C+C)*s ≤ (max (l-u) 0)^2+(min (r-t) 0)^2-s*s
  c₁ : max ((l-u)^2) ((r-t)^2)-s*s ≤ (D+D)*s
  e₀ : twice (scatter n*s) ≤ min (zz t l) (zz u l)
  e₁ : eight (scatter m*s) ≤ -(four (max (zz t r) (zz u r))+(u-t)^2)
  low : E ≤ scaledExp n
  high : scale*scale ≤ F*scaledExp m
  a₀ : A*s ≤ min (C*E) (C*F)+e*l
  a₁ : max (D*E) (D*F)+e*r ≤ B*s
  y₀ : Y*s ≤ (l-u)*s+min (C*t) (C*u)
  y₁ : (r-t)*s+max (D*t) (D*u) ≤ U*s
  j₀ : K*s ≤ twice (min (Y*E) (Y*F))+twice (e*s)
  j₁ : twice (max (U*E) (U*F))+twice (e*s) ≤ J*s

variable {t u l r e C D A B Y U K J : ℤ} {E F n m : ℕ}

theorem Limits.sound (h : Limits t u l r e C D E F n m A B Y U K J) :
    ParamBox (coeff t) (coeff u) (coeff l) (coeff r) (coeff e) (coeff C) (coeff D)
      (value E) (value F) (coeff A) (coeff B) (coeff Y) (coeff U) (coeff K) (coeff J) := by
  constructor
  · have hh := qu_le h.c₀
    simp only [qu_sub,qu_add,co_sq,co_mul,co_add,co_max,co_min,co_zero,co_sub,co_ss] at hh
    linarith only [hh]
  · have hh := qu_le h.c₁
    simp only [qu_sub,qu_max,co_sq,co_mul,co_add,co_sub,co_ss] at hh
    linarith only [hh]
  · refine lower_of n E ?_ h.low
    have hh := qu_le h.e₀
    simp only [qu_twice,co_mul,co_ss,qu_min,qu_zz] at hh
    exact le_min (by linarith only [le_min_iff.mp hh |>.1])
      (by linarith only [le_min_iff.mp hh |>.2])
  · refine upper_of m F ?_ h.high
    have hh := qu_le h.e₁
    simp only [qu_eight,qu_neg,qu_add,qu_four,qu_max,co_mul,co_ss,qu_zz,co_sq,co_sub] at hh
    rw [←mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)] at hh
    linarith only [hh]
  · have hh := qu_le h.a₀
    simpa only [qu_add,qu_min,co_mul,co_ss,co_val,mul_one] using hh
  · have hh := qu_le h.a₁
    simpa only [qu_add,qu_max,co_mul,co_ss,co_val,mul_one] using hh
  · have hh := qu_le h.y₀
    simpa only [qu_add,qu_min,co_mul,co_sub,co_ss,mul_one] using hh
  · have hh := qu_le h.y₁
    simpa only [qu_add,qu_max,co_mul,co_sub,co_ss,mul_one] using hh
  · have hh := qu_le h.j₀
    simpa only [qu_add,qu_min,qu_twice,co_mul,co_ss,co_val,mul_one] using hh
  · have hh := qu_le h.j₁
    simpa only [qu_add,qu_max,qu_twice,co_mul,co_ss,co_val,mul_one] using hh
end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed

end

/- V14SlopeCost -/
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option Elab.async false

def roundUp (x y : ℤ) : ℤ := -((-x)/y)

theorem roundUp_le (x : ℤ) {y : ℤ} (h : 0 < y) : x ≤ roundUp x y*y := by
  rw [roundUp,neg_mul]
  linarith only [Int.ediv_mul_le (-x) h.ne']

theorem sp : 0 < s := by unfold s;exact_mod_cast scale_pos
theorem ss : 0 < s*s := mul_pos sp sp

def vertex (a k x : ℤ) : ℤ :=
  let z := max 0 (roundUp ((a*x+k)*x) (s*s))
  if 0 ≤ a ∨ k ≤ 0 ∨ 0 ≤ twice (a*x)+k then z
  else max z (roundUp (k^2) (-four (a*s)*s))

theorem vertex_sound (a k x w : ℤ) (hw : vertex a k x ≤ w) :
    Vertex (coeff a) (quad k) (coeff x) (coeff w) := by
  have hq : max 0 (roundUp ((a*x+k)*x) (s*s)) ≤ w := by
    apply le_trans _ hw
    simp only [vertex]
    split
    · exact le_rfl
    exact le_max_left _ _
  have hp := (max_le_iff.mp hq).1
  refine ⟨by simpa only [co_zero] using co_le hp,?_,?_⟩
  · have hh := (roundUp_le ((a*x+k)*x) ss).trans
      (mul_le_mul_of_nonneg_right (max_le_iff.mp hq).2 ss.le)
    rw [←mul_assoc w] at hh
    have hu := cu_le hh
    simp only [qu_mul,qu_add,co_mul,co_ss] at hu
    linarith only [hu]
  by_cases h : 0 ≤ a ∨ k ≤ 0 ∨ 0 ≤ twice (a*x)+k
  · rcases h with h|h|h
    · left; simpa only [co_zero] using co_le h
    · right; left; simpa only [qu_zero] using qu_le h
    right; right; left
    simpa only [qu_zero,qu_add,qu_twice,co_mul,mul_assoc] using qu_le h
  right; right; right
  have ha : a < 0 := lt_of_not_ge (fun h' => h (.inl h'))
  have ht : 0 < -four (a*s)*s := by
    have hn := mul_neg_of_neg_of_pos ha sp
    apply mul_pos _ sp
    unfold four twice
    linarith only [hn]
  simp only [vertex] at hw
  rw [if_neg h] at hw
  have hh := (roundUp_le (k^2) ht).trans
    (mul_le_mul_of_nonneg_right (max_le_iff.mp hw).2 ht.le)
  rw [show w*(-four (a*s)*s) = (-four (a*s))*(w*s) by ring] at hh
  have hu := fo_le hh
  simp only [qu_sq,qu_pair,qu_neg,qu_four,co_mul,co_ss] at hu
  linarith only [hu]

end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed

end

/- V14SlopePrepared -/
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option Elab.async false

structure Strip where
  l : ℤ
  r : ℤ
  X : ℤ
  L : ℤ
  U : ℤ
  P : ℤ

def Strip.valid (B m H k : ℝ) (g : Strip) :=
  EnvelopeBox B m H k (coeff g.l) (coeff g.r) (coeff g.X) (coeff g.L) (coeff g.U) (coeff g.P)

def fee (g : Strip) (A B K J : ℤ) :=
  let Q := max (vertex B (J*s-twice (min A 0*g.X)) g.L)
    (vertex B (twice (max B 0*g.X)-K*s) g.U)
  roundUp (((g.r-g.l)*g.P)*Q) (s*s)

theorem fee_sound {t u e C D A B Y W K J : ℤ} {E F n m : ℕ} {g : Strip}
    {a b c d : ℝ} (hg : g.valid a b c d)
    (h : Limits t u g.l g.r e C D E F n m A B Y W K J) :
    Report a b c d (coeff t) (coeff u) (coeff e) (coeff g.l) (coeff g.r)
      (coeff (fee g A B K J)) := by
  let i := J*s-twice (min A 0*g.X)
  let j := twice (max B 0*g.X)-K*s
  let Q := max (vertex B i g.L) (vertex B j g.U)
  apply Report.cell (Q := coeff Q) hg h.sound
  · have hh := vertex_sound B i g.L Q (le_max_left _ _)
    simpa only [i,qu_sub,qu_twice,co_mul,co_ss,mul_one,co_min,co_zero,mul_assoc] using hh
  · have hh := vertex_sound B j g.U Q (le_max_right _ _)
    simpa only [j,qu_sub,qu_twice,co_mul,co_ss,mul_one,co_max,co_zero,mul_assoc] using hh
  have hh := roundUp_le (((g.r-g.l)*g.P)*Q) ss
  rw [←mul_assoc _ s s] at hh
  have hk := cu_le hh
  simpa only [qu_mul,co_mul,co_sub,co_ss,mul_one] using! hk

end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed

end

/- V14SlopeCharge -/
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option Elab.async false

def seed (x d : ℤ) : ℕ := (s+x/(d*(2^repeats:ℕ))).toNat
def invScale (n : ℕ) := scale*scale / n+1
def start₀ (l t u : ℤ) := seed (min (zz t l) (zz u l)) (s+s)
def start₁ (r t u : ℤ) := seed (-(four (max (zz t r) (zz u r))+(u-t)^2)) (eight s)
def val₀ (l t u : ℤ) := scaledExp (start₀ l t u)
def val₁ (r t u : ℤ) := invScale (scaledExp (start₁ r t u))

def ready (l r t u : ℤ) : Prop :=
  twice (scatter (start₀ l t u)*s) ≤ min (zz t l) (zz u l) ∧
  eight (scatter (start₁ r t u)*s) ≤ -(four (max (zz t r) (zz u r))+(u-t)^2) ∧
  scale*scale ≤ val₁ r t u * scaledExp (start₁ r t u)

instance (l r t u : ℤ) : Decidable (ready l r t u) := by unfold ready; infer_instance

def loC (x y : ℤ) := ((max x 0)^2+(min y 0)^2-s*s)/(s+s)
def hiC (x y : ℤ) := roundUp (max (x^2) (y^2)-s*s) (s+s)
def loA (l e C E F : ℤ) := (min (C*E) (C*F)+e*l)/s
def hiA (r e D E F : ℤ) := roundUp (max (D*E) (D*F)+e*r) s
def loY (x t u C : ℤ) := (x*s+min (C*t) (C*u))/s
def hiY (y t u D : ℤ) := roundUp (y*s+max (D*t) (D*u)) s
def loJ (Y E F e : ℤ) := (twice (min (Y*E) (Y*F))+twice (e*s))/s
def hiJ (U E F e : ℤ) := roundUp (twice (max (U*E) (U*F))+twice (e*s)) s

theorem raw_band (l r t u e : ℤ) (h : ready l r t u) :
    let x := l-u
    let y := r-t
    let C := loC x y
    let D := hiC x y
    let E := val₀ l t u
    let F := val₁ r t u
    let Y := loY x t u C
    let U := hiY y t u D
    Limits t u l r e C D E F (start₀ l t u) (start₁ r t u)
      (loA l e C E F) (hiA r e D E F) Y U (loJ Y E F e) (hiJ U E F e) := by
  have hs := add_pos sp sp
  dsimp only
  refine ⟨?_,?_,h.1,h.2.1,le_rfl,h.2.2,?_,?_,?_,?_,?_,?_⟩
  · rw [add_mul,←mul_add]
    exact Int.ediv_mul_le _ hs.ne'
  · rw [add_mul,←mul_add]
    exact roundUp_le _ hs
  · exact Int.ediv_mul_le _ sp.ne'
  · exact roundUp_le _ sp
  · exact Int.ediv_mul_le _ sp.ne'
  · exact roundUp_le _ sp
  · exact Int.ediv_mul_le _ sp.ne'
  exact roundUp_le _ sp

def charge (t u e : ℤ) (g : Strip) :=
  let x := g.l-u
  let y := g.r-t
  let C := loC x y
  let D := hiC x y
  let E := val₀ g.l t u
  let F := val₁ g.r t u
  let Y := loY x t u C
  let U := hiY y t u D
  fee g (loA g.l e C E F) (hiA g.r e D E F) (loJ Y E F e) (hiJ U E F e)

theorem charge_sound {g : Strip} {a b c d : ℝ} (hg : g.valid a b c d)
    {t u : ℤ} (e : ℤ) (h : ready g.l g.r t u) :
    Report a b c d (coeff t) (coeff u) (coeff e) (coeff g.l) (coeff g.r)
      (coeff (charge t u e g)) :=
  fee_sound hg (raw_band g.l g.r t u e h)

end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed

end

/- V14SlopeGrid -/
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option Elab.async false

/-- A binary grid stores the expensive envelope information once. The
    two witnesses are the tangent location and the tangent case. -/
inductive Grid where
| tile (g : Strip) (q : ℤ) (mode : Bool)
| pair (a b : Grid)

namespace Grid
def left : Grid → ℤ
| tile g _ _ => g.l
| pair a _ => a.left

def right : Grid → ℤ
| tile g _ _ => g.r
| pair _ b => b.right

def Valid (B m H k : ℝ) : Grid → Prop
| tile g _ _ => g.valid B m H k
| pair a b => a.Valid B m H k ∧ b.Valid B m H k ∧ a.right = b.left

def test (t u : ℤ) : Grid → Bool
| tile g _ _ => decide (ready g.l g.r t u)
| pair a b => a.test t u && b.test t u

def due (t u e : ℤ) : Grid → ℤ
| tile g _ _ => charge t u e g
| pair a b => a.due t u e + b.due t u e

variable {B m H k : ℝ} {t u e : ℤ} {g : Grid}

theorem sound (h : g.Valid B m H k) (w : g.test t u = true) (e : ℤ) :
    coeff g.left ≤ coeff g.right ∧
    Report B m H k (coeff t) (coeff u) (coeff e) (coeff g.left) (coeff g.right)
      (coeff (g.due t u e)) := by
  induction g with
  | tile g q mode =>
    rw [test,decide_eq_true_eq] at w
    rw [Valid] at h
    exact ⟨EnvelopeBox.order h,charge_sound h e w⟩
  | pair a b ih₁ ih₂ =>
    rw [Valid] at h
    rw [test,Bool.and_eq_true] at w
    obtain ⟨ha,h₁⟩ := ih₁ h.1 w.1
    obtain ⟨hb,h₂⟩ := ih₂ h.2.1 w.2
    rw [←h.2.2] at hb h₂
    rw [left,right,due,co_add]
    exact ⟨ha.trans hb,.merge ha hb h₁ h₂ le_rfl⟩

end Grid
end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed

end

/- V14SlopeBell -/
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option Elab.async false

open Real (exp)
variable {x : ℝ} {z : ℤ}

def arg (z : ℤ) := seed z (s+s)
def low (z : ℤ) := scaledExp (arg z)
def high (z : ℤ) := (scale*scale-1)/low (-z)+1
def lowerOK (z : ℤ) := twice (scatter (arg z)*s) ≤ z
def upperOK (z : ℤ) := lowerOK (-z) ∧ scale*scale ≤ high z*low (-z)
instance (z : ℤ) : Decidable (lowerOK z) := by unfold lowerOK; infer_instance
instance (z : ℤ) : Decidable (upperOK z) := by unfold upperOK; infer_instance

theorem scatter_sound (h : lowerOK z) (hx : quad z = 2*x) :
    coeff (scatter (arg z)) ≤ x := by
  have hh := qu_le h
  rw [qu_twice,co_mul,co_ss,hx] at hh
  linarith only [hh]

theorem low_sound (h : lowerOK z) (hx : quad z = 2*x) : value (low z) ≤ exp x :=
  lower _ (scatter_sound h hx)
theorem high_sound (h : upperOK z) (hx : quad z = 2*x) : exp x ≤ value (high z) :=
  upper_of (arg (-z)) _ (scatter_sound h.1 (by rw [qu_neg,hx];ring)) h.2

def bell : ℤ := 398944000000000000
def normal (l r p : ℤ) : Prop :=
  upperOK (-min (l^2) (r^2)) ∧ bell * high (-min (l^2) (r^2)) ≤ p*s
instance (l r p : ℤ) : Decidable (normal l r p) := by unfold normal; infer_instance
theorem co_bell : coeff bell = 0.398944 := by norm_num [bell,coeff,scale]

theorem normal_sound {l r p : ℤ} (h : normal l r p) :
    0.398944*exp (-min ((coeff l)^2) ((coeff r)^2)/2) ≤ coeff p := by
  have hh := qu_le h.2
  rw [co_mul,co_bell,co_val,co_mul,co_ss,mul_one] at hh
  refine le_trans (mul_le_mul_of_nonneg_left (high_sound h.1 ?_) (by norm_num)) hh
  rw [qu_neg,qu_min,co_sq,co_sq]
  ring

def floorTerm (B r : ℤ) := min 0 (zz B r)
theorem floor_sound {B r : ℤ} (h : lowerOK (floorTerm B r)) :
    value (low (floorTerm B r)) ≤ Adjacent.foot (coeff B) (coeff r) := by
  unfold Adjacent.foot
  apply low_sound h
  have hh : tilt (coeff B) (coeff r) = coeff B*(coeff r-coeff B/2) := by unfold tilt;ring
  rw [floorTerm,qu_min,qu_zero,qu_zz,hh,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),mul_zero]

end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed

end

/- V14SlopeLeft -/
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option Elab.async false

open Real (exp)
variable {l r B k H m L : ℤ}
def wide (B k l r L : ℤ) : Prop :=
  max (B-l) 0 ≤ L ∧ (max |l| |r|+B)^2+twice (k*s) ≤ (L-max (B-l) 0)^2
instance (B k l r L : ℤ) : Decidable (wide B k l r L) := by unfold wide;infer_instance

theorem wide_sound (h : wide B k l r L) :
    max (coeff B-coeff l) 0+
      Real.sqrt ((max |coeff l| |coeff r|+coeff B)^2+2*coeff k) ≤ coeff L := by
  have h₀ := co_le h.1
  have h₁ := qu_le h.2
  simp only [co_max,co_zero,co_sub] at h₀
  simp only [qu_add,co_sq,co_add,co_max,co_abs,qu_twice,co_mul,co_ss,mul_one,co_sub,co_zero] at h₁
  exact add_le_of_le_sub_left (Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr h₀,h₁⟩)

def near : ℤ := 1900000000000000000
def mid : ℤ := 2300000000000000000
def gap : ℤ := 4200000000000000000
theorem co_near : coeff near = 1.9 := by norm_num [near,coeff,scale]
theorem co_mid : coeff mid = 2.3 := by norm_num [mid,coeff,scale]
theorem co_gap : coeff gap = 4.2 := by norm_num [gap,coeff,scale]

def leftArg (B H l : ℤ) := -(twice (gap*(l+near)))+H*max (B-(l+l)) 0
def narrow (B m H l L : ℤ) : Prop :=
  0 ≤ l+near ∧ upperOK (leftArg B H l) ∧
    mid*(gap+B)*high (leftArg B H l) ≤ gap*(s-m)*L
instance (B m H l L : ℤ) : Decidable (narrow B m H l L) := by unfold narrow;infer_instance

theorem left_arg (B H l : ℤ) : quad (leftArg B H l) =
    2*(-4.2*(coeff l+1.9)+coeff H*max (coeff B/2-coeff l) 0) := by
  have hh : max (coeff B-(coeff l+coeff l)) 0 =
      2*max (coeff B/2-coeff l) 0 := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),mul_zero]
    rw [show 2*(coeff B/2-coeff l) = coeff B-(coeff l+coeff l) by ring]
  simp only [leftArg,qu_add,qu_neg,qu_twice,co_mul,co_add,co_gap,co_near,co_max,co_sub,co_zero,hh]
  ring

theorem narrow_sound (hB : 0 ≤ coeff B) (hm : coeff m < 1) (h : narrow B m H l L) :
    -1.9 ≤ coeff l ∧ 2.3*(1+coeff B/4.2)*(1+odds (coeff m))*
    exp (-4.2*(coeff l+1.9)+coeff H*max (coeff B/2-coeff l) 0) ≤ coeff L := by
  have h₀ := co_le h.1
  rw [co_zero,co_add,co_near] at h₀
  refine ⟨by linarith only [h₀],?_⟩
  have h₁ := high_sound h.2.1 (left_arg B H l)
  have h₂ := cu_le h.2.2
  simp only [qu_mul,co_mul,co_add,co_mid,co_gap,co_sub,co_ss,co_val] at h₂
  have hd := sub_pos.mpr hm
  have he : 1+odds (coeff m) = 1/(1-coeff m) := by
    unfold odds
    field_simp; ring
  have eq (x : ℝ) : 2.3*(1+coeff B/4.2)*(1+odds (coeff m))*x =
      (2.3*(4.2+coeff B)*x)/(4.2*(1-coeff m)) := by
        rw [he,div_eq_mul_inv _ (4.2*(1-coeff m)),mul_inv_rev]
        ring
  rw [eq,div_le_iff₀ (mul_pos (by norm_num) hd),mul_comm (coeff L)]
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans h₂

end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed

end

/- V14SlopeRoof -/
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option Elab.async false

open Real (exp)

def Roof (B m r U : ℝ) : Prop :=
  ∃ c q, 0 ≤ c ∧ c ≤ U ∧ c ≤ q ∧
    ((q-c)*(q-r) = 1 ∨ q = 4.6 ∧ 1 ≤ (q-c)*(q-r)) ∧
    odds m*((q-c)*exp (q*r-q^2/2)) ≤ c*Adjacent.foot B r

variable {B m r U q c E F : ℝ}

theorem roof_of_product (hm₀ : 0 ≤ m) (hm₁ : m < 1)
    (hE : exp (q*r-q^2/2) ≤ E) (hF : F ≤ Adjacent.foot B r)
    (hp : 0 ≤ c) (hu : c ≤ U) (hq : c ≤ q)
    (he : (q-c)*(q-r) = 1 ∨ q = 4.6 ∧ 1 ≤ (q-c)*(q-r))
    (hm : m*(q-c)*E ≤ c*(1-m)*F) : Roof B m r U := by
  refine ⟨c,q,hp,hu,hq,he,?_⟩
  rw [odds,div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hm₁),←mul_assoc]
  refine (mul_le_mul_of_nonneg_left hE (mul_nonneg hm₀ (sub_nonneg.mpr hq))).trans
    (hm.trans ?_)
  rw [mul_right_comm c]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF hp) (sub_nonneg.mpr hm₁.le)

theorem roof_of_inverse (hm₀ : 0 ≤ m) (hm₁ : m < 1)
    (hE : exp (q*r-q^2/2) ≤ E) (hF : F ≤ Adjacent.foot B r)
    (hr : r < q) (hp : 1 ≤ q*(q-r)) (hu : q*(q-r)-1 ≤ U*(q-r))
    (hw : m*E ≤ (q*(q-r)-1)*((1-m)*F)) : Roof B m r U := by
  let v := q-1/(q-r)
  have hd := sub_pos.mpr hr
  have he : (q-v)*(q-r) = 1 := by
    rw [show q-v = 1/(q-r) by unfold v; ring,div_mul_cancel₀ _ hd.ne']
  have hx : v*(q-r) = q*(q-r)-1 := by linarith only [he]
  refine roof_of_product hm₀ hm₁ hE hF (c:=v) ?_ ?_ ?_ (.inl he) ?_
  · apply le_of_mul_le_mul_right _ hd
    rw [zero_mul,hx]
    exact sub_nonneg.mpr hp
  · apply le_of_mul_le_mul_right _ hd
    rw [hx]
    exact hu
  · exact sub_le_self _ (by positivity)
  · apply le_of_mul_le_mul_right _ hd
    calc
      m*(q-v)*E*(q-r) = m*E*((q-v)*(q-r)) := by ring
      _ = m*E := by rw [he,mul_one]
      _ ≤ _ := hw
      _ = _ := by rw [←hx];ring

end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed

end

/- V14SlopeRight -/
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option Elab.async false

open Real (exp)
variable {B m r U q E F : ℤ}
def first : ℤ := 4600000000000000000
theorem co_first : coeff first = 4.6 := by norm_num [first,coeff,scale]
theorem co_lt (h : r < q) : coeff r < coeff q :=
  div_lt_div_of_pos_right (Int.cast_lt.mpr h) real_pos

def directTest (m r U q E F : ℤ) : Prop :=
  q = first ∧ 0 ≤ U ∧ U ≤ q ∧ s*s ≤ (q-U)*(q-r) ∧ m*(q-U)*E ≤ U*(s-m)*F
def inverseTest (m r U q E F : ℤ) : Prop :=
  r < q ∧ s*s ≤ q*(q-r) ∧ q*(q-r)-s*s ≤ U*(q-r) ∧
    s*s*(m*E) ≤ (q*(q-r)-s*s)*((s-m)*F)
instance (m r U q E F : ℤ) : Decidable (directTest m r U q E F) := by
  unfold directTest;infer_instance
instance (m r U q E F : ℤ) : Decidable (inverseTest m r U q E F) := by
  unfold inverseTest;infer_instance

theorem direct_sound (hm₀ : 0 ≤ coeff m) (hm₁ : coeff m < 1)
    (hE : exp (coeff q*coeff r-(coeff q)^2/2) ≤ coeff E)
    (hF : coeff F ≤ Adjacent.foot (coeff B) (coeff r))
    (h : directTest m r U q E F) : Roof (coeff B) (coeff m) (coeff r) (coeff U) := by
  refine roof_of_product hm₀ hm₁ hE hF ?_ le_rfl (co_le h.2.2.1) (.inr ⟨?_,?_⟩) ?_
  · simpa only [co_zero] using co_le h.2.1
  · rw [h.1,co_first]
  · simpa only [co_mul,co_ss,mul_one,co_sub] using qu_le h.2.2.2.1
  simpa only [qu_mul,co_mul,co_sub,co_ss] using cu_le h.2.2.2.2

theorem inverse_sound (hm₀ : 0 ≤ coeff m) (hm₁ : coeff m < 1)
    (hE : exp (coeff q*coeff r-(coeff q)^2/2) ≤ coeff E)
    (hF : coeff F ≤ Adjacent.foot (coeff B) (coeff r))
    (h : inverseTest m r U q E F) : Roof (coeff B) (coeff m) (coeff r) (coeff U) := by
  refine roof_of_inverse hm₀ hm₁ hE hF (co_lt h.1) ?_ ?_ ?_
  · simpa only [co_mul,co_ss,mul_one,co_sub] using qu_le h.2.1
  · simpa only [qu_sub,co_mul,co_ss,mul_one,co_sub] using qu_le h.2.2.1
  simpa only [qu_pair,qu_sub,co_mul,co_sub,co_ss,mul_one,one_mul] using fo_le h.2.2.2

def rightTest (B m r U q : ℤ) (mode : Bool) : Prop :=
  upperOK (zz q r) ∧ lowerOK (floorTerm B r) ∧
    if mode then inverseTest m r U q (high (zz q r)) (low (floorTerm B r))
    else directTest m r U q (high (zz q r)) (low (floorTerm B r))
instance (B m r U q : ℤ) (mode : Bool) : Decidable (rightTest B m r U q mode) := by
  unfold rightTest;infer_instance

theorem right_sound {mode : Bool} (hm₀ : 0 ≤ coeff m) (hm₁ : coeff m < 1)
    (h : rightTest B m r U q mode) : Roof (coeff B) (coeff m) (coeff r) (coeff U) := by
  have hE := high_sound h.1 (qu_zz q r)
  have hF := floor_sound h.2.1
  rw [←co_val] at hE hF
  cases mode
  · exact direct_sound hm₀ hm₁ hE hF h.2.2
  exact inverse_sound hm₀ hm₁ hE hF h.2.2

end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed

end

/- V14SlopeSurvey -/
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option Elab.async false

variable {B m H k q : ℤ} {mode : Bool} {g : Strip}

def review (B m H k : ℤ) (g : Strip) (q : ℤ) (mode : Bool) : Prop :=
  g.l ≤ g.r ∧ normal g.l g.r g.P ∧ (g.r ≤ 0 ∨ 0 ≤ g.l) ∧
  (B ≤ g.X ∨ g.r ≤ 0 ∧ H ≤ g.X) ∧
  (wide B k g.l g.r g.L ∨ narrow B m H g.l g.L) ∧
  rightTest B m g.r g.U q mode
instance (B m H k : ℤ) (g : Strip) (q : ℤ) (mode : Bool) :
    Decidable (review B m H k g q mode) := by unfold review;infer_instance

theorem review_sound (hB : 0 ≤ coeff B) (hm₀ : 0 ≤ coeff m) (hm₁ : coeff m < 1)
    (h : review B m H k g q mode) :
    g.valid (coeff B) (coeff m) (coeff H) (coeff k) := by
  rcases h with ⟨ho,hn,hs,hm,hd,hu⟩
  refine ⟨co_le ho,normal_sound hn,?_,?_,?_,right_sound hm₀ hm₁ hu⟩
  · rcases hs with h|h
    · left;simpa only [co_zero] using co_le h
    right;simpa only [co_zero] using co_le h
  · rcases hm with h|⟨hr,hh⟩
    · exact .inl (co_le h)
    exact .inr ⟨by simpa only [co_zero] using co_le hr,co_le hh⟩
  exact hd.imp wide_sound (narrow_sound hB hm₁)

namespace Grid

def survey (B m H k : ℤ) : Grid → Bool
| .tile g q mode => decide (review B m H k g q mode)
| .pair a b => (a.survey B m H k && b.survey B m H k) && decide (a.right = b.left)

theorem survey_valid {w : Grid} (hB : 0 ≤ coeff B) (hm₀ : 0 ≤ coeff m) (hm₁ : coeff m < 1)
    (hs : w.survey B m H k = true) :
    w.Valid (coeff B) (coeff m) (coeff H) (coeff k) := by
  induction w with
  | tile g q mode =>
    rw [survey,decide_eq_true_eq] at hs
    exact review_sound hB hm₀ hm₁ hs
  | pair a b ih₁ ih₂ =>
    rw [survey,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hs
    exact ⟨ih₁ hs.1.1,ih₂ hs.1.2,hs.2⟩

end Grid
end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed

end

/- V14SlopeCover -/
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed
open Set
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option Elab.async false

def Cover (D B m H k a b : ℝ) : Prop :=
  ∀ θ ∈ Icc a b, ∃ t u η w, θ ∈ Icc t u ∧ η ∈ Icc 0 1.5 ∧
    Report B m H k t u η (-10) 10 w ∧ 1+0.08*η*D+w+10^(-9:ℤ) < 979/525

theorem Cover.join {D B m H k a b c : ℝ} (h : Cover D B m H k a b)
    (h' : Cover D B m H k b c) : Cover D B m H k a c := by
  intro θ hθ
  rcases le_total θ b with hb|hb
  · exact h θ ⟨hθ.1,hb⟩
  exact h' θ ⟨hb,hθ.2⟩

def cap (D e n : ℤ) : Prop :=
  0 ≤ e ∧ e+e ≤ 3*s ∧
  525*(100*s*(s+n+1000000000)+8*e*D) < 979*100*s*s

instance (D e n : ℤ) : Decidable (cap D e n) := by unfold cap;infer_instance

theorem cap_sound {D e n : ℤ} (h : cap D e n) :
    coeff e ∈ Icc 0 1.5 ∧ 1+0.08*coeff e*coeff D+coeff n+10^(-9:ℤ) < 979/525 := by
  have h₀ := co_le h.1
  have h₁ := co_le h.2.1
  have ht : ((525*(100*s*(s+n+1000000000)+8*e*D):ℤ):ℝ) <
      ((979*100*s*s:ℤ):ℝ) := Int.cast_lt.mpr h.2.2
  simp only [co_zero,co_add] at h₀ h₁
  refine ⟨⟨h₀,?_⟩,?_⟩
  · norm_num [coeff,s,scale] at h₁ ⊢
    linarith only [h₁]
  norm_num [coeff,s,scale] at ht ⊢
  linarith only [ht]

theorem full_width {g : Grid} (h : g.left = -10000000000000000000 ∧
    g.right = 10000000000000000000) :
    coeff g.left = -10 ∧ coeff g.right = 10 := by
  rw [h.1,h.2]
  norm_num [coeff,scale]

theorem covered {B m H k : ℝ} {D t u e n : ℤ} {g : Grid}
    (hv : g.Valid B m H k) (hl : coeff g.left = -10 ∧ coeff g.right = 10)
    (hx : g.test t u = true ∧ g.due t u e ≤ n)
    (hc : cap D e n) : Cover (coeff D) B m H k (coeff t) (coeff u) := by
  intro θ hθ
  obtain ⟨ha,hb⟩ := cap_sound hc
  have hr := (Grid.sound hv hx.1 e).2
  rw [hl.1,hl.2] at hr
  exact ⟨_,_,_,_,hθ,ha,hr,
    lt_of_le_of_lt (add_le_add (add_le_add le_rfl (co_le hx.2)) le_rfl) hb⟩

end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed

end

end

-- V14NewFeesRow1 a88055b7f709ca98f513699935e725a2f74178fa22be4b10e1b09e13298f773c
section

noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Row1
set_option maxHeartbeats 0
set_option maxRecDepth 32000
set_option Elab.async false

def box0 : Grid :=
  (.pair
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨-10000000000000000000,-6350000000000000000,110000000000000000,21732317266063236244,46,699863524⟩ 4600000000000000000 false)
    (.tile ⟨-6350000000000000000,-5750000000000000000,110000000000000000,14896824781317846185,504,26393405620⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-5750000000000000000,-5350000000000000000,110000000000000000,13812733281115217221,2744,243010834691⟩ 4600000000000000000 false)
    (.tile ⟨-5350000000000000000,-5150000000000000000,110000000000000000,13099458708186953527,6403,694437786788⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-5150000000000000000,-5000000000000000000,110000000000000000,12746027915921828449,12090,1486753615720⟩ 4600000000000000000 false)
    (.tile ⟨-5000000000000000000,-4840000000000000000,110000000000000000,12482471481164385821,23829,3266740469331⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-4840000000000000000,-4680000000000000000,110000000000000000,12202856560004638565,46955,6996364323325⟩ 4600000000000000000 false)
    (.tile ⟨-4680000000000000000,-4600000000000000000,110000000000000000,11924881988821594900,65913,10141031095965⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨-4600000000000000000,-4520000000000000000,110000000000000000,11786536457091546216,92528,14605362775390⟩ 4600000000000000000 false)
    (.tile ⟨-4520000000000000000,-4440000000000000000,110000000000000000,11648633540087688926,129894,20900810060376⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-4440000000000000000,-4360000000000000000,110000000000000000,11511184694225006948,182346,29719015832464⟩ 4600000000000000000 false)
    (.tile ⟨-4360000000000000000,-4280000000000000000,110000000000000000,11374201680141653176,255981,41988103817034⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-4280000000000000000,-4240000000000000000,110000000000000000,11237696567742411720,303292,49788596261124⟩ 4600000000000000000 false)
    (.tile ⟨-4240000000000000000,-4200000000000000000,110000000000000000,11169627082262736776,359347,58943868441957⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-4200000000000000000,-4160000000000000000,110000000000000000,11101681740959277209,425764,69671076507761⟩ 4600000000000000000 false)
    (.tile ⟨-4160000000000000000,-4120000000000000000,110000000000000000,11033862141617674734,504458,82218876933410⟩ 4600000000000000000 false)))))
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨-4120000000000000000,-4080000000000000000,110000000000000000,10966169902184185000,597698,96871425936821⟩ 4600000000000000000 false)
    (.tile ⟨-4080000000000000000,-4040000000000000000,110000000000000000,10898606660882825430,708169,113952793931417⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-4040000000000000000,-4000000000000000000,110000000000000000,10831174076325410740,839060,133831823677271⟩ 4600000000000000000 false)
    (.tile ⟨-4000000000000000000,-3960000000000000000,110000000000000000,10763873827614032560,994142,156927460556742⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-3960000000000000000,-3920000000000000000,110000000000000000,10696707614435524674,1177887,183714582690109⟩ 4600000000000000000 false)
    (.tile ⟨-3920000000000000000,-3880000000000000000,110000000000000000,10629677157147440359,1395594,214730357398662⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3880000000000000000,-3840000000000000000,110000000000000000,10562784196855053190,1653542,250581148742196⟩ 4600000000000000000 false)
    (.tile ⟨-3840000000000000000,-3800000000000000000,110000000000000000,10496030495478877523,1959163,291949998423657⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨-3800000000000000000,-3760000000000000000,110000000000000000,10429417835812189668,2321274,339604699194843⟩ 4600000000000000000 false)
    (.tile ⟨-3760000000000000000,-3740000000000000000,110000000000000000,10362948021568015587,2526703,366054476805217⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3740000000000000000,-3720000000000000000,110000000000000000,10329767250869008189,2750315,394406475942436⟩ 4600000000000000000 false)
    (.tile ⟨-3720000000000000000,-3700000000000000000,110000000000000000,10296622877415035863,2993712,424784474119563⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-3700000000000000000,-3680000000000000000,110000000000000000,10263515132567986249,3258653,457319284804051⟩ 4600000000000000000 false)
    (.tile ⟨-3680000000000000000,-3660000000000000000,110000000000000000,10230444249001843648,3547040,492149082071902⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3660000000000000000,-3640000000000000000,110000000000000000,10197410460702769264,3860946,529419734919364⟩ 4600000000000000000 false)
    (.tile ⟨-3640000000000000000,-3620000000000000000,110000000000000000,10164414002968976451,4202634,569285151140488⟩ 4600000000000000000 false))))))

def box32 : Grid :=
  (.pair
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨-3620000000000000000,-3600000000000000000,110000000000000000,10131455112410396188,4574563,611907630636399⟩ 4600000000000000000 false)
    (.tile ⟨-3600000000000000000,-3580000000000000000,110000000000000000,10098534026948127947,4979405,657458228001735⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3580000000000000000,-3560000000000000000,110000000000000000,10065650985813671053,5420076,706117124174765⟩ 4600000000000000000 false)
    (.tile ⟨-3560000000000000000,-3540000000000000000,110000000000000000,10032806229547931614,5899746,758074006917058⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-3540000000000000000,-3520000000000000000,110000000000000000,10000000000000000001,6421866,813528459815222⟩ 4600000000000000000 false)
    (.tile ⟨-3520000000000000000,-3500000000000000000,110000000000000000,9967232540325693850,6990191,872690359497733⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3500000000000000000,-3480000000000000000,110000000000000000,9934504094985861478,7608815,935780280632550⟩ 4600000000000000000 false)
    (.tile ⟨-3480000000000000000,-3460000000000000000,110000000000000000,9901814909744440556,8282185,1003029908327211⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨-3460000000000000000,-3440000000000000000,110000000000000000,9869165231666266860,9015147,1074682457424484⟩ 4600000000000000000 false)
    (.tile ⟨-3440000000000000000,-3420000000000000000,110000000000000000,9836555309114627834,9812976,1150993098112610⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3420000000000000000,-3400000000000000000,110000000000000000,9803985391748555694,10681413,1232229387278469⟩ 4600000000000000000 false)
    (.tile ⟨-3400000000000000000,-3380000000000000000,110000000000000000,9771455730519854706,11626704,1318671705012798⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-3380000000000000000,-3360000000000000000,110000000000000000,9738966577669857297,12655651,1410613695339664⟩ 4600000000000000000 false)
    (.tile ⟨-3360000000000000000,-3340000000000000000,110000000000000000,9706518186725903534,13775660,1508362710676134⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3340000000000000000,-3320000000000000000,110000000000000000,9674110812497538533,14994788,1612240258876980⟩ 4600000000000000000 false)
    (.tile ⟨-3320000000000000000,-3300000000000000000,110000000000000000,9641744711072422296,16321806,1722582452148677⟩ 4600000000000000000 false)))))
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨-3300000000000000000,-3280000000000000000,110000000000000000,9609420139811946413,17766266,1839740456787209⟩ 4600000000000000000 false)
    (.tile ⟨-3280000000000000000,-3260000000000000000,110000000000000000,9577137357346552076,19338558,1964080942591060⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3260000000000000000,-3240000000000000000,110000000000000000,9544896623570743787,21049995,2095986530955272⟩ 4600000000000000000 false)
    (.tile ⟨-3240000000000000000,-3220000000000000000,110000000000000000,9512698199637793115,22912895,2235856240400875⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-3220000000000000000,-3200000000000000000,110000000000000000,9480542347954126836,24940655,2384105928142014⟩ 4600000000000000000 false)
    (.tile ⟨-3200000000000000000,-3180000000000000000,110000000000000000,9448429332173393758,27147873,2541168726548755⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3180000000000000000,-3160000000000000000,110000000000000000,9416359417190204509,29550424,2707495472863675⟩ 4600000000000000000 false)
    (.tile ⟨-3160000000000000000,-3140000000000000000,110000000000000000,9384332869133538535,32165601,2883555130819789⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨-3140000000000000000,-3120000000000000000,110000000000000000,9352349955359812555,35012214,3069835202493053⟩ 4600000000000000000 false)
    (.tile ⟨-3120000000000000000,-3100000000000000000,110000000000000000,9320410944445604677,38110751,3266842128815540⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3100000000000000000,-3080000000000000000,110000000000000000,9288516106180028392,41483507,3475101676900048⟩ 4600000000000000000 false)
    (.tile ⟨-3080000000000000000,-3060000000000000000,110000000000000000,9256665711556750620,45154744,3695159312409774⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-3060000000000000000,-3040000000000000000,110000000000000000,9224860032765648003,49150884,3927580555227232⟩ 4600000000000000000 false)
    (.tile ⟨-3040000000000000000,-3020000000000000000,110000000000000000,9193099343184095614,53500675,4172951316254925⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3020000000000000000,-3000000000000000000,110000000000000000,9161383917367882256,58235418,4431878213443079⟩ 4600000000000000000 false)
    (.tile ⟨-3000000000000000000,-2980000000000000000,110000000000000000,9129714031041746527,63389181,4704988865088032⟩ 4600000000000000000 false))))))

def box64 : Grid :=
  (.pair
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨-2980000000000000000,-2970000000000000000,110000000000000000,9098089961089527820,66134658,4847065038297244⟩ 4600000000000000000 false)
    (.tile ⟨-2970000000000000000,-2960000000000000000,110000000000000000,9082295194094266926,68999044,4992932157767695⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-2960000000000000000,-2950000000000000000,110000000000000000,9066511985543926455,71987493,5142674697067604⟩ 4600000000000000000 false)
    (.tile ⟨-2950000000000000000,-2940000000000000000,110000000000000000,9050740370370358423,75105376,5296378487481376⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-2940000000000000000,-2930000000000000000,110000000000000000,9034980383575867124,78358298,5454130724060576⟩ 4600000000000000000 false)
    (.tile ⟨-2930000000000000000,-2920000000000000000,110000000000000000,9019232060232854628,81752108,5616019970854027⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-2920000000000000000,-2910000000000000000,110000000000000000,9003495435483459875,85292910,5782136165730614⟩ 4600000000000000000 false)
    (.tile ⟨-2910000000000000000,-2900000000000000000,110000000000000000,8987770544539191283,88987068,5952570624726344⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨-2900000000000000000,-2890000000000000000,110000000000000000,8972057422680552850,92841227,6127416045750230⟩ 4600000000000000000 false)
    (.tile ⟨-2890000000000000000,-2880000000000000000,110000000000000000,8956356105256663703,96862314,6306766511574788⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-2880000000000000000,-2870000000000000000,110000000000000000,8940666627684871032,101057562,6490717492498500⟩ 4600000000000000000 false)
    (.tile ⟨-2870000000000000000,-2860000000000000000,110000000000000000,8924989025450356389,105434510,6679365848049321⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-2860000000000000000,-2850000000000000000,110000000000000000,8909323334105735285,110001033,6872809828319506⟩ 4600000000000000000 false)
    (.tile ⟨-2850000000000000000,-2840000000000000000,110000000000000000,8893669589270650065,114765336,7071149074533286⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-2840000000000000000,-2820000000000000000,110000000000000000,8878027826631355987,124921927,7482918883125116⟩ 4600000000000000000 false)
    (.tile ⟨-2820000000000000000,-2800000000000000000,110000000000000000,8846780391015695608,135977367,7915500201449839⟩ 4600000000000000000 false)))))
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨-2800000000000000000,-2780000000000000000,110000000000000000,8815581314064894603,148011198,8369740129768670⟩ 4600000000000000000 false)
    (.tile ⟨-2780000000000000000,-2755000000000000000,110000000000000000,8784430883623255069,164561982,8969323660258257⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-2755000000000000000,-2725000000000000000,110000000000000000,8745561694893325650,186883706,9737751116475904⟩ 4600000000000000000 false)
    (.tile ⟨-2725000000000000000,-2685000000000000000,110000000000000000,8699020395402923722,221425349,10850488533272116⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-2685000000000000000,-2665000000000000000,110000000000000000,8637139572650167680,241021226,11446798219864027⟩ 4600000000000000000 false)
    (.tile ⟨-2665000000000000000,-2645000000000000000,110000000000000000,8606274496026870743,262351314,12071049890775919⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-2645000000000000000,-2625000000000000000,110000000000000000,8575460034862470854,285569091,12724254448391722⟩ 4600000000000000000 false)
    (.tile ⟨-2625000000000000000,-2600000000000000000,110000000000000000,8544696484521434737,317501765,13583046280358881⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨-2600000000000000000,-2580000000000000000,110000000000000000,8506314091358332007,345600293,14305189544473979⟩ 4600000000000000000 false)
    (.tile ⟨-2580000000000000000,-2560000000000000000,110000000000000000,8475666174906142225,376185507,15059700516688665⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-2560000000000000000,-2520000000000000000,110000000000000000,8445070135301451538,445715747,16670192727284754⟩ 4600000000000000000 false)
    (.tile ⟨-2520000000000000000,-2480000000000000000,110000000000000000,8384034883610386422,528097243,18423410828181574⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-2480000000000000000,-2440000000000000000,110000000000000000,8323210738244518722,625705288,20328464835586101⟩ 4600000000000000000 false)
    (.tile ⟨-2440000000000000000,-2400000000000000000,110000000000000000,8262600113499065200,741354202,22394648967299193⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-2400000000000000000,-2320000000000000000,110000000000000000,8202205435299185764,1040728918,27048239487845129⟩ 4600000000000000000 false)
    (.tile ⟨-2320000000000000000,-2240000000000000000,110000000000000000,8082073675913722671,1460997608,32460429915776022⟩ 4600000000000000000 false))))))

def box96 : Grid :=
  (.pair
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨-2240000000000000000,-2160000000000000000,110000000000000000,7962835071116768924,2050979887,38707048099814532⟩ 4600000000000000000 false)
    (.tile ⟨-2160000000000000000,-2080000000000000000,110000000000000000,7844509367068481363,2879209803,45861299533410671⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-2080000000000000000,-1920000000000000000,110000000000000000,7727116416346437894,5674102493,63156859243481542⟩ 4600000000000000000 false)
    (.tile ⟨-1920000000000000000,-1760000000000000000,110000000000000000,7495208528908503770,11182041422,84776750970544588⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-1760000000000000000,-1600000000000000000,110000000000000000,1984908882283727191,22036624579,110921334456438007⟩ 4600000000000000000 false)
    (.tile ⟨-1600000000000000000,-1440000000000000000,110000000000000000,995981225210863054,43427927558,141460593100960791⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-1440000000000000000,-1360000000000000000,110000000000000000,499760327687152935,60965079025,158225488513850167⟩ 4600000000000000000 false)
    (.tile ⟨-1360000000000000000,-1280000000000000000,110000000000000000,354011287146834889,85584120279,175848202337958750⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨-1280000000000000000,-1200000000000000000,110000000000000000,250768194345962429,120144876102,194186904002616900⟩ 4600000000000000000 false)
    (.tile ⟨-1200000000000000000,-1160000000000000000,110000000000000000,177634700815957725,142351251681,203572276749881494⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-1160000000000000000,-1120000000000000000,110000000000000000,149504922258265148,168662032532,213070075180157494⟩ 4600000000000000000 false)
    (.tile ⟨-1120000000000000000,-1080000000000000000,110000000000000000,125829704642620885,199835836234,222654467504525871⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-1080000000000000000,-1040000000000000000,110000000000000000,105903634766505286,236771495746,232298014134741741⟩ 4600000000000000000 false)
    (.tile ⟨-1040000000000000000,-960000000000000000,110000000000000000,89133006932615495,332385077078,251645432155057409⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-960000000000000000,-880000000000000000,110000000000000000,63138455046028178,466609554409,270865144170478970⟩ 4600000000000000000 false)
    (.tile ⟨-880000000000000000,-800000000000000000,110000000000000000,44724897720639820,655036870745,289692804983819919⟩ 4600000000000000000 false)))))
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨-800000000000000000,-720000000000000000,110000000000000000,31681429825203333,919555343056,307852589896042384⟩ 4600000000000000000 false)
    (.tile ⟨-720000000000000000,-640000000000000000,110000000000000000,22441930007195295,1290892275748,325063666856612379⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-640000000000000000,-560000000000000000,110000000000000000,15897017259046540,1812183334023,341047259672511236⟩ 4600000000000000000 false)
    (.tile ⟨-560000000000000000,-480000000000000000,110000000000000000,11260848100706857,2543983300714,355534061555363463⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-480000000000000000,-320000000000000000,110000000000000000,7976760764295141,5013470361126,379032160042416827⟩ 4600000000000000000 false)
    (.tile ⟨-320000000000000000,-160000000000000000,110000000000000000,4002557112945245,9880125872881,393870059305454386⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-160000000000000000,0,110000000000000000,2008392345240969,19470903917924,398944000000000000⟩ 4600000000000000000 false)
    (.tile ⟨0,360000000000000000,360000000000000000,1007765824675995,95593119450261,398944000000000000⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨360000000000000000,840000000000000000,360000000000000000,217825501778368,869508812028538,373912217264555729⟩ 4600000000000000000 false)
    (.tile ⟨840000000000000000,1640000000000000000,360000000000000000,29011704109106,34222742666504182,280345023392268826⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨1640000000000000000,2120000000000000000,360000000000000000,1007739701063,293650749891089027,103961565855589952⟩ 4600000000000000000 false)
    (.tile ⟨2120000000000000000,2280000000000000000,360000000000000000,134219002521,573219003175191769,42166314098322723⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨2280000000000000000,2320000000000000000,360000000000000000,68543979242,672099049877427504,29654736553114631⟩ 4600000000000000000 false)
    (.tile ⟨2320000000000000000,2340000000000000000,360000000000000000,57943956637,726634941645433755,27048239487845129⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨2340000000000000000,2360000000000000000,360000000000000000,53275503789,784711961898075523,25816709819516352⟩ 4600000000000000000 false)
    (.tile ⟨2360000000000000000,2380000000000000000,360000000000000000,48983180879,846416496603893871,24631398248139278⟩ 4600000000000000000 false))))))

def box128 : Grid :=
  (.pair
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨2380000000000000000,2400000000000000000,360000000000000000,45036683698,911813482452123608,23491109076349297⟩ 4600000000000000000 false)
    (.tile ⟨2400000000000000000,2420000000000000000,360000000000000000,41408149605,980942789758654197,22394648967299193⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨2420000000000000000,2440000000000000000,360000000000000000,38071960806,1053815638389104423,21340828700235750⟩ 4600000000000000000 false)
    (.tile ⟨2440000000000000000,2460000000000000000,360000000000000000,35004563495,1130411166956708795,20328464835586101⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨2460000000000000000,2480000000000000000,360000000000000000,32184301559,1210673291264897681,19356381290873540⟩ 4600000000000000000 false)
    (.tile ⟨2480000000000000000,2500000000000000000,360000000000000000,29591263688,1294507999819675584,18423410828181574⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨2500000000000000000,2520000000000000000,360000000000000000,27207142789,1381781239500680115,17528396453236721⟩ 4600000000000000000 false)
    (.tile ⟨2520000000000000000,2540000000000000000,360000000000000000,25015106747,1472317541842719431,16670192727284754⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨2540000000000000000,2560000000000000000,360000000000000000,22999679589,1565899528643404154,15847666993238568⟩ 4600000000000000000 false)
    (.tile ⟨2560000000000000000,2580000000000000000,360000000000000000,21146632208,1662268413388861583,15059700516688665⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨2580000000000000000,2590000000000000000,360000000000000000,19442881926,1711406115317790638,14305189544473979⟩ 4600000000000000000 false)
    (.tile ⟨2590000000000000000,2600000000000000000,360000000000000000,18643195443,1761125582646984016,13940139287748590⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨2600000000000000000,2610000000000000000,360000000000000000,17876400101,1811383709394006914,13583046280358881⟩ 4600000000000000000 false)
    (.tile ⟨2610000000000000000,2620000000000000000,360000000000000000,17141143090,1862135299786601237,13233777188238378⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨2620000000000000000,2630000000000000000,360000000000000000,16436127236,1913333213086307157,12892199782380954⟩ 4600000000000000000 false)
    (.tile ⟨2630000000000000000,2640000000000000000,360000000000000000,15760108715,1964928524274738064,12558182962880285⟩ 4600000000000000000 false)))))
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨2640000000000000000,2650000000000000000,360000000000000000,15111894867,2016870699587272216,12231596781166875⟩ 4600000000000000000 false)
    (.tile ⟨2650000000000000000,2660000000000000000,360000000000000000,14490342087,2069107785597567869,11912312461811914⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨2660000000000000000,2670000000000000000,360000000000000000,13894353799,2121586610531725114,11600202422714812⟩ 4600000000000000000 false)
    (.tile ⟨2670000000000000000,2680000000000000000,360000000000000000,13322878536,2174252996186058305,11295140294228152⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨2680000000000000000,2690000000000000000,360000000000000000,12774908077,2227051978635340437,10997000937447736⟩ 4600000000000000000 false)
    (.tile ⟨2690000000000000000,2700000000000000000,360000000000000000,12249475666,2279928035949337573,10705660461154015⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨2700000000000000000,2710000000000000000,360000000000000000,11745654314,2332825320905330098,10420996237724752⟩ 4600000000000000000 false)
    (.tile ⟨2710000000000000000,2720000000000000000,360000000000000000,11262555155,2385687896527089210,10142886918212752⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨2720000000000000000,2730000000000000000,360000000000000000,10799325888,2438459972534115517,9871212445954734⟩ 4600000000000000000 false)
    (.tile ⟨2730000000000000000,2740000000000000000,360000000000000000,10355149258,2491086140398156657,9605854069751628⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨2740000000000000000,2750000000000000000,360000000000000000,9929241633,2543511605023463131,9346694355711270⟩ 4600000000000000000 false)
    (.tile ⟨2750000000000000000,2760000000000000000,360000000000000000,9520851607,2595682410937406146,9093617197962132⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨2760000000000000000,2770000000000000000,360000000000000000,9129258676,2647545661094670840,8846507828765213⟩ 4600000000000000000 false)
    (.tile ⟨2770000000000000000,2780000000000000000,360000000000000000,8753771983,2699049726350869046,8605252827769169⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨2780000000000000000,2790000000000000000,360000000000000000,8393729070,2750144443966168405,8369740129768670⟩ 4600000000000000000 false)
    (.tile ⟨2790000000000000000,2800000000000000000,360000000000000000,8048494737,2800781303584722770,8139859032197649⟩ 4600000000000000000 false))))))

def box160 : Grid :=
  (.pair
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨2800000000000000000,2810000000000000000,360000000000000000,7717459906,2850913619255472021,7915500201449839⟩ 4600000000000000000 false)
    (.tile ⟨2810000000000000000,2820000000000000000,360000000000000000,7400040551,2900496686386366070,7696555678431931⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨2820000000000000000,2830000000000000000,360000000000000000,7095676666,2949487922653678030,7482918883125116⟩ 4600000000000000000 false)
    (.tile ⟨2830000000000000000,2840000000000000000,360000000000000000,6803831282,2997846992077462697,7274484618709069⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨2840000000000000000,2850000000000000000,360000000000000000,6523989508,3045535911787301825,7071149074533286⟩ 4600000000000000000 false)
    (.tile ⟨2850000000000000000,2860000000000000000,360000000000000000,6255657636,3092519141160578365,6872809828319506⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨2860000000000000000,2870000000000000000,360000000000000000,5998362264,3138763653151924241,6679365848049321⟩ 4600000000000000000 false)
    (.tile ⟨2870000000000000000,2880000000000000000,360000000000000000,5751649461,3184238988046788235,6490717492498500⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨2880000000000000000,2890000000000000000,360000000000000000,5515083963,3228917289866924849,6306766511574788⟩ 4600000000000000000 false)
    (.tile ⟨2890000000000000000,2900000000000000000,360000000000000000,5288248413,3272773325859349870,6127416045750230⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨2900000000000000000,2910000000000000000,360000000000000000,5070742620,3315784489791182531,5952570624726344⟩ 4600000000000000000 false)
    (.tile ⟨2910000000000000000,2920000000000000000,360000000000000000,4862182845,3357930789804171519,5782136165730614⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨2920000000000000000,2930000000000000000,360000000000000000,4662201142,3399194821659435098,5616019970854027⟩ 4600000000000000000 false)
    (.tile ⟨2930000000000000000,2940000000000000000,360000000000000000,4470444694,3439561728474076471,5454130724060576⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨2940000000000000000,2950000000000000000,360000000000000000,4286575195,3479019147988061973,5296378487481376⟩ 4600000000000000000 false)
    (.tile ⟨2950000000000000000,2960000000000000000,360000000000000000,4110268254,3517557148455844735,5142674697067604⟩ 4600000000000000000 false)))))
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨2960000000000000000,2970000000000000000,360000000000000000,3941212823,3555168154452603934,4992932157767695⟩ 4600000000000000000 false)
    (.tile ⟨2970000000000000000,2980000000000000000,360000000000000000,3779110648,3591846863710226834,4847065038297244⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨2980000000000000000,2990000000000000000,360000000000000000,3623675742,3627590156249772331,4704988865088032⟩ 4600000000000000000 false)
    (.tile ⟨2990000000000000000,3000000000000000000,360000000000000000,3474633878,3662396996965994352,4566620515991277⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨3000000000000000000,3010000000000000000,360000000000000000,3331722109,3696268332877823689,4431878213443079⟩ 4600000000000000000 false)
    (.tile ⟨3010000000000000000,3020000000000000000,360000000000000000,3194688306,3729206986164898632,4300681517142430⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨3020000000000000000,3030000000000000000,360000000000000000,3063290710,3761217544063290716,4172951316254925⟩ 4600000000000000000 false)
    (.tile ⟨3030000000000000000,3040000000000000000,360000000000000000,2937297497,3792306246649320072,4048609821216143⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨3040000000000000000,3050000000000000000,360000000000000000,2816486392,3822480873515860802,3927580555227232⟩ 4600000000000000000 false)
    (.tile ⟨3050000000000000000,3060000000000000000,360000000000000000,2700644250,3851750630146695549,3809788345193274⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨3060000000000000000,3070000000000000000,360000000000000000,2589566699,3880126034890904958,3695159312409774⟩ 4600000000000000000 false)
    (.tile ⟨3070000000000000000,3080000000000000000,360000000000000000,2483057771,3907618807220629067,3583620862793866⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨3080000000000000000,3090000000000000000,360000000000000000,2380929559,3934241757933359062,3475101676900048⟩ 4600000000000000000 false)
    (.tile ⟨3090000000000000000,3100000000000000000,360000000000000000,2283001882,3960337847391322301,3369531699486473⟩ 4618766784667968750 true))
    (.pair
    (.tile ⟨3100000000000000000,3110000000000000000,360000000000000000,2189101975,3986411544120992714,3266842128815540⟩ 4640004425048828125 true)
    (.tile ⟨3110000000000000000,3120000000000000000,360000000000000000,2099064172,4012445399138146397,3166965405779778⟩ 4661263656616210937 true))))))

def box192 : Grid :=
  (.pair
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨3120000000000000000,3130000000000000000,360000000000000000,2012729626,4038469155378579168,3069835202493053⟩ 4682564697265625000 true)
    (.tile ⟨3130000000000000000,3140000000000000000,360000000000000000,1929946024,4064466683748351391,2975386410858506⟩ 4703895568847656250 true))
    (.pair
    (.tile ⟨3140000000000000000,3160000000000000000,360000000000000000,1850567311,4116410266320811969,2883555130819789⟩ 4746663589477539062 true)
    (.tile ⟨3160000000000000000,3180000000000000000,360000000000000000,1701470152,4168254341745003628,2707495472863675⟩ 4789547119140625000 true)))
    (.pair
    (.pair
    (.tile ⟨3180000000000000000,3200000000000000000,360000000000000000,1564385505,4219992515054522762,2541168726548755⟩ 4832536315917968750 true)
    (.tile ⟨3200000000000000000,3220000000000000000,360000000000000000,1438345545,4271648896989953958,2384105928142014⟩ 4875643615722656250 true))
    (.pair
    (.tile ⟨3220000000000000000,3240000000000000000,360000000000000000,1322460420,4323202029336818711,2235856240400875⟩ 4918848419189453125 true)
    (.tile ⟨3240000000000000000,3260000000000000000,360000000000000000,1215911970,4374645756875528232,2095986530955272⟩ 4962141113281250000 true))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨3260000000000000000,3280000000000000000,360000000000000000,1117947953,4426004353777992949,1964080942591060⟩ 5005534820556640625 true)
    (.tile ⟨3280000000000000000,3300000000000000000,360000000000000000,1027876738,4477256575961290571,1839740456787209⟩ 5049008941650390625 true))
    (.pair
    (.tile ⟨3300000000000000000,3320000000000000000,360000000000000000,945062413,4528396414916016885,1722582452148677⟩ 5092554092407226562 true)
    (.tile ⟨3320000000000000000,3340000000000000000,360000000000000000,868920304,4579433080781365389,1612240258876980⟩ 5136172485351562500 true)))
    (.pair
    (.pair
    (.tile ⟨3340000000000000000,3360000000000000000,360000000000000000,798912837,4630375824396217249,1508362710676134⟩ 5179866638183593750 true)
    (.tile ⟨3360000000000000000,3380000000000000000,360000000000000000,734545759,4681218741771719621,1410613695339664⟩ 5223627624511718750 true))
    (.pair
    (.tile ⟨3380000000000000000,3400000000000000000,360000000000000000,675364628,4731940731561072439,1318671705012798⟩ 5267434692382812500 true)
    (.tile ⟨3400000000000000000,3420000000000000000,360000000000000000,620951625,4782566338739075344,1232229387278469⟩ 5311302490234375000 true)))))
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨3420000000000000000,3440000000000000000,360000000000000000,570922589,4833089725678903515,1150993098112610⟩ 5355222320556640625 true)
    (.tile ⟨3440000000000000000,3460000000000000000,360000000000000000,524924308,4883505058515013080,1074682457424484⟩ 5399185485839843750 true))
    (.pair
    (.tile ⟨3460000000000000000,3480000000000000000,360000000000000000,482632033,4933821777664227921,1003029908327211⟩ 5443195419311523437 true)
    (.tile ⟨3480000000000000000,3500000000000000000,360000000000000000,443747177,4984034094310640876,935780280632550⟩ 5487243652343750000 true)))
    (.pair
    (.pair
    (.tile ⟨3500000000000000000,3520000000000000000,360000000000000000,407995210,5034151532583526074,872690359497733⟩ 5531333999633789062 true)
    (.tile ⟨3520000000000000000,3540000000000000000,360000000000000000,375123719,5084153011065950724,813528459815222⟩ 5575445861816406250 true))
    (.pair
    (.tile ⟨3540000000000000000,3560000000000000000,360000000000000000,344900629,5134063443650487193,758074006917058⟩ 5619595642089843750 true)
    (.tile ⟨3560000000000000000,3580000000000000000,360000000000000000,317112565,5183861750112598382,706117124174765⟩ 5663762817382812500 true))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨3580000000000000000,3600000000000000000,360000000000000000,291563338,5233572994811766580,657458228001735⟩ 5707964324951171875 true)
    (.tile ⟨3600000000000000000,3620000000000000000,360000000000000000,268072570,5283176100944546857,611907630636399⟩ 5752179718017578125 true))
    (.pair
    (.tile ⟨3620000000000000000,3640000000000000000,360000000000000000,246474415,5332680822694188227,569285151140488⟩ 5796413726806640625 true)
    (.tile ⟨3640000000000000000,3660000000000000000,360000000000000000,226616385,5382097020085409091,529419734919364⟩ 5840671386718750000 true)))
    (.pair
    (.pair
    (.tile ⟨3660000000000000000,3680000000000000000,360000000000000000,208358286,5431403576997078140,492149082071902⟩ 5884932250976562500 true)
    (.tile ⟨3680000000000000000,3700000000000000000,360000000000000000,191571210,5480625967965076472,457319284804051⟩ 5929214477539062500 true))
    (.pair
    (.tile ⟨3700000000000000000,3720000000000000000,360000000000000000,176136642,5529743082013437130,424784474119563⟩ 5973497695922851562 true)
    (.tile ⟨3720000000000000000,3740000000000000000,360000000000000000,161945610,5578780606309166963,394406475942436⟩ 6017800598144531250 true))))))

def box224 : Grid :=
  (.pair
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨3740000000000000000,3760000000000000000,360000000000000000,148897926,5627717439938767193,366054476805217⟩ 6062102890014648437 true)
    (.tile ⟨3760000000000000000,3780000000000000000,360000000000000000,136901472,5676563773426216829,339604699194843⟩ 6106410522460937500 true))
    (.pair
    (.tile ⟨3780000000000000000,3800000000000000000,360000000000000000,125871552,5725314169601921356,314940086622443⟩ 6150716400146484375 true)
    (.tile ⟨3800000000000000000,3820000000000000000,360000000000000000,115730297,5773994793123546786,291949998423657⟩ 6195040283203125000 true)))
    (.pair
    (.pair
    (.tile ⟨3820000000000000000,3840000000000000000,360000000000000000,106406101,5822568725499582882,270529914330755⟩ 6239348526000976562 true)
    (.tile ⟨3840000000000000000,3860000000000000000,360000000000000000,97833144,5871062270145593268,250581148742196⟩ 6283661193847656250 true))
    (.pair
    (.tile ⟨3860000000000000000,3880000000000000000,360000000000000000,89950894,5919470186197878009,232010574692864⟩ 6327971649169921875 true)
    (.tile ⟨3880000000000000000,3900000000000000000,360000000000000000,82703703,5967787221864561722,214730357398662⟩ 6372273254394531250 true))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨3900000000000000000,3920000000000000000,360000000000000000,76040408,6016024137547529485,198657697334168⟩ 6416573181152343750 true)
    (.tile ⟨3920000000000000000,3960000000000000000,360000000000000000,69913961,6112237034746191007,183714582690109⟩ 6505142364501953125 true))
    (.pair
    (.tile ⟨3960000000000000000,4000000000000000000,360000000000000000,59102095,6208148677893772565,156927460556742⟩ 6593698501586914062 true)
    (.tile ⟨4000000000000000000,4040000000000000000,360000000000000000,49962231,6303735378918548996,133831823677271⟩ 6682206878662109375 true)))
    (.pair
    (.pair
    (.tile ⟨4040000000000000000,4080000000000000000,360000000000000000,42235806,6399006514754763294,113952793931417⟩ 6770662231445312500 true)
    (.tile ⟨4080000000000000000,4120000000000000000,360000000000000000,35704236,6493989038261551131,96871425936821⟩ 6859075698852539062 true))
    (.pair
    (.tile ⟨4120000000000000000,4160000000000000000,360000000000000000,30182744,6588678189767153440,82218876933410⟩ 6947431411743164062 true)
    (.tile ⟨4160000000000000000,4200000000000000000,360000000000000000,25515125,6683086667051990367,69671076507761⟩ 7035729598999023437 true)))))
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨4200000000000000000,4240000000000000000,360000000000000000,21569330,6777228354648192440,58943868441957⟩ 7123972320556640625 true)
    (.tile ⟨4240000000000000000,4280000000000000000,360000000000000000,18233736,6871084464762825633,49788596261124⟩ 7212133102416992187 true))
    (.pair
    (.tile ⟨4280000000000000000,4320000000000000000,360000000000000000,15413974,6964704810652923938,41988103817034⟩ 7300247421264648437 true)
    (.tile ⟨4320000000000000000,4360000000000000000,360000000000000000,13030277,7058055515869115825,35353122338135⟩ 7388276367187500000 true)))
    (.pair
    (.pair
    (.tile ⟨4360000000000000000,4400000000000000000,360000000000000000,11015207,7151154511788342812,29719015832464⟩ 7476227951049804687 true)
    (.tile ⟨4400000000000000000,4440000000000000000,360000000000000000,9311757,7244021059237513464,24942857416648⟩ 7564112014770507812 true))
    (.pair
    (.tile ⟨4440000000000000000,4520000000000000000,360000000000000000,7871737,7429070076241918106,20900810060376⟩ 7739661712646484375 true)
    (.tile ⟨4520000000000000000,4600000000000000000,360000000000000000,5625339,7613220347938816899,14605362775390⟩ 7914889526367187500 true))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨4600000000000000000,4680000000000000000,360000000000000000,4020005,7796541954976378407,10141031095965⟩ 8089813156127929687 true)
    (.tile ⟨4680000000000000000,4760000000000000000,360000000000000000,2872797,7979078053462412222,6996364323325⟩ 8264431076049804687 true))
    (.pair
    (.tile ⟨4760000000000000000,4840000000000000000,360000000000000000,2052972,8160860944814932895,4796045070531⟩ 8438736267089843750 true)
    (.tile ⟨4840000000000000000,4920000000000000000,360000000000000000,1467105,8341920052189637587,3266740469331⟩ 8612722930908203125 true)))
    (.pair
    (.pair
    (.tile ⟨4920000000000000000,5000000000000000000,360000000000000000,1048431,8522319168636936883,2210887011728⟩ 8786420822143554687 true)
    (.tile ⟨5000000000000000000,5150000000000000000,360000000000000000,749236,8858830525240204813,1486753615720⟩ 9111274528503417968 true))
    (.pair
    (.tile ⟨5150000000000000000,5250000000000000000,360000000000000000,399038,9082011928555770984,694437786788⟩ 9327273845672607421 true)
    (.tile ⟨5250000000000000000,5450000000000000000,360000000000000000,262189,9525859443399675366,412858225618⟩ 9757986450195312500 true))))))

def box256 : Grid :=
  (.pair
    (.pair
    (.tile ⟨5450000000000000000,5650000000000000000,360000000000000000,113192,9966631425632666009,141614405073⟩ 10187039470672607421 true)
    (.tile ⟨5650000000000000000,6250000000000000000,360000000000000000,48867,11273579797664354175,46670486493⟩ 11465322494506835937 true))
    (.pair
    (.tile ⟨6250000000000000000,6850000000000000000,360000000000000000,3932,12562374903533604396,1314067238⟩ 12732374286651611327 true)
    (.tile ⟨6850000000000000000,10000000000000000000,360000000000000000,318,19161758984329386521,25813627⟩ 19269638061523437500 true)))

def data : Grid := (.pair (.pair (.pair box0 box32) (.pair box64 box96)) (.pair (.pair box128 box160) (.pair box192 (.pair box224 box256))))

theorem cost₀ : data.test 0 40000000000000000 = true ∧
    data.due 0 40000000000000000 1200000000000000000 ≤ 594299999000000000 := by decide +kernel
end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Row1

end

noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Row1
set_option maxHeartbeats 0
set_option maxRecDepth 32000
set_option Elab.async false

theorem envelope : data.survey 360000000000000000 135000000000000000 110000000000000000 11000000000000000000 = true := by decide +kernel

theorem ends : data.left = -10000000000000000000 ∧ data.right = 10000000000000000000 := by decide +kernel

theorem cost1 : data.test 40000000000000000 102000000000000000 = true ∧
    data.due 40000000000000000 102000000000000000 1204000000000000000 ≤ 593403999000000000 := by decide +kernel

theorem cost2 : data.test 102000000000000000 187000000000000000 = true ∧
    data.due 102000000000000000 187000000000000000 1091000000000000000 ≤ 618715999000000000 := by decide +kernel

end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Row1

end

noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Row1
set_option maxHeartbeats 0
set_option maxRecDepth 32000
set_option Elab.async false

theorem cost3 : data.test 187000000000000000 287000000000000000 = true ∧
    data.due 187000000000000000 287000000000000000 930000000000000000 ≤ 654779999000000000 := by decide +kernel

theorem cost4 : data.test 287000000000000000 360000000000000000 = true ∧
    data.due 287000000000000000 360000000000000000 741000000000000000 ≤ 697115999000000000 := by decide +kernel

theorem coverage : Cover 2.8 0.36 0.135 0.11 11 0 0.36 := by
  have hv := Grid.survey_valid (by norm_num [coeff,scale])
    (by norm_num [coeff,scale]) (by norm_num [coeff,scale]) envelope
  have hw := full_width ends
  have h0 := covered (D:=2800000000000000000) hv hw cost₀ (by decide +kernel)
  have h1 := covered (D:=2800000000000000000) hv hw cost1 (by decide +kernel)
  have h2 := covered (D:=2800000000000000000) hv hw cost2 (by decide +kernel)
  have h3 := covered (D:=2800000000000000000) hv hw cost3 (by decide +kernel)
  have h4 := covered (D:=2800000000000000000) hv hw cost4 (by decide +kernel)
  have hx := h0.join h1
  have hx := hx.join h2
  have hx := hx.join h3
  have hx := hx.join h4
  norm_num [coeff,scale] at hx ⊢
  exact hx

end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Row1

end

end

-- V14NewFeesRow2 2e5baedcba7def1572c6beb351733e1d3a0c0f0c5ec8515bf1c3b0ea35aebcaa
section

noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Row2
set_option maxHeartbeats 0
set_option maxRecDepth 32000
set_option Elab.async false

def box0 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨-10000000000000000000,-6350000000000000000,110000000000000000,21789653503506148235,39,699863524⟩ 4600000000000000000 false)
  (.tile ⟨-6350000000000000000,-5750000000000000000,110000000000000000,14951431056764709877,422,26393405620⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-5750000000000000000,-5350000000000000000,110000000000000000,13866551624107613507,2268,243010834691⟩ 4600000000000000000 false)
  (.tile ⟨-5350000000000000000,-5150000000000000000,110000000000000000,13152664837964819249,5261,694437786788⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-5150000000000000000,-5000000000000000000,110000000000000000,12798897987986881746,9890,1486753615720⟩ 4600000000000000000 false)
  (.tile ⟨-5000000000000000000,-4840000000000000000,110000000000000000,12535075227035751791,19398,3266740469331⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-4840000000000000000,-4680000000000000000,110000000000000000,12255161919842132721,38040,6996364323325⟩ 4600000000000000000 false)
  (.tile ⟨-4680000000000000000,-4600000000000000000,110000000000000000,11976873388154730031,53271,10141031095965⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨-4600000000000000000,-4520000000000000000,110000000000000000,11838364768322435087,74603,14605362775390⟩ 4600000000000000000 false)
  (.tile ⟨-4520000000000000000,-4440000000000000000,110000000000000000,11700294544421471560,104478,20900810060376⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-4440000000000000000,-4360000000000000000,110000000000000000,11562674060133907894,146315,29719015832464⟩ 4600000000000000000 false)
  (.tile ⟨-4360000000000000000,-4280000000000000000,110000000000000000,11425514961409344337,204908,41988103817034⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-4280000000000000000,-4240000000000000000,110000000000000000,11288829201603558527,242489,49788596261124⟩ 4600000000000000000 false)
  (.tile ⟨-4240000000000000000,-4200000000000000000,110000000000000000,11220667644480337472,286961,58943868441957⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-4200000000000000000,-4160000000000000000,110000000000000000,11152629046350250628,339592,69671076507761⟩ 4600000000000000000 false)
  (.tile ⟨-4160000000000000000,-4120000000000000000,110000000000000000,11084714989959393784,401876,82218876933410⟩ 4600000000000000000 false)))))
  (.pair (.pair (.pair (.pair (.tile ⟨-4120000000000000000,-4080000000000000000,110000000000000000,11016927078122206835,475584,96871425936821⟩ 4600000000000000000 false)
  (.tile ⟨-4080000000000000000,-4040000000000000000,110000000000000000,10949266933843673646,562809,113952793931417⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-4040000000000000000,-4000000000000000000,110000000000000000,10881736200434732592,666034,133831823677271⟩ 4600000000000000000 false)
  (.tile ⟨-4000000000000000000,-3960000000000000000,110000000000000000,10814336541620465263,788189,156927460556742⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-3960000000000000000,-3920000000000000000,110000000000000000,10747069641640616062,932748,183714582690109⟩ 4600000000000000000 false)
  (.tile ⟨-3920000000000000000,-3880000000000000000,110000000000000000,10679937205341980450,1103821,214730357398662⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3880000000000000000,-3840000000000000000,110000000000000000,10612940958262184550,1306272,250581148742196⟩ 4600000000000000000 false)
  (.tile ⟨-3840000000000000000,-3800000000000000000,110000000000000000,10546082646704363700,1545852,291949998423657⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨-3800000000000000000,-3760000000000000000,110000000000000000,10479364037802232354,1829375,339604699194843⟩ 4600000000000000000 false)
  (.tile ⟨-3760000000000000000,-3740000000000000000,110000000000000000,10412786919575022553,1990077,366054476805217⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3740000000000000000,-3720000000000000000,110000000000000000,10379551983942528980,2164898,394406475942436⟩ 4600000000000000000 false)
  (.tile ⟨-3720000000000000000,-3700000000000000000,110000000000000000,10346353100971753027,2355073,424784474119563⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-3700000000000000000,-3680000000000000000,110000000000000000,10313190500057024609,2561958,457319284804051⟩ 4600000000000000000 false)
  (.tile ⟨-3680000000000000000,-3660000000000000000,110000000000000000,10280064411904275893,2787015,492149082071902⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3660000000000000000,-3640000000000000000,110000000000000000,10246975068531420194,3031841,529419734919364⟩ 4600000000000000000 false)
  (.tile ⟨-3640000000000000000,-3620000000000000000,110000000000000000,10213922703268532933,3298175,569285151140488⟩ 4600000000000000000 false))))))

def box32 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨-3620000000000000000,-3600000000000000000,110000000000000000,10180907550757829981,3587907,611907630636399⟩ 4600000000000000000 false)
  (.tile ⟨-3600000000000000000,-3580000000000000000,110000000000000000,10147929846953438622,3903089,657458228001735⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3580000000000000000,-3560000000000000000,110000000000000000,10114989829120956324,4245958,706117124174765⟩ 4600000000000000000 false)
  (.tile ⟨-3560000000000000000,-3540000000000000000,110000000000000000,10082087735836792478,4618948,758074006917058⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-3540000000000000000,-3520000000000000000,110000000000000000,10049223806987288156,5024704,813528459815222⟩ 4600000000000000000 false)
  (.tile ⟨-3520000000000000000,-3500000000000000000,110000000000000000,10016398283767608947,5466101,872690359497733⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3500000000000000000,-3480000000000000000,110000000000000000,9983611408680405837,5946276,935780280632550⟩ 4600000000000000000 false)
  (.tile ⟨-3480000000000000000,-3460000000000000000,110000000000000000,9950863425534239049,6468631,1003029908327211⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨-3460000000000000000,-3440000000000000000,110000000000000000,9918154579441759739,7036873,1074682457424484⟩ 4600000000000000000 false)
  (.tile ⟨-3440000000000000000,-3420000000000000000,110000000000000000,9885485116817644364,7655033,1150993098112610⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3420000000000000000,-3400000000000000000,110000000000000000,9852855285376276492,8327496,1232229387278469⟩ 4600000000000000000 false)
  (.tile ⟨-3400000000000000000,-3380000000000000000,110000000000000000,9820265334129170805,9059032,1318671705012798⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-3380000000000000000,-3360000000000000000,110000000000000000,9787715513382133953,9854829,1410613695339664⟩ 4600000000000000000 false)
  (.tile ⟨-3360000000000000000,-3340000000000000000,110000000000000000,9755206074732156934,10720535,1508362710676134⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3340000000000000000,-3320000000000000000,110000000000000000,9722737271064033557,11662288,1612240258876980⟩ 4600000000000000000 false)
  (.tile ⟨-3320000000000000000,-3300000000000000000,110000000000000000,9690309356546699584,12686771,1722582452148677⟩ 4600000000000000000 false)))))
  (.pair (.pair (.pair (.pair (.tile ⟨-3300000000000000000,-3280000000000000000,110000000000000000,9657922586629287034,13801251,1839740456787209⟩ 4600000000000000000 false)
  (.tile ⟨-3280000000000000000,-3260000000000000000,110000000000000000,9625577218036888153,15013633,1964080942591060⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3260000000000000000,-3240000000000000000,110000000000000000,9593273508766023466,16332518,2095986530955272⟩ 4600000000000000000 false)
  (.tile ⟨-3240000000000000000,-3220000000000000000,110000000000000000,9561011718079808347,17767262,2235856240400875⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-3220000000000000000,-3200000000000000000,110000000000000000,9528792106502812454,19328041,2384105928142014⟩ 4600000000000000000 false)
  (.tile ⟨-3200000000000000000,-3180000000000000000,110000000000000000,9496614935815606391,21025930,2541168726548755⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3180000000000000000,-3160000000000000000,110000000000000000,9464480469048989902,22872969,2707495472863675⟩ 4600000000000000000 false)
  (.tile ⟨-3160000000000000000,-3140000000000000000,110000000000000000,9432388970477895897,24882265,2883555130819789⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨-3140000000000000000,-3120000000000000000,110000000000000000,9400340705614964560,27068067,3069835202493053⟩ 4600000000000000000 false)
  (.tile ⟨-3120000000000000000,-3100000000000000000,110000000000000000,9368335941203781803,29445884,3266842128815540⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3100000000000000000,-3080000000000000000,110000000000000000,9336374945211776272,32032584,3475101676900048⟩ 4600000000000000000 false)
  (.tile ⟨-3080000000000000000,-3060000000000000000,110000000000000000,9304457986822769127,34846513,3695159312409774⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-3060000000000000000,-3040000000000000000,110000000000000000,9272585336429170791,37907635,3927580555227232⟩ 4600000000000000000 false)
  (.tile ⟨-3040000000000000000,-3020000000000000000,110000000000000000,9240757265623818846,41237663,4172951316254925⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3020000000000000000,-3000000000000000000,110000000000000000,9208974047191451262,44860221,4431878213443079⟩ 4600000000000000000 false)
  (.tile ⟨-3000000000000000000,-2980000000000000000,110000000000000000,9177235955099809131,48801005,4704988865088032⟩ 4600000000000000000 false))))))

def box64 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨-2980000000000000000,-2970000000000000000,110000000000000000,9145543264490363075,50899375,4847065038297244⟩ 4600000000000000000 false)
  (.tile ⟨-2970000000000000000,-2960000000000000000,110000000000000000,9129714031041746527,53087971,4992932157767695⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2960000000000000000,-2950000000000000000,110000000000000000,9113896251668657508,55370675,5142674697067604⟩ 4600000000000000000 false)
  (.tile ⟨-2950000000000000000,-2940000000000000000,110000000000000000,9098089961089527820,57751531,5296378487481376⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-2940000000000000000,-2930000000000000000,110000000000000000,9082295194094266926,60234759,5454130724060576⟩ 4600000000000000000 false)
  (.tile ⟨-2930000000000000000,-2920000000000000000,110000000000000000,9066511985543926455,62824763,5616019970854027⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2920000000000000000,-2910000000000000000,110000000000000000,9050740370370358423,65526134,5782136165730614⟩ 4600000000000000000 false)
  (.tile ⟨-2910000000000000000,-2900000000000000000,110000000000000000,9034980383575867124,68343658,5952570624726344⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨-2900000000000000000,-2890000000000000000,110000000000000000,9019232060232854628,71282333,6127416045750230⟩ 4600000000000000000 false)
  (.tile ⟨-2890000000000000000,-2880000000000000000,110000000000000000,9003495435483459875,74347366,6306766511574788⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2880000000000000000,-2870000000000000000,110000000000000000,8987770544539191283,77544192,6490717492498500⟩ 4600000000000000000 false)
  (.tile ⟨-2870000000000000000,-2860000000000000000,110000000000000000,8972057422680552850,80878475,6679365848049321⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-2860000000000000000,-2850000000000000000,110000000000000000,8956356105256663703,84356129,6872809828319506⟩ 4600000000000000000 false)
  (.tile ⟨-2850000000000000000,-2840000000000000000,110000000000000000,8940666627684871032,87983316,7071149074533286⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2840000000000000000,-2820000000000000000,110000000000000000,8924989025450356389,95712286,7482918883125116⟩ 4600000000000000000 false)
  (.tile ⟨-2820000000000000000,-2800000000000000000,110000000000000000,8893669589270650065,104120217,7915500201449839⟩ 4600000000000000000 false)))))
  (.pair (.pair (.pair (.pair (.tile ⟨-2800000000000000000,-2780000000000000000,110000000000000000,8862398081940300495,113266749,8369740129768670⟩ 4600000000000000000 false)
  (.tile ⟨-2780000000000000000,-2755000000000000000,110000000000000000,8831174789741083414,125837954,8969323660258257⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2755000000000000000,-2725000000000000000,110000000000000000,8792213914843318560,142778466,9737751116475904⟩ 4600000000000000000 false)
  (.tile ⟨-2725000000000000000,-2685000000000000000,110000000000000000,8745561694893325650,168965275,10850488533272116⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-2685000000000000000,-2665000000000000000,110000000000000000,8683531447714276658,183808180,11446798219864027⟩ 4600000000000000000 false)
  (.tile ⟨-2665000000000000000,-2645000000000000000,110000000000000000,8652590999706927498,199954974,12071049890775919⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2645000000000000000,-2625000000000000000,110000000000000000,8621700725830944312,217520198,12724254448391722⟩ 4600000000000000000 false)
  (.tile ⟨-2625000000000000000,-2600000000000000000,110000000000000000,8590860920073240134,241662249,13583046280358881⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨-2600000000000000000,-2580000000000000000,110000000000000000,8552382583030404967,262891288,14305189544473979⟩ 4600000000000000000 false)
  (.tile ⟨-2580000000000000000,-2560000000000000000,110000000000000000,8521657410179414160,285985211,15059700516688665⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2560000000000000000,-2520000000000000000,110000000000000000,8490983667184013637,338437393,16670192727284754⟩ 4600000000000000000 false)
  (.tile ⟨-2520000000000000000,-2480000000000000000,110000000000000000,8429791662735107252,400509764,18423410828181574⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-2480000000000000000,-2440000000000000000,110000000000000000,8368808961948032616,473966754,20328464835586101⟩ 4600000000000000000 false)
  (.tile ⟨-2440000000000000000,-2400000000000000000,110000000000000000,8308037969930475026,560896402,22394648967299193⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2400000000000000000,-2320000000000000000,110000000000000000,8247481103952628438,785510901,27048239487845129⟩ 4600000000000000000 false)
  (.tile ⟨-2320000000000000000,-2240000000000000000,110000000000000000,8127019475689560414,1100073724,32460429915776022⟩ 4600000000000000000 false))))))

def box96 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨-2240000000000000000,-2160000000000000000,110000000000000000,8007443630573917974,1540605277,38707048099814532⟩ 4600000000000000000 false)
  (.tile ⟨-2160000000000000000,-2080000000000000000,110000000000000000,7888773267333985593,2157550574,45861299533410671⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2080000000000000000,-1920000000000000000,110000000000000000,7771028202150975164,4231557380,63156859243481542⟩ 4600000000000000000 false)
  (.tile ⟨-1920000000000000000,-1760000000000000000,110000000000000000,7538393634760106699,8299263250,84776750970544588⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-1760000000000000000,-1600000000000000000,110000000000000000,1919174982779938789,16277170132,110921334456438007⟩ 4600000000000000000 false)
  (.tile ⟨-1600000000000000000,-1440000000000000000,110000000000000000,962997479269428080,31924074887,141460593100960791⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-1440000000000000000,-1360000000000000000,110000000000000000,483209847224056258,44708289108,158225488513850167⟩ 4600000000000000000 false)
  (.tile ⟨-1360000000000000000,-1280000000000000000,110000000000000000,342287553607457666,62612031354,175848202337958750⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨-1280000000000000000,-1200000000000000000,110000000000000000,242463545287479954,87685453187,194186904002616900⟩ 4600000000000000000 false)
  (.tile ⟨-1200000000000000000,-1160000000000000000,110000000000000000,171752001614319587,103767758187,203572276749881494⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-1160000000000000000,-1120000000000000000,110000000000000000,144553792302172946,122799704266,213070075180157494⟩ 4600000000000000000 false)
  (.tile ⟨-1120000000000000000,-1080000000000000000,110000000000000000,121662622971845680,145322282590,222654467504525871⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-1080000000000000000,-1040000000000000000,110000000000000000,102396441473522751,171975707078,232298014134741741⟩ 4600000000000000000 false)
  (.tile ⟨-1040000000000000000,-960000000000000000,110000000000000000,86181203763394530,240844591904,251645432155057409⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-960000000000000000,-880000000000000000,110000000000000000,61047509179034477,337292516332,270865144170478970⟩ 4600000000000000000 false)
  (.tile ⟨-880000000000000000,-800000000000000000,110000000000000000,43243750607709931,472363707312,289692804983819919⟩ 4600000000000000000 false)))))
  (.pair (.pair (.pair (.pair (.tile ⟨-800000000000000000,-720000000000000000,110000000000000000,30632241098316236,661525132681,307852589896042384⟩ 4600000000000000000 false)
  (.tile ⟨-720000000000000000,-640000000000000000,110000000000000000,21698724280784591,926437618759,325063666856612379⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-640000000000000000,-560000000000000000,110000000000000000,15370558335815094,1297436223009,341047259672511236⟩ 4600000000000000000 false)
  (.tile ⟨-560000000000000000,-480000000000000000,110000000000000000,10887924432482926,1817003885714,355534061555363463⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-480000000000000000,-320000000000000000,110000000000000000,7712595679227497,3563653794766,379032160042416827⟩ 4600000000000000000 false)
  (.tile ⟨-320000000000000000,-160000000000000000,110000000000000000,3870005080890447,6989322084223,393870059305454386⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-160000000000000000,0,110000000000000000,1941880742498478,13708007958631,398944000000000000⟩ 4600000000000000000 false)
  (.tile ⟨0,360000000000000000,390000000000000000,974391807457714,66547424687459,398944000000000000⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨360000000000000000,840000000000000000,390000000000000000,210264587706107,605342002809367,373912217264555729⟩ 4600000000000000000 false)
  (.tile ⟨840000000000000000,1640000000000000000,390000000000000000,28004682433187,23878088318179274,280345023392268826⟩ 4600000000000000000 false))
  (.pair (.tile ⟨1640000000000000000,2120000000000000000,390000000000000000,972760172841,208468180756871352,103961565855589952⟩ 4600000000000000000 false)
  (.tile ⟨2120000000000000000,2280000000000000000,390000000000000000,129560143312,414749527870936913,42166314098322723⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨2280000000000000000,2320000000000000000,390000000000000000,66164757649,489617436321957629,29654736553114631⟩ 4600000000000000000 false)
  (.tile ⟨2320000000000000000,2340000000000000000,390000000000000000,55932671119,531349319907231780,27048239487845129⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2340000000000000000,2360000000000000000,390000000000000000,51426264361,576139597268833856,25816709819516352⟩ 4600000000000000000 false)
  (.tile ⟨2360000000000000000,2380000000000000000,390000000000000000,47282931741,624126313325092485,24631398248139278⟩ 4600000000000000000 false))))))

def box128 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨2380000000000000000,2400000000000000000,390000000000000000,43473420936,675438948607969455,23491109076349297⟩ 4600000000000000000 false)
  (.tile ⟨2400000000000000000,2420000000000000000,390000000000000000,39970836441,730195473206152241,22394648967299193⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2420000000000000000,2440000000000000000,390000000000000000,36750449680,788499146133758865,21340828700235750⟩ 4600000000000000000 false)
  (.tile ⟨2440000000000000000,2460000000000000000,390000000000000000,33789524418,850435105464370421,20328464835586101⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨2460000000000000000,2480000000000000000,390000000000000000,31067156245,916066812699156518,19356381290873540⟩ 4600000000000000000 false)
  (.tile ⟨2480000000000000000,2500000000000000000,390000000000000000,28564124991,985432434539902745,18423410828181574⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2500000000000000000,2520000000000000000,390000000000000000,26262759018,1058541264800937468,17528396453236721⟩ 4600000000000000000 false)
  (.tile ⟨2520000000000000000,2540000000000000000,390000000000000000,24146810468,1135370307629916446,16670192727284754⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨2540000000000000000,2560000000000000000,390000000000000000,22201340553,1215861159114143831,15847666993238568⟩ 4600000000000000000 false)
  (.tile ⟨2560000000000000000,2580000000000000000,390000000000000000,20412614071,1299917335508651842,15059700516688665⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2580000000000000000,2590000000000000000,390000000000000000,18768002455,1343241332276972079,14305189544473979⟩ 4600000000000000000 false)
  (.tile ⟨2590000000000000000,2600000000000000000,390000000000000000,17996073790,1387402201265174289,13940139287748590⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨2600000000000000000,2610000000000000000,390000000000000000,17255894586,1432376372008672057,13583046280358881⟩ 4600000000000000000 false)
  (.tile ⟨2610000000000000000,2620000000000000000,390000000000000000,16546158991,1478137646896455510,13233777188238378⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2620000000000000000,2630000000000000000,390000000000000000,15865614855,1524657210320155062,12892199782380954⟩ 4600000000000000000 false)
  (.tile ⟨2630000000000000000,2640000000000000000,390000000000000000,15213061529,1571903654325485596,12558182962880285⟩ 4600000000000000000 false)))))
  (.pair (.pair (.pair (.pair (.tile ⟨2640000000000000000,2650000000000000000,390000000000000000,14587347752,1619843021345927246,12231596781166875⟩ 4600000000000000000 false)
  (.tile ⟨2650000000000000000,2660000000000000000,390000000000000000,13987369613,1668438864361362301,11912312461811914⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2660000000000000000,2670000000000000000,390000000000000000,13412068601,1717652324796017878,11600202422714812⟩ 4600000000000000000 false)
  (.tile ⟨2670000000000000000,2680000000000000000,390000000000000000,12860429746,1767442228157504691,11295140294228152⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨2680000000000000000,2690000000000000000,390000000000000000,12331479822,1817765197179930872,10997000937447736⟩ 4600000000000000000 false)
  (.tile ⟨2690000000000000000,2700000000000000000,390000000000000000,11824285630,1868575782172745421,10705660461154015⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2700000000000000000,2710000000000000000,390000000000000000,11337952359,1919826607943159289,10420996237724752⟩ 4600000000000000000 false)
  (.tile ⟨2710000000000000000,2720000000000000000,390000000000000000,10871621995,1971468536360402917,10142886918212752⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨2720000000000000000,2730000000000000000,390000000000000000,10424471822,2023450843704144466,9871212445954734⟩ 4600000000000000000 false)
  (.tile ⟨2730000000000000000,2740000000000000000,390000000000000000,9995712952,2075721411373438772,9605854069751628⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2740000000000000000,2750000000000000000,390000000000000000,9584588954,2128226928629712734,9346694355711270⟩ 4600000000000000000 false)
  (.tile ⟨2750000000000000000,2760000000000000000,390000000000000000,9190374503,2180913105695548443,9093617197962132⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨2760000000000000000,2770000000000000000,390000000000000000,8812374107,2233724895509397802,8846507828765213⟩ 4600000000000000000 false)
  (.tile ⟨2770000000000000000,2780000000000000000,390000000000000000,8449920886,2286606722147246959,8605252827769169⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2780000000000000000,2790000000000000000,390000000000000000,8102375378,2339502713987019476,8369740129768670⟩ 4600000000000000000 false)
  (.tile ⟨2790000000000000000,2800000000000000000,390000000000000000,7769124431,2392356939544198892,8139859032197649⟩ 4600000000000000000 false))))))

def box160 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨2800000000000000000,2810000000000000000,390000000000000000,7449580109,2445113643801229524,7915500201449839⟩ 4600000000000000000 false)
  (.tile ⟨2810000000000000000,2820000000000000000,390000000000000000,7143178658,2497717482978370738,7696555678431931⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2820000000000000000,2830000000000000000,390000000000000000,6849379511,2550113755637533916,7482918883125116⟩ 4600000000000000000 false)
  (.tile ⟨2830000000000000000,2840000000000000000,390000000000000000,6567664335,2602248628037245785,7274484618709069⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨2840000000000000000,2850000000000000000,390000000000000000,6297536114,2654069351843810797,7071149074533286⟩ 4600000000000000000 false)
  (.tile ⟨2850000000000000000,2860000000000000000,390000000000000000,6038518277,2705524472357476149,6872809828319506⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2860000000000000000,2870000000000000000,390000000000000000,5790153853,2756564025469126984,6679365848049321⟩ 4600000000000000000 false)
  (.tile ⟨2870000000000000000,2880000000000000000,390000000000000000,5552004667,2807139721956692331,6490717492498500⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨2880000000000000000,2890000000000000000,390000000000000000,5323650565,2857205117700847148,6306766511574788⟩ 4600000000000000000 false)
  (.tile ⟨2890000000000000000,2900000000000000000,390000000000000000,5104688676,2906715768623396977,6127416045750230⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2900000000000000000,2910000000000000000,390000000000000000,4894732699,2955629369507273391,5952570624726344⟩ 4600000000000000000 false)
  (.tile ⟨2910000000000000000,2920000000000000000,390000000000000000,4693412217,3003905875952068903,5782136165730614⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨2920000000000000000,2930000000000000000,390000000000000000,4500372055,3051507608883580186,5616019970854027⟩ 4600000000000000000 false)
  (.tile ⟨2930000000000000000,2940000000000000000,390000000000000000,4315271640,3098399341445930519,5454130724060576⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2940000000000000000,2950000000000000000,390000000000000000,4137784413,3144548368153515652,5296378487481376⟩ 4600000000000000000 false)
  (.tile ⟨2950000000000000000,2960000000000000000,390000000000000000,3967597241,3189924556374296307,5142674697067604⟩ 4600000000000000000 false)))))
  (.pair (.pair (.pair (.pair (.tile ⟨2960000000000000000,2970000000000000000,390000000000000000,3804409872,3234500380587046506,4992932157767695⟩ 4600000000000000000 false)
  (.tile ⟨2970000000000000000,2980000000000000000,390000000000000000,3647934405,3278250939801740965,4847065038297244⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2980000000000000000,2990000000000000000,390000000000000000,3497894781,3321153958862251600,4704988865088032⟩ 4600000000000000000 false)
  (.tile ⟨2990000000000000000,3000000000000000000,390000000000000000,3354026290,3363189774373042789,4566620515991277⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨3000000000000000000,3010000000000000000,390000000000000000,3216075115,3404341306211617062,4431878213443079⟩ 4600000000000000000 false)
  (.tile ⟨3010000000000000000,3020000000000000000,390000000000000000,3083797875,3444594015622642077,4300681517142430⟩ 4600000000000000000 false))
  (.pair (.tile ⟨3020000000000000000,3030000000000000000,390000000000000000,2956961204,3483935850970686580,4172951316254925⟩ 4600000000000000000 false)
  (.tile ⟨3030000000000000000,3040000000000000000,390000000000000000,2835341326,3522357182303808521,4048609821216143⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨3040000000000000000,3050000000000000000,390000000000000000,2718723681,3559850725970318825,3927580555227232⟩ 4600000000000000000 false)
  (.tile ⟨3050000000000000000,3060000000000000000,390000000000000000,2606902521,3596411460393291546,3809788345193274⟩ 4600000000000000000 false))
  (.pair (.tile ⟨3060000000000000000,3070000000000000000,390000000000000000,2499680569,3632036534321163187,3695159312409774⟩ 4600000000000000000 false)
  (.tile ⟨3070000000000000000,3080000000000000000,390000000000000000,2396868660,3666725168684987090,3583620862793866⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨3080000000000000000,3090000000000000000,390000000000000000,2298285407,3700478553233617948,3475101676900048⟩ 4600000000000000000 false)
  (.tile ⟨3090000000000000000,3100000000000000000,390000000000000000,2203756886,3733299739127825351,3369531699486473⟩ 4600000000000000000 false))
  (.pair (.tile ⟨3100000000000000000,3110000000000000000,390000000000000000,2113116327,3765193528519683960,3266842128815540⟩ 4600000000000000000 false)
  (.tile ⟨3110000000000000000,3120000000000000000,390000000000000000,2026203815,3796166362135463208,3166965405779778⟩ 4600000000000000000 false))))))

def box192 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨3120000000000000000,3130000000000000000,390000000000000000,1942866017,3826226205859982674,3069835202493053⟩ 4600000000000000000 false)
  (.tile ⟨3130000000000000000,3140000000000000000,390000000000000000,1862955906,3855382437164995363,2975386410858506⟩ 4600000000000000000 false))
  (.pair (.tile ⟨3140000000000000000,3160000000000000000,390000000000000000,1786332498,3911040584699101310,2883555130819789⟩ 4603703558444976806 true)
  (.tile ⟨3160000000000000000,3180000000000000000,390000000000000000,1642410631,3965162401604694753,2707495472863675⟩ 4646880972385406493 true)))
  (.pair (.pair (.tile ⟨3180000000000000000,3200000000000000000,390000000000000000,1510084313,4019164860137286774,2541168726548755⟩ 4690210843086242675 true)
  (.tile ⟨3200000000000000000,3220000000000000000,390000000000000000,1388419310,4073043895732074577,2384105928142014⟩ 4733683836460113525 true))
  (.pair (.tile ⟨3220000000000000000,3240000000000000000,390000000000000000,1276556660,4126797003861354997,2235856240400875⟩ 4777291655540466308 true)
  (.tile ⟨3240000000000000000,3260000000000000000,390000000000000000,1173706600,4180421684248132530,2095986530955272⟩ 4821026003360748290 true))))
  (.pair (.pair (.pair (.tile ⟨3260000000000000000,3280000000000000000,390000000000000000,1079143000,4233915422271221665,1964080942591060⟩ 4864878582954406737 true)
  (.tile ⟨3280000000000000000,3300000000000000000,390000000000000000,992198235,4287278548235721065,1839740456787209⟩ 4908843171596527099 true))
  (.pair (.tile ⟨3300000000000000000,3320000000000000000,390000000000000000,912258468,4340508401516672834,1722582452148677⟩ 4952911472320556640 true)
  (.tile ⟨3320000000000000000,3340000000000000000,390000000000000000,838759319,4393603684462328328,1612240258876980⟩ 4997076225280761718 true)))
  (.pair (.pair (.tile ⟨3340000000000000000,3360000000000000000,390000000000000000,771181873,4446565801150017309,1508362710676134⟩ 5041332244873046875 true)
  (.tile ⟨3360000000000000000,3380000000000000000,390000000000000000,709049032,4499390386438833132,1410613695339664⟩ 5085670197010040283 true))
  (.pair (.tile ⟨3380000000000000000,3400000000000000000,390000000000000000,651922129,4552081345670039005,1318671705012798⟩ 5130086970329284667 true)
  (.tile ⟨3400000000000000000,3420000000000000000,390000000000000000,599397850,4604635440927445762,1232229387278469⟩ 5174574267864227293 true)))))
  (.pair (.pair (.pair (.pair (.tile ⟨3420000000000000000,3440000000000000000,390000000000000000,551105366,4657056181831393509,1150993098112610⟩ 5219128978252410887 true)
  (.tile ⟨3440000000000000000,3460000000000000000,390000000000000000,506703725,4709340038517593339,1074682457424484⟩ 5263742804527282714 true))
  (.pair (.tile ⟨3460000000000000000,3480000000000000000,390000000000000000,465879452,4761491487894969471,1003029908327211⟩ 5308413672447204589 true)
  (.tile ⟨3480000000000000000,3500000000000000000,390000000000000000,428344323,4813508031703628243,935780280632550⟩ 5353134322166442870 true)))
  (.pair (.pair (.tile ⟨3500000000000000000,3520000000000000000,390000000000000000,393833339,4865391058514301311,872690359497733⟩ 5397900605201721191 true)
  (.tile ⟨3520000000000000000,3540000000000000000,390000000000000000,362102846,4917143081121007551,813528459815222⟩ 5442709410190582275 true))
  (.pair (.tile ⟨3540000000000000000,3560000000000000000,390000000000000000,332928826,4968762442627424723,758074006917058⟩ 5487554514408111571 true)
  (.tile ⟨3560000000000000000,3580000000000000000,390000000000000000,306105310,5020252596974547829,706117124174765⟩ 5532433843612670898 true))))
  (.pair (.pair (.pair (.tile ⟨3580000000000000000,3600000000000000000,390000000000000000,281442919,5071614160381368469,657458228001735⟩ 5577343249320983885 true)
  (.tile ⟨3600000000000000000,3620000000000000000,390000000000000000,258767536,5122847580558178703,611907630636399⟩ 5622278583049774168 true))
  (.pair (.tile ⟨3620000000000000000,3640000000000000000,390000000000000000,237919072,5173955722184240693,569285151140488⟩ 5667237770557403564 true)
  (.tile ⟨3640000000000000000,3660000000000000000,390000000000000000,218750331,5224937395232309329,529419734919364⟩ 5712215626239776610 true)))
  (.pair (.pair (.tile ⟨3660000000000000000,3680000000000000000,390000000000000000,201125988,5275795118541288031,492149082071902⟩ 5757210075855255126 true)
  (.tile ⟨3680000000000000000,3700000000000000000,390000000000000000,184921606,5326531222667546001,457319284804051⟩ 5802219045162200926 true))
  (.pair (.tile ⟨3700000000000000000,3720000000000000000,390000000000000000,170022784,5377146592963042747,424784474119563⟩ 5847239422798156737 true)
  (.tile ⟨3720000000000000000,3740000000000000000,390000000000000000,156324336,5427641965922101422,394406475942436⟩ 5892268097400665283 true))))))

def box224 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨3740000000000000000,3760000000000000000,390000000000000000,143729548,5478020447483876396,366054476805217⟩ 5937304031848907470 true)
  (.tile ⟨3760000000000000000,3780000000000000000,390000000000000000,132149502,5528281215026159635,339604699194843⟩ 5982343077659606933 true))
  (.pair (.tile ⟨3780000000000000000,3800000000000000000,390000000000000000,121502440,5578428321425244426,314940086622443⟩ 6027385234832763671 true)
  (.tile ⟨3800000000000000000,3820000000000000000,390000000000000000,111713197,5628460674128799266,291949998423657⟩ 6072426354885101317 true)))
  (.pair (.pair (.tile ⟨3820000000000000000,3840000000000000000,390000000000000000,102712652,5678382030953224701,270529914330755⟩ 6117466437816619872 true)
  (.tile ⟨3840000000000000000,3860000000000000000,390000000000000000,94437270,5728193520451877248,250581148742196⟩ 6162503409385681151 true))
  (.pair (.tile ⟨3860000000000000000,3880000000000000000,390000000000000000,86828620,5777894921158207244,232010574692864⟩ 6207534158229827880 true)
  (.tile ⟨3880000000000000000,3900000000000000000,390000000000000000,79832985,5827489585476955002,214730357398662⟩ 6252558684349060058 true))))
  (.pair (.pair (.pair (.tile ⟨3900000000000000000,3920000000000000000,390000000000000000,73400979,5876979502488839009,198657697334168⟩ 6297575950622558593 true)
  (.tile ⟨3920000000000000000,3960000000000000000,390000000000000000,67487186,5975646391144595306,183714582690109⟩ 6387579369544982909 true))
  (.pair (.tile ⟨3960000000000000000,4000000000000000000,390000000000000000,57050609,6073908101939643611,156927460556742⟩ 6477535080909729003 true)
  (.tile ⟨4000000000000000000,4040000000000000000,390000000000000000,48227999,6171777905425763427,133831823677271⟩ 6567435824871063231 true)))
  (.pair (.pair (.tile ⟨4040000000000000000,4080000000000000000,390000000000000000,40769764,6269265143425492638,113952793931417⟩ 6657272267341613768 true)
  (.tile ⟨4080000000000000000,4120000000000000000,390000000000000000,34464910,6366382553660914052,96871425936821⟩ 6747039222717285156 true))
  (.pair (.tile ⟨4120000000000000000,4160000000000000000,390000000000000000,29135074,6463141551382956719,82218876933410⟩ 6836731505393981933 true)
  (.tile ⟨4160000000000000000,4200000000000000000,390000000000000000,24629473,6559551172244672593,69671076507761⟩ 6926342892646789550 true)))))
  (.pair (.pair (.pair (.pair (.tile ⟨4200000000000000000,4240000000000000000,390000000000000000,20820640,6655624062347179494,58943868441957⟩ 7015871310234069823 true)
  (.tile ⟨4240000000000000000,4280000000000000000,390000000000000000,17600827,6751368308483037937,49788596261124⟩ 7105311572551727293 true))
  (.pair (.tile ⟨4280000000000000000,4320000000000000000,390000000000000000,14878942,6846795736212106003,41988103817034⟩ 7194662642478942870 true)
  (.tile ⟨4320000000000000000,4360000000000000000,390000000000000000,12577984,6941913793741850293,35353122338135⟩ 7283920371532440184 true)))
  (.pair (.pair (.tile ⟨4360000000000000000,4400000000000000000,390000000000000000,10632859,7036732616027747880,29719015832464⟩ 7373083722591400145 true)
  (.tile ⟨4400000000000000000,4440000000000000000,390000000000000000,8988538,7131261579879999050,24942857416648⟩ 7462151658535003661 true))
  (.pair (.tile ⟨4440000000000000000,4520000000000000000,390000000000000000,7598502,7319482878263462891,20900810060376⟩ 7639996099472045898 true)
  (.tile ⟨4520000000000000000,4600000000000000000,390000000000000000,5430078,7506640949353501337,14605362775390⟩ 7817446434497833251 true))))
  (.pair (.pair (.pair (.tile ⟨4600000000000000000,4680000000000000000,390000000000000000,3880467,7692798391957562266,10141031095965⟩ 7994502770900726318 true)
  (.tile ⟨4680000000000000000,4760000000000000000,390000000000000000,2773080,7878012270990573654,6996364323325⟩ 8171167070865631103 true))
  (.pair (.tile ⟨4760000000000000000,4840000000000000000,390000000000000000,1981712,8062332460786163792,4796045070531⟩ 8347440636157989501 true)
  (.tile ⟨4840000000000000000,4920000000000000000,390000000000000000,1416181,8245809668146491871,3266740469331⟩ 8523330686092376708 true)))
  (.pair (.pair (.tile ⟨4920000000000000000,5000000000000000000,390000000000000000,1012039,8428488319461018804,2210887011728⟩ 8698843121528625488 true)
  (.tile ⟨5000000000000000000,5150000000000000000,390000000000000000,723229,8769006267679094366,1486753615720⟩ 9026941546797752379 true))
  (.pair (.tile ⟨5150000000000000000,5250000000000000000,390000000000000000,385187,8994667779637177039,694437786788⟩ 9244981810450553893 true)
  (.tile ⟨5250000000000000000,5450000000000000000,390000000000000000,253088,9443044524330672504,412858225618⟩ 9679480198025703429 true))))))

def box256 : Grid :=
  (.pair (.pair (.tile ⟨5450000000000000000,5650000000000000000,390000000000000000,109263,9887880680934759486,141614405073⟩ 10111995646357536315 true)
  (.tile ⟨5650000000000000000,6250000000000000000,390000000000000000,47170,11204857568488291320,46670486493⟩ 11399067491292953490 true))
  (.pair (.tile ⟨6250000000000000000,6850000000000000000,390000000000000000,3796,12501318400635451256,1314067238⟩ 12673049718141555784 true)
  (.tile ⟨6850000000000000000,10000000000000000000,390000000000000000,307,19122802954844185446,25813627⟩ 19231132030487060546 true)))

def data : Grid := (.pair (.pair (.pair box0
  box32)
  (.pair box64
  box96))
  (.pair (.pair box128
  box160)
  (.pair box192
  (.pair box224
  box256))))

theorem envelope : data.survey 390000000000000000 98000000000000000 110000000000000000 11000000000000000000 = true := by decide +kernel

theorem ends : data.left = -10000000000000000000 ∧ data.right = 10000000000000000000 := by decide +kernel


theorem cost0 : data.test 0 37000000000000000 = true ∧
    data.due 0 37000000000000000 1251000000000000000 ≤ 501736428963789601 := by decide +kernel

theorem cost1 : data.test 37000000000000000 96000000000000000 = true ∧
    data.due 37000000000000000 96000000000000000 1199000000000000000 ≤ 516230158275315286 := by decide +kernel

theorem cost2 : data.test 96000000000000000 183000000000000000 = true ∧
    data.due 96000000000000000 183000000000000000 1102000000000000000 ≤ 545045220289985981 := by decide +kernel

theorem cost3 : data.test 183000000000000000 289000000000000000 = true ∧
    data.due 183000000000000000 289000000000000000 945000000000000000 ≤ 586911323003263915 := by decide +kernel

theorem cost4 : data.test 289000000000000000 390000000000000000 = true ∧
    data.due 289000000000000000 390000000000000000 780000000000000000 ≤ 634927816980651239 := by decide +kernel

theorem coverage : Cover 3.5 0.39 0.098 0.11 11 0 0.39 := by
  have hv := Grid.survey_valid (by norm_num [coeff,scale])
    (by norm_num [coeff,scale]) (by norm_num [coeff,scale]) envelope
  have hw := full_width ends
  have h0 := covered (D:=3500000000000000000) hv hw cost0 (by decide +kernel)
  have h1 := covered (D:=3500000000000000000) hv hw cost1 (by decide +kernel)
  have h2 := covered (D:=3500000000000000000) hv hw cost2 (by decide +kernel)
  have h3 := covered (D:=3500000000000000000) hv hw cost3 (by decide +kernel)
  have h4 := covered (D:=3500000000000000000) hv hw cost4 (by decide +kernel)
  have hx := h0.join h1
  have hx := hx.join h2
  have hx := hx.join h3
  have hx := hx.join h4
  norm_num [coeff,scale] at hx ⊢
  exact hx

end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Row2
end

end

-- V14NewFeesRow3 ab24493c72de0710ae780b2b8d89ee5dfc3731497550d9fcbc243235f5e8a130
section

noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Row3
set_option maxHeartbeats 0
set_option maxRecDepth 32000
set_option Elab.async false

def box0 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨-10000000000000000000,-6350000000000000000,110000000000000000,21827885093133491506,33,699863524⟩ 4600000000000000000 false)
  (.tile ⟨-6350000000000000000,-5750000000000000000,110000000000000000,14987855127552988217,356,26393405620⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-5750000000000000000,-5350000000000000000,110000000000000000,13902454391212130350,1899,243010834691⟩ 4600000000000000000 false)
  (.tile ⟨-5350000000000000000,-5150000000000000000,110000000000000000,13188162626114212909,4387,694437786788⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-5150000000000000000,-5000000000000000000,110000000000000000,12834173492569447921,8222,1486753615720⟩ 4600000000000000000 false)
  (.tile ⟨-5000000000000000000,-4840000000000000000,110000000000000000,12570174578877249695,16076,3266740469331⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-4840000000000000000,-4680000000000000000,110000000000000000,12290063920164361690,31425,6996364323325⟩ 4600000000000000000 false)
  (.tile ⟨-4680000000000000000,-4600000000000000000,110000000000000000,12011567741487473155,43936,10141031095965⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨-4600000000000000000,-4520000000000000000,110000000000000000,11872951260208686635,61431,14605362775390⟩ 4600000000000000000 false)
  (.tile ⟨-4520000000000000000,-4440000000000000000,110000000000000000,11734770385545716561,85894,20900810060376⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-4440000000000000000,-4360000000000000000,110000000000000000,11597036386444051185,120098,29719015832464⟩ 4600000000000000000 false)
  (.tile ⟨-4360000000000000000,-4280000000000000000,110000000000000000,11459760832795145600,167923,41988103817034⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-4280000000000000000,-4240000000000000000,110000000000000000,11322955600635360804,198561,49788596261124⟩ 4600000000000000000 false)
  (.tile ⟨-4240000000000000000,-4200000000000000000,110000000000000000,11254733151308991379,234789,58943868441957⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-4200000000000000000,-4160000000000000000,110000000000000000,11186632877088396517,277629,69671076507761⟩ 4600000000000000000 false)
  (.tile ⟨-4160000000000000000,-4120000000000000000,110000000000000000,11118656350733331923,328286,82218876933410⟩ 4600000000000000000 false)))))
  (.pair (.pair (.pair (.pair (.tile ⟨-4120000000000000000,-4080000000000000000,110000000000000000,11050805165008382614,388186,96871425936821⟩ 4600000000000000000 false)
  (.tile ⟨-4080000000000000000,-4040000000000000000,110000000000000000,10983080932808399856,459015,113952793931417⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-4040000000000000000,-4000000000000000000,110000000000000000,10915485287277359508,542768,133831823677271⟩ 4600000000000000000 false)
  (.tile ⟨-4000000000000000000,-3960000000000000000,110000000000000000,10848019881920216624,641802,156927460556742⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-3960000000000000000,-3920000000000000000,110000000000000000,10780686390707316452,758905,183714582690109⟩ 4600000000000000000 false)
  (.tile ⟨-3920000000000000000,-3880000000000000000,110000000000000000,10713486508170907069,897376,214730357398662⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3880000000000000000,-3840000000000000000,110000000000000000,10646421949493283915,1061114,250581148742196⟩ 4600000000000000000 false)
  (.tile ⟨-3840000000000000000,-3800000000000000000,110000000000000000,10579494450586081366,1254725,291949998423657⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨-3800000000000000000,-3760000000000000000,110000000000000000,10512705768160211365,1483665,339604699194843⟩ 4600000000000000000 false)
  (.tile ⟨-3760000000000000000,-3740000000000000000,110000000000000000,10446057679785933899,1613353,366054476805217⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3740000000000000000,-3720000000000000000,110000000000000000,10412786919575022553,1754379,394406475942436⟩ 4600000000000000000 false)
  (.tile ⟨-3720000000000000000,-3700000000000000000,110000000000000000,10379551983942528980,1907728,424784474119563⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-3700000000000000000,-3680000000000000000,110000000000000000,10346353100971753027,2074485,457319284804051⟩ 4600000000000000000 false)
  (.tile ⟨-3680000000000000000,-3660000000000000000,110000000000000000,10313190500057024609,2255818,492149082071902⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3660000000000000000,-3640000000000000000,110000000000000000,10280064411904275893,2452999,529419734919364⟩ 4600000000000000000 false)
  (.tile ⟨-3640000000000000000,-3620000000000000000,110000000000000000,10246975068531420194,2667418,569285151140488⟩ 4600000000000000000 false))))))

def box32 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨-3620000000000000000,-3600000000000000000,110000000000000000,10213922703268532933,2900579,611907630636399⟩ 4600000000000000000 false)
  (.tile ⟨-3600000000000000000,-3580000000000000000,110000000000000000,10180907550757829981,3154120,657458228001735⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3580000000000000000,-3560000000000000000,110000000000000000,10147929846953438622,3429824,706117124174765⟩ 4600000000000000000 false)
  (.tile ⟨-3560000000000000000,-3540000000000000000,110000000000000000,10114989829120956324,3729628,758074006917058⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-3540000000000000000,-3520000000000000000,110000000000000000,10082087735836792478,4055638,813528459815222⟩ 4600000000000000000 false)
  (.tile ⟨-3520000000000000000,-3500000000000000000,110000000000000000,10049223806987288156,4410143,872690359497733⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3500000000000000000,-3480000000000000000,110000000000000000,10016398283767608947,4795637,935780280632550⟩ 4600000000000000000 false)
  (.tile ⟨-3480000000000000000,-3460000000000000000,110000000000000000,9983611408680405837,5214827,1003029908327211⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨-3460000000000000000,-3440000000000000000,110000000000000000,9950863425534239049,5670659,1074682457424484⟩ 4600000000000000000 false)
  (.tile ⟨-3440000000000000000,-3420000000000000000,110000000000000000,9918154579441759739,6166336,1150993098112610⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3420000000000000000,-3400000000000000000,110000000000000000,9885485116817644364,6705341,1232229387278469⟩ 4600000000000000000 false)
  (.tile ⟨-3400000000000000000,-3380000000000000000,110000000000000000,9852855285376276492,7291459,1318671705012798⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-3380000000000000000,-3360000000000000000,110000000000000000,9820265334129170805,7928811,1410613695339664⟩ 4600000000000000000 false)
  (.tile ⟨-3360000000000000000,-3340000000000000000,110000000000000000,9787715513382133953,8621874,1508362710676134⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3340000000000000000,-3320000000000000000,110000000000000000,9755206074732156934,9375518,1612240258876980⟩ 4600000000000000000 false)
  (.tile ⟨-3320000000000000000,-3300000000000000000,110000000000000000,9722737271064033557,10195039,1722582452148677⟩ 4600000000000000000 false)))))
  (.pair (.pair (.pair (.pair (.tile ⟨-3300000000000000000,-3280000000000000000,110000000000000000,9690309356546699584,11086195,1839740456787209⟩ 4600000000000000000 false)
  (.tile ⟨-3280000000000000000,-3260000000000000000,110000000000000000,9657922586629287034,12055248,1964080942591060⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3260000000000000000,-3240000000000000000,110000000000000000,9625577218036888153,13109006,2095986530955272⟩ 4600000000000000000 false)
  (.tile ⟨-3240000000000000000,-3220000000000000000,110000000000000000,9593273508766023466,14254876,2235856240400875⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-3220000000000000000,-3200000000000000000,110000000000000000,9561011718079808347,15500904,2384105928142014⟩ 4600000000000000000 false)
  (.tile ⟨-3200000000000000000,-3180000000000000000,110000000000000000,9528792106502812454,16855852,2541168726548755⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3180000000000000000,-3160000000000000000,110000000000000000,9496614935815606391,18329234,2707495472863675⟩ 4600000000000000000 false)
  (.tile ⟨-3160000000000000000,-3140000000000000000,110000000000000000,9464480469048989902,19931407,2883555130819789⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨-3140000000000000000,-3120000000000000000,110000000000000000,9432388970477895897,21673626,3069835202493053⟩ 4600000000000000000 false)
  (.tile ⟨-3120000000000000000,-3100000000000000000,110000000000000000,9400340705614964560,23568135,3266842128815540⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3100000000000000000,-3080000000000000000,110000000000000000,9368335941203781803,25628246,3475101676900048⟩ 4600000000000000000 false)
  (.tile ⟨-3080000000000000000,-3060000000000000000,110000000000000000,9336374945211776272,27868430,3695159312409774⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-3060000000000000000,-3040000000000000000,110000000000000000,9304457986822769127,30304432,3927580555227232⟩ 4600000000000000000 false)
  (.tile ⟨-3040000000000000000,-3020000000000000000,110000000000000000,9272585336429170791,32953367,4172951316254925⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3020000000000000000,-3000000000000000000,110000000000000000,9240757265623818846,35833847,4431878213443079⟩ 4600000000000000000 false)
  (.tile ⟨-3000000000000000000,-2980000000000000000,110000000000000000,9208974047191451262,38966112,4704988865088032⟩ 4600000000000000000 false))))))

def box64 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨-2980000000000000000,-2970000000000000000,110000000000000000,9177235955099809131,40633469,4847065038297244⟩ 4600000000000000000 false)
  (.tile ⟨-2970000000000000000,-2960000000000000000,110000000000000000,9161383917367882256,42372171,4992932157767695⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2960000000000000000,-2950000000000000000,110000000000000000,9145543264490363075,44185273,5142674697067604⟩ 4600000000000000000 false)
  (.tile ⟨-2950000000000000000,-2940000000000000000,110000000000000000,9129714031041746527,46075958,5296378487481376⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-2940000000000000000,-2930000000000000000,110000000000000000,9113896251668657508,48047544,5454130724060576⟩ 4600000000000000000 false)
  (.tile ⟨-2930000000000000000,-2920000000000000000,110000000000000000,9098089961089527820,50103494,5616019970854027⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2920000000000000000,-2910000000000000000,110000000000000000,9082295194094266926,52247419,5782136165730614⟩ 4600000000000000000 false)
  (.tile ⟨-2910000000000000000,-2900000000000000000,110000000000000000,9066511985543926455,54483081,5952570624726344⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨-2900000000000000000,-2890000000000000000,110000000000000000,9050740370370358423,56814408,6127416045750230⟩ 4600000000000000000 false)
  (.tile ⟨-2890000000000000000,-2880000000000000000,110000000000000000,9034980383575867124,59245491,6306766511574788⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2880000000000000000,-2870000000000000000,110000000000000000,9019232060232854628,61780602,6490717492498500⟩ 4600000000000000000 false)
  (.tile ⟨-2870000000000000000,-2860000000000000000,110000000000000000,9003495435483459875,64424188,6679365848049321⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-2860000000000000000,-2850000000000000000,110000000000000000,8987770544539191283,67180895,6872809828319506⟩ 4600000000000000000 false)
  (.tile ⟨-2850000000000000000,-2840000000000000000,110000000000000000,8972057422680552850,70055560,7071149074533286⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2840000000000000000,-2820000000000000000,110000000000000000,8956356105256663703,76179174,7482918883125116⟩ 4600000000000000000 false)
  (.tile ⟨-2820000000000000000,-2800000000000000000,110000000000000000,8924989025450356389,82838059,7915500201449839⟩ 4600000000000000000 false)))))
  (.pair (.pair (.pair (.pair (.tile ⟨-2800000000000000000,-2780000000000000000,110000000000000000,8893669589270650065,90079002,8369740129768670⟩ 4600000000000000000 false)
  (.tile ⟨-2780000000000000000,-2755000000000000000,110000000000000000,8862398081940300495,100026629,8969323660258257⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2755000000000000000,-2725000000000000000,110000000000000000,8823376533953886672,113424302,9737751116475904⟩ 4600000000000000000 false)
  (.tile ⟨-2725000000000000000,-2685000000000000000,110000000000000000,8776650910859338167,134119964,10850488533272116⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-2685000000000000000,-2665000000000000000,110000000000000000,8714521776806279092,145843503,11446798219864027⟩ 4600000000000000000 false)
  (.tile ⟨-2665000000000000000,-2645000000000000000,110000000000000000,8683531447714276658,158591806,12071049890775919⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2645000000000000000,-2625000000000000000,110000000000000000,8652590999706927498,172454450,12724254448391722⟩ 4600000000000000000 false)
  (.tile ⟨-2625000000000000000,-2600000000000000000,110000000000000000,8621700725830944312,191498987,13583046280358881⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨-2600000000000000000,-2580000000000000000,110000000000000000,8583158888817005548,208238077,14305189544473979⟩ 4600000000000000000 false)
  (.tile ⟨-2580000000000000000,-2560000000000000000,110000000000000000,8552382583030404967,226440345,15059700516688665⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2560000000000000000,-2520000000000000000,110000000000000000,8521657410179414160,267757187,16670192727284754⟩ 4600000000000000000 false)
  (.tile ⟨-2520000000000000000,-2480000000000000000,110000000000000000,8460361651827120791,316612801,18423410828181574⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-2480000000000000000,-2440000000000000000,110000000000000000,8399273999357810122,374382729,20328464835586101⟩ 4600000000000000000 false)
  (.tile ⟨-2440000000000000000,-2400000000000000000,110000000000000000,8338396851540529773,442693499,22394648967299193⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2400000000000000000,-2320000000000000000,110000000000000000,8277732619651403547,618981736,27048239487845129⟩ 4600000000000000000 false)
  (.tile ⟨-2320000000000000000,-2240000000000000000,110000000000000000,8157052607078726301,865471035,32460429915776022⟩ 4600000000000000000 false))))))

def box96 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨-2240000000000000000,-2160000000000000000,110000000000000000,8037253474638073868,1210116705,38707048099814532⟩ 4600000000000000000 false)
  (.tile ⟨-2160000000000000000,-2080000000000000000,110000000000000000,7918354887252714834,1692006349,45861299533410671⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2080000000000000000,-1920000000000000000,110000000000000000,7800376634477068803,3307893319,63156859243481542⟩ 4600000000000000000 false)
  (.tile ⟨-1920000000000000000,-1760000000000000000,110000000000000000,7567260734391596052,6466973157,84776750970544588⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-1760000000000000000,-1600000000000000000,110000000000000000,1881678151793611940,12643015720,110921334456438007⟩ 4600000000000000000 false)
  (.tile ⟨-1600000000000000000,-1440000000000000000,110000000000000000,944182439277399742,24717261570,141460593100960791⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-1440000000000000000,-1360000000000000000,110000000000000000,473768895531628117,34560117643,158225488513850167⟩ 4600000000000000000 false)
  (.tile ⟨-1360000000000000000,-1280000000000000000,110000000000000000,335599940985531910,48322576754,175848202337958750⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨-1280000000000000000,-1200000000000000000,110000000000000000,237726293651880727,67565496201,194186904002616900⟩ 4600000000000000000 false)
  (.tile ⟨-1200000000000000000,-1160000000000000000,110000000000000000,168396311779827692,79893678689,203572276749881494⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-1160000000000000000,-1120000000000000000,110000000000000000,141729500952284301,94471295294,213070075180157494⟩ 4600000000000000000 false)
  (.tile ⟨-1120000000000000000,-1080000000000000000,110000000000000000,119285579180686459,111708784078,222654467504525871⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-1080000000000000000,-1040000000000000000,110000000000000000,100395820247066466,132091472808,232298014134741741⟩ 4600000000000000000 false)
  (.tile ⟨-1040000000000000000,-960000000000000000,110000000000000000,84497395776855901,184692690465,251645432155057409⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-960000000000000000,-880000000000000000,110000000000000000,59854763203156880,258240673233,270865144170478970⟩ 4600000000000000000 false)
  (.tile ⟨-880000000000000000,-800000000000000000,110000000000000000,42398854387567393,361076807582,289692804983819919⟩ 4600000000000000000 false)))))
  (.pair (.pair (.pair (.pair (.tile ⟨-800000000000000000,-720000000000000000,110000000000000000,30033748495994933,504864173505,307852589896042384⟩ 4600000000000000000 false)
  (.tile ⟨-720000000000000000,-640000000000000000,110000000000000000,21274774691859841,705910303451,325063666856612379⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-640000000000000000,-560000000000000000,110000000000000000,15070248426666250,987016687289,341047259672511236⟩ 4600000000000000000 false)
  (.tile ⟨-560000000000000000,-480000000000000000,110000000000000000,10675196206182988,1380064781922,355534061555363463⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-480000000000000000,-320000000000000000,110000000000000000,7561907013405506,2698046443491,379032160042416827⟩ 4600000000000000000 false)
  (.tile ⟨-320000000000000000,-160000000000000000,110000000000000000,3794392935263295,5274718739545,393870059305454386⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-160000000000000000,0,110000000000000000,1903940283050468,10312145139949,398944000000000000⟩ 4600000000000000000 false)
  (.tile ⟨0,360000000000000000,410000000000000000,955354143410905,49662987367084,398944000000000000⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨360000000000000000,840000000000000000,410000000000000000,205929791883952,451767830780708,373912217264555729⟩ 4600000000000000000 false)
  (.tile ⟨840000000000000000,1640000000000000000,410000000000000000,27427340419790,17843165782316141,280345023392268826⟩ 4600000000000000000 false))
  (.pair (.tile ⟨1640000000000000000,2120000000000000000,410000000000000000,952705836639,157384676381953903,103961565855589952⟩ 4600000000000000000 false)
  (.tile ⟨2120000000000000000,2280000000000000000,410000000000000000,126889143054,316764424015471738,42166314098322723⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨2280000000000000000,2320000000000000000,410000000000000000,64800710959,375531760126117412,29654736553114631⟩ 4600000000000000000 false)
  (.tile ⟨2320000000000000000,2340000000000000000,410000000000000000,54779568203,408506108168683168,27048239487845129⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2340000000000000000,2360000000000000000,410000000000000000,50366065122,444071478991281546,25816709819516352⟩ 4600000000000000000 false)
  (.tile ⟨2360000000000000000,2380000000000000000,410000000000000000,46308151075,482376896487960957,24631398248139278⟩ 4600000000000000000 false))))))

def box128 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨2380000000000000000,2400000000000000000,410000000000000000,42577176801,523570254660571997,23491109076349297⟩ 4600000000000000000 false)
  (.tile ⟨2400000000000000000,2420000000000000000,410000000000000000,39146801273,567796306979529110,22394648967299193⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2420000000000000000,2440000000000000000,410000000000000000,35992805716,615194355845576522,21340828700235750⟩ 4600000000000000000 false)
  (.tile ⟨2440000000000000000,2460000000000000000,410000000000000000,33092922622,665895643042009249,20328464835586101⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨2460000000000000000,2480000000000000000,410000000000000000,30426678547,720020453254880768,19356381290873540⟩ 4600000000000000000 false)
  (.tile ⟨2480000000000000000,2500000000000000000,410000000000000000,27975249560,777674956712568331,18423410828181574⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2500000000000000000,2520000000000000000,410000000000000000,25721328341,838947833041736891,17528396453236721⟩ 4600000000000000000 false)
  (.tile ⟨2520000000000000000,2540000000000000000,410000000000000000,23649001996,903906736439776760,16670192727284754⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨2540000000000000000,2560000000000000000,410000000000000000,21743639714,972594681737446767,15847666993238568⟩ 4600000000000000000 false)
  (.tile ⟨2560000000000000000,2580000000000000000,410000000000000000,19991789456,1045026450555679077,15059700516688665⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2580000000000000000,2590000000000000000,410000000000000000,18381083005,1082642312637272133,14305189544473979⟩ 4600000000000000000 false)
  (.tile ⟨2590000000000000000,2600000000000000000,410000000000000000,17625068352,1121185135590864085,13940139287748590⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨2600000000000000000,2610000000000000000,410000000000000000,16900148616,1160647331922685863,13583046280358881⟩ 4600000000000000000 false)
  (.tile ⟨2610000000000000000,2620000000000000000,410000000000000000,16205044866,1201018957425001011,13233777188238378⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2620000000000000000,2630000000000000000,410000000000000000,15538530766,1242287636991890287,12892199782380954⟩ 4600000000000000000 false)
  (.tile ⟨2630000000000000000,2640000000000000000,410000000000000000,14899430422,1284438500599716606,12558182962880285⟩ 4600000000000000000 false)))))
  (.pair (.pair (.pair (.pair (.tile ⟨2640000000000000000,2650000000000000000,410000000000000000,14286616303,1327454130638862788,12231596781166875⟩ 4600000000000000000 false)
  (.tile ⟨2650000000000000000,2660000000000000000,410000000000000000,13699007260,1371314521679080031,11912312461811914⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2660000000000000000,2670000000000000000,410000000000000000,13135566602,1415997053828027915,11600202422714812⟩ 4600000000000000000 false)
  (.tile ⟨2670000000000000000,2680000000000000000,410000000000000000,12595300284,1461476480658944981,11295140294228152⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨2680000000000000000,2690000000000000000,410000000000000000,12077255143,1507724932551398547,10997000937447736⟩ 4600000000000000000 false)
  (.tile ⟨2690000000000000000,2700000000000000000,410000000000000000,11580517221,1554711936306353786,10705660461154015⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2700000000000000000,2710000000000000000,410000000000000000,11104210153,1602404451651275919,10420996237724752⟩ 4600000000000000000 false)
  (.tile ⟨2710000000000000000,2720000000000000000,410000000000000000,10647493614,1650766925012882636,10142886918212752⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨2720000000000000000,2730000000000000000,410000000000000000,10209561848,1699761361024724694,9871212445954734⟩ 4600000000000000000 false)
  (.tile ⟨2730000000000000000,2740000000000000000,410000000000000000,9789642233,1749347411709843023,9605854069751628⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2740000000000000000,2750000000000000000,410000000000000000,9386993930,1799482483342966528,9346694355711270⟩ 4600000000000000000 false)
  (.tile ⟨2750000000000000000,2760000000000000000,410000000000000000,9000906569,1850121860618756119,9093617197962132⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨2760000000000000000,2770000000000000000,410000000000000000,8630698995,1901218847659759909,8846507828765213⟩ 4600000000000000000 false)
  (.tile ⟨2770000000000000000,2780000000000000000,410000000000000000,8275718077,1952724925025987489,8605252827769169⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2780000000000000000,2790000000000000000,410000000000000000,7935337536,2004589921831189686,8369740129768670⟩ 4600000000000000000 false)
  (.tile ⟨2790000000000000000,2800000000000000000,410000000000000000,7608956861,2056762201791577329,8139859032197649⟩ 4600000000000000000 false))))))

def box160 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨2800000000000000000,2810000000000000000,410000000000000000,7296000235,2109188861770506728,7915500201449839⟩ 4600000000000000000 false)
  (.tile ⟨2810000000000000000,2820000000000000000,410000000000000000,6995915530,2161815941331646649,7696555678431931⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2820000000000000000,2830000000000000000,410000000000000000,6708173319,2214588641573724741,7482918883125116⟩ 4600000000000000000 false)
  (.tile ⟨2830000000000000000,2840000000000000000,410000000000000000,6432265958,2267451551350637409,7274484618709069⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨2840000000000000000,2850000000000000000,410000000000000000,6167706676,2320348878968712902,7071149074533286⟩ 4600000000000000000 false)
  (.tile ⟨2850000000000000000,2860000000000000000,410000000000000000,5914028728,2373224687309123235,6872809828319506⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2860000000000000000,2870000000000000000,410000000000000000,5670784562,2426023130182867335,6679365848049321⟩ 4600000000000000000 false)
  (.tile ⟨2870000000000000000,2880000000000000000,410000000000000000,5437545038,2478688687940191698,6490717492498500⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨2880000000000000000,2890000000000000000,410000000000000000,5213898664,2531166400152224363,6306766511574788⟩ 4600000000000000000 false)
  (.tile ⟨2890000000000000000,2900000000000000000,410000000000000000,4999450874,2583402093249771896,6127416045750230⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2900000000000000000,2910000000000000000,410000000000000000,4793823331,2635342601232806817,5952570624726344⟩ 4600000000000000000 false)
  (.tile ⟨2910000000000000000,2920000000000000000,410000000000000000,4596653253,2686935977544675000,5782136165730614⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨2920000000000000000,2930000000000000000,410000000000000000,4407592789,2738131696277490739,5616019970854027⟩ 4600000000000000000 false)
  (.tile ⟨2930000000000000000,2940000000000000000,410000000000000000,4226308389,2788880841236768716,5454130724060576⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2940000000000000000,2950000000000000000,410000000000000000,4052480222,2839136281398456995,5296378487481376⟩ 4600000000000000000 false)
  (.tile ⟨2950000000000000000,2960000000000000000,410000000000000000,3885801613,2888852831473393460,5142674697067604⟩ 4600000000000000000 false)))))
  (.pair (.pair (.pair (.pair (.tile ⟨2960000000000000000,2970000000000000000,410000000000000000,3725978500,2937987396697169293,4992932157767695⟩ 4600000000000000000 false)
  (.tile ⟨2970000000000000000,2980000000000000000,410000000000000000,3572728917,2986499100929830471,4847065038297244⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2980000000000000000,2990000000000000000,410000000000000000,3425782497,3034349397554675230,4704988865088032⟩ 4600000000000000000 false)
  (.tile ⟨2990000000000000000,3000000000000000000,410000000000000000,3284879986,3081502162755348807,4566620515991277⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨3000000000000000000,3010000000000000000,410000000000000000,3149772799,3127923771075357296,4431878213443079⟩ 4600000000000000000 false)
  (.tile ⟨3010000000000000000,3020000000000000000,410000000000000000,3020222575,3173583153298866984,4300681517142430⟩ 4600000000000000000 false))
  (.pair (.tile ⟨3020000000000000000,3030000000000000000,410000000000000000,2896000758,3218451836888717808,4172951316254925⟩ 4600000000000000000 false)
  (.tile ⟨3030000000000000000,3040000000000000000,410000000000000000,2776888185,3262503969417751257,4048609821216143⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨3040000000000000000,3050000000000000000,410000000000000000,2662674718,3305716325654186716,3927580555227232⟩ 4600000000000000000 false)
  (.tile ⟨3050000000000000000,3060000000000000000,410000000000000000,2553158853,3348068298928049987,3809788345193274⟩ 4600000000000000000 false))
  (.pair (.tile ⟨3060000000000000000,3070000000000000000,410000000000000000,2448147380,3389541877774651443,3695159312409774⟩ 4600000000000000000 false)
  (.tile ⟨3070000000000000000,3080000000000000000,410000000000000000,2347455031,3430121608758589920,3583620862793866⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨3080000000000000000,3090000000000000000,410000000000000000,2250904162,3469794546545467089,3475101676900048⟩ 4600000000000000000 false)
  (.tile ⟨3090000000000000000,3100000000000000000,410000000000000000,2158324432,3508550192413286269,3369531699486473⟩ 4600000000000000000 false))
  (.pair (.tile ⟨3100000000000000000,3110000000000000000,410000000000000000,2069552511,3546380422319853235,3266842128815540⟩ 4600000000000000000 false)
  (.tile ⟨3110000000000000000,3120000000000000000,410000000000000000,1984431779,3583279405728109075,3166965405779778⟩ 4600000000000000000 false))))))

def box192 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨3120000000000000000,3130000000000000000,410000000000000000,1902812066,3619243516455375565,3069835202493053⟩ 4600000000000000000 false)
  (.tile ⟨3130000000000000000,3140000000000000000,410000000000000000,1824549374,3654271236705728693,2975386410858506⟩ 4600000000000000000 false))
  (.pair (.tile ⟨3140000000000000000,3160000000000000000,410000000000000000,1749505628,3721521362417336145,2883555130819789⟩ 4600000000000000000 false)
  (.tile ⟨3160000000000000000,3180000000000000000,410000000000000000,1608550842,3785055844192443710,2707495472863675⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨3180000000000000000,3200000000000000000,410000000000000000,1478952551,3844927603664387224,2541168726548755⟩ 4600000000000000000 false)
  (.tile ⟨3200000000000000000,3220000000000000000,410000000000000000,1359795783,3901474422208766279,2384105928142014⟩ 4617194426059722900 true))
  (.pair (.tile ⟨3220000000000000000,3240000000000000000,410000000000000000,1250239282,3957247472278410360,2235856240400875⟩ 4660984778404235839 true)
  (.tile ⟨3240000000000000000,3260000000000000000,410000000000000000,1149509571,4012868255910539251,2095986530955272⟩ 4704938995838165283 true))))
  (.pair (.pair (.pair (.tile ⟨3260000000000000000,3280000000000000000,410000000000000000,1056895485,4068334674261494719,1964080942591060⟩ 4749047744274139403 true)
  (.tile ⟨3280000000000000000,3300000000000000000,410000000000000000,971743166,4123641638043201074,1839740456787209⟩ 4793299615383148192 true))
  (.pair (.tile ⟨3300000000000000000,3320000000000000000,410000000000000000,893451430,4178790113041902397,1722582452148677⟩ 4837687349319458007 true)
  (.tile ⟨3320000000000000000,3340000000000000000,410000000000000000,821467532,4233777960884385542,1612240258876980⟩ 4882201611995697020 true)))
  (.pair (.pair (.tile ⟨3340000000000000000,3360000000000000000,410000000000000000,755283257,4288601526669811936,1508362710676134⟩ 4926832032203674316 true)
  (.tile ⟨3360000000000000000,3380000000000000000,410000000000000000,694431340,4343261472605427194,1410613695339664⟩ 4971571350097656250 true))
  (.pair (.tile ⟨3380000000000000000,3400000000000000000,410000000000000000,638482162,4397758267878804122,1318671705012798⟩ 5016412305831909179 true)
  (.tile ⟨3400000000000000000,3420000000000000000,410000000000000000,587040718,4452089342175332291,1232229387278469⟩ 5061345565319061278 true)))))
  (.pair (.pair (.pair (.pair (.tile ⟨3420000000000000000,3440000000000000000,410000000000000000,539743827,4506256252262073851,1150993098112610⟩ 5106364905834197997 true)
  (.tile ⟨3440000000000000000,3460000000000000000,410000000000000000,496257567,4560258908720517589,1074682457424484⟩ 5151463067531585692 true))
  (.pair (.tile ⟨3460000000000000000,3480000000000000000,410000000000000000,456274923,4614098412228601822,1003029908327211⟩ 5196633827686309814 true)
  (.tile ⟨3480000000000000000,3500000000000000000,410000000000000000,419513615,4667774246394295086,935780280632550⟩ 5241869926452636718 true)))
  (.pair (.pair (.tile ⟨3500000000000000000,3520000000000000000,410000000000000000,385714106,4721288440002892783,872690359497733⟩ 5287166178226470946 true)
  (.tile ⟨3520000000000000000,3540000000000000000,410000000000000000,354637766,4774642756159843801,813528459815222⟩ 5332517397403717040 true))
  (.pair (.tile ⟨3540000000000000000,3560000000000000000,410000000000000000,326065195,4827836000461578584,758074006917058⟩ 5377916324138641356 true)
  (.tile ⟨3560000000000000000,3580000000000000000,410000000000000000,299794670,4880870828441954062,706117124174765⟩ 5423358809947967528 true))))
  (.pair (.pair (.pair (.tile ⟨3580000000000000000,3600000000000000000,410000000000000000,275640717,4933748287946452244,657458228001735⟩ 5468839669227600097 true)
  (.tile ⟨3600000000000000000,3620000000000000000,410000000000000000,253432808,4986471849829434438,611907630636399⟩ 5514355790615081786 true))
  (.pair (.tile ⟨3620000000000000000,3640000000000000000,410000000000000000,233014154,5039040748009720142,569285151140488⟩ 5559900951385498046 true)
  (.tile ⟨3640000000000000000,3660000000000000000,410000000000000000,214240594,5091457970917738963,529419734919364⟩ 5605472040176391601 true)))
  (.pair (.pair (.tile ⟨3660000000000000000,3680000000000000000,410000000000000000,196979592,5143724944363612622,492149082071902⟩ 5651064908504486083 true)
  (.tile ⟨3680000000000000000,3700000000000000000,410000000000000000,181109279,5195842875943565543,457319284804051⟩ 5696675407886505126 true))
  (.pair (.tile ⟨3700000000000000000,3720000000000000000,410000000000000000,166517610,5247815346278128529,424784474119563⟩ 5742301464080810546 true)
  (.tile ⟨3720000000000000000,3740000000000000000,410000000000000000,153101567,5299641833209924826,394406475942436⟩ 5787937891483306884 true))))))

def box224 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨3740000000000000000,3760000000000000000,410000000000000000,140766433,5351326764727472565,366054476805217⟩ 5833583652973175048 true)
  (.tile ⟨3760000000000000000,3780000000000000000,410000000000000000,129425120,5402871772986626221,339604699194843⟩ 5879235637187957762 true))
  (.pair (.tile ⟨3780000000000000000,3800000000000000000,410000000000000000,118997557,5454277031820082012,314940086622443⟩ 5924889695644378661 true)
  (.tile ⟨3800000000000000000,3820000000000000000,410000000000000000,109410128,5505546338698363269,291949998423657⟩ 5970544791221618651 true)))
  (.pair (.pair (.tile ⟨3820000000000000000,3840000000000000000,410000000000000000,100595137,5556680762117346338,270529914330755⟩ 6016197812557220458 true)
  (.tile ⟨3840000000000000000,3860000000000000000,410000000000000000,92490360,5607682457433791581,250581148742196⟩ 6061846685409545898 true))
  (.pair (.tile ⟨3860000000000000000,3880000000000000000,410000000000000000,85038569,5658553403927236731,232010574692864⟩ 6107489335536956786 true)
  (.tile ⟨3880000000000000000,3900000000000000000,410000000000000000,78187156,5709296655165924279,214730357398662⟩ 6153124725818634033 true))))
  (.pair (.pair (.pair (.tile ⟨3900000000000000000,3920000000000000000,410000000000000000,71887751,5759912614030547147,198657697334168⟩ 6198749744892120360 true)
  (.tile ⟨3920000000000000000,3960000000000000000,410000000000000000,66095877,5860772208089399805,183714582690109⟩ 6289963483810424804 true))
  (.pair (.tile ⟨3960000000000000000,4000000000000000000,410000000000000000,55874459,5961148558897672935,156927460556742⟩ 6381119143962860106 true)
  (.tile ⟨4000000000000000000,4040000000000000000,410000000000000000,47233735,6061058241895680965,133831823677271⟩ 6472207391262054442 true)))
  (.pair (.pair (.tile ⟨4040000000000000000,4080000000000000000,410000000000000000,39929258,6160513359106076370,113952793931417⟩ 6563216817378997801 true)
  (.tile ⟨4080000000000000000,4120000000000000000,410000000000000000,33754385,6259531395410319594,96871425936821⟩ 6654142236709594726 true))
  (.pair (.tile ⟨4120000000000000000,4160000000000000000,410000000000000000,28534428,6358124468345533080,82218876933410⟩ 6744975352287292479 true)
  (.tile ⟨4160000000000000000,4200000000000000000,410000000000000000,24121714,6456307894818057185,69671076507761⟩ 6835712015628814696 true)))))
  (.pair (.pair (.pair (.pair (.tile ⟨4200000000000000000,4240000000000000000,410000000000000000,20391404,6554093137659362493,58943868441957⟩ 6926346004009246825 true)
  (.tile ⟨4240000000000000000,4280000000000000000,410000000000000000,17237970,6651493876278392411,49788596261124⟩ 7016874206066131591 true))
  (.pair (.tile ⟨4280000000000000000,4320000000000000000,410000000000000000,14572199,6748523709765973079,41988103817034⟩ 7107294547557830809 true)
  (.tile ⟨4320000000000000000,4360000000000000000,410000000000000000,12318678,6845192749941000095,35353122338135⟩ 7197602880001068114 true)))
  (.pair (.pair (.tile ⟨4360000000000000000,4400000000000000000,410000000000000000,10413653,6941512416178925868,29719015832464⟩ 7287797129154205321 true)
  (.tile ⟨4400000000000000000,4440000000000000000,410000000000000000,8803231,7037495482034092980,24942857416648⟩ 7377877295017242431 true))
  (.pair (.tile ⟨4440000000000000000,4520000000000000000,410000000000000000,7441852,7228490397750357159,20900810060376⟩ 7557688117027282714 true)
  (.tile ⟨4520000000000000000,4600000000000000000,410000000000000000,5318132,7418257324700243435,14605362775390⟩ 7737030160427093505 true))))
  (.pair (.pair (.pair (.tile ⟨4600000000000000000,4680000000000000000,410000000000000000,3800468,7606872022637039307,10141031095965⟩ 7915904617309570312 true)
  (.tile ⟨4680000000000000000,4760000000000000000,410000000000000000,2715911,7794403417082127760,6996364323325⟩ 8094315085411071776 true))
  (.pair (.tile ⟨4760000000000000000,4840000000000000000,410000000000000000,1940857,7980914104186557413,4796045070531⟩ 8272266750335693359 true)
  (.tile ⟨4840000000000000000,4920000000000000000,410000000000000000,1386985,8166463933396199392,3266740469331⟩ 8449768621921539306 true)))
  (.pair (.pair (.tile ⟨4920000000000000000,5000000000000000000,410000000000000000,991175,8351107552921054385,2210887011728⟩ 8626830399036407469 true)
  (.tile ⟨5000000000000000000,5150000000000000000,410000000000000000,708319,8695043623002797950,1486753615720⟩ 8957671332359313964 true))
  (.pair (.tile ⟨5150000000000000000,5250000000000000000,410000000000000000,377246,8922811174023047348,694437786788⟩ 9177430570125579833 true)
  (.tile ⟨5250000000000000000,5450000000000000000,410000000000000000,247871,9375041106852321675,412858225618⟩ 9615129670500755308 true))))))

def box256 : Grid :=
  (.pair (.pair (.tile ⟨5450000000000000000,5650000000000000000,410000000000000000,107010,9823315092018772752,141614405073⟩ 10050558951497077941 true)
  (.tile ⟨5650000000000000000,6250000000000000000,410000000000000000,46198,11148700655158037555,46670486493⟩ 11344972565770149229 true))
  (.pair (.tile ⟨6250000000000000000,6850000000000000000,410000000000000000,3718,12451538100765041201,1314067238⟩ 12624707058072090147 true)
  (.tile ⟨6850000000000000000,10000000000000000000,410000000000000000,301,19091225270843053273,25813627⟩ 19199921846389770507 true)))

def data : Grid := (.pair (.pair (.pair box0
  box32)
  (.pair box64
  box96))
  (.pair (.pair box128
  box160)
  (.pair box192
  (.pair box224
  box256))))

theorem envelope : data.survey 410000000000000000 75000000000000000 110000000000000000 11000000000000000000 = true := by decide +kernel

theorem ends : data.left = -10000000000000000000 ∧ data.right = 10000000000000000000 := by decide +kernel


theorem cost0 : data.test 0 38000000000000000 = true ∧
    data.due 0 38000000000000000 1241000000000000000 ≤ 456143266792829561 := by decide +kernel

theorem cost1 : data.test 38000000000000000 101000000000000000 = true ∧
    data.due 38000000000000000 101000000000000000 1199000000000000000 ≤ 469683462102287011 := by decide +kernel

theorem cost2 : data.test 101000000000000000 195000000000000000 = true ∧
    data.due 101000000000000000 195000000000000000 1095000000000000000 ≤ 501234348897048522 := by decide +kernel

theorem cost3 : data.test 195000000000000000 310000000000000000 = true ∧
    data.due 195000000000000000 310000000000000000 935000000000000000 ≤ 552369181174748535 := by decide +kernel

theorem cost4 : data.test 310000000000000000 410000000000000000 = true ∧
    data.due 310000000000000000 410000000000000000 761000000000000000 ≤ 589105741680088908 := by decide +kernel

theorem coverage : Cover 4 0.41 0.075 0.11 11 0 0.41 := by
  have hv := Grid.survey_valid (by norm_num [coeff,scale])
    (by norm_num [coeff,scale]) (by norm_num [coeff,scale]) envelope
  have hw := full_width ends
  have h0 := covered (D:=4000000000000000000) hv hw cost0 (by decide +kernel)
  have h1 := covered (D:=4000000000000000000) hv hw cost1 (by decide +kernel)
  have h2 := covered (D:=4000000000000000000) hv hw cost2 (by decide +kernel)
  have h3 := covered (D:=4000000000000000000) hv hw cost3 (by decide +kernel)
  have h4 := covered (D:=4000000000000000000) hv hw cost4 (by decide +kernel)
  have hx := h0.join h1
  have hx := hx.join h2
  have hx := hx.join h3
  have hx := hx.join h4
  norm_num [coeff,scale] at hx ⊢
  exact hx

end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Row3
end

end

-- V14NewFeesRow4 42b71bdc509ac4967b01ed9bb968c067fcfe03b5d21bce396390cf9381f5b54a
section

noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Row4
set_option maxHeartbeats 0
set_option maxRecDepth 32000
set_option Elab.async false

def box0 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨-10000000000000000000,-6350000000000000000,110000000000000000,21890980127515945335,36,699863524⟩ 4600000000000000000 false)
  (.tile ⟨-6350000000000000000,-5750000000000000000,110000000000000000,15047989339787181095,374,26393405620⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-5750000000000000000,-5350000000000000000,110000000000000000,13961735353968495174,1970,243010834691⟩ 4600000000000000000 false)
  (.tile ⟨-5350000000000000000,-5150000000000000000,110000000000000000,13246780852694825506,4522,694437786788⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-5150000000000000000,-5000000000000000000,110000000000000000,12892427991288084486,8432,1486753615720⟩ 4600000000000000000 false)
  (.tile ⟨-5000000000000000000,-4840000000000000000,110000000000000000,12628140847610434979,16399,3266740469331⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-4840000000000000000,-4680000000000000000,110000000000000000,12347707283391152648,31889,6996364323325⟩ 4600000000000000000 false)
  (.tile ⟨-4680000000000000000,-4600000000000000000,110000000000000000,12068871363623141560,44468,10141031095965⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨-4600000000000000000,-4520000000000000000,110000000000000000,11930078408149568904,62010,14605362775390⟩ 4600000000000000000 false)
  (.tile ⟨-4520000000000000000,-4440000000000000000,110000000000000000,11791716497263596314,86475,20900810060376⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-4440000000000000000,-4360000000000000000,110000000000000000,11653796777337213804,120591,29719015832464⟩ 4600000000000000000 false)
  (.tile ⟨-4360000000000000000,-4280000000000000000,110000000000000000,11516330693478461441,168168,41988103817034⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-4280000000000000000,-4240000000000000000,110000000000000000,11379329994824475348,198589,49788596261124⟩ 4600000000000000000 false)
  (.tile ⟨-4240000000000000000,-4200000000000000000,110000000000000000,11311007920936727427,234513,58943868441957⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-4200000000000000000,-4160000000000000000,110000000000000000,11242806739594728467,276936,69671076507761⟩ 4600000000000000000 false)
  (.tile ⟨-4160000000000000000,-4120000000000000000,110000000000000000,11174728007153065370,327034,82218876933410⟩ 4600000000000000000 false)))))
  (.pair (.pair (.pair (.pair (.tile ⟨-4120000000000000000,-4080000000000000000,110000000000000000,11106773299863007938,386196,96871425936821⟩ 4600000000000000000 false)
  (.tile ⟨-4080000000000000000,-4040000000000000000,110000000000000000,11038944214003063425,456059,113952793931417⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-4040000000000000000,-4000000000000000000,110000000000000000,10971242366003292267,538562,133831823677271⟩ 4600000000000000000 false)
  (.tile ⟨-4000000000000000000,-3960000000000000000,110000000000000000,10903669392562971877,635989,156927460556742⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-3960000000000000000,-3920000000000000000,110000000000000000,10836226950761180787,751039,183714582690109⟩ 4600000000000000000 false)
  (.tile ⟨-3920000000000000000,-3880000000000000000,110000000000000000,10768916718159860686,886903,214730357398662⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3880000000000000000,-3840000000000000000,110000000000000000,10701740392898898970,1047347,250581148742196⟩ 4600000000000000000 false)
  (.tile ⟨-3840000000000000000,-3800000000000000000,110000000000000000,10634699693782759437,1236813,291949998423657⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨-3800000000000000000,-3760000000000000000,110000000000000000,10567796360358173619,1460555,339604699194843⟩ 4600000000000000000 false)
  (.tile ⟨-3760000000000000000,-3740000000000000000,110000000000000000,10501032152982390102,1587175,366054476805217⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3740000000000000000,-3720000000000000000,110000000000000000,10467702777379372617,1724773,394406475942436⟩ 4600000000000000000 false)
  (.tile ⟨-3720000000000000000,-3700000000000000000,110000000000000000,10434408852881463987,1874298,424784474119563⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-3700000000000000000,-3680000000000000000,110000000000000000,10401150605410515367,2036788,457319284804051⟩ 4600000000000000000 false)
  (.tile ⟨-3680000000000000000,-3660000000000000000,110000000000000000,10367928262198053465,2213364,492149082071902⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3660000000000000000,-3640000000000000000,110000000000000000,10334742051786161664,2405247,529419734919364⟩ 4600000000000000000 false)
  (.tile ⟨-3640000000000000000,-3620000000000000000,110000000000000000,10301592204028175379,2613765,569285151140488⟩ 4600000000000000000 false))))))

def box32 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨-3620000000000000000,-3600000000000000000,110000000000000000,10268478950089187113,2840362,611907630636399⟩ 4600000000000000000 false)
  (.tile ⟨-3600000000000000000,-3580000000000000000,110000000000000000,10235402522446356604,3086601,657458228001735⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3580000000000000000,-3560000000000000000,110000000000000000,10202363154889021410,3354189,706117124174765⟩ 4600000000000000000 false)
  (.tile ⟨-3560000000000000000,-3540000000000000000,110000000000000000,10169361082518603208,3644975,758074006917058⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-3540000000000000000,-3520000000000000000,110000000000000000,10136396541748305043,3960970,813528459815222⟩ 4600000000000000000 false)
  (.tile ⟨-3520000000000000000,-3500000000000000000,110000000000000000,10103469770302594691,4304358,872690359497733⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3500000000000000000,-3480000000000000000,110000000000000000,10070581007216469269,4677518,935780280632550⟩ 4600000000000000000 false)
  (.tile ⟨-3480000000000000000,-3460000000000000000,110000000000000000,10037730492834496136,5083027,1003029908327211⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨-3460000000000000000,-3440000000000000000,110000000000000000,10004918468809625123,5523691,1074682457424484⟩ 4600000000000000000 false)
  (.tile ⟨-3440000000000000000,-3420000000000000000,110000000000000000,9972145178101767020,6002558,1150993098112610⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3420000000000000000,-3400000000000000000,110000000000000000,9939410864976133261,6522940,1232229387278469⟩ 4600000000000000000 false)
  (.tile ⟨-3400000000000000000,-3380000000000000000,110000000000000000,9906715775001331641,7088435,1318671705012798⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-3380000000000000000,-3360000000000000000,110000000000000000,9874060155047212882,7702954,1410613695339664⟩ 4600000000000000000 false)
  (.tile ⟨-3360000000000000000,-3340000000000000000,110000000000000000,9841444253282462821,8370749,1508362710676134⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3340000000000000000,-3320000000000000000,110000000000000000,9808868319171934909,9096437,1612240258876980⟩ 4600000000000000000 false)
  (.tile ⟨-3320000000000000000,-3300000000000000000,110000000000000000,9776332603473717718,9885036,1722582452148677⟩ 4600000000000000000 false)))))
  (.pair (.pair (.pair (.pair (.tile ⟨-3300000000000000000,-3280000000000000000,110000000000000000,9743837358235932060,10742003,1839740456787209⟩ 4600000000000000000 false)
  (.tile ⟨-3280000000000000000,-3260000000000000000,110000000000000000,9711382836793252316,11673263,1964080942591060⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3260000000000000000,-3240000000000000000,110000000000000000,9678969293763146505,12685257,2095986530955272⟩ 4600000000000000000 false)
  (.tile ⟨-3240000000000000000,-3220000000000000000,110000000000000000,9646596985041829602,13784985,2235856240400875⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-3220000000000000000,-3200000000000000000,110000000000000000,9614266167799924575,14980049,2384105928142014⟩ 4600000000000000000 false)
  (.tile ⟨-3200000000000000000,-3180000000000000000,110000000000000000,9581977100477825551,16278721,2541168726548755⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3180000000000000000,-3160000000000000000,110000000000000000,9549730042780757532,17689976,2707495472863675⟩ 4600000000000000000 false)
  (.tile ⟨-3160000000000000000,-3140000000000000000,110000000000000000,9517525255673527007,19223580,2883555130819789⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨-3140000000000000000,-3120000000000000000,110000000000000000,9485363001374957793,20890135,3069835202493053⟩ 4600000000000000000 false)
  (.tile ⟨-3120000000000000000,-3100000000000000000,110000000000000000,9453243543352006426,22701171,3266842128815540⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3100000000000000000,-3080000000000000000,110000000000000000,9421167146313551367,24669212,3475101676900048⟩ 4600000000000000000 false)
  (.tile ⟨-3080000000000000000,-3060000000000000000,110000000000000000,9389134076203850287,26807868,3695159312409774⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-3060000000000000000,-3040000000000000000,110000000000000000,9357144600195659670,29131932,3927580555227232⟩ 4600000000000000000 false)
  (.tile ⟨-3040000000000000000,-3020000000000000000,110000000000000000,9325198986683010954,31657476,4172951316254925⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-3020000000000000000,-3000000000000000000,110000000000000000,9293297505273637407,34401969,4431878213443079⟩ 4600000000000000000 false)
  (.tile ⟨-3000000000000000000,-2980000000000000000,110000000000000000,9261440426781045939,37384391,4704988865088032⟩ 4600000000000000000 false))))))

def box64 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨-2980000000000000000,-2970000000000000000,110000000000000000,9229628023216228030,38971203,4847065038297244⟩ 4600000000000000000 false)
  (.tile ⟨-2970000000000000000,-2960000000000000000,110000000000000000,9213738659860483665,40625368,4992932157767695⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2960000000000000000,-2950000000000000000,110000000000000000,9197860567779003948,42349747,5142674697067604⟩ 4600000000000000000 false)
  (.tile ⟨-2950000000000000000,-2940000000000000000,110000000000000000,9181993781306039718,44147319,5296378487481376⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-2940000000000000000,-2930000000000000000,110000000000000000,9166138334848994428,46021189,5454130724060576⟩ 4600000000000000000 false)
  (.tile ⟨-2930000000000000000,-2920000000000000000,110000000000000000,9150294262888121229,47974597,5616019970854027⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2920000000000000000,-2910000000000000000,110000000000000000,9134461599976213998,50010920,5782136165730614⟩ 4600000000000000000 false)
  (.tile ⟨-2910000000000000000,-2900000000000000000,110000000000000000,9118640380738292284,52133676,5952570624726344⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨-2900000000000000000,-2890000000000000000,110000000000000000,9102830639871280105,54346535,6127416045750230⟩ 4600000000000000000 false)
  (.tile ⟨-2890000000000000000,-2880000000000000000,110000000000000000,9087032412143678567,56653319,6306766511574788⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2880000000000000000,-2870000000000000000,110000000000000000,9071245732395232249,59058019,6490717492498500⟩ 4600000000000000000 false)
  (.tile ⟨-2870000000000000000,-2860000000000000000,110000000000000000,9055470635536589316,61564786,6679365848049321⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-2860000000000000000,-2850000000000000000,110000000000000000,9039707156548955306,64177957,6872809828319506⟩ 4600000000000000000 false)
  (.tile ⟨-2850000000000000000,-2840000000000000000,110000000000000000,9023955330483740562,66902045,7071149074533286⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2840000000000000000,-2820000000000000000,110000000000000000,9008215192462201242,72702008,7482918883125116⟩ 4600000000000000000 false)
  (.tile ⟨-2820000000000000000,-2800000000000000000,110000000000000000,8976770121382203455,79004791,7915500201449839⟩ 4600000000000000000 false)))))
  (.pair (.pair (.pair (.pair (.tile ⟨-2800000000000000000,-2780000000000000000,110000000000000000,8945372225661877994,85853983,8369740129768670⟩ 4600000000000000000 false)
  (.tile ⟨-2780000000000000000,-2755000000000000000,110000000000000000,8914021788747605911,95256413,8969323660258257⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2755000000000000000,-2725000000000000000,110000000000000000,8874900915112047295,107908276,9737751116475904⟩ 4600000000000000000 false)
  (.tile ⟨-2725000000000000000,-2685000000000000000,110000000000000000,8828055123406484988,127429153,10850488533272116⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-2685000000000000000,-2665000000000000000,110000000000000000,8765764095809614488,138476418,11446798219864027⟩ 4600000000000000000 false)
  (.tile ⟨-2665000000000000000,-2645000000000000000,110000000000000000,8734692101048359302,150481408,12071049890775919⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2645000000000000000,-2625000000000000000,110000000000000000,8703669505944950105,163527151,12724254448391722⟩ 4600000000000000000 false)
  (.tile ⟨-2625000000000000000,-2600000000000000000,110000000000000000,8672696601958039977,181436080,13583046280358881⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨-2600000000000000000,-2580000000000000000,110000000000000000,8634050795691271486,197165390,14305189544473979⟩ 4600000000000000000 false)
  (.tile ⟨-2580000000000000000,-2560000000000000000,110000000000000000,8603190767348370860,214258328,15059700516688665⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2560000000000000000,-2520000000000000000,110000000000000000,8572381383959981601,253018205,16670192727284754⟩ 4600000000000000000 false)
  (.tile ⟨-2520000000000000000,-2480000000000000000,110000000000000000,8510915734760217139,298789846,18423410828181574⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-2480000000000000000,-2440000000000000000,110000000000000000,8449656222346383651,352841696,20328464835586101⟩ 4600000000000000000 false)
  (.tile ⟨-2440000000000000000,-2400000000000000000,110000000000000000,8388605234667665491,416671668,22394648967299193⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2400000000000000000,-2320000000000000000,110000000000000000,8327765172730734149,581061529,27048239487845129⟩ 4600000000000000000 false)
  (.tile ⟨-2320000000000000000,-2240000000000000000,110000000000000000,8206727491342673741,810308302,32460429915776022⟩ 4600000000000000000 false))))))

def box96 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨-2240000000000000000,-2160000000000000000,110000000000000000,8086562621086203347,1130000065,38707048099814532⟩ 4600000000000000000 false)
  (.tile ⟨-2160000000000000000,-2080000000000000000,110000000000000000,7967290167394004797,1575820198,45861299533410671⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-2080000000000000000,-1920000000000000000,110000000000000000,7848929871862752945,3064524470,63156859243481542⟩ 4600000000000000000 false)
  (.tile ⟨-1920000000000000000,-1760000000000000000,110000000000000000,7615025228423793473,5959633888,84776750970544588⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-1760000000000000000,-1600000000000000000,110000000000000000,1878284899031773620,11589804890,110921334456438007⟩ 4600000000000000000 false)
  (.tile ⟨-1600000000000000000,-1440000000000000000,110000000000000000,942479783488917479,22538900421,141460593100960791⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-1440000000000000000,-1360000000000000000,110000000000000000,472914542122824629,31431206050,158225488513850167⟩ 4600000000000000000 false)
  (.tile ⟨-1360000000000000000,-1280000000000000000,110000000000000000,334994749341584786,43831807531,175848202337958750⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨-1280000000000000000,-1200000000000000000,110000000000000000,237297598765718705,61124839084,194186904002616900⟩ 4600000000000000000 false)
  (.tile ⟨-1200000000000000000,-1160000000000000000,110000000000000000,168092640516989092,72182498101,203572276749881494⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-1160000000000000000,-1120000000000000000,110000000000000000,141473918286634354,85240520063,213070075180157494⟩ 4600000000000000000 false)
  (.tile ⟨-1120000000000000000,-1080000000000000000,110000000000000000,119070469924313028,100660776602,222654467504525871⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-1080000000000000000,-1040000000000000000,110000000000000000,100214775134156280,118870603034,232298014134741741⟩ 4600000000000000000 false)
  (.tile ⟨-1040000000000000000,-960000000000000000,110000000000000000,84345020497212571,165768823032,251645432155057409⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-960000000000000000,-880000000000000000,110000000000000000,59746826302258052,231169883665,270865144170478970⟩ 4600000000000000000 false)
  (.tile ⟨-880000000000000000,-800000000000000000,110000000000000000,42322395955893612,322373746626,289692804983819919⟩ 4600000000000000000 false)))))
  (.pair (.pair (.pair (.pair (.tile ⟨-800000000000000000,-720000000000000000,110000000000000000,29979588223724062,449560442048,307852589896042384⟩ 4600000000000000000 false)
  (.tile ⟨-720000000000000000,-640000000000000000,110000000000000000,21236409594502699,626926347288,325063666856612379⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-640000000000000000,-560000000000000000,110000000000000000,15043072035673050,874268763426,341047259672511236⟩ 4600000000000000000 false)
  (.tile ⟨-560000000000000000,-480000000000000000,110000000000000000,10655945473097223,1219195656248,355534061555363463⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨-480000000000000000,-320000000000000000,110000000000000000,7548270517847932,2370993127939,379032160042416827⟩ 4600000000000000000 false)
  (.tile ⟨-320000000000000000,-160000000000000000,110000000000000000,3787550450840845,4610915226726,393870059305454386⟩ 4600000000000000000 false))
  (.pair (.tile ⟨-160000000000000000,0,110000000000000000,1900506879048715,8966931185322,398944000000000000⟩ 4600000000000000000 false)
  (.tile ⟨0,360000000000000000,443000000000000000,953631338705996,42580986989201,398944000000000000⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨360000000000000000,840000000000000000,443000000000000000,205185686066885,387350035560807,373912217264555729⟩ 4600000000000000000 false)
  (.tile ⟨840000000000000000,1640000000000000000,443000000000000000,27328234586844,15307152931622813,280345023392268826⟩ 4600000000000000000 false))
  (.pair (.tile ⟨1640000000000000000,2120000000000000000,443000000000000000,949263333500,135602836411968154,103961565855589952⟩ 4600000000000000000 false)
  (.tile ⟨2120000000000000000,2280000000000000000,443000000000000000,126430642375,274286483990526157,42166314098322723⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨2280000000000000000,2320000000000000000,443000000000000000,64566560351,325772536298379360,29654736553114631⟩ 4600000000000000000 false)
  (.tile ⟨2320000000000000000,2340000000000000000,443000000000000000,54581627949,354744571368489940,27048239487845129⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2340000000000000000,2360000000000000000,443000000000000000,50184072601,386060462552495208,25816709819516352⟩ 4600000000000000000 false)
  (.tile ⟨2360000000000000000,2380000000000000000,443000000000000000,46140821402,419867421792653555,24631398248139278⟩ 4600000000000000000 false))))))

def box128 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨2380000000000000000,2400000000000000000,443000000000000000,42423328615,456314248959395122,23491109076349297⟩ 4600000000000000000 false)
  (.tile ⟨2400000000000000000,2420000000000000000,443000000000000000,39005348391,495549801046105414,22394648967299193⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2420000000000000000,2440000000000000000,443000000000000000,35862749468,537721178985650907,21340828700235750⟩ 4600000000000000000 false)
  (.tile ⟨2440000000000000000,2460000000000000000,443000000000000000,32973344799,582971619273842282,20328464835586101⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨2460000000000000000,2480000000000000000,443000000000000000,30316734919,631438084846958562,19356381290873540⟩ 4600000000000000000 false)
  (.tile ⟨2480000000000000000,2500000000000000000,443000000000000000,27874163915,683248559536204006,18423410828181574⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2500000000000000000,2520000000000000000,443000000000000000,25628387005,738519062528724370,17528396453236721⟩ 4600000000000000000 false)
  (.tile ⟨2520000000000000000,2540000000000000000,443000000000000000,23563548795,797350413808499481,16670192727284754⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨2540000000000000000,2560000000000000000,443000000000000000,21665071341,859824798461219501,15847666993238568⟩ 4600000000000000000 false)
  (.tile ⟨2560000000000000000,2580000000000000000,443000000000000000,19919551211,926002196219986997,15059700516688665⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2580000000000000000,2590000000000000000,443000000000000000,18314664879,960491305591535837,14305189544473979⟩ 4600000000000000000 false)
  (.tile ⟨2590000000000000000,2600000000000000000,443000000000000000,17561382006,995916762232188934,13940139287748590⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨2600000000000000000,2610000000000000000,443000000000000000,16839081692,1032278215589475955,13583046280358881⟩ 4600000000000000000 false)
  (.tile ⟨2610000000000000000,2620000000000000000,443000000000000000,16146489627,1069573264577042222,13233777188238378⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2620000000000000000,2630000000000000000,443000000000000000,15482383907,1107797358211311941,12892199782380954⟩ 4600000000000000000 false)
  (.tile ⟨2630000000000000000,2640000000000000000,443000000000000000,14845592884,1146943702385523085,12558182962880285⟩ 4600000000000000000 false)))))
  (.pair (.pair (.pair (.pair (.tile ⟨2640000000000000000,2650000000000000000,443000000000000000,14234993106,1187003173975657597,12231596781166875⟩ 4600000000000000000 false)
  (.tile ⟨2650000000000000000,2660000000000000000,443000000000000000,13649507326,1227964243430458289,11912312461811914⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2660000000000000000,2670000000000000000,443000000000000000,13088102602,1269812907127133417,11600202422714812⟩ 4600000000000000000 false)
  (.tile ⟨2670000000000000000,2680000000000000000,443000000000000000,12549788480,1312532630663793492,11295140294228152⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨2680000000000000000,2690000000000000000,443000000000000000,12033615242,1356104304196468643,10997000937447736⟩ 4600000000000000000 false)
  (.tile ⟨2690000000000000000,2700000000000000000,443000000000000000,11538672231,1400506211005646546,10705660461154015⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2700000000000000000,2710000000000000000,443000000000000000,11064086248,1445714010306923883,10420996237724752⟩ 4600000000000000000 false)
  (.tile ⟨2710000000000000000,2720000000000000000,443000000000000000,10609020006,1491700735151493085,10142886918212752⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨2720000000000000000,2730000000000000000,443000000000000000,10172670662,1538436806399683161,9871212445954734⟩ 4600000000000000000 false)
  (.tile ⟨2730000000000000000,2740000000000000000,443000000000000000,9754268382,1585890063298539654,9605854069751628⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2740000000000000000,2750000000000000000,443000000000000000,9353075007,1634025811293859626,9346694355711270⟩ 4600000000000000000 false)
  (.tile ⟨2750000000000000000,2760000000000000000,443000000000000000,8968382732,1682806887378172830,9093617197962132⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨2760000000000000000,2770000000000000000,443000000000000000,8599512865,1732193743208102434,8846507828765213⟩ 4600000000000000000 false)
  (.tile ⟨2770000000000000000,2780000000000000000,443000000000000000,8245814633,1782144545877397918,8605252827769169⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2780000000000000000,2790000000000000000,443000000000000000,7906664022,1832615296174575314,8369740129768670⟩ 4600000000000000000 false)
  (.tile ⟨2790000000000000000,2800000000000000000,443000000000000000,7581462689,1883559963870322841,8139859032197649⟩ 4600000000000000000 false))))))

def box160 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨2800000000000000000,2810000000000000000,443000000000000000,7269636900,1934930639296951264,7915500201449839⟩ 4600000000000000000 false)
  (.tile ⟨2810000000000000000,2820000000000000000,443000000000000000,6970636519,1986677700391355381,7696555678431931⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2820000000000000000,2830000000000000000,443000000000000000,6683934034,2038749994086249680,7482918883125116⟩ 4600000000000000000 false)
  (.tile ⟨2830000000000000000,2840000000000000000,443000000000000000,6409023636,2091095030701911564,7274484618709069⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨2840000000000000000,2850000000000000000,443000000000000000,6145420312,2143659189901782780,7071149074533286⟩ 4600000000000000000 false)
  (.tile ⟨2850000000000000000,2860000000000000000,443000000000000000,5892659002,2196387936547284693,6872809828319506⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2860000000000000000,2870000000000000000,443000000000000000,5650293774,2249226044551644194,6679365848049321⟩ 4600000000000000000 false)
  (.tile ⟨2870000000000000000,2880000000000000000,443000000000000000,5417897037,2302117826944380154,6490717492498500⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨2880000000000000000,2890000000000000000,443000000000000000,5195058785,2355007370050124002,6306766511574788⟩ 4600000000000000000 false)
  (.tile ⟨2890000000000000000,2900000000000000000,443000000000000000,4981385880,2407838769643005906,6127416045750230⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2900000000000000000,2910000000000000000,443000000000000000,4776501350,2460556367060210989,5952570624726344⟩ 4600000000000000000 false)
  (.tile ⟨2910000000000000000,2920000000000000000,443000000000000000,4580043726,2513104983134892512,5782136165730614⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨2920000000000000000,2930000000000000000,443000000000000000,4391666413,2565430147780122470,5616019970854027⟩ 4600000000000000000 false)
  (.tile ⟨2930000000000000000,2940000000000000000,443000000000000000,4211037064,2617478323329186696,5454130724060576⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2940000000000000000,2950000000000000000,443000000000000000,4037837008,2669197119659195706,5296378487481376⟩ 4600000000000000000 false)
  (.tile ⟨2950000000000000000,2960000000000000000,443000000000000000,3871760675,2720535499234703048,5142674697067604⟩ 4600000000000000000 false)))))
  (.pair (.pair (.pair (.pair (.tile ⟨2960000000000000000,2970000000000000000,443000000000000000,3712515066,2771443970558990448,4992932157767695⟩ 4600000000000000000 false)
  (.tile ⟨2970000000000000000,2980000000000000000,443000000000000000,3559819234,2821874768436451088,4847065038297244⟩ 4600000000000000000 false))
  (.pair (.tile ⟨2980000000000000000,2990000000000000000,443000000000000000,3413403790,2871782019829374266,4704988865088032⟩ 4600000000000000000 false)
  (.tile ⟨2990000000000000000,3000000000000000000,443000000000000000,3273010415,2921121894162258732,4566620515991277⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨3000000000000000000,3010000000000000000,443000000000000000,3138391424,2969852737253855588,4431878213443079⟩ 4600000000000000000 false)
  (.tile ⟨3010000000000000000,3020000000000000000,443000000000000000,3009309316,3017935188200731649,4300681517142430⟩ 4600000000000000000 false))
  (.pair (.tile ⟨3020000000000000000,3030000000000000000,443000000000000000,2885536362,3065332278756501743,4172951316254925⟩ 4600000000000000000 false)
  (.tile ⟨3030000000000000000,3040000000000000000,443000000000000000,2766854189,3112009514986627565,4048609821216143⟩ 4600000000000000000 false))))
  (.pair (.pair (.pair (.tile ⟨3040000000000000000,3050000000000000000,443000000000000000,2653053421,3157934941251820755,3927580555227232⟩ 4600000000000000000 false)
  (.tile ⟨3050000000000000000,3060000000000000000,443000000000000000,2543933280,3203079186581485160,3809788345193274⟩ 4600000000000000000 false))
  (.pair (.tile ⟨3060000000000000000,3070000000000000000,443000000000000000,2439301255,3247415493940926879,3695159312409774⟩ 4600000000000000000 false)
  (.tile ⟨3070000000000000000,3080000000000000000,443000000000000000,2338972747,3290919732855919951,3583620862793866⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨3080000000000000000,3090000000000000000,443000000000000000,2242770755,3333570396093007383,3475101676900048⟩ 4600000000000000000 false)
  (.tile ⟨3090000000000000000,3100000000000000000,443000000000000000,2150525552,3375348581291921194,3369531699486473⟩ 4600000000000000000 false))
  (.pair (.tile ⟨3100000000000000000,3110000000000000000,443000000000000000,2062074399,3416237958430616920,3266842128815540⟩ 4600000000000000000 false)
  (.tile ⟨3110000000000000000,3120000000000000000,443000000000000000,1977261242,3456224724159470578,3166965405779778⟩ 4600000000000000000 false))))))

def box192 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨3120000000000000000,3130000000000000000,443000000000000000,1895936453,3495297544174205699,3069835202493053⟩ 4600000000000000000 false)
  (.tile ⟨3130000000000000000,3140000000000000000,443000000000000000,1817956556,3533447484742927206,2975386410858506⟩ 4600000000000000000 false))
  (.pair (.tile ⟨3140000000000000000,3160000000000000000,443000000000000000,1743183972,3606954518304079301,2883555130819789⟩ 4600000000000000000 false)
  (.tile ⟨3160000000000000000,3180000000000000000,443000000000000000,1602738511,3676719196915160451,2707495472863675⟩ 4600000000000000000 false)))
  (.pair (.pair (.tile ⟨3180000000000000000,3200000000000000000,443000000000000000,1473608510,3742747531443603673,2541168726548755⟩ 4600000000000000000 false)
  (.tile ⟨3200000000000000000,3220000000000000000,443000000000000000,1354882303,3805074779852286264,2384105928142014⟩ 4600000000000000000 false))
  (.pair (.tile ⟨3220000000000000000,3240000000000000000,443000000000000000,1245721673,3863761880187919061,2235856240400875⟩ 4600000000000000000 false)
  (.tile ⟨3240000000000000000,3260000000000000000,443000000000000000,1145355938,3920526501996873897,2095986530955272⟩ 4643388986587524413 true))))
  (.pair (.pair (.pair (.tile ⟨3260000000000000000,3280000000000000000,443000000000000000,1053076503,3977121579248825917,1964080942591060⟩ 4687567222118377684 true)
  (.tile ⟨3280000000000000000,3300000000000000000,443000000000000000,968231873,4033545707068834397,1839740456787209⟩ 4731912434101104735 true))
  (.pair (.tile ⟨3300000000000000000,3320000000000000000,443000000000000000,890223036,4089796416402798163,1722582452148677⟩ 4776414251327514648 true)
  (.tile ⟨3320000000000000000,3340000000000000000,443000000000000000,818499245,4145871260152073272,1612240258876980⟩ 4821062302589416503 true)))
  (.pair (.pair (.tile ⟨3340000000000000000,3360000000000000000,443000000000000000,752554119,4201766286471556531,1508362710676134⟩ 4865845179557800292 true)
  (.tile ⟨3360000000000000000,3380000000000000000,443000000000000000,691922085,4257482003478513743,1410613695339664⟩ 4910754585266113281 true))
  (.pair (.tile ⟨3380000000000000000,3400000000000000000,443000000000000000,636175073,4313018739929614502,1318671705012798⟩ 4955782222747802734 true)
  (.tile ⟨3400000000000000000,3420000000000000000,443000000000000000,584919507,4368372280589869878,1232229387278469⟩ 5000916683673858642 true)))))
  (.pair (.pair (.pair (.pair (.tile ⟨3420000000000000000,3440000000000000000,443000000000000000,537793519,4423545566971528920,1150993098112610⟩ 5046151745319366454 true)
  (.tile ⟨3440000000000000000,3460000000000000000,443000000000000000,494464392,4478538378942147193,1074682457424484⟩ 5091479110717773437 true))
  (.pair (.tile ⟨3460000000000000000,3480000000000000000,443000000000000000,454626221,4533348876104044295,1003029908327211⟩ 5136889445781707762 true)
  (.tile ⟨3480000000000000000,3500000000000000000,443000000000000000,417997746,4587980670381655751,935780280632550⟩ 5182377564907073974 true)))
  (.pair (.pair (.tile ⟨3500000000000000000,3520000000000000000,443000000000000000,384320368,4642432854116099339,872690359497733⟩ 5227935171127319335 true)
  (.tile ⟨3520000000000000000,3540000000000000000,443000000000000000,353356320,4696707081582819713,813528459815222⟩ 5273556041717529296 true))
  (.pair (.tile ⟨3540000000000000000,3560000000000000000,443000000000000000,324886992,4750804724995993070,758074006917058⟩ 5319233953952789306 true)
  (.tile ⟨3560000000000000000,3580000000000000000,443000000000000000,298711393,4804726883910250532,706117124174765⟩ 5364962685108184814 true))))
  (.pair (.pair (.pair (.tile ⟨3580000000000000000,3600000000000000000,443000000000000000,274644718,4858477101334953183,657458228001735⟩ 5410738086700439452 true)
  (.tile ⟨3600000000000000000,3620000000000000000,443000000000000000,252517055,4912054561478042494,611907630636399⟩ 5456552898883819579 true))
  (.pair (.tile ⟨3620000000000000000,3640000000000000000,443000000000000000,232172182,4965460913474192087,569285151140488⟩ 5502401936054229735 true)
  (.tile ⟨3640000000000000000,3660000000000000000,443000000000000000,213466458,5018701522934725000,529419734919364⟩ 5548283123970031737 true)))
  (.pair (.pair (.tile ⟨3660000000000000000,3680000000000000000,443000000000000000,196267827,5071774804801834473,492149082071902⟩ 5594189202785491942 true)
  (.tile ⟨3680000000000000000,3700000000000000000,443000000000000000,180454859,5124684245237158650,457319284804051⟩ 5640117061138153075 true))
  (.pair (.tile ⟨3700000000000000000,3720000000000000000,443000000000000000,165915916,5177433039664122879,424784474119563⟩ 5686063587665557860 true)
  (.tile ⟨3720000000000000000,3740000000000000000,443000000000000000,152548351,5230021511233763649,394406475942436⟩ 5732023596763610839 true))))))

def box224 : Grid :=
  (.pair (.pair (.pair (.pair (.pair (.tile ⟨3740000000000000000,3760000000000000000,443000000000000000,140257788,5282452359323299850,366054476805217⟩ 5777993977069854735 true)
  (.tile ⟨3760000000000000000,3780000000000000000,443000000000000000,128957456,5334729318393226233,339604699194843⟩ 5823972654342651367 true))
  (.pair (.tile ⟨3780000000000000000,3800000000000000000,443000000000000000,118567572,5386853302484592275,314940086622443⟩ 5869955480098724364 true)
  (.tile ⟨3800000000000000000,3820000000000000000,443000000000000000,109014786,5438826298959612358,291949998423657⟩ 5915939342975616454 true)))
  (.pair (.pair (.tile ⟨3820000000000000000,3840000000000000000,443000000000000000,100231647,5490651348936391422,270529914330755⟩ 5961922168731689452 true)
  (.tile ⟨3840000000000000000,3860000000000000000,443000000000000000,92156156,5542330006521744239,250581148742196⟩ 6007900846004486083 true))
  (.pair (.tile ⟨3860000000000000000,3880000000000000000,443000000000000000,84731291,5593866147379008191,232010574692864⟩ 6053874337673187255 true)
  (.tile ⟨3880000000000000000,3900000000000000000,443000000000000000,77904635,5645259669510173882,214730357398662⟩ 6099838495254516601 true))))
  (.pair (.pair (.pair (.tile ⟨3900000000000000000,3920000000000000000,443000000000000000,71627992,5696515305566961355,198657697334168⟩ 6145793318748474120 true)
  (.tile ⟨3920000000000000000,3960000000000000000,443000000000000000,65857046,5798617148251238225,183714582690109⟩ 6237663555145263671 true))
  (.pair (.tile ⟨3960000000000000000,4000000000000000000,443000000000000000,55672562,5900189655327626172,156927460556742⟩ 6329471564292907714 true)
  (.tile ⟨4000000000000000000,4040000000000000000,443000000000000000,47063060,6001250660538630627,133831823677271⟩ 6421205937862396239 true)))
  (.pair (.pair (.tile ⟨4040000000000000000,4080000000000000000,443000000000000000,39784978,6101815608343744382,113952793931417⟩ 6512855267524719237 true)
  (.tile ⟨4080000000000000000,4120000000000000000,443000000000000000,33632417,6201902612314458954,96871425936821⟩ 6604412293434143066 true))
  (.pair (.tile ⟨4120000000000000000,4160000000000000000,443000000000000000,28431322,6301527736508918078,82218876933410⟩ 6695869755744934081 true)
  (.tile ⟨4160000000000000000,4200000000000000000,443000000000000000,24034552,6400705197806791171,69671076507761⟩ 6787220394611358642 true)))))
  (.pair (.pair (.pair (.pair (.tile ⟨4200000000000000000,4240000000000000000,443000000000000000,20317721,6499449916938522780,58943868441957⟩ 6878459024429321288 true)
  (.tile ⟨4240000000000000000,4280000000000000000,443000000000000000,17175683,6597777620836122756,49788596261124⟩ 6969582533836364745 true))
  (.pair (.tile ⟨4280000000000000000,4320000000000000000,443000000000000000,14519544,6695701411346078844,41988103817034⟩ 7060586774349212645 true)
  (.tile ⟨4320000000000000000,4360000000000000000,443000000000000000,12274166,6793235437577586939,35353122338135⟩ 7151469671726226806 true)))
  (.pair (.pair (.tile ⟨4360000000000000000,4400000000000000000,443000000000000000,10376024,6890391471071152142,29719015832464⟩ 7242228114604949950 true)
  (.tile ⟨4400000000000000000,4440000000000000000,443000000000000000,8771421,6987182522294016807,24942857416648⟩ 7332861065864562987 true))
  (.pair (.tile ⟨4440000000000000000,4520000000000000000,443000000000000000,7414961,7179717862519909240,20900810060376⟩ 7513747382164001464 true)
  (.tile ⟨4520000000000000000,4600000000000000000,443000000000000000,5298916,7370928977794842395,14605362775390⟩ 7694122397899627684 true))))
  (.pair (.pair (.pair (.tile ⟨4600000000000000000,4680000000000000000,443000000000000000,3786735,7560902064563072024,10141031095965⟩ 7873990075588226318 true)
  (.tile ⟨4680000000000000000,4760000000000000000,443000000000000000,2706097,7749710543971402209,6996364323325⟩ 8053352501392364501 true))
  (.pair (.tile ⟨4760000000000000000,4840000000000000000,443000000000000000,1933844,7937426061534981680,4796045070531⟩ 8232218401432037352 true)
  (.tile ⟨4840000000000000000,4920000000000000000,443000000000000000,1381973,8124114388624860342,3266740469331⟩ 8410598232746124267 true)))
  (.pair (.pair (.tile ⟨4920000000000000000,5000000000000000000,443000000000000000,987593,8309834305713573591,2210887011728⟩ 8588502109050750731 true)
  (.tile ⟨5000000000000000000,5150000000000000000,443000000000000000,705760,8655639830258229196,1486753615720⟩ 8920833209156990050 true))
  (.pair (.tile ⟨5150000000000000000,5250000000000000000,443000000000000000,375883,8884556235950037936,694437786788⟩ 9141524910926818847 true)
  (.tile ⟨5250000000000000000,5450000000000000000,443000000000000000,246975,9338882164427926161,412858225618⟩ 9580956831574440001 true))))))

def box256 : Grid :=
  (.pair (.pair (.tile ⟨5450000000000000000,5650000000000000000,443000000000000000,106624,9789020936737926048,141614405073⟩ 10017960724234580992 true)
  (.tile ⟨5650000000000000000,6250000000000000000,443000000000000000,46031,11118945182130382245,46670486493⟩ 11316326841711997985 true))
  (.pair (.tile ⟨6250000000000000000,6850000000000000000,443000000000000000,3704,12425203861591306050,1314067238⟩ 12599142834544181823 true)
  (.tile ⟨6850000000000000000,10000000000000000000,443000000000000000,300,19074581845641405343,25813627⟩ 19183473110198974609 true)))

def data : Grid := (.pair (.pair (.pair box0
  box32)
  (.pair box64
  box96))
  (.pair (.pair box128
  box160)
  (.pair box192
  (.pair box224
  box256))))

theorem envelope : data.survey 443000000000000000 65000000000000000 110000000000000000 11000000000000000000 = true := by decide +kernel

theorem ends : data.left = -10000000000000000000 ∧ data.right = 10000000000000000000 := by decide +kernel


theorem cost0 : data.test 0 8000000000000000 = true ∧
    data.due 0 8000000000000000 1166000000000000000 ≤ 408040654057701901 := by decide +kernel

theorem cost1 : data.test 8000000000000000 22000000000000000 = true ∧
    data.due 8000000000000000 22000000000000000 1162000000000000000 ≤ 409255208806603699 := by decide +kernel

theorem cost2 : data.test 22000000000000000 46000000000000000 = true ∧
    data.due 22000000000000000 46000000000000000 1153000000000000000 ≤ 411550108797265999 := by decide +kernel

theorem cost3 : data.test 46000000000000000 87000000000000000 = true ∧
    data.due 46000000000000000 87000000000000000 1131000000000000000 ≤ 419664920107026411 := by decide +kernel

theorem cost4 : data.test 87000000000000000 154000000000000000 = true ∧
    data.due 87000000000000000 154000000000000000 1082000000000000000 ≤ 439063607285432702 := by decide +kernel

theorem cost5 : data.test 154000000000000000 250000000000000000 = true ∧
    data.due 154000000000000000 250000000000000000 981000000000000000 ≤ 478290655607850515 := by decide +kernel

theorem cost6 : data.test 250000000000000000 357000000000000000 = true ∧
    data.due 250000000000000000 357000000000000000 829000000000000000 ≤ 533815671016851908 := by decide +kernel

theorem cost7 : data.test 357000000000000000 443000000000000000 = true ∧
    data.due 357000000000000000 443000000000000000 708000000000000000 ≤ 564154624626958846 := by decide +kernel

theorem coverage : Cover 4.78 0.443 0.065 0.11 11 0 0.443 := by
  have hv := Grid.survey_valid (by norm_num [coeff,scale])
    (by norm_num [coeff,scale]) (by norm_num [coeff,scale]) envelope
  have hw := full_width ends
  have h0 := covered (D:=4780000000000000000) hv hw cost0 (by decide +kernel)
  have h1 := covered (D:=4780000000000000000) hv hw cost1 (by decide +kernel)
  have h2 := covered (D:=4780000000000000000) hv hw cost2 (by decide +kernel)
  have h3 := covered (D:=4780000000000000000) hv hw cost3 (by decide +kernel)
  have h4 := covered (D:=4780000000000000000) hv hw cost4 (by decide +kernel)
  have h5 := covered (D:=4780000000000000000) hv hw cost5 (by decide +kernel)
  have h6 := covered (D:=4780000000000000000) hv hw cost6 (by decide +kernel)
  have h7 := covered (D:=4780000000000000000) hv hw cost7 (by decide +kernel)
  have hx := h0.join h1
  have hx := hx.join h2
  have hx := hx.join h3
  have hx := hx.join h4
  have hx := hx.join h5
  have hx := hx.join h6
  have hx := hx.join h7
  norm_num [coeff,scale] at hx ⊢
  exact hx

end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Row4
end

end

-- V14NewFeesRow5 cfcfbc4a5eeabb1858ff9eaebb7c5f9aa5eebd437ca6da397e80fa2ae78b4192
section

noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Row5
set_option maxHeartbeats 0
set_option maxRecDepth 32000
set_option Elab.async false

def box0 : Grid :=
  (.pair
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨-10000000000000000000,-7050000000000000000,75000000000000000,24289591786302261347,6,6429589⟩ 4600000000000000000 false)
    (.tile ⟨-7050000000000000000,-6050000000000000000,75000000000000000,19251516736434395342,67,4495700707⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-6050000000000000000,-5450000000000000000,75000000000000000,17632958457296987092,775,141614405073⟩ 4600000000000000000 false)
    (.tile ⟨-5450000000000000000,-5150000000000000000,75000000000000000,16689447947087953003,2646,694437786788⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-5150000000000000000,-5000000000000000000,75000000000000000,16226275095685496494,4894,1486753615720⟩ 4600000000000000000 false)
    (.tile ⟨-5000000000000000000,-4840000000000000000,75000000000000000,15996952519180187245,9435,3266740469331⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-4840000000000000000,-4680000000000000000,75000000000000000,15754057027493657113,18186,6996364323325⟩ 4600000000000000000 false)
    (.tile ⟨-4680000000000000000,-4600000000000000000,75000000000000000,15512973826768987034,25249,10141031095965⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨-4600000000000000000,-4520000000000000000,75000000000000000,15393125254216191420,35055,14605362775390⟩ 4600000000000000000 false)
    (.tile ⟨-4520000000000000000,-4440000000000000000,75000000000000000,15273745901688477384,48670,20900810060376⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-4440000000000000000,-4360000000000000000,75000000000000000,15154841194811633168,67574,29719015832464⟩ 4600000000000000000 false)
    (.tile ⟨-4360000000000000000,-4280000000000000000,75000000000000000,15036416576265681611,93820,41988103817034⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-4280000000000000000,-4240000000000000000,75000000000000000,14918477503549820509,110548,49788596261124⟩ 4600000000000000000 false)
    (.tile ⟨-4240000000000000000,-4200000000000000000,75000000000000000,14859691755828172819,130258,58943868441957⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-4200000000000000000,-4160000000000000000,75000000000000000,14801029446656087026,153484,69671076507761⟩ 4600000000000000000 false)
    (.tile ⟨-4160000000000000000,-4120000000000000000,75000000000000000,14742491261337876731,180851,82218876933410⟩ 4600000000000000000 false)))))
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨-4120000000000000000,-4080000000000000000,75000000000000000,14684077885651392078,213098,96871425936821⟩ 4600000000000000000 false)
    (.tile ⟨-4080000000000000000,-4040000000000000000,75000000000000000,14625790005767437415,251095,113952793931417⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-4040000000000000000,-4000000000000000000,75000000000000000,14567628308167755825,295867,133831823677271⟩ 4600000000000000000 false)
    (.tile ⟨-4000000000000000000,-3960000000000000000,75000000000000000,14509593479561582759,348622,156927460556742⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-3960000000000000000,-3920000000000000000,75000000000000000,14451686206800771870,410783,183714582690109⟩ 4600000000000000000 false)
    (.tile ⟨-3920000000000000000,-3880000000000000000,75000000000000000,14393907176793497010,484028,214730357398662⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3880000000000000000,-3840000000000000000,75000000000000000,14336257076416535252,570334,250581148742196⟩ 4600000000000000000 false)
    (.tile ⟨-3840000000000000000,-3800000000000000000,75000000000000000,14278736592426136709,672028,291949998423657⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨-3800000000000000000,-3760000000000000000,75000000000000000,14221346411367487881,791855,339604699194843⟩ 4600000000000000000 false)
    (.tile ⟨-3760000000000000000,-3720000000000000000,75000000000000000,14164087219482776188,933049,394406475942436⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3720000000000000000,-3700000000000000000,75000000000000000,14106959702617864344,1012822,424784474119563⟩ 4600000000000000000 false)
    (.tile ⟨-3700000000000000000,-3680000000000000000,75000000000000000,14078445536513016983,1099418,457319284804051⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-3680000000000000000,-3660000000000000000,75000000000000000,14049964546127584225,1193416,492149082071902⟩ 4600000000000000000 false)
    (.tile ⟨-3660000000000000000,-3640000000000000000,75000000000000000,14021516817038433985,1295451,529419734919364⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3640000000000000000,-3620000000000000000,75000000000000000,13993102434779660879,1406210,569285151140488⟩ 4600000000000000000 false)
    (.tile ⟨-3620000000000000000,-3600000000000000000,75000000000000000,13964721484839509769,1526439,611907630636399⟩ 4600000000000000000 false))))))

def box32 : Grid :=
  (.pair
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨-3600000000000000000,-3580000000000000000,75000000000000000,13936374052657278390,1656947,657458228001735⟩ 4600000000000000000 false)
    (.tile ⟨-3580000000000000000,-3560000000000000000,75000000000000000,13908060223620199165,1798614,706117124174765⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3560000000000000000,-3540000000000000000,75000000000000000,13879780083060300328,1952393,758074006917058⟩ 4600000000000000000 false)
    (.tile ⟨-3540000000000000000,-3520000000000000000,75000000000000000,13851533716251246467,2119320,813528459815222⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-3520000000000000000,-3500000000000000000,75000000000000000,13823321208405158616,2300518,872690359497733⟩ 4600000000000000000 false)
    (.tile ⟨-3500000000000000000,-3480000000000000000,75000000000000000,13795142644669414019,2497209,935780280632550⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3480000000000000000,-3460000000000000000,75000000000000000,13766998110123425701,2710717,1003029908327211⟩ 4600000000000000000 false)
    (.tile ⟨-3460000000000000000,-3440000000000000000,75000000000000000,13738887689775401976,2942479,1074682457424484⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨-3440000000000000000,-3420000000000000000,75000000000000000,13710811468559086043,3194057,1150993098112610⟩ 4600000000000000000 false)
    (.tile ⟨-3420000000000000000,-3400000000000000000,75000000000000000,13682769531330475800,3467145,1232229387278469⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3400000000000000000,-3380000000000000000,75000000000000000,13654761962864524041,3763581,1318671705012798⟩ 4600000000000000000 false)
    (.tile ⟨-3380000000000000000,-3360000000000000000,75000000000000000,13626788847851819178,4085361,1410613695339664⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-3360000000000000000,-3340000000000000000,75000000000000000,13598850270895246648,4434654,1508362710676134⟩ 4600000000000000000 false)
    (.tile ⟨-3340000000000000000,-3320000000000000000,75000000000000000,13570946316506631180,4813811,1612240258876980⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3320000000000000000,-3300000000000000000,75000000000000000,13543077069103360068,5225384,1722582452148677⟩ 4600000000000000000 false)
    (.tile ⟨-3300000000000000000,-3280000000000000000,75000000000000000,13515242613004987641,5672148,1839740456787209⟩ 4600000000000000000 false)))))
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨-3280000000000000000,-3260000000000000000,75000000000000000,13487443032429821101,6157108,1964080942591060⟩ 4600000000000000000 false)
    (.tile ⟨-3260000000000000000,-3240000000000000000,75000000000000000,13459678411491487900,6683532,2095986530955272⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3240000000000000000,-3220000000000000000,75000000000000000,13431948834195484860,7254966,2235856240400875⟩ 4600000000000000000 false)
    (.tile ⟨-3220000000000000000,-3195000000000000000,75000000000000000,13404254384435709213,8038443,2422528093644147⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-3195000000000000000,-3175000000000000000,75000000000000000,13369685847954350120,8725719,2581863912109932⟩ 4600000000000000000 false)
    (.tile ⟨-3175000000000000000,-3155000000000000000,75000000000000000,13342070741286362106,9471756,2750579203778843⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3155000000000000000,-3115000000000000000,75000000000000000,13314491033996771246,11160638,3118061086876618⟩ 4600000000000000000 false)
    (.tile ⟨-3115000000000000000,-3070000000000000000,75000000000000000,13259438150944627293,13423165,3583620862793866⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨-3070000000000000000,-3000000000000000000,75000000000000000,13197674137788879511,17887819,4431878213443079⟩ 4600000000000000000 false)
    (.tile ⟨-3000000000000000000,-2920000000000000000,75000000000000000,13101957725854482332,24835593,5616019970854027⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-2920000000000000000,-2760000000000000000,75000000000000000,12993109607727736085,47875009,8846507828765213⟩ 4600000000000000000 false)
    (.tile ⟨-2760000000000000000,-2600000000000000000,75000000000000000,12777168240975678859,92287582,13583046280358881⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-2600000000000000000,-2440000000000000000,75000000000000000,12563601090263628895,177900726,20328464835586101⟩ 4600000000000000000 false)
    (.tile ⟨-2440000000000000000,-2280000000000000000,75000000000000000,12352448682742925229,342935329,29654736553114631⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-2280000000000000000,-2120000000000000000,75000000000000000,12143750583909439130,661069004,42166314098322723⟩ 4600000000000000000 false)
    (.tile ⟨-2120000000000000000,-2040000000000000000,75000000000000000,11937545267876539480,917833910,49800328097443845⟩ 4600000000000000000 false))))))

def box64 : Grid :=
  (.pair
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨-2040000000000000000,-1960000000000000000,75000000000000000,11835389095869872220,1274328564,58441221940687168⟩ 4600000000000000000 false)
    (.tile ⟨-1960000000000000000,-1880000000000000000,75000000000000000,11733869986152242314,1769288891,68143885196228995⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-1880000000000000000,-1660000000000000000,75000000000000000,2857837715227151401,4362359869,100586824757553234⟩ 4600000000000000000 false)
    (.tile ⟨-1660000000000000000,-1500000000000000000,75000000000000000,1115793023267970118,8409230867,129518173479198668⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-1500000000000000000,-1420000000000000000,75000000000000000,563023213750028227,11675451660,145564775115040311⟩ 4600000000000000000 false)
    (.tile ⟨-1420000000000000000,-1340000000000000000,75000000000000000,399942585181611163,16210302468,162555771522170357⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-1340000000000000000,-1300000000000000000,75000000000000000,284098545132697389,19100724382,171369345301697886⟩ 4600000000000000000 false)
    (.tile ⟨-1300000000000000000,-1240000000000000000,75000000000000000,239444405461596449,24430813230,184938091146974453⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨-1240000000000000000,-1200000000000000000,75000000000000000,185271333333742976,28787016173,194186904002616900⟩ 4600000000000000000 false)
    (.tile ⟨-1200000000000000000,-1120000000000000000,75000000000000000,156150694160312892,39968156622,213070075180157494⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-1120000000000000000,-1040000000000000000,75000000000000000,110921392415103354,55492156076,232298014134741741⟩ 4600000000000000000 false)
    (.tile ⟨-1040000000000000000,-960000000000000000,75000000000000000,78792833451995362,77045822044,251645432155057409⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-960000000000000000,-880000000000000000,75000000000000000,55970364610294660,106971134253,270865144170478970⟩ 4600000000000000000 false)
    (.tile ⟨-880000000000000000,-800000000000000000,75000000000000000,39758461077104026,148519719884,289692804983819919⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-800000000000000000,-720000000000000000,75000000000000000,28242361512324859,206206169467,307852589896042384⟩ 4600000000000000000 false)
    (.tile ⟨-720000000000000000,-640000000000000000,75000000000000000,20061918505537275,286298584059,325063666856612379⟩ 4600000000000000000 false)))))
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨-640000000000000000,-560000000000000000,75000000000000000,14250953666670295,397499655657,341047259672511236⟩ 4600000000000000000 false)
    (.tile ⟨-560000000000000000,-480000000000000000,75000000000000000,10123143806802078,551892285622,355534061555363463⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-480000000000000000,-320000000000000000,75000000000000000,7190960393784034,1063872248655,379032160042416827⟩ 4600000000000000000 false)
    (.tile ⟨-320000000000000000,-160000000000000000,75000000000000000,3628523280811140,2050806329384,393870059305454386⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-160000000000000000,0,75000000000000000,1830935222414866,3953300143325,398944000000000000⟩ 4600000000000000000 false)
    (.tile ⟨0,425000000000000000,498000000000000000,923881122755989,24668810881905,398944000000000000⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨425000000000000000,1545000000000000000,498000000000000000,152156899156525,4258241359667719,364493441132606279⟩ 4600000000000000000 false)
    (.tile ⟨1545000000000000000,2025000000000000000,498000000000000000,1378403312232,38451091009822191,120941713869203602⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨2025000000000000000,2345000000000000000,498000000000000000,183586973859,162992597638299643,51341996233079942⟩ 4600000000000000000 false)
    (.tile ⟨2345000000000000000,2425000000000000000,498000000000000000,47879815386,231844198249839203,25516095710465884⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨2425000000000000000,2505000000000000000,498000000000000000,34216071707,327632596316076012,21083897274555459⟩ 4600000000000000000 false)
    (.tile ⟨2505000000000000000,2545000000000000000,498000000000000000,24451631343,388233494755309777,17310438995341482⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨2545000000000000000,2585000000000000000,498000000000000000,20670295706,458839678624443927,15647478822888144⟩ 4600000000000000000 false)
    (.tile ⟨2585000000000000000,2625000000000000000,498000000000000000,17473726866,540638382576528519,14121661384063538⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨2625000000000000000,2665000000000000000,498000000000000000,14771493206,634784286433632267,12724254448391722⟩ 4600000000000000000 false)
    (.tile ⟨2665000000000000000,2705000000000000000,498000000000000000,12487147973,742326601256871735,11446798219864027⟩ 4600000000000000000 false))))))

def box96 : Grid :=
  (.pair
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨2705000000000000000,2745000000000000000,498000000000000000,10556066567,864117818885237431,10281129748959598⟩ 4600000000000000000 false)
    (.tile ⟨2745000000000000000,2785000000000000000,498000000000000000,8923618296,1000707502800142410,9219402661726017⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨2785000000000000000,2825000000000000000,498000000000000000,7543620866,1152228710687976027,8254102496430497⟩ 4600000000000000000 false)
    (.tile ⟨2825000000000000000,2845000000000000000,498000000000000000,6377033874,1233489242101771557,7378057955234907⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨2845000000000000000,2865000000000000000,498000000000000000,5863246600,1318289391237328030,6971361261261021⟩ 4600000000000000000 false)
    (.tile ⟨2865000000000000000,2885000000000000000,498000000000000000,5390854342,1406483761756492306,6584448390432658⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨2885000000000000000,2905000000000000000,498000000000000000,4956521970,1497885311914600862,6216522213715753⟩ 4600000000000000000 false)
    (.tile ⟨2905000000000000000,2925000000000000000,498000000000000000,4557183060,1592265124915529453,5866807851018781⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨2925000000000000000,2945000000000000000,498000000000000000,4190018241,1689353201980557290,5534552632323274⟩ 4600000000000000000 false)
    (.tile ⟨2945000000000000000,2965000000000000000,498000000000000000,3852435302,1788840351637724496,5219026018215951⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨2965000000000000000,2985000000000000000,498000000000000000,3542050876,1890381204724690141,4919519481907588⟩ 4600000000000000000 false)
    (.tile ⟨2985000000000000000,3005000000000000000,498000000000000000,3256673622,1993598333495879085,4635346355054362⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨3005000000000000000,3025000000000000000,498000000000000000,2994288750,2098087398998309718,4365841640016830⟩ 4600000000000000000 false)
    (.tile ⟨3025000000000000000,3045000000000000000,498000000000000000,2753043806,2203423196009433929,4110361790961599⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨3045000000000000000,3065000000000000000,498000000000000000,2531235574,2309166415068316605,3868284465853715⟩ 4600000000000000000 false)
    (.tile ⟨3065000000000000000,3085000000000000000,498000000000000000,2327298073,2414870899380128623,3639008251923340⟩ 4600000000000000000 false)))))
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨3085000000000000000,3105000000000000000,498000000000000000,2139791487,2520091144825680529,3421952366499502⟩ 4600000000000000000 false)
    (.tile ⟨3105000000000000000,3135000000000000000,498000000000000000,1967392003,2676060809913757265,3216556335569273⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨3135000000000000000,3160000000000000000,498000000000000000,1734483097,2803437501512605257,2929147528783975⟩ 4600000000000000000 false)
    (.tile ⟨3160000000000000000,3180000000000000000,498000000000000000,1561598496,2903094902941150094,2707495472863675⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨3180000000000000000,3200000000000000000,498000000000000000,1435783078,3000378496122515806,2541168726548755⟩ 4600000000000000000 false)
    (.tile ⟨3200000000000000000,3220000000000000000,498000000000000000,1320104404,3094976192366729631,2384105928142014⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨3220000000000000000,3240000000000000000,498000000000000000,1213745772,3186614904234358173,2235856240400875⟩ 4600000000000000000 false)
    (.tile ⟨3240000000000000000,3260000000000000000,498000000000000000,1115956282,3275062520797769647,2095986530955272⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨3260000000000000000,3280000000000000000,498000000000000000,1026045530,3360128782755406173,1964080942591060⟩ 4600000000000000000 false)
    (.tile ⟨3280000000000000000,3300000000000000000,498000000000000000,943378740,3441665127788800607,1839740456787209⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨3300000000000000000,3320000000000000000,498000000000000000,867372279,3519563612416678556,1722582452148677⟩ 4600000000000000000 false)
    (.tile ⟨3320000000000000000,3340000000000000000,498000000000000000,797489535,3593755042395409358,1612240258876980⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨3340000000000000000,3360000000000000000,498000000000000000,733237127,3664206459040069334,1508362710676134⟩ 4600000000000000000 false)
    (.tile ⟨3360000000000000000,3380000000000000000,498000000000000000,674161431,3730918134703973466,1410613695339664⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨3380000000000000000,3400000000000000000,498000000000000000,619845365,3794146900589802193,1318671705012798⟩ 4616307449340820312 true)
    (.tile ⟨3400000000000000000,3420000000000000000,498000000000000000,569905457,3856410067603919857,1232229387278469⟩ 4661734924316406250 true))))))

def box128 : Grid :=
  (.pair
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨3420000000000000000,3440000000000000000,498000000000000000,523989125,3918376767051161015,1150993098112610⟩ 4707396087646484375 true)
    (.tile ⟨3440000000000000000,3460000000000000000,498000000000000000,481772195,3980059111719693971,1074682457424484⟩ 4753284301757812500 true))
    (.pair
    (.tile ⟨3460000000000000000,3480000000000000000,498000000000000000,442956614,4041468600424385647,1003029908327211⟩ 4799392929077148437 true)
    (.tile ⟨3480000000000000000,3500000000000000000,498000000000000000,407268340,4102597174346879536,935780280632550⟩ 4845703125000000000 true)))
    (.pair
    (.pair
    (.tile ⟨3500000000000000000,3520000000000000000,498000000000000000,374455412,4163417929245453663,872690359497733⟩ 4892183456420898437 true)
    (.tile ⟨3520000000000000000,3540000000000000000,498000000000000000,344286166,4223960384797327142,813528459815222⟩ 4938838958740234375 true))
    (.pair
    (.tile ⟨3540000000000000000,3560000000000000000,498000000000000000,316547606,4284197162278561870,758074006917058⟩ 4985637664794921875 true)
    (.tile ⟨3560000000000000000,3580000000000000000,498000000000000000,291043897,4344156441001521803,706117124174765⟩ 5032584533691406250 true))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨3580000000000000000,3600000000000000000,498000000000000000,267594979,4403828559952566263,657458228001735⟩ 5079659652709960937 true)
    (.tile ⟨3600000000000000000,3640000000000000000,498000000000000000,246035302,4522307505672016984,611907630636399⟩ 5174138946533203125 true))
    (.pair
    (.tile ⟨3640000000000000000,3680000000000000000,498000000000000000,207987078,4639657211184767166,529419734919364⟩ 5268988418579101562 true)
    (.tile ⟨3680000000000000000,3720000000000000000,498000000000000000,175822840,4755909379756676885,457319284804051⟩ 5364132766723632812 true)))
    (.pair
    (.pair
    (.tile ⟨3720000000000000000,3760000000000000000,498000000000000000,148632652,4871086365367432423,394406475942436⟩ 5459496078491210937 true)
    (.tile ⟨3760000000000000000,3800000000000000000,498000000000000000,125647302,4985219541993424715,339604699194843⟩ 5555015182495117187 true))
    (.pair
    (.tile ⟨3800000000000000000,3840000000000000000,498000000000000000,106216531,5098349634193027639,291949998423657⟩ 5650640411376953125 true)
    (.tile ⟨3840000000000000000,3880000000000000000,498000000000000000,89790638,5210492114233670489,250581148742196⟩ 5746309051513671875 true)))))
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨3880000000000000000,3920000000000000000,498000000000000000,75904934,5321708404163936550,214730357398662⟩ 5841999816894531250 true)
    (.tile ⟨3920000000000000000,3960000000000000000,498000000000000000,64166589,5432018602333373334,183714582690109⟩ 5937665328979492187 true))
    (.pair
    (.tile ⟨3960000000000000000,4000000000000000000,498000000000000000,54243527,5541455046012955035,156927460556742⟩ 6033272933959960937 true)
    (.tile ⟨4000000000000000000,4040000000000000000,498000000000000000,45855019,5650062942078063047,133831823677271⟩ 6128805465698242187 true)))
    (.pair
    (.pair
    (.tile ⟨4040000000000000000,4080000000000000000,498000000000000000,38763754,5757848422812067333,113952793931417⟩ 6224218750000000000 true)
    (.tile ⟨4080000000000000000,4120000000000000000,498000000000000000,32769121,5864884414509850979,96871425936821⟩ 6319527511596679687 true))
    (.pair
    (.tile ⟨4120000000000000000,4160000000000000000,498000000000000000,27701531,5971188421062789064,82218876933410⟩ 6414705352783203125 true)
    (.tile ⟨4160000000000000000,4200000000000000000,498000000000000000,23417620,6076757848702115727,69671076507761⟩ 6509712219238281250 true))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨4200000000000000000,4280000000000000000,498000000000000000,19796194,6285920318889894896,58943868441957⟩ 6699268417358398437 true)
    (.tile ⟨4280000000000000000,4360000000000000000,498000000000000000,14146848,6492566291565146631,41988103817034⟩ 6888117523193359375 true))
    (.pair
    (.tile ⟨4360000000000000000,4440000000000000000,498000000000000000,10109687,6696875043489514595,29719015832464⟩ 7076207809448242187 true)
    (.tile ⟨4440000000000000000,4520000000000000000,498000000000000000,7224630,6899073124061395708,20900810060376⟩ 7263562698364257812 true)))
    (.pair
    (.pair
    (.tile ⟨4520000000000000000,4600000000000000000,498000000000000000,5162900,7099277470979723017,14605362775390⟩ 7450137710571289062 true)
    (.tile ⟨4600000000000000000,4680000000000000000,498000000000000000,3689535,7297652444044488950,10141031095965⟩ 7635952835083007812 true))
    (.pair
    (.tile ⟨4680000000000000000,4840000000000000000,498000000000000000,2636635,7689420483546382036,6996364323325⟩ 8005342102050781250 true)
    (.tile ⟨4840000000000000000,5000000000000000000,498000000000000000,1346500,8075286255082413420,3266740469331⟩ 8371858596801757812 true))))))

def box160 : Grid :=
  (.pair
    (.pair
    (.tile ⟨5000000000000000000,5150000000000000000,498000000000000000,687644,8432372010950493644,1486753615720⟩ 8713031864166259765 true)
    (.tile ⟨5150000000000000000,5450000000000000000,498000000000000000,366235,9134964347122884069,694437786788⟩ 9388845825195312500 true))
    (.pair
    (.tile ⟨5450000000000000000,6050000000000000000,498000000000000000,103887,10504336083355173303,141614405073⟩ 10718535995483398437 true)
    (.pair
    (.tile ⟨6050000000000000000,7250000000000000000,498000000000000000,8360,13149998616387721197,4495700707⟩ 13314882278442382812 true)
    (.tile ⟨7250000000000000000,10000000000000000000,498000000000000000,56,18982672444690956980,1538672⟩ 19092651367187500000 true))))

def data : Grid := (.pair (.pair box0 (.pair box32 box64)) (.pair box96 (.pair box128 box160)))

theorem cost₀ : data.test 0 25000000000000000 = true ∧
    data.due 0 25000000000000000 1399000000000000000 ≤ 325883999000000000 := by decide +kernel
end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Row5

end

noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Row5
set_option maxHeartbeats 0
set_option maxRecDepth 32000
set_option Elab.async false

theorem envelope : data.survey 498000000000000000 29000000000000000 75000000000000000 40000000000000000000 = true := by decide +kernel

theorem ends : data.left = -10000000000000000000 ∧ data.right = 10000000000000000000 := by decide +kernel

theorem cost1 : data.test 25000000000000000 79000000000000000 = true ∧
    data.due 25000000000000000 79000000000000000 1371000000000000000 ≤ 336635999000000000 := by decide +kernel

theorem cost2 : data.test 79000000000000000 182000000000000000 = true ∧
    data.due 79000000000000000 182000000000000000 1275000000000000000 ≤ 373499999000000000 := by decide +kernel

theorem cost3 : data.test 182000000000000000 320000000000000000 = true ∧
    data.due 182000000000000000 320000000000000000 1058000000000000000 ≤ 445764495784280358 := by decide +kernel

theorem cost4 : data.test 320000000000000000 450000000000000000 = true ∧
    data.due 320000000000000000 450000000000000000 820000000000000000 ≤ 537330373815858061 := by decide +kernel

theorem cost5 : data.test 450000000000000000 498000000000000000 = true ∧
    data.due 450000000000000000 498000000000000000 597000000000000000 ≤ 423408890039009165 := by decide +kernel

theorem coverage : Cover 4.8 0.498 0.029 0.075 40 0 0.498 := by
  have hv := Grid.survey_valid (by norm_num [coeff,scale])
    (by norm_num [coeff,scale]) (by norm_num [coeff,scale]) envelope
  have hw := full_width ends
  have h0 := covered (D:=4800000000000000000) hv hw cost₀ (by decide +kernel)
  have h1 := covered (D:=4800000000000000000) hv hw cost1 (by decide +kernel)
  have h2 := covered (D:=4800000000000000000) hv hw cost2 (by decide +kernel)
  have h3 := covered (D:=4800000000000000000) hv hw cost3 (by decide +kernel)
  have h4 := covered (D:=4800000000000000000) hv hw cost4 (by decide +kernel)
  have h5 := covered (D:=4800000000000000000) hv hw cost5 (by decide +kernel)
  have hx := h0.join h1
  have hx := hx.join h2
  have hx := hx.join h3
  have hx := hx.join h4
  have hx := hx.join h5
  norm_num [coeff,scale] at hx ⊢
  exact hx

end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Row5
end

end

-- V14NewFeesRow6 dd1a66050deb9122e5ad22be5165e98602fe2d9bb2d967f626b523cb994d2a61
section

noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Row6
set_option maxHeartbeats 0
set_option maxRecDepth 32000
set_option Elab.async false

def box0 : Grid :=
  (.pair
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨-10000000000000000000,-6050000000000000000,75000000000000000,24289591786302261347,9,4495700707⟩ 4600000000000000000 false)
    (.tile ⟨-6050000000000000000,-5450000000000000000,75000000000000000,17632958457296987092,105,141614405073⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-5450000000000000000,-5150000000000000000,75000000000000000,16689447947087953003,356,694437786788⟩ 4600000000000000000 false)
    (.tile ⟨-5150000000000000000,-5000000000000000000,75000000000000000,16226275095685496494,659,1486753615720⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-5000000000000000000,-4840000000000000000,75000000000000000,15996952519180187245,1269,3266740469331⟩ 4600000000000000000 false)
    (.tile ⟨-4840000000000000000,-4680000000000000000,75000000000000000,15754057027493657113,2446,6996364323325⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-4680000000000000000,-4520000000000000000,75000000000000000,15512973826768987034,4714,14605362775390⟩ 4600000000000000000 false)
    (.tile ⟨-4520000000000000000,-4440000000000000000,75000000000000000,15273745901688477384,6545,20900810060376⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨-4440000000000000000,-4360000000000000000,75000000000000000,15154841194811633168,9087,29719015832464⟩ 4600000000000000000 false)
    (.tile ⟨-4360000000000000000,-4280000000000000000,75000000000000000,15036416576265681611,12616,41988103817034⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-4280000000000000000,-4200000000000000000,75000000000000000,14918477503549820509,17516,58943868441957⟩ 4600000000000000000 false)
    (.tile ⟨-4200000000000000000,-4120000000000000000,75000000000000000,14801029446656087026,24319,82218876933410⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-4120000000000000000,-4080000000000000000,75000000000000000,14684077885651392078,28656,96871425936821⟩ 4600000000000000000 false)
    (.tile ⟨-4080000000000000000,-4040000000000000000,75000000000000000,14625790005767437415,33765,113952793931417⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-4040000000000000000,-4000000000000000000,75000000000000000,14567628308167755825,39785,133831823677271⟩ 4600000000000000000 false)
    (.tile ⟨-4000000000000000000,-3960000000000000000,75000000000000000,14509593479561582759,46879,156927460556742⟩ 4600000000000000000 false)))))
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨-3960000000000000000,-3920000000000000000,75000000000000000,14451686206800771870,55238,183714582690109⟩ 4600000000000000000 false)
    (.tile ⟨-3920000000000000000,-3880000000000000000,75000000000000000,14393907176793497010,65087,214730357398662⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3880000000000000000,-3840000000000000000,75000000000000000,14336257076416535252,76693,250581148742196⟩ 4600000000000000000 false)
    (.tile ⟨-3840000000000000000,-3800000000000000000,75000000000000000,14278736592426136709,90367,291949998423657⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-3800000000000000000,-3760000000000000000,75000000000000000,14221346411367487881,106480,339604699194843⟩ 4600000000000000000 false)
    (.tile ⟨-3760000000000000000,-3720000000000000000,75000000000000000,14164087219482776188,125466,394406475942436⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3720000000000000000,-3680000000000000000,75000000000000000,14106959702617864344,147838,457319284804051⟩ 4600000000000000000 false)
    (.tile ⟨-3680000000000000000,-3640000000000000000,75000000000000000,14049964546127584225,174198,529419734919364⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨-3640000000000000000,-3600000000000000000,75000000000000000,13993102434779660879,205259,611907630636399⟩ 4600000000000000000 false)
    (.tile ⟨-3600000000000000000,-3560000000000000000,75000000000000000,13936374052657278390,241858,706117124174765⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3560000000000000000,-3520000000000000000,75000000000000000,13879780083060300328,284983,813528459815222⟩ 4600000000000000000 false)
    (.tile ⟨-3520000000000000000,-3500000000000000000,75000000000000000,13823321208405158616,309349,872690359497733⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-3500000000000000000,-3480000000000000000,75000000000000000,13795142644669414019,335797,935780280632550⟩ 4600000000000000000 false)
    (.tile ⟨-3480000000000000000,-3460000000000000000,75000000000000000,13766998110123425701,364508,1003029908327211⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3460000000000000000,-3440000000000000000,75000000000000000,13738887689775401976,395672,1074682457424484⟩ 4600000000000000000 false)
    (.tile ⟨-3440000000000000000,-3420000000000000000,75000000000000000,13710811468559086043,429502,1150993098112610⟩ 4600000000000000000 false))))))

def box32 : Grid :=
  (.pair
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨-3420000000000000000,-3400000000000000000,75000000000000000,13682769531330475800,466224,1232229387278469⟩ 4600000000000000000 false)
    (.tile ⟨-3400000000000000000,-3380000000000000000,75000000000000000,13654761962864524041,506085,1318671705012798⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3380000000000000000,-3360000000000000000,75000000000000000,13626788847851819178,549355,1410613695339664⟩ 4600000000000000000 false)
    (.tile ⟨-3360000000000000000,-3340000000000000000,75000000000000000,13598850270895246648,596324,1508362710676134⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-3340000000000000000,-3320000000000000000,75000000000000000,13570946316506631180,647308,1612240258876980⟩ 4600000000000000000 false)
    (.tile ⟨-3320000000000000000,-3300000000000000000,75000000000000000,13543077069103360068,702652,1722582452148677⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3300000000000000000,-3280000000000000000,75000000000000000,13515242613004987641,762728,1839740456787209⟩ 4600000000000000000 false)
    (.tile ⟨-3280000000000000000,-3260000000000000000,75000000000000000,13487443032429821101,827940,1964080942591060⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨-3260000000000000000,-3240000000000000000,75000000000000000,13459678411491487900,898728,2095986530955272⟩ 4600000000000000000 false)
    (.tile ⟨-3240000000000000000,-3220000000000000000,75000000000000000,13431948834195484860,975568,2235856240400875⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3220000000000000000,-3200000000000000000,75000000000000000,13404254384435709213,1058977,2384105928142014⟩ 4600000000000000000 false)
    (.tile ⟨-3200000000000000000,-3180000000000000000,75000000000000000,13376595145990971763,1149518,2541168726548755⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-3180000000000000000,-3160000000000000000,75000000000000000,13348971202521492361,1247801,2707495472863675⟩ 4600000000000000000 false)
    (.tile ⟨-3160000000000000000,-3140000000000000000,75000000000000000,13321382637565377914,1354486,2883555130819789⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3140000000000000000,-3115000000000000000,75000000000000000,13293829534535083123,1500759,3118061086876618⟩ 4600000000000000000 false)
    (.tile ⟨-3115000000000000000,-3090000000000000000,75000000000000000,13259438150944627293,1662829,3369531699486473⟩ 4600000000000000000 false)))))
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨-3090000000000000000,-3060000000000000000,75000000000000000,13225102469103459731,1880579,3695159312409774⟩ 4600000000000000000 false)
    (.tile ⟨-3060000000000000000,-3020000000000000000,75000000000000000,13183973405323744193,2215900,4172951316254925⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-3020000000000000000,-2940000000000000000,75000000000000000,13129260271161113448,3076573,5296378487481376⟩ 4600000000000000000 false)
    (.tile ⟨-2940000000000000000,-2780000000000000000,75000000000000000,13020267163881416222,5930639,8369740129768670⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-2780000000000000000,-2620000000000000000,75000000000000000,12804031912606633715,11432359,12892199782380954⟩ 4600000000000000000 false)
    (.tile ⟨-2620000000000000000,-2460000000000000000,75000000000000000,12590165750238960003,22037905,19356381290873540⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-2460000000000000000,-2300000000000000000,75000000000000000,12378709315120597649,42481985,28327183467083300⟩ 4600000000000000000 false)
    (.tile ⟨-2300000000000000000,-2140000000000000000,75000000000000000,12169702300009321146,81891600,40407753351876370⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨-2140000000000000000,-2060000000000000000,75000000000000000,11963183322594789611,113699003,47799806570704309⟩ 4600000000000000000 false)
    (.tile ⟨-2060000000000000000,-1980000000000000000,75000000000000000,11860868589849047202,157860681,56183409810344579⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-1980000000000000000,-1900000000000000000,75000000000000000,11759189794417523924,219175145,65616123089329863⟩ 4600000000000000000 false)
    (.tile ⟨-1900000000000000000,-1760000000000000000,75000000000000000,3034796916336948685,389221357,84776750970544588⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-1760000000000000000,-1600000000000000000,75000000000000000,1668032066186667342,750293896,110921334456438007⟩ 4600000000000000000 false)
    (.tile ⟨-1600000000000000000,-1520000000000000000,75000000000000000,841680033376000885,1041714742,125665198444881448⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-1520000000000000000,-1440000000000000000,75000000000000000,597885963653431069,1446326092,141460593100960791⟩ 4600000000000000000 false)
    (.tile ⟨-1440000000000000000,-1360000000000000000,75000000000000000,424707277498359565,2008092186,158225488513850167⟩ 4600000000000000000 false))))))

def box64 : Grid :=
  (.pair
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨-1360000000000000000,-1280000000000000000,75000000000000000,301690100713948588,2788053387,175848202337958750⟩ 4600000000000000000 false)
    (.tile ⟨-1280000000000000000,-1200000000000000000,75000000000000000,214305061932451717,3870958712,194186904002616900⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-1200000000000000000,-1120000000000000000,75000000000000000,152231249025766885,5374474501,213070075180157494⟩ 4600000000000000000 false)
    (.tile ⟨-1120000000000000000,-1040000000000000000,75000000000000000,108137220918740318,7461969826,232298014134741741⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨-1040000000000000000,-960000000000000000,75000000000000000,76815101688642065,10360267870,251645432155057409⟩ 4600000000000000000 false)
    (.tile ⟨-960000000000000000,-880000000000000000,75000000000000000,54565485980518188,14384292128,270865144170478970⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-880000000000000000,-800000000000000000,75000000000000000,38760507736815270,19971285423,289692804983819919⟩ 4600000000000000000 false)
    (.tile ⟨-800000000000000000,-640000000000000000,75000000000000000,27533466896051644,38498260643,325063666856612379⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨-640000000000000000,-480000000000000000,75000000000000000,13893249006362305,74212361860,355534061555363463⟩ 4600000000000000000 false)
    (.tile ⟨-480000000000000000,-320000000000000000,75000000000000000,7010464399964154,143057770424,379032160042416827⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨-320000000000000000,0,75000000000000000,3537445889224515,531596357091,398944000000000000⟩ 4600000000000000000 false)
    (.tile ⟨0,510000000000000000,498000000000000000,900691335538218,4904342224990,398944000000000000⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨510000000000000000,1470000000000000000,498000000000000000,103802730605998,405867790215444,350293389192981058⟩ 4600000000000000000 false)
    (.tile ⟨1470000000000000000,1950000000000000000,498000000000000000,1841359108857,3689742067897160,135418664124902988⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨1950000000000000000,2430000000000000000,498000000000000000,245247158361,33350812727495893,59594988626088436⟩ 4600000000000000000 false)
    (.tile ⟨2430000000000000000,2670000000000000000,498000000000000000,32664039665,99143708008135704,20829538413085543⟩ 4600000000000000000 false)))))
    (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨2670000000000000000,2830000000000000000,498000000000000000,11920734277,202229037523342969,11295140294228152⟩ 4600000000000000000 false)
    (.tile ⟨2830000000000000000,2910000000000000000,498000000000000000,6087773341,286584483668178629,7274484618709069⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨2910000000000000000,2990000000000000000,498000000000000000,4350470474,402903309205357496,5782136165730614⟩ 4600000000000000000 false)
    (.tile ⟨2990000000000000000,3070000000000000000,498000000000000000,3108951797,560300962117427623,4566620515991277⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨3070000000000000000,3150000000000000000,498000000000000000,2221732473,767936876499028170,3583620862793866⟩ 4600000000000000000 false)
    (.tile ⟨3150000000000000000,3230000000000000000,498000000000000000,1587704037,1032845411733955553,2794278658248966⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨3230000000000000000,3270000000000000000,498000000000000000,1134611935,1187627195634984856,2164900279266377⟩ 4600000000000000000 false)
    (.tile ⟨3270000000000000000,3310000000000000000,498000000000000000,959149380,1356782003850318974,1900989354807494⟩ 4600000000000000000 false))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨3310000000000000000,3350000000000000000,498000000000000000,810821315,1539162519012335399,1666581685089052⟩ 4600000000000000000 false)
    (.tile ⟨3350000000000000000,3390000000000000000,498000000000000000,685431511,1732959254787772587,1458742567663771⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨3390000000000000000,3430000000000000000,498000000000000000,579432671,1935725411182072572,1274781755888860⟩ 4600000000000000000 false)
    (.tile ⟨3430000000000000000,3470000000000000000,498000000000000000,489826068,2144470852648872035,1112239089421542⟩ 4600000000000000000 false)))
    (.pair
    (.pair
    (.tile ⟨3470000000000000000,3510000000000000000,498000000000000000,414076717,2355822451326699353,968870205416620⟩ 4600000000000000000 false)
    (.tile ⟨3510000000000000000,3560000000000000000,498000000000000000,350041659,2618278476168432548,842632448427419⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨3560000000000000000,3600000000000000000,498000000000000000,283738579,2822648579427771407,706117124174765⟩ 4600000000000000000 false)
    (.tile ⟨3600000000000000000,3640000000000000000,498000000000000000,239859717,3018671619837212974,611907630636399⟩ 4600000000000000000 false))))))

def box96 : Grid :=
  (.pair
    (.pair
    (.pair
    (.pair
    (.tile ⟨3640000000000000000,3680000000000000000,498000000000000000,202766519,3203769429362852434,529419734919364⟩ 4600000000000000000 false)
    (.tile ⟨3680000000000000000,3720000000000000000,498000000000000000,171409616,3375986343137996384,457319284804051⟩ 4600000000000000000 false))
    (.pair
    (.tile ⟨3720000000000000000,3760000000000000000,498000000000000000,144901913,3536255682898459929,394406475942436⟩ 4654366073608398437 true)
    (.pair
    (.tile ⟨3760000000000000000,3800000000000000000,498000000000000000,122493504,3693262022116320126,339604699194843⟩ 4748054122924804687 true)
    (.tile ⟨3800000000000000000,3840000000000000000,498000000000000000,103550454,3847831195253600745,291949998423657⟩ 4843923263549804687 true))))
    (.pair
    (.pair
    (.tile ⟨3840000000000000000,3880000000000000000,498000000000000000,87536857,3999844257580177040,250581148742196⟩ 4941715850830078125 true)
    (.pair
    (.tile ⟨3880000000000000000,3920000000000000000,498000000000000000,73999689,4149206596525419319,214730357398662⟩ 5041148834228515625 true)
    (.tile ⟨3920000000000000000,3960000000000000000,498000000000000000,62555982,4295922850453412919,183714582690109⟩ 5141968841552734375 true)))
    (.pair
    (.tile ⟨3960000000000000000,4040000000000000000,498000000000000000,52881993,4581488496554130280,156927460556742⟩ 5346747360229492187 true)
    (.pair
    (.tile ⟨4040000000000000000,4120000000000000000,498000000000000000,37790769,4857118242574968607,113952793931417⟩ 5554315109252929687 true)
    (.tile ⟨4120000000000000000,4200000000000000000,498000000000000000,27006211,5123609691087707818,82218876933410⟩ 5763287353515625000 true)))))
    (.pair
    (.pair
    (.pair
    (.tile ⟨4200000000000000000,4280000000000000000,498000000000000000,19299302,5381818614542985441,58943868441957⟩ 5972619018554687500 true)
    (.tile ⟨4280000000000000000,4360000000000000000,498000000000000000,13791756,5632613143660949436,41988103817034⟩ 6181585464477539062 true))
    (.pair
    (.tile ⟨4360000000000000000,4440000000000000000,498000000000000000,9855929,5876811387783465280,29719015832464⟩ 6389708557128906250 true)
    (.pair
    (.tile ⟨4440000000000000000,4520000000000000000,498000000000000000,7043289,6115109914841824277,20900810060376⟩ 6596653823852539062 true)
    (.tile ⟨4520000000000000000,4680000000000000000,498000000000000000,5033309,6576495437836360115,14605362775390⟩ 7006352844238281250 true))))
    (.pair
    (.pair
    (.tile ⟨4680000000000000000,4840000000000000000,498000000000000000,2570455,7020951338020253718,6996364323325⟩ 7410048980712890625 true)
    (.pair
    (.tile ⟨4840000000000000000,5150000000000000000,498000000000000000,1312702,7844998664735425369,3266740469331⟩ 8175520324707031250 true)
    (.tile ⟨5150000000000000000,5450000000000000000,498000000000000000,357042,8607688187765129164,694437786788⟩ 8897733783721923828 true)))
    (.pair
    (.tile ⟨5450000000000000000,6050000000000000000,498000000000000000,101279,10063940553512385323,141614405073⟩ 10299274826049804687 true)
    (.pair
    (.tile ⟨6050000000000000000,7250000000000000000,498000000000000000,8150,12814404620350636375,4495700707⟩ 12988661289215087890 true)
    (.tile ⟨7250000000000000000,10000000000000000000,498000000000000000,55,18760616436904962500,1538672⟩ 18873313903808593750 true))))))

def data : Grid := (.pair (.pair box0 box32) (.pair box64 box96))

theorem cost₀ : data.test 0 45000000000000000 = true ∧
    data.due 0 45000000000000000 1419000000000000000 ≤ 199007999000000000 := by decide +kernel
end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Row6

end

noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Row6
set_option maxHeartbeats 0
set_option maxRecDepth 32000
set_option Elab.async false

theorem envelope : data.survey 498000000000000000 4000000000000000 75000000000000000 40000000000000000000 = true := by decide +kernel

theorem ends : data.left = -10000000000000000000 ∧ data.right = 10000000000000000000 := by decide +kernel

theorem cost1 : data.test 45000000000000000 158000000000000000 = true ∧
    data.due 45000000000000000 158000000000000000 1383000000000000000 ≤ 215855999000000000 := by decide +kernel

theorem cost2 : data.test 158000000000000000 356000000000000000 = true ∧
    data.due 158000000000000000 356000000000000000 1189000000000000000 ≤ 306647999000000000 := by decide +kernel

end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Row6

end

noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Row6
set_option maxHeartbeats 0
set_option maxRecDepth 32000
set_option Elab.async false

theorem cost3 : data.test 356000000000000000 498000000000000000 = true ∧
    data.due 356000000000000000 498000000000000000 778000000000000000 ≤ 498995999000000000 := by decide +kernel

theorem coverage : Cover 5.85 0.498 0.004 0.075 40 0 0.498 := by
  have hv := Grid.survey_valid (by norm_num [coeff,scale])
    (by norm_num [coeff,scale]) (by norm_num [coeff,scale]) envelope
  have hw := full_width ends
  have h0 := covered (D:=5850000000000000000) hv hw cost₀ (by decide +kernel)
  have h1 := covered (D:=5850000000000000000) hv hw cost1 (by decide +kernel)
  have h2 := covered (D:=5850000000000000000) hv hw cost2 (by decide +kernel)
  have h3 := covered (D:=5850000000000000000) hv hw cost3 (by decide +kernel)
  have hx := h0.join h1
  have hx := hx.join h2
  have hx := hx.join h3
  norm_num [coeff,scale] at hx ⊢
  exact hx

end Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Row6

end

end

-- V14NewFeesSix 97c18408f98a477e06df388d54b44a7175a6c413b28d3364c91d29deab43bbb4
section

noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided
set_option Elab.async false

theorem Fees.allRows : Fees.BoundedRows := by
  intro D B m V H k θ h ht
  cases h with
  | first => exact Fees.Fixed.Row1.coverage θ ht
  | second => exact Fees.Fixed.Row2.coverage θ ht
  | third => exact Fees.Fixed.Row3.coverage θ ht
  | fourth => exact Fees.Fixed.Row4.coverage θ ht
  | fifth => exact Fees.Fixed.Row5.coverage θ ht
  | sixth => exact Fees.Fixed.Row6.coverage θ ht

/-- Exact interface used in V14SlopeSix. The witnesses are chosen separately
    for closed subintervals of the signal displacement. -/
theorem six_integrals_paid : SixIntegrals := by
  intro D B m V H k θ f g h ht hb
  have hr : Fees.UpperRow D B m V H k := by
    cases h with
    | first => exact .first
    | second => exact .second
    | third => exact .third
    | fourth => exact .fourth
    | fifth => exact .fifth
    | sixth => exact .sixth
  have hg : Fees.BandBound f g B m H k :=
    ⟨hb.branch,hb.left,hb.tall,hb.trace,hb.right⟩
  exact Fees.compact_sufficient (Fees.boxes_compact Fees.allRows) f g hr ht hg

end Wits.Gaussian.V14.Adjacent.OneSided

end
end

-- V14AdjacentLeft 99ae473e5ce240396564745eeeb4b88b939738c0af36175fd844e6b26e3d343e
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

def fallBound (P B U t z : ℝ) :=
  2.3*(1+B/4.2)/P*exp (-4.2*(1.9+t-z)+U*max (z+B/2-t) 0)

theorem Strip.before (hs : Strip ν w b) (hu : ∀ᵐ x ∂ν, x ∈ Icc u (u+2*w))
    (ht : t ≤ -u) (hm : (∫ x, x-u ∂ν) ≤ U) (z : ℝ) :
    Wits.Gaussian.W (-z) u * exp (-U*max (z+w-t) 0) ≤ Z ν (-z) := by
  let c := max (z+w-t) 0
  have hi : Integrable (fun x => (x- -z)^2) ν := hs.int (by fun_prop)
  have hj : Integrable (fun x => x-u) ν := hs.int (by fun_prop)
  have hh : (∫ x, (x- -z)^2 ∂ν) ≤ (u- -z)^2+2*c*U := by
    have hx : (∫ x, (x- -z)^2 ∂ν) ≤ ∫ x, (u- -z)^2+2*c*(x-u) ∂ν := by
      apply integral_mono_ae hi ((integrable_const _).add (hj.const_mul _))
      filter_upwards [hu] with x hx
      have h1 : x+u+2*z ≤ 2*c := by
        unfold c
        linarith only [hx.2,ht,le_max_left (z+w-t) 0]
      dsimp only [Pi.add_apply]
      linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hx.1)]
    rw [integral_add (integrable_const _) (hj.const_mul _),integral_const_mul,
      integral_const,probReal_univ,one_smul] at hx
    exact hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm
      (mul_nonneg (by norm_num) (le_max_right _ _))))
  rw [Wits.Gaussian.W,← Real.exp_add,← Real.le_log_iff_exp_le (Zpos _ _)]
  unfold c at hh
  linarith only [hh,jensen_prior hi]

omit [IsProbabilityMeasure μ] in
theorem Blend.before_cost (h : Blend μ ν ρ ξ a m n) (hu : ∀ᵐ x ∂ξ, 4.2 ≤ u-x)
    (hH : H ≤ u+B) (hB : 0 ≤ B) (r : ℝ) :
    n*distance ξ (-1) (u-r) H ≤ (1+B/4.2)*prefixGap μ u r := by
  let g (x : ℝ) := (u-x)*Wits.Gaussian.W (u-r) x
  let g' := (Iio u).indicator g
  have h1 : ∀ x, 0 ≤ g' x := indicator_nonneg (fun x hx =>
    mul_nonneg (sub_nonneg.mpr (le_of_lt hx)) (Wpos _ _).le)
  have i1 : Integrable g' ν := (gap_integrable ν u _).indicator measurableSet_Iio
  have i2 : Integrable g' ρ := (gap_integrable ρ u _).indicator measurableSet_Iio
  have i3 : Integrable g' ξ := (gap_integrable ξ u _).indicator measurableSet_Iio
  have h2 : n*(∫ x, g' x ∂ξ) ≤ prefixGap μ u r := by
    rw [prefixGap,← integral_indicator measurableSet_Iio,h.split i1 i2 i3]
    exact le_add_of_nonneg_left (add_nonneg (mul_nonneg h.mass.le (integral_nonneg h1))
      (mul_nonneg h.pos (integral_nonneg h1)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [mul_left_comm _ n,distance_id]
  apply mul_le_mul_of_nonneg_left _ h.neg
  rw [← integral_const_mul]
  apply integral_mono_ae (distance_int _ _ _ _) (i3.const_mul _)
  filter_upwards [hu] with x hx
  have h3 : g' x = g x := indicator_of_mem (show x ∈ Iio u from by
    change x < u
    linarith) _
  rw [h3]
  unfold g
  rw [← mul_assoc (1+B/4.2)]
  apply mul_le_mul_of_nonneg_right _ (Wpos _ _).le
  rw [show (4.2:ℝ)=21/5 by norm_num]
  linarith only [hH,mul_le_mul_of_nonneg_left hx hB]
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentTraceFall f6fd4efd0b1b49f974449b239361e4f10eca2cab8f5862cc6f9ee2539217510f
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

theorem Blend.left (h : Blend μ ν ρ ξ a m n) (hs : Strip ν w b)
    (hi : Integrable (fun x => x^2) μ) (hg : ∀ᵐ x ∂μ.restrict (Iio u), 4.2 ≤ u-x)
    (hu : ∀ᵐ x ∂ξ, 4.2 ≤ u-x) (hb : ∀ᵐ x ∂ν, x ∈ Icc u (u+2*w))
    (ht : t ≤ -u) (hm : (∫ x, x-u ∂ν) ≤ U)
    (hT : 0 < μ.real (Ici u)) (hr : R (post μ) u ≤ 0.24)
    (hp : 0 < P) (hP : P*μ.real (Ici u) ≤ a)
    (hz : z ≤ 1.9+t) : pull μ ν ξ n (-1) (-z) ≤ fallBound P (2*w) U t z := by
  have h₁ := prefix_estimate hi hg hT hr (y:= -u-z) (by linarith)
  rw [show -(-u-z)=u+z by ring,incoming,suffixUnit,div_le_iff₀ (mul_pos hT (Wpos _ _))] at h₁
  have h₂ : prefixGap μ u (u+z) ≤
      2.3*exp (-4.2*(1.9+t-z))*(μ.real (Ici u)*Wits.Gaussian.W (-z) u) := by
    rw [show u-(u+z) = -z by ring] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
      (mul_pos hT (Wpos _ _)).le)
  have h₃ : post ν (-z) ≤ u+2*w := by
    rw [post,div_le_iff₀ (Zpos ν _),Z,Wits.Gaussian.M,← integral_const_mul]
    apply integral_mono_ae (Mint _ _) ((Zint _ _).const_mul _)
    filter_upwards [hb] with x hx using mul_le_mul_of_nonneg_right hx.2 (Wpos _ _).le
  have h₄ := h.before_cost hu h₃ (mul_nonneg (by norm_num) hs.pos.le) (u+z)
  rw [show u-(u+z) = -z by ring] at h₄
  have h₅ := (mul_le_mul hP (hs.before hb ht hm z)
      (mul_pos (Wpos _ _) (Real.exp_pos _)).le h.mass.le).trans (h.major _).1
  rw [pull,div_le_iff₀ (Zpos μ _)]
  have hw := hs.pos
  refine h₄.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₅ (by unfold fallBound; positivity))
  rw [fallBound,show z+2*w/2-t=z+w-t by ring,mul_mul_mul_comm _ (exp _) (P*_) (_*exp _),
    mul_left_comm (exp _) _ (exp _),← Real.exp_add]
  simp only [show -4.2*(1.9+t-z)+U*max (z+w-t) 0 + -U*max (z+w-t) 0 =
    -4.2*(1.9+t-z) by ring]
  field_simp
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentInverse 96afc3b52fdc6140aee5a2431577d40b689955d9407bc4a9d7e1d7462b0bcc50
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

theorem cell_mass (hp : p.σ = 5) (ha : 1 ≤ a) (hL : 1 ≤ L) (hq : 0 ≤ q)
    (hk : a^2/50+3 ≤ k/2) :
    exp (-k/2) < p.source.real (Ioc (a-L) (a+q)) := by
  have h₁ := Geo.source_lower hp (x:=a-1) (by linarith) (y:=a) (by linarith)
  rw [← Geo.span p (by linarith : a-1 ≤ a),show a-(a-1) = 1 by ring,one_mul] at h₁
  have h₂ : exp (-3) < unitFactor/5 := by
    rw [Real.exp_neg,← one_div,div_lt_iff₀ (Real.exp_pos _)]
    have h₃ := Numbers.normal_lower.2
    norm_num [Numbers.rho,Numbers.phiInt] at h₃
    have h₄ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show 2.7 ≤ exp 1 by linarith [Real.exp_one_gt_d9]) 3
    rw [← Real.exp_nat_mul] at h₄
    norm_num at h₄
    nlinarith
  refine lt_of_lt_of_le ?_ (h₁.trans (measureReal_mono
    (Ioc_subset_Ioc (by linarith) (by linarith))))
  rw [Geo.dens_exp hp]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right h₂ (Real.exp_pos _))
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

theorem mass_ranges (hp : p.σ = 5) (ha : a ∈ Icc 10 41) (hL : 1 ≤ L) (hq : 0 ≤ q) :
    exp (-40) < p.source.real (Ioc (a-L) (a+q)) ∧
    (a ≤ 20 → exp (-11) < p.source.real (Ioc (a-L) (a+q))) := by
  constructor
  · rw [show (-40:ℝ) = -80/2 by norm_num]
    exact cell_mass hp (by linarith [ha.1]) hL hq (by nlinarith [ha.1,ha.2])
  intro h
  rw [show (-11:ℝ) = -22/2 by norm_num]
  exact cell_mass hp (by linarith [ha.1]) hL hq (by nlinarith [ha.1])

theorem Strip.observation (hs : Strip ν w 0) (ha : exp (-k/2) ≤ a)
    (hn : a*Z ν z ≤ Z μ z) :
    -(post μ z-post ν z) ≤ max (2*w-z) 0 + Real.sqrt ((|z|+2*w)^2+k) := by
  have hp : exp (-k/2)*exp (-((|z|+2*w)^2)/2) ≤ Z μ z :=
    le_trans (mul_le_mul ha (hs.floor z) (Real.exp_pos _).le ((Real.exp_pos _).le.trans ha)) hn
  rw [← Real.exp_add,← Real.le_log_iff_exp_le (Zpos μ z)] at hp
  have h1 : (z-post μ z)^2 ≤ loss μ z z / Z μ z := by
    rw [le_div_iff₀ (Zpos μ z),projection]
    exact le_add_of_nonneg_left (loss_nonneg _ _ _)
  have h2 := h1.trans (jensen_posterior μ z)
  have h3 := Real.le_sqrt_of_sq_le (show (z-post μ z)^2 ≤ (|z|+2*w)^2+k by linarith)
  linarith only [h3,(hs.mean z).2,le_max_left (2*w-z) 0]

theorem Blend.trace_upper (h : Blend μ ν ρ ξ a m n) (hs : Strip ν w 0)
    (hi : Integrable (fun x => x^2) μ) (hg : ∀ᵐ x ∂μ.restrict (Iio 0), 4.2 ≤ -x)
    (hu : ∀ᵐ x ∂ξ, 4.2 ≤ -x)
    (hm : (∫ x, x ∂ν) ≤ H) (hT : 0 < μ.real (Ici 0)) (hr : R (post μ) 0 ≤ 0.24)
    (hM : 0 ≤ M) (hP : μ.real (Ici 0) ≤ (1+M)*a)
    (hf : Separated ρ ν 1 D G)
    (hz : -1.9 ≤ z) :
    -(post μ z-post ν z) ≤ 2.3*(1+2*w/4.2)*(1+M)*exp (-4.2*(z+1.9)+H*(max (w-z) 0)) := by
  have h₁ : (1/(1+M))*μ.real (Ici 0) ≤ a := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,mul_comm a]
    exact hP
  have h₂ := h.left hs hi (by simpa using hg) (by simpa using hu) (by simpa using hs.span)
    (show (0:ℝ) ≤ -0 by simp) (show (∫ x, x-0 ∂ν) ≤ H by simpa using hm)
    hT hr (by positivity) h₁ (show -z ≤ 1.9+0 by linarith)
  rw [h.delta,neg_sub]
  refine (sub_le_self _ (hf.pull_nn h.pos z)).trans ?_
  rw [neg_neg,fallBound,div_div_eq_mul_div,div_one] at h₂
  convert h₂ using 1
  ring_nf
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentFacing ca82fcb1c5722f4c5e9606c406f87c8c104c0acda99b72c627becd8079bb653a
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

theorem Strip.reverse (hs : Strip ν w b) (hy : y ≤ -b) :
    post ν y ≤ ∫ x, x ∂ν := by
  let m := ∫ x, x ∂ν
  have hi : Integrable (fun x => x) ν := hs.int continuous_id'
  have hm : -b ≤ m := by
    have h0 := integral_mono_ae (integrable_const (-b)) hi
      (hs.span.mono (fun _ h => h.1))
    simpa [m] using h0
  have hW : AntitoneOn (Wits.Gaussian.W y) (Ici (-b)) := by
    intro x hx v _ he
    apply Real.exp_le_exp.mpr
    have hx' : y ≤ x := hy.trans hx
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hx') (sub_le_sub he (le_refl y)) 2]
  have h1 : (∫ x, x*Wits.Gaussian.W y x-m*Wits.Gaussian.W y x ∂ν) ≤
      ∫ x, x*Wits.Gaussian.W y m-m*Wits.Gaussian.W y m ∂ν := by
    apply integral_mono_ae ((Mint ν y).sub ((Zint ν y).const_mul _))
      ((hi.mul_const _).sub (integrable_const _))
    filter_upwards [hs.span] with x hx
    dsimp only [Pi.sub_apply]
    rcases le_total m x with h|h
    · linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h)
        (sub_nonpos.mpr (hW hm hx.1 h))]
    linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (sub_nonneg.mpr (hW hx.1 hm h))]
  rw [integral_sub (Mint ν _) ((Zint ν _).const_mul _),integral_sub (hi.mul_const _)
    (integrable_const _),integral_const_mul,integral_mul_const,integral_const,
    probReal_univ,one_smul] at h1
  rw [post,div_le_iff₀ (Zpos ν _),Z,Wits.Gaussian.M]
  unfold m at h1
  linarith only [h1]

def amount (w D e G z A : ℝ) := max (z-C z*(D-e-w^2/G-z)) 0*A

theorem opposite (hw : 0 < w) (hc : 2*w ≤ 2) (hD : 4.2 ≤ D)
    (hG : 4.2 ≤ G) (ht : |t| ≤ 2*w) (hz : 1 ≤ z) :
    0 ≤ C z*(D-t-w^2/G+z)+z := by
  have h1 : w^2/G ≤ 1 := (div_le_iff₀ (by linarith : 0 < G)).mpr (by nlinarith)
  have h2 : 0 ≤ D-t-w^2/G+z := by linarith [(le_abs_self t).trans ht]
  have h3 : 0 ≤ C z := by unfold C; nlinarith
  exact add_nonneg (mul_nonneg h3 h2) (by linarith)

theorem oriented_cost {Q : ℝ} (hw : 0 < w) (hc : 2*w ≤ 2) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (he : d=P-Q) (hz : 0 ≤ z) (ht : |t| ≤ 2*w) (hb : 1 ≤ z → -e ≤ t)
    (hl : P ≤ A) (hr : Q ≤ B) (hD : 4.2 ≤ D₂) (hG : 4.2 ≤ G₂)
    (hv : (D₁-t-w^2/G₁)*P+(D₂+t-w^2/G₂)*Q ≤ d^2+r) :
    0 ≤ C z*(d^2+2*t*d)-2*z*d+
      (if z<1 then 0 else z*d+C z*r-z*C z*d)+
      (if z<1 then fee w z A+fee w z B else amount w D₁ e G₁ z A) := by
  split
  · linarith only [fee_sum hp hq he hz ht,fee_mono hw.le hz hp hl,fee_mono hw.le hz hq hr]
  rename_i h
  have hz' := le_of_not_gt h
  have hC : 0 ≤ C z := by unfold C; nlinarith
  have hQ := mul_nonneg (opposite hw hc hD hG ht hz') hq
  have hP := mul_le_mul (le_max_left (z-C z*(D₁-e-w^2/G₁-z)) 0) hl hp (le_max_right _ _)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb hz') hC) hp
  have hv' := mul_le_mul_of_nonneg_left hv hC
  unfold amount
  subst d
  linarith only [hh,hQ,hP,hv']
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentStripRisk c3900330f486d33314c779524ee200fa9b73b441ad776d586a1489e8cf987217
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

theorem fixed_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Measurable (fixedSlope μ x) ∧ Measurable (fixedCurve μ x) := by
  have h := (post_cont μ).measurable
  have h' := measurable_deriv (post μ)
  have h'' := measurable_deriv (deriv (post μ))
  unfold fixedSlope fixedCurve
  constructor <;> fun_prop

theorem Strip.slope_formula (hs : Strip μ w b) (x : ℝ) :
    Integrable (fixedSlope μ x) noise ∧
    HasDerivAt (R (post μ)) (∫ z, fixedSlope μ x z ∂noise) x := by
  obtain ⟨K,hK⟩ := hs.dom x
  have hc := post_cont μ
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := noise)
    (F := fun t z => (t-post μ (t+z))^2) (F' := fixedSlope μ)
    (bound := fun _ => K) (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1))
    (.of_forall fun t => by apply Continuous.aestronglyMeasurable; fun_prop)
    (R_integrable hc (Real.sqrt_nonneg _) (post_growth (hs.int (f:=fun u => u^2) (by fun_prop))) x)
    (fixed_meas μ x).1.aestronglyMeasurable
    (by
      filter_upwards with z
      intro t ht
      rw [Real.norm_eq_abs]
      exact (hK t (by simpa [Real.dist_eq] using (Metric.mem_ball.mp ht).le) z).1)
    (integrable_const _) (.of_forall fun z t _ => fixed_first μ t z)
  exact h

theorem Strip.half_formula (hs : Strip μ w b) (x : ℝ) :
    Integrable (fixedCurve μ x) noise ∧
    deriv (deriv (R (post μ))) x/2 = ∫ z, fixedCurve μ x z ∂noise := by
  obtain ⟨K,hK⟩ := hs.dom x
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := noise)
    (F := fixedSlope μ) (F' := fun t z => 2*fixedCurve μ t z)
    (bound := fun _ => K) (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1))
    (.of_forall fun t => (fixed_meas μ t).1.aestronglyMeasurable)
    (hs.slope_formula x).1
    ((measurable_const.mul (fixed_meas μ x).2).aestronglyMeasurable)
    (by
      filter_upwards with z
      intro t ht
      rw [Real.norm_eq_abs]
      exact (hK t (by simpa [Real.dist_eq] using (Metric.mem_ball.mp ht).le) z).2)
    (integrable_const _) (.of_forall fun z t _ => hs.fixed_second t z)
  have hd : deriv (R (post μ)) = fun y => ∫ z, fixedSlope μ y z ∂noise :=
    funext fun y => (hs.slope_formula y).2.deriv
  constructor
  · have hi := h.1.div_const (2:ℝ)
    simpa using hi
  rw [hd,h.2.deriv,integral_const_mul]
  ring
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentBase 64e77cc900f0f9f92f0a12ab1bfc3e5c7dc51f45d4fa31ceeef907edc613ac5f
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

theorem Strip.product_bound (hs : Strip μ w b) (hx : x ∈ Icc (-b) (2*w-b)) (z : ℝ) :
    |(post μ (x+z)-x)*deriv (deriv (post μ)) (x+z)| ≤
      max (2*w-b-x) (b+x) * (2*w*deriv (post μ) (x+z)) := by
  have hm := hs.mean (x+z)
  have h0 : |post μ (x+z)-x| ≤ max (2*w-b-x) (b+x) := by
    apply abs_le.mpr
    constructor
    · linarith only [hm.1,le_max_right (2*w-b-x) (b+x)]
    linarith only [hm.2,le_max_left (2*w-b-x) (b+x)]
  rw [abs_mul]
  exact mul_le_mul h0 (hs.third_bounds _) (abs_nonneg _)
    (le_max_of_le_right (by linarith [hx.1]))

theorem Strip.curve_lower (hs : Strip μ w b) (hx : x ∈ Icc (-b) (2*w-b)) :
    1-(2+2*w*max (2*w-b-x) (b+x))*(∫ z, deriv (post μ) (x+z) ∂noise)
      ≤ deriv (deriv (R (post μ))) x/2 := by
  obtain ⟨hi,he⟩ := hs.half_formula x
  rw [he,← integral_const_mul]
  let F := 2+2*w*max (2*w-b-x) (b+x)
  have h1 : (∫ _z : ℝ, (1:ℝ) ∂noise) = 1 := by simp
  conv_lhs => lhs; rw [← h1]
  rw [← integral_sub (integrable_const 1) ((hs.deriv_int x).const_mul F)]
  apply integral_mono ((integrable_const _).sub ((hs.deriv_int x).const_mul F)) hi
  intro z
  dsimp only [Pi.sub_apply, fixedCurve]
  unfold F
  have h₂ := (abs_le.mp (hs.product_bound hx z)).1
  have h₄ := sq_nonneg (deriv (post μ) (x+z))
  ring_nf at h₂ h₄ ⊢
  linarith only [h₂,h₄]

theorem Strip.curve_upper (hs : Strip μ w 0) (hw : 2*w ≤ 0.5) (hx : x ∈ Icc 0 (2*w)) :
    deriv (deriv (R (post μ))) x/2 ≤ 1 := by
  obtain ⟨hi,he⟩ := hs.half_formula x
  rw [he]
  apply le_trans _ (show (∫ _z : ℝ, (1:ℝ) ∂noise) ≤ 1 by simp)
  apply integral_mono hi (integrable_const 1)
  intro z
  have h := (hs.product_bound (x:=x) (by simpa using hx) z)
  have hv := (hs.var_bounds (x+z))
  have h₁ : max (2*w-0-x) (0+x) ≤ 2*w := max_le (by linarith [hx.1]) (by linarith [hx.2])
  have h₂ := h.trans (mul_le_mul_of_nonneg_right h₁
    (mul_nonneg (by linarith [hs.pos]) hv.1))
  have h₃ : w^2 ≤ 1/16 := by nlinarith [hs.pos]
  have h₄ := mul_le_mul_of_nonneg_right h₃ hv.1
  have h₅ := mul_le_mul_of_nonneg_right hv.2.2 hv.1
  unfold fixedCurve
  have h₆ := (abs_le.mp h₂).2
  ring_nf at h₆ h₄ h₅ ⊢
  linarith only [h₆,h₄,h₅,hv.1]

theorem Strip.trace_deriv (hs : Strip μ w 0) (hw : 2*w ≤ 0.5) :
    deriv (R (post μ)) 0 ≤ 0 := by
  rw [(hs.slope_formula 0).2.deriv]
  apply integral_nonpos
  intro z
  have h₁ : 0 ≤ post μ (0+z) := by simpa only [neg_zero] using (hs.mean (0+z)).1
  have h₂ : deriv (post μ) (0+z) ≤ 1 := (hs.var_bounds _).2.2.trans (by nlinarith [hs.pos])
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (sub_nonpos.mpr h₁)) (sub_nonneg.mpr h₂)
end Wits.Gaussian.V14.Adjacent

end
end

-- V14AdjacentUpper ec1965a3b983026bb7f8a4333232329c15bf60a7dc601a266873d2a8172aa5f1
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

open Local.Low

theorem Strip.correction (hs : Strip μ w 0) (hw : 2*w ≤ 0.5) (hx : θ ∈ Icc 0 (2*w))
    (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ z, |h z| ≤ 2*|z|+B)
    (hη : 0 ≤ η) (hβ : 0 ≤ β) (hd : deriv (R h) 0 = -0.08*D) (hv : R h 0 ≤ V) :
    deriv (deriv (R h)) θ/2 ≤ 1 + 0.08*η*D + β*V +
      ∫ z, diff θ η β z (post μ z) (h z-post μ z) ∂noise := by
  have h0 := hs.pos
  have h1 : ∀ z, |post μ z| ≤ 2*|z|+2*w :=
    fun z => (hs.abs_mean z).trans (le_add_of_nonneg_left (by positivity))
  rw [(avg_diff hc hb hg (post_cont μ) (by positivity) h1 θ η β).2,hd]
  linarith only [hs.curve_upper hw hx,mul_nonpos_of_nonneg_of_nonpos hη (hs.trace_deriv hw),
    mul_nonneg hβ (R_nn (post μ) 0),mul_le_mul_of_nonneg_left hv hβ]

theorem Strip.upper (hs : Strip μ w 0) (hw : 2*w ≤ 0.5) (hx : θ ∈ Icc 0 (2*w))
    (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ z, |h z| ≤ 2*|z|+B) (hm : Monotone h)
    (hη : 0 ≤ η) (hβ : 0 ≤ β) (hd : deriv (R h) u = -0.08*D) (hv : R h u ≤ V) :
    deriv (deriv (R h)) (u+θ)/2 ≤ 1 + 0.08*η*D + β*V +
      ∫ z, diff θ η β z (post μ z) (h (u+z)-u-post μ z) ∂noise := by
  obtain ⟨h1,h2,h3⟩ := turn_growth hc hb hg abs_one u
  have hj := turn_jets (forced hc hm hb hg) hc abs_one u
  have h4 : deriv (R (turn h u 1)) 0 = -0.08*D := by simpa [(hj 0).1] using hd
  have h5 : R (turn h u 1) 0 ≤ V := by simpa [turn_risk hc abs_one u 0] using hv
  have h6 := hs.correction hw hx h1 h2 h3 hη hβ h4 h5
  rw [(hj θ).2] at h6
  simpa only [turn,one_mul] using h6
end Wits.Gaussian.V14.Adjacent

end
end

-- V14NewFeesBranch 864c72a2590e1d1fc69d4137289da87c8f0e769e92dd92342732ad10d21d37c5
section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified
open Parameters Transfer Central Local Local.Low Trace Packet PacketEstimate
open Outer Outer.Debit Outer.Debit.Late
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {T h f : ℝ → ℝ}
variable {x y t s r a b ℓ q c : ℝ}
open Saving.Near
variable {D B m V H k A j d : ℝ}
variable {μ ν ρ ξ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]

/- From V14SlopeCore -/
theorem local_secant (h : Control p T a ℓ r) (hx : ℓ ≤ x) (hy : y ≤ r) (hxy : x ≤ y) :
    inverseBranch (R (p.fit T)) a y - inverseBranch (R (p.fit T)) a x ≤ 0.04164*(y-x) :=
  secant_le h.branch.continuous (fun z hz => ⟨(h.branch.derivs _ hz).1.hasDerivAt,
    (h.slope z (Ioo_subset_Icc_self hz)).2⟩) hx hy hxy


/- From V14SlopeCarry -/
/-- The two possible origins of an actual step. -/
def Preceded (T f : ℝ → ℝ) (ℓ a : ℝ) : Prop :=
  (a < 19.70 ∧ 5.075 < T ℓ-leftSignal T ℓ ∧ T ℓ-ℓ < 4.33) ∨
  (14.734 < a ∧ 12.434 < ℓ ∧ 4.6 < T ℓ-leftSignal T ℓ ∧ f (T ℓ) < 0.22 ∧
    T ℓ-ℓ < 5.85 ∧ (25 ≤ a → 2.5 ≤ T ℓ-ℓ))

theorem Preceded.gap (h : Preceded T f ℓ a) :
    4.6 < T ℓ-leftSignal T ℓ ∧ (a ≤ 14.734 → 5.075 < T ℓ-leftSignal T ℓ) := by
  rcases h with h|h
  · exact ⟨by linarith only [h.2.1],fun _ => h.2.1⟩
  exact ⟨h.2.2.1,fun hle => (not_lt_of_ge hle h.1).elim⟩

theorem Preceded.late (h : Preceded T f ℓ a) (ha : 20 ≤ a) :
    f (T ℓ) < 0.22 ∧ T ℓ-ℓ < 5.85 ∧ (25 ≤ a → 2.5 ≤ T ℓ-ℓ) := by
  rcases h with h|h
  · linarith only [h.1,ha]
  exact h.2.2.2

theorem advance_jump (hs : Step T f a q b) (hj : 4.6 < T (a+q)-leftSignal T (a+q)) :
    4.6 < b-a := by
  have hh := (hs.reached.slab q (right_mem_Icc.mpr (show 0 ≤ q by linarith only [hs.advance.1]))).2.1
  simp [sideValue] at hh
  linarith only [hs.incoming.offset.1,hh,hj]

theorem preceded_next (hi : IncomingData T f ℓ a) (hs : Step T f a q b)
    (hj : 4.6 < T (a+q)-leftSignal T (a+q)) : Preceded T f (a+q) b :=
  Or.inr ⟨by linarith only [hi.first,advance_jump hs hj],by linarith only [hi.first,hs.advance.1],
    hj,hs.nextRisk,hs.displacement.2,hs.beyond⟩

/-- Lower tests restricted to the two possible origins, with the stronger
    incoming gap propagated from the previous branch. -/
def CarryLow (p : Parameters) (T : ℝ → ℝ) :=
  ∀ {ℓ a q b}, 6.45 ≤ ℓ → a ≤ 41 → IncomingData T (R (p.fit T)) ℓ a →
    Preceded T (R (p.fit T)) ℓ a → Step T (R (p.fit T)) a q b →
    LowBound (p.fit T) (arc T a q) ℓ (a+q)


/- From V14SlopeCarry -/
theorem carry_jump (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (hp : p.σ=5)
    (h : CarryLow p T) (hl : 6.45 ≤ ℓ) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a)
    (he : Preceded T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b) :
    4.6 < T (a+q)-leftSignal T (a+q) :=
  later_jump ht hk hp hi hs.reached hl (h hl ha hi he hs) hs.advance.1.le hs.incoming.jump hs.nextRisk.le

theorem carry_state (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (hp : p.σ=5)
    (h : CarryLow p T) {n : ℕ} (hn : Chain T (R (p.fit T)) n a c)
    (hi : IncomingData T (R (p.fit T)) ℓ a)
    (hl : 6.45 ≤ ℓ) (he : Preceded T (R (p.fit T)) ℓ a)
    (hx : Center (R (p.fit T)) x) (ha : a ≤ x) (hc : x < c) (hw : x ≤ 41) :
    ∃ r q b, 6.45 ≤ r ∧ IncomingData T (R (p.fit T)) r x ∧
      Preceded T (R (p.fit T)) r x ∧ Step T (R (p.fit T)) x q b := by
  induction hn generalizing ℓ with
  | start => exact (not_lt_of_ge ha hc).elim
  | @add n a q b c hs _ ih =>
    rcases ha.eq_or_lt with hh|hh
    · subst x
      exact ⟨ℓ,q,b,hl,hi,he,hs⟩
    have hj := carry_jump ht hk hp h hl (hh.le.trans hw) hi he hs
    exact ih hs.incoming (by linarith only [hi.first,hs.advance.1]) (preceded_next hi hs hj)
      (no_skip hs hx hh) hc


/- From V14SlopeCritical -/
/-- Endpoints plus stationary curvatures. No choice of tie is involved. -/
def peaks (f : ℝ → ℝ) (u v : ℝ) : Set ℝ :=
  {z ∈ Icc u v | z = u ∨ z = v ∨ deriv (deriv (deriv f)) z = 0}

theorem analytic_classical (ht : T ∈ p.canonical) :
    ∀ z, AnalyticAt ℝ (R (p.fit T)) z := by
  obtain ⟨s,hs,rfl⟩ := p.canonical_stream ht
  rw [(p.in_canonical hs).2]
  exact p.signal_analytic_risk _

theorem peaks_finite (ht : T ∈ p.canonical)
    (hn : Geo.Next (R (p.fit T)) a b) (u v : ℝ) :
    (peaks (R (p.fit T)) u v).Finite := by
  let g := R (p.fit T)
  let F := deriv (deriv g)
  have hf (z : ℝ) : AnalyticAt ℝ F z := (analytic_classical ht z).deriv.deriv
  have hz : {z ∈ Icc u v | deriv F z = 0}.Finite := by
    by_contra h
    obtain ⟨x,_,hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h isCompact_Icc
      (fun _ hy => hy.1)
    have hd : ∃ᶠ z in 𝓝[≠] x, deriv F z = 0 := by
      intro hbad
      obtain ⟨z,he,h₀⟩ := (accPt_iff_frequently.mp hx |>.and_eventually
        (eventually_nhdsWithin_iff.mp hbad)).exists
      exact h₀ he.1 he.2.2
    have ha : AnalyticOnNhd ℝ (deriv F) univ := fun y _ => (hf y).deriv
    have he := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ x) hd
    obtain ⟨y,_,hy⟩ := exists_deriv_eq_zero hn.2.2.1 (actual ht).diff₂.continuous.continuousOn
      (hn.1.2.trans hn.2.1.2.symm)
    have h₁ : deriv (deriv (R (p.fit T))) a = 0 :=
      (is_const_of_deriv_eq_zero (fun z => (hf z).differentiableAt) (fun z => he (mem_univ z)) a y).trans hy
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg freq)
      (sub_nonpos.mpr hn.1.1.le))) (by simpa only [h₁,zero_add] using (actual ht).force a)
  refine ((hz.insert u).insert v).subset ?_
  intro z h
  rcases h.2 with rfl|rfl|hh
  · exact .inr (.inl rfl)
  · exact .inl rfl
  exact .inr (.inr ⟨h.1,hh⟩)

theorem min_test (ht : T ∈ p.canonical) {u v L : ℝ}
    (hp : ∀ z ∈ peaks (R (p.fit T)) u v, L < deriv (deriv (R (p.fit T))) z / 2)
    (hx : x ∈ Icc u v) : L < deriv (deriv (R (p.fit T))) x / 2 := by
  have hc : Continuous (deriv (deriv (R (p.fit T)))) :=
    continuous_iff_continuousAt.mpr fun z => (analytic_classical ht z).deriv.deriv.continuousAt
  obtain ⟨y,hy,hs⟩ := isCompact_Icc.exists_isMinOn ⟨_,hx⟩ hc.continuousOn
  refine (hp y ⟨hy,?_⟩).trans_le (div_le_div_of_nonneg_right (hs hx) (by norm_num))
  rcases hy.1.eq_or_lt with hu|hu
  · exact .inl hu.symm
  rcases hy.2.eq_or_lt with hv|hv
  · exact .inr (.inl hv)
  exact .inr (.inr (hs.isLocalMin (Icc_mem_nhds hu hv)).deriv_eq_zero)

theorem max_test (ht : T ∈ p.canonical) {u v L : ℝ}
    (hp : ∀ z ∈ peaks (R (p.fit T)) u v, deriv (deriv (R (p.fit T))) z / 2 < L)
    (hx : x ∈ Icc u v) : deriv (deriv (R (p.fit T))) x / 2 < L := by
  have hc : Continuous (deriv (deriv (R (p.fit T)))) :=
    continuous_iff_continuousAt.mpr fun z => (analytic_classical ht z).deriv.deriv.continuousAt
  obtain ⟨y,hy,hs⟩ := isCompact_Icc.exists_isMaxOn ⟨_,hx⟩ hc.continuousOn
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (hs hx) (by norm_num)) (hp y ⟨hy,?_⟩)
  rcases hy.1.eq_or_lt with hu|hu
  · exact .inl hu.symm
  rcases hy.2.eq_or_lt with hv|hv
  · exact .inr (.inl hv)
  exact .inr (.inr (hs.isLocalMax (Icc_mem_nhds hu hv)).deriv_eq_zero)


/- From V14SlopeSmall -/
theorem arc_range (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b) :
    arc T a q '' Icc ℓ (a+q) = Icc (T ℓ) (leftSignal T (a+q)) := by
  obtain ⟨hc,_,hf⟩ := entered_arc ht hk hi hs.reached
  have hq : 0 < q := by linarith only [hs.advance.1]
  have hℓ : ℓ ≤ a := by linarith only [hi.length.1,(limits a).1]
  have hl : ℓ ≤ a+q := by linarith only [hq,hℓ]
  have hm : MonotoneOn (arc T a q) (Icc ℓ (a+q)) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl|hh
    · exact le_rfl
    exact ordered (by norm_num) hh (hf _ hx) (hf _ hy)
  have he : arc T a q (a+q) = leftSignal T (a+q) := if_pos rfl
  rw [←arc_left (T:=T) hq hℓ,←he]
  refine Set.Subset.antisymm ?_ (intermediate_value_Icc hl hc)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨hm (left_mem_Icc.mpr hl) hx hx.1,hm hx (right_mem_Icc.mpr hl) hx.2⟩

/-- Only the endpoints and the stationary values of the curvature
    require comparison. The set depends on the particular receiver. -/
theorem low_iff_peaks (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b) :
    LowBound (p.fit T) (arc T a q) ℓ (a+q) ↔
      ∀ w ∈ peaks (R (p.fit T)) (T ℓ) (leftSignal T (a+q)),
        23959/26025 < deriv (deriv (R (p.fit T))) w / 2 := by
  have he := arc_range ht hk hi hs
  constructor
  · intro hh w hw
    obtain ⟨x,hx,hh'⟩ := (Set.ext_iff.mp he w).mpr hw.1
    exact hh' ▸ hh x hx
  intro hh x hx
  exact min_test ht hh ((Set.ext_iff.mp he _).mp (mem_image_of_mem _ hx))

def CriticalLow (p : Parameters) (T : ℝ → ℝ) : Prop :=
  ∀ {ℓ a q b}, 6.45 ≤ ℓ → a ≤ 41 → IncomingData T (R (p.fit T)) ℓ a →
    Preceded T (R (p.fit T)) ℓ a → Step T (R (p.fit T)) a q b →
    ∀ w ∈ peaks (R (p.fit T)) (T ℓ) (leftSignal T (a+q)),
      23959/26025 < deriv (deriv (R (p.fit T))) w / 2

theorem carry_iff (ht : T ∈ p.canonical) (hk : p.k^2=0.04) :
    CarryLow p T ↔ CriticalLow p T := by
  constructor
  · intro h ℓ a q b hl ha hi hp hs
    exact (low_iff_peaks ht hk hi hs).mp (h hl ha hi hp hs)
  intro h ℓ a q b hl ha hi hp hs
  exact (low_iff_peaks ht hk hi hs).mpr (h hl ha hi hp hs)

/-- A ray through 41 needs at most seven later arcs, even if an earlier
    passage witness had a longer suffix. -/
theorem short_chain (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (hp : p.σ=5)
    (h : CarryLow p T) {n : ℕ} (hn : Chain T (R (p.fit T)) n a c)
    (hi : IncomingData T (R (p.fit T)) ℓ a)
    (hl : 6.45 ≤ ℓ) (he : Preceded T (R (p.fit T)) ℓ a)
    (hc : 41 < c) {N : ℕ} (hw : 41 < a+4.6*N) :
    ∃ k ≤ N, ∃ u, Chain T (R (p.fit T)) k a u ∧ 41 < u := by
  induction hn generalizing ℓ N with
  | start => exact ⟨0,Nat.zero_le _,_,.start _,hc⟩
  | @add n a q b c hs _ ih =>
    rcases lt_or_ge 41 a with hf|hf
    · exact ⟨0,Nat.zero_le _,a,.start a,hf⟩
    cases N with
    | zero => simp only [Nat.cast_zero,mul_zero,add_zero] at hw; exact (not_lt_of_ge hf hw).elim
    | succ N =>
      rw [Nat.cast_succ] at hw
      have hj := carry_jump ht hk hp h hl hf hi he hs
      have hy : 41 < b+4.6*N := by linarith only [hw,advance_jump hs hj]
      obtain ⟨k,hm,u,hy',hv⟩ := ih hs.incoming (by linarith only [hi.first,hs.advance.1])
        (preceded_next hi hs hj) hc hy
      exact ⟨k+1,Nat.succ_le_succ hm,u,.add hs hy',hv⟩


/- From V14SlopeRows -/
theorem row_limits (h : UpperRow D B m V H k) :
    0 < D ∧ 0 < B ∧ B ≤ 0.498 ∧ 0 < m ∧ m < 1 ∧ 0 < V ∧ 0 < H ∧ 0 < k := by
  cases h <;> norm_num

def relativeMean (p : Parameters) (f : ℝ → ℝ) (ℓ r : ℝ) :=
  (∫ x in Ioc ℓ r, f x-f ℓ ∂p.source)/Source.mass p ℓ r

structure PriceData (p : Parameters) (T : ℝ → ℝ) (ℓ a q D B m V H k : ℝ) : Prop where
  row : UpperRow D B m V H k
  shift : T ℓ-ℓ ≤ D
  width : leftSignal T (a+q)-T ℓ ≤ B
  ratio_bound : ratio p a (a-ℓ) q < m
  risk : R (p.fit T) (T ℓ) < V
  mean : relativeMean p (inverseBranch (R (p.fit T)) a) ℓ (a+q) < H
  mass : Real.exp (-k) < p.source.real (Ioc ℓ (a+q))

theorem trace_secant (_hi : IncomingData T (R (p.fit T)) ℓ a)
    (hs : Step T (R (p.fit T)) a q b)
    (he : EqOn (inverseBranch (R (p.fit T)) a) (arc T a q) (Icc ℓ (a+q)))
    (h : Control p T a ℓ (a+q)) :
    leftSignal T (a+q)-T ℓ ≤ 0.04164*(a+q-ℓ) := by
  have hl := (h.domain.1.trans h.domain.2).le
  have hw := local_secant h le_rfl le_rfl hl
  rw [he (right_mem_Icc.mpr hl),he (left_mem_Icc.mpr hl),
    arc_left (x:=ℓ) (by linarith only [hs.advance.1]) h.domain.1.le,
    arc,if_pos rfl] at hw
  exact hw

theorem six_rows (hp : p.σ=5) (hl : 6.45 ≤ ℓ) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a)
    (he : Preceded T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (heq : EqOn (inverseBranch (R (p.fit T)) a) (arc T a q) (Icc ℓ (a+q)))
    (h : Control p T a ℓ (a+q)) : ∃ D B m V H k, PriceData p T ℓ a q D B m V H k := by
  have h₀ := h.domain.1.trans h.domain.2
  have h₁ : 10 ≤ a := by linarith only [hi.first]
  have h₂ := (limits a).1.trans hi.length.1
  have h₃ := hi.length.2.trans (limits a).2.1
  have h₄ := trace_secant hi hs heq h
  have h₅ := hs.advance.2
  have h₆ := hi.offset.1
  have hv := branch_prior hp h₀ (displacement_mean p h₀ h.branch)
  have hm := mass_ranges hp (L:=a-ℓ) (q:=q) ⟨h₁,ha⟩
    (by linarith only [h₂]) (by linarith only [hs.advance.1])
  rw [sub_sub_cancel] at hm
  obtain ⟨hA,hB,hC,hD,hE,hF⟩ := later_ratios (a:=a) (L:=a-ℓ) hp (show 2.3 ≤ q by linarith only [hs.advance.1])
  rcases lt_or_ge a 20 with hlow|hhigh
  · have h₇ : a-ℓ ≤ 4.78 := by simpa only [maxLength,if_pos hlow.le] using hi.length.2
    have hv' := hv.1 hl
    have hm' := hm.2 hlow.le
    rcases le_or_gt (a-ℓ) 2.8 with hd|hd
    · exact ⟨_,_,_,_,_,_,.first,by linarith only [h₆,hd],by linarith only [h₄,hd,h₅],
        hA h₁ h₂,hi.traceRisk,hv',hm'⟩
    rcases le_or_gt (a-ℓ) 3.5 with hd'|hd'
    · exact ⟨_,_,_,_,_,_,.second,by linarith only [h₆,hd'],by linarith only [h₄,hd',h₅],
        hB h₁ hd.le,hi.traceRisk,hv',hm'⟩
    rcases le_or_gt (a-ℓ) 4 with hd''|hd''
    · exact ⟨_,_,_,_,_,_,.third,by linarith only [h₆,hd''],by linarith only [h₄,hd'',h₅],
        hC h₁ hd'.le,hi.traceRisk,hv',hm'⟩
    exact ⟨_,_,_,_,_,_,.fourth,by linarith only [h₆,h₇],by linarith only [h₄,h₇,h₅],
      hD h₁ hd''.le,hi.traceRisk,hv',hm'⟩
  have hv' := hv.2 (by linarith only [h₃,hhigh])
  have h₇ := he.late hhigh
  rcases le_or_gt (T ℓ-ℓ) 4.8 with hd|hd
  · exact ⟨_,_,_,_,_,_,.fifth,hd,by linarith only [h₄,h₃,h₅],
      hE hhigh h₂,h₇.1,hv',hm.1⟩
  exact ⟨_,_,_,_,_,_,.sixth,h₇.2.1.le,by linarith only [h₄,h₃,h₅],
    hF hhigh (by linarith only [hd,h₆]),h₇.1,hv',hm.1⟩


/- From V14SlopeLaw -/
/-- Signal relative to the left trace, under the conditional source law. -/
def relative (p : Parameters) (T : ℝ → ℝ) (ℓ r : ℝ) :=
  (ProbabilityTheory.cond p.source (Ioc ℓ r)).map (fun x => T x - T ℓ)

theorem relative_prob (p : Parameters) (hm : Measurable T) (hl : ℓ < r) :
    IsProbabilityMeasure (relative p T ℓ r) := by
  have hh : p.source (Ioc ℓ r) ≠ 0 := by
    intro he
    have hh := interval_mass_pos p hl
    rw [Measure.real,he,ENNReal.toReal_zero] at hh
    exact lt_irrefl _ hh
  letI := cond_isProbabilityMeasure hh
  exact (Measure.isProbabilityMeasure_map_iff (hm.sub measurable_const).aemeasurable).mpr inferInstance

theorem trace_span (hs : Step T (R (p.fit T)) a q b)
    (he : EqOn (inverseBranch (R (p.fit T)) a) (arc T a q) (Icc ℓ (a+q)))
    (h : Control p T a ℓ (a+q)) (hx : x ∈ Icc ℓ (a+q)) :
    inverseBranch (R (p.fit T)) a x - T ℓ ∈ Icc 0 (leftSignal T (a+q)-T ℓ) := by
  have hl := (h.domain.1.trans h.domain.2).le
  have h₁ := (h.branch.difference le_rfl hx.2 hx.1).1
  have h₂ := (h.branch.difference hx.1 le_rfl hx.2).1
  rw [he (left_mem_Icc.mpr hl),arc_left (by linarith only [hs.advance.1]) h.domain.1.le] at h₁
  rw [he (right_mem_Icc.mpr hl),arc,if_pos rfl] at h₂
  exact ⟨h₁,sub_le_sub_right (sub_nonneg.mp h₂) _⟩

theorem relative_ae (hs : Step T (R (p.fit T)) a q b)
    (he : EqOn (inverseBranch (R (p.fit T)) a) (arc T a q) (Icc ℓ (a+q)))
    (h : Control p T a ℓ (a+q)) :
    ∀ᵐ x ∂ProbabilityTheory.cond p.source (Ioc ℓ (a+q)),
      T x-T ℓ = inverseBranch (R (p.fit T)) a x - inverseBranch (R (p.fit T)) a ℓ ∧
      T x-T ℓ ∈ Icc 0 (leftSignal T (a+q)-T ℓ) := by
  have hn : ∀ᵐ x ∂p.source, x ≠ a+q := by simp [ae_iff]
  have hl := (h.domain.1.trans h.domain.2).le
  filter_upwards [ae_cond_mem measurableSet_Ioc,hn.filter_mono cond_absolutelyContinuous.ae_le]
    with x hx hx'
  have h₁ := he (Ioc_subset_Icc_self hx)
  rw [arc,if_neg hx'] at h₁
  rw [←h₁]
  refine ⟨?_,trace_span hs he h (Ioc_subset_Icc_self hx)⟩
  rw [he (left_mem_Icc.mpr hl),arc_left (by linarith only [hs.advance.1]) h.domain.1.le]

theorem relative_data (ht : T ∈ p.canonical) (hs : Step T (R (p.fit T)) a q b)
    (he : EqOn (inverseBranch (R (p.fit T)) a) (arc T a q) (Icc ℓ (a+q)))
    (h : Control p T a ℓ (a+q)) (hd : PriceData p T ℓ a q D B m V H k) :
    Strip (relative p T ℓ (a+q)) (B/2) 0 ∧
    (∫ u, u ∂relative p T ℓ (a+q)) < H := by
  have hm : Measurable (fun x => T x-T ℓ) := ht.1.sig.sub measurable_const
  have ha := relative_ae hs he h
  constructor
  · refine ⟨half_pos (row_limits hd.row).2.1,le_rfl,by linarith only [(row_limits hd.row).2.1],?_⟩
    apply (ae_map_iff hm.aemeasurable measurableSet_Icc).mpr
    filter_upwards [ha] with x hx
    exact ⟨by linarith only [hx.2.1],by linarith only [hx.2.2,hd.width]⟩
  unfold relative
  rw [integral_map hm.aemeasurable (f:=fun u : ℝ => u) measurable_id.aestronglyMeasurable,
    integral_congr_ae (ha.mono (fun _ hx => hx.1)),ProbabilityTheory.cond,integral_smul_measure,
    ENNReal.toReal_inv,smul_eq_mul,← div_eq_inv_mul]
  exact hd.mean


/- From V14SlopeMixture -/
def shifted (p : Parameters) (T : ℝ → ℝ) (ℓ : ℝ) :=
  p.source.map (fun x => T x - T ℓ)

def onRegion (p : Parameters) (T : ℝ → ℝ) (ℓ : ℝ) (A : Set ℝ) :=
  (ProbabilityTheory.cond p.source A).map (fun x => T x - T ℓ)

theorem onRegion_prob (hm : Measurable T) {A : Set ℝ} (ha : p.source A ≠ 0) :
    IsProbabilityMeasure (onRegion p T ℓ A) := by
  letI := cond_isProbabilityMeasure ha
  exact (Measure.isProbabilityMeasure_map_iff (hm.sub measurable_const).aemeasurable).mpr inferInstance

theorem rescale (T : ℝ → ℝ) (ℓ : ℝ) {A : Set ℝ} (ha : p.source A ≠ 0) (hm : Measurable T) :
    ENNReal.ofReal (p.source.real A) • onRegion p T ℓ A =
      (p.source.restrict A).map (fun x => T x - T ℓ) := by
  rw [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _),onRegion,ProbabilityTheory.cond,
    Measure.map_smul _ (show AEMeasurable (fun x => T x - T ℓ) _ from (hm.sub measurable_const).aemeasurable),smul_smul,ENNReal.mul_inv_cancel ha (measure_ne_top _ _),one_smul]

theorem ordered_blend (p : Parameters) (hm : Measurable T) (hl : ℓ < r) :
    Blend (shifted p T ℓ) (relative p T ℓ r) (onRegion p T ℓ (Ioi r))
      (onRegion p T ℓ (Iic ℓ)) (p.source.real (Ioc ℓ r))
      (p.source.real (Ioi r)) (p.source.real (Iic ℓ)) := by
  have hb : p.source (Ioc ℓ r) ≠ 0 := by
    intro he
    have hh := interval_mass_pos p hl
    rw [Measure.real,he,ENNReal.toReal_zero] at hh
    exact lt_irrefl _ hh
  have hr : p.source (Ioi r) ≠ 0 := by simpa only [compl_Iic] using (Saving.split_mass p r).2
  have he : relative p T ℓ r = onRegion p T ℓ (Ioc ℓ r) := rfl
  have hs : Measurable (fun x => T x - T ℓ) := hm.sub measurable_const
  refine ⟨interval_mass_pos p hl,measureReal_nonneg,measureReal_nonneg,?_⟩
  rw [he,rescale T ℓ hb hm,rescale T ℓ hr hm,rescale T ℓ (Saving.split_mass p ℓ).1 hm,
    ←Measure.map_add _ _ hs,←Measure.map_add _ _ hs,
    ← Measure.restrict_union Ioc_disjoint_Ioi_same measurableSet_Ioi,
    Ioc_union_Ioi_eq_Ioi hl.le,←compl_Ioi,Measure.restrict_add_restrict_compl measurableSet_Ioi]
  rfl

theorem shifted_support (hm : Monotone T) (ht : Measurable T) (p : Parameters)
    (hj : 4.6 < T ℓ-leftSignal T ℓ) (ho : 4.6 < T r-leftSignal T r) :
    (∀ᵐ u ∂onRegion p T ℓ (Iic ℓ), u ≤ -4.6) ∧
    (∀ᵐ u ∂onRegion p T ℓ (Ioi r), 4.6+(leftSignal T r-T ℓ) ≤ u) := by
  have hg : Measurable (fun x => T x - T ℓ) := ht.sub measurable_const
  constructor
  · apply (ae_map_iff hg.aemeasurable measurableSet_Iic).mpr
    have he : ∀ᵐ x ∂p.source, x ≠ ℓ := by simp [ae_iff]
    filter_upwards [ae_cond_mem measurableSet_Iic,he.filter_mono cond_absolutelyContinuous.ae_le]
      with x hx hn
    have hh : T x ≤ leftSignal T ℓ := le_csSup (hm.map_bddAbove bddAbove_Iio)
      (mem_image_of_mem T (lt_of_le_of_ne hx hn))
    change T x-T ℓ ≤ -4.6
    linarith only [hh,hj]
  apply (ae_map_iff hg.aemeasurable measurableSet_Ici).mpr
  filter_upwards [ae_cond_mem measurableSet_Ioi] with x hx
  change 4.6+(leftSignal T r-T ℓ) ≤ T x-T ℓ
  linarith only [hm (le_of_lt hx),ho]

theorem fraction_bound {m : ℝ} (ha : a-ℓ > 0) (hq : 0 < q) (hm : m < 1)
    (hr : ratio p a (a-ℓ) q < m) :
    p.source.real (Ioi (a+q)) ≤ m/(1-m)*p.source.real (Ioc ℓ (a+q)) := by
  rw [ratio,sub_sub_cancel,div_lt_iff₀ (Geo.tpos p _)] at hr
  change Geo.tail p (a+q) ≤ _
  rw [Geo.span p (by linarith : ℓ ≤ a+q),div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < 1-m)]
  linarith only [hr]

/- From V14SlopeTranslated -/
theorem translate_receiver (μ : Measure ℝ) [IsProbabilityMeasure μ] (u z : ℝ) :
    post (μ.map (fun v => v-u)) z = post μ (u+z) - u := by
  have hm : Measurable (fun v : ℝ => v-u) := measurable_id.sub measurable_const
  have hw (v : ℝ) : Wits.Gaussian.W z (v-u) = Wits.Gaussian.W (u+z) v := by
    unfold Wits.Gaussian.W
    rw [show v-u-z=v-(u+z) by ring]
  have hM : Wits.Gaussian.M (μ.map (fun v => v-u)) z =
      Wits.Gaussian.M μ (u+z) - u*Z μ (u+z) := by
    rw [Wits.Gaussian.M,Wits.Gaussian.M,Z,integral_map hm.aemeasurable
      (Continuous.aestronglyMeasurable (continuous_id'.fun_mul (Wcont z))),←integral_const_mul,
      ←integral_sub (Mint μ _) ((Zint μ _).const_mul u)]
    apply integral_congr_ae
    filter_upwards with v
    simp only [hw,sub_mul]
  have hZ : Z (μ.map (fun v => v-u)) z = Z μ (u+z) := by
    rw [Z,Z,integral_map hm.aemeasurable (Wcont z).aestronglyMeasurable]
    simp only [hw]
  rw [post,post,hM,hZ,sub_div,mul_div_cancel_right₀ _ (Zpos μ _).ne']

theorem shifted_post (p : Parameters) (hm : Measurable T) (ℓ : ℝ) :
    post (shifted p T ℓ) = fun z => p.fit T (T ℓ+z)-T ℓ := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  funext z
  have h := translate_receiver (p.source.map T) (T ℓ) z
  rw [Measure.map_map (show Measurable (fun v => v-T ℓ) by fun_prop) hm] at h
  exact h

theorem shifted_risk (p : Parameters) (hm : Measurable T) (ℓ : ℝ) :
    R (post (shifted p T ℓ)) 0 = R (p.fit T) (T ℓ) := by
  rw [shifted_post p hm]
  unfold R
  apply integral_congr_ae
  filter_upwards with z
  simp only [zero_add]
  ring

theorem shifted_trace (p : Parameters) (hm : Monotone T) (ht : Measurable T)
    (hj : 4.6 < T ℓ-leftSignal T ℓ) :
    (∀ᵐ u ∂(shifted p T ℓ).restrict (Iio 0), 4.2 ≤ -u) ∧
      (shifted p T ℓ).real (Ici 0) = Geo.tail p ℓ := by
  let g := fun x => T x-T ℓ
  have hg : Measurable g := ht.sub measurable_const
  have h₁ (x : ℝ) (hx : x < ℓ) : g x ≤ -4.6 := by
    have hh : T x ≤ leftSignal T ℓ := le_csSup (hm.map_bddAbove bddAbove_Iio)
      (mem_image_of_mem T hx)
    unfold g
    linarith only [hh,hj]
  have h₂ (x : ℝ) (hx : ℓ ≤ x) : 0 ≤ g x := sub_nonneg.mpr (hm hx)
  have he : g ⁻¹' Ici 0 = Ici ℓ := by
    ext x
    exact ⟨fun hx => le_of_not_gt (fun he => by
      have hh : 0 ≤ g x := hx
      exact (not_le.mpr (show (-4.6:ℝ) < 0 by norm_num)) (hh.trans (h₁ x he))),h₂ x⟩
  constructor
  · have hs : ∀ᵐ x ∂p.source.map g, x ∈ Iic (-4.6) ∪ Ici 0 := by
      apply (ae_map_iff hg.aemeasurable (measurableSet_Iic.union measurableSet_Ici)).mpr
      filter_upwards with x
      exact (lt_or_ge x ℓ).imp (h₁ x) (h₂ x)
    filter_upwards [ae_restrict_of_ae hs,ae_restrict_mem measurableSet_Iio] with x hx hx'
    have hn : x ∉ Ici 0 := not_le.mpr (mem_Iio.mp hx')
    have hv : x ≤ -4.6 := hx.resolve_right hn
    linarith only [hv]
  change (p.source.map g).real (Ici 0) = p.source.real (Ioi ℓ)
  rw [measureReal_congr Ioi_ae_eq_Ici (μ:=p.source)]
  simp only [Measure.real,Measure.map_apply hg measurableSet_Ici,he]


/- From V14SlopeBound -/
theorem band_of_blend (hd : UpperRow D B m V H k)
    (hs : Strip ν (B/2) 0) (hv : (∫ x, x ∂ν) ≤ H)
    (h : Blend μ ν ρ ξ A j d) (ha : Real.exp (-k) ≤ A)
    (hm : j ≤ odds m*A) (hi : Integrable (fun x => x^2) μ)
    (hg : ∀ᵐ x ∂μ.restrict (Iio 0), 4.2 ≤ -x)
    (hu : ∀ᵐ x ∂ξ, x ≤ -4.6) (hr : ∀ᵐ x ∂ρ, 4.6 ≤ x)
    (hT : 0 < μ.real (Ici 0)) (hP : μ.real (Ici 0) ≤ (1+odds m)*A)
    (hR : R (post μ) 0 ≤ V) :
    BandBound (post ν) (post μ) B m H k := by
  have hw : 2*(B/2) = B := by ring
  have h₁ : Adjacent.Separated ρ ν 1 4.6 4 := by
    refine hs.right_gap (by norm_num) ?_
    filter_upwards [hr] with u hu'
    exact ⟨hu',by linarith only [hu',(row_limits hd).2.2.1]⟩
  have h₂ : Adjacent.Separated ξ ν (-1) 4.6 4 := by
    refine hs.left_gap (by norm_num) ?_
    filter_upwards [hu] with u hu'
    exact ⟨hu',by linarith only [hu']⟩
  have hv' : V ≤ 0.24 := by cases hd <;> norm_num
  have hm' : 0 ≤ odds m := div_nonneg (row_limits hd).2.2.2.1.le (sub_nonneg.mpr (row_limits hd).2.2.2.2.1.le)
  refine ⟨fun z => ?_,fun z hz => ?_,fun z => ?_,fun z hz => ?_,fun z c hc he => ?_⟩
  · simpa only [hw,sub_zero,neg_zero,mem_Icc] using hs.mean z
  · exact (hs.reverse (by simpa only [neg_zero] using hz)).trans hv
  · have h₃ : Real.exp (-(2*k)/2) ≤ A := by rw [show -(2*k)/2 = -k by ring];exact ha
    simpa only [hw] using hs.observation h₃ (h.major z).1
  · have h₃ : ∀ᵐ x ∂ξ, 4.2 ≤ -x := by
      filter_upwards [hu] with x hx
      linarith only [hx]
    simpa only [hw] using h.trace_upper hs hi hg h₃ hv hT (hR.trans hv') hm' hP h₁ hz
  exact h.ceiling hs h₁ h₂ hm hc (by simpa only [hw] using he)


/- From V14SlopeSix -/
theorem shifted_integrable (ht : T ∈ p.canonical) (ℓ : ℝ) :
    Integrable (fun x => x^2) (shifted p T ℓ) := by
  have hm : Measurable (fun x => T x - T ℓ) := ht.1.sig.sub measurable_const
  have hi := (memLp_two_iff_integrable_sq ht.1.sig.aestronglyMeasurable).mpr
    (signal_moment p.source_moment.1 ht.1).1
  have hs := hi.sub (memLp_const (T ℓ))
  apply (integrable_map_measure (by fun_prop) hm.aemeasurable).mpr
  exact (memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mp hs

theorem bound_actual (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hs : Step T (R (p.fit T)) a q b)
    (he : EqOn (inverseBranch (R (p.fit T)) a) (arc T a q) (Icc ℓ (a+q)))
    (h : Control p T a ℓ (a+q)) (hd : PriceData p T ℓ a q D B m V H k)
    (hj : 4.6 < T ℓ-leftSignal T ℓ) (ho : 4.6 < T (a+q)-leftSignal T (a+q)) :
    BandBound (post (relative p T ℓ (a+q))) (fun z => p.fit T (T ℓ+z)-T ℓ) B m H k := by
  have hx := h.domain.1.trans h.domain.2
  have hm : Monotone T := by
    intro u v huv
    rcases huv.eq_or_lt with rfl|hl
    · exact le_rfl
    exact ordered (by rw [hk];norm_num) hl ((Remote.canonical_policy ht).opt _)
      ((Remote.canonical_policy ht).opt _)
  have hr : p.source (Ioi (a+q)) ≠ 0 := by
    simpa only [compl_Iic] using (Saving.split_mass p (a+q)).2
  letI : IsProbabilityMeasure (shifted p T ℓ) :=
    (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI := relative_prob p ht.1.sig hx
  letI := onRegion_prob (ℓ:=ℓ) ht.1.sig hr
  letI := onRegion_prob (ℓ:=ℓ) ht.1.sig (Saving.split_mass p ℓ).1
  obtain ⟨hstrip,hmean⟩ := relative_data ht hs he h hd
  obtain ⟨hu,hv⟩ := shifted_support hm ht.1.sig p hj ho
  obtain ⟨hg,hT⟩ := shifted_trace p hm ht.1.sig hj
  have hw : 0 ≤ leftSignal T (a+q)-T ℓ := by
    obtain ⟨h₁,h₂⟩ := trace_span hs he h (left_mem_Icc.mpr hx.le)
    exact h₁.trans h₂
  have hm' : p.source.real (Ioi (a+q)) ≤ odds m*p.source.real (Ioc ℓ (a+q)) :=
    fraction_bound (by linarith only [h.domain.1]) (by linarith only [hs.advance.1])
      (row_limits hd.row).2.2.2.2.1 hd.ratio_bound
  have hf : (shifted p T ℓ).real (Ici 0) ≤ (1+odds m)*p.source.real (Ioc ℓ (a+q)) := by
    rw [hT,add_mul,one_mul]
    have hy := Geo.span p hx.le
    change p.source.real (Ioc ℓ (a+q)) = Geo.tail p ℓ-p.source.real (Ioi (a+q)) at hy
    linarith only [hm',hy]
  rw [←shifted_post p ht.1.sig]
  refine band_of_blend hd.row hstrip hmean.le (ordered_blend p ht.1.sig hx)
    hd.mass.le hm' (shifted_integrable ht ℓ) hg hu ?_ (hT.symm ▸ Geo.tpos p ℓ) hf ?_
  · filter_upwards [hv] with x hx'
    linarith only [hx',hw]
  rw [shifted_risk p ht.1.sig]
  exact hd.risk.le


/-- An actual later arc.  The one curvature premise is local and one-sided.
    Both jumps and both closed endpoints are retained. -/
theorem complete_step (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (hp : p.σ=5)
    (hl : 6.45 ≤ ℓ) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a)
    (he : Preceded T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hL : LowBound (p.fit T) (arc T a q) ℓ (a+q)) :
    BranchResult p (p.fit T) (inverseBranch (R (p.fit T)) a) ℓ (a+q) ∧
    4.6 < T (a+q)-leftSignal T (a+q) ∧ 4.6 < b-a ∧
    Preceded T (R (p.fit T)) (a+q) b := by
  obtain ⟨heq,hc⟩ := later_complete ht hk hp hi hs.reached hl hL
  have hj := later_jump ht hk hp hi hs.reached hl hL hs.advance.1.le hs.incoming.jump hs.nextRisk.le
  refine ⟨(hc.complete_iff ht).mpr ?_,hj,advance_jump hs hj,preceded_next hi hs hj⟩
  obtain ⟨D,B,m,V,H,k,hd⟩ := six_rows hp hl ha hi he hs heq hc
  have hv := bound_actual ht hk hs heq hc hd he.gap.1 hj
  let μ := p.source.map T
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hμ : Integrable (fun v => v^2) μ := (signal_moment p.source_moment.1 ht.1).2.1
  letI := relative_prob p ht.1.sig (hc.domain.1.trans hc.domain.2)
  have hclose := (relative_data ht hs heq hc hd).1
  have hw : 2*(B/2) ≤ 0.5 := by linarith only [(row_limits hd.row).2.2.1]
  have hdv : deriv (R (p.fit T)) (T ℓ) = -0.08*(T ℓ-ℓ) := by
    have ho := (Remote.canonical_policy ht).opt ℓ
    rw [hk] at ho
    linarith only [Wits.stationary ho ((actual ht).diff (T ℓ)).hasDerivAt]
  intro x hx
  let y := inverseBranch (R (p.fit T)) a x
  have hh := trace_span hs heq hc hx
  have hx' : y-T ℓ ∈ Icc 0 B := ⟨hh.1,hh.2.trans hd.width⟩
  obtain ⟨η,β,hη,hβ,hz⟩ := six_integrals_paid _ _ hd.row hx' hv
  have hθ : y-T ℓ ∈ Icc 0 (2*(B/2)) := by simpa only [show 2*(B/2)=B by ring] using hx'
  have hu := hclose.upper hw hθ (post_cont μ) (Real.sqrt_nonneg _) (post_growth hμ)
    (post_mono μ) hη hβ hdv hd.risk.le
  rw [show T ℓ+(y-T ℓ) = y by ring] at hu
  refine lt_of_le_of_lt hu (lt_of_le_of_lt ?_ hz)
  exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd.shift
    (show 0 ≤ 0.08*η by positivity))) le_rfl) le_rfl

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified

end
end
-- Lower fees
section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified
open Parameters Transfer Central Local Local.Low V11.Swap
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false
variable {p : Parameters} {T h : ℝ → ℝ} {x z u l r s d m A B : ℝ}

/-- Lower tangent to (z*d-2)^2 in the second kernel.  It is affine in
    the noise and concave in the receiver displacement. -/
def tangentValue (m z d : ℝ) := 2*m*(z*d-2)-m^2-d^2-2

theorem endpoint_noise (hz : z ∈ Icc l r)
    (hl : A ≤ tangentValue m l d) (hr : A ≤ tangentValue m r d) :
    A ≤ tangentValue m z d := by
  unfold tangentValue at *
  rcases le_total 0 (m*d) with hp|hp
  · linarith only [hl,mul_le_mul_of_nonneg_right hz.1 hp]
  linarith only [hr,mul_le_mul_of_nonpos_right hz.2 hp]

theorem endpoint_value (hd : d ∈ Icc l r)
    (hl : A ≤ tangentValue m z l) (hr : A ≤ tangentValue m z r) :
    A ≤ tangentValue m z d := by
  unfold tangentValue at *
  rcases le_total (d+l) (2*m*z) with hp|hp
  · linarith only [hl,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hd.1)]
  have hp' : 2*m*z ≤ d+r := by linarith only [hd.1,hd.2,hp]
  linarith only [hr,mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hd.2)]

theorem tangent_le (h : ℝ → ℝ) (m x z : ℝ) :
    tangentValue m z (h (x+z)-x) ≤ Central.second h x (x+z) := by
  unfold Central.second tangentValue
  linarith only [sq_nonneg (z*(h (x+z)-x)-2-m)]

/-- No derivative or interior value of the receiver is needed in a leaf. -/
inductive Samples (h : ℝ → ℝ) (x : ℝ) : ℝ → ℝ → ℝ → Prop
| box {l r lo hi m c s : ℝ}
    (low : lo ≤ h (x+l)-x) (high : h (x+r)-x ≤ hi)
    (ll : c ≤ tangentValue m l lo) (rl : c ≤ tangentValue m r lo)
    (lh : c ≤ tangentValue m l hi) (rh : c ≤ tangentValue m r hi)
    (mass : s ≤ noise.real (Ioc l r)*c) : Samples h x l r s
| add {l a r u v w : ℝ} (hl : l ≤ a) (hr : a ≤ r)
    (left : Samples h x l a u) (right : Samples h x a r v)
    (sum : w ≤ u+v) : Samples h x l r w

theorem Samples.sound (q : Samples h x l r s) (hm : Monotone h)
    (hi : Integrable (fun z => Central.second h x (x+z)) noise) :
    s ≤ (∫ z in Ioc l r, Central.second h x (x+z) ∂noise) := by
  induction q with
  | @box l r lo hi' m c s low high ll rl lh rh mass =>
    have hb (z : ℝ) (hz : z ∈ Ioc l r) : c ≤ Central.second h x (x+z) := by
      have hd : h (x+z)-x ∈ Icc lo hi' :=
        ⟨low.trans (sub_le_sub_right (hm (add_le_add le_rfl hz.1.le)) x),
          (sub_le_sub_right (hm (add_le_add le_rfl hz.2)) x).trans high⟩
      have hc := Ioc_subset_Icc_self hz
      exact (endpoint_value hd (endpoint_noise hc ll rl) (endpoint_noise hc lh rh)).trans
        (tangent_le h m x z)
    have hv := setIntegral_mono_on (integrable_const c) hi.integrableOn measurableSet_Ioc hb
    rw [setIntegral_const,smul_eq_mul] at hv
    exact mass.trans hv
  | @add l a r u v w hl hr _ _ hs h₁ h₂ =>
    rw [← Ioc_union_Ioc_eq_Ioc hl hr,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc hi.integrableOn hi.integrableOn]
    exact hs.trans (add_le_add h₁ h₂)

theorem remote_second (h : ℝ → ℝ) (x : ℝ) (hz : 10 ≤ |z|) :
    0 ≤ Central.second h x (x+z) + V11.Swap.high 9.5 z := by
  have h₀ : (100:ℝ) ≤ z^2 := by
    have hh := pow_le_pow_left₀ (show (0:ℝ) ≤ 10 by norm_num) hz 2
    rw [sq_abs] at hh
    norm_num at hh
    exact hh
  have h₁ : (3:ℝ) ≤ V11.Swap.high 9.5 z := by
    rw [V11.Swap.high,indicator_of_mem (show z ∈ outside 9.5 from by
      change 9.5 < |z|
      linarith only [hz])]
    linarith only [h₀,sq_nonneg (z^2-1)]
  have h₂ : -3 ≤ Central.second h x (x+z) := by
    apply le_of_mul_le_mul_left _ (show 0 < z^2-1 by linarith only [h₀])
    unfold Central.second
    linarith only [sq_nonneg ((z^2-1)*(x-h (x+z))+2*z),h₀]
  linarith only [h₁,h₂]

def SampleTest (h : ℝ → ℝ) (x : ℝ) :=
  ∃ s, Samples h x (-10) 10 s ∧ 2*(23959/26025:ℝ)+10^(-15:ℤ) ≤ s

theorem SampleTest.sound (q : SampleTest h x) (hm : Monotone h)
    (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ z, |h z| ≤ 2*|z|+B) :
    23959/26025 < deriv (deriv (R h)) x/2 := by
  obtain ⟨s,hs,hbound⟩ := q
  obtain ⟨hi,he⟩ := avg_second hc hb hg x
  have hu := hs.sound hm hi
  rw [← integral_indicator measurableSet_Ioc] at hu
  have hv : s ≤ ∫ z, Central.second h x (x+z) + V11.Swap.high 9.5 z ∂noise := by
    apply hu.trans
    refine integral_mono (hi.indicator measurableSet_Ioc) (hi.add (high_int _)) ?_
    intro z
    by_cases hz : z ∈ Ioc (-10:ℝ) 10
    · rw [indicator_of_mem hz]
      exact le_add_of_nonneg_right (high_nn _ _)
    rw [indicator_of_notMem hz]
    apply remote_second
    by_contra! ha
    exact hz ⟨(abs_lt.mp ha).1,(abs_lt.mp ha).2.le⟩
  rw [integral_add hi (high_int _),he] at hv
  linarith only [hv,hbound,fourth_small]

theorem SampleTest.actual (ht : T ∈ p.canonical) (q : SampleTest (p.fit T) x) :
    23959/26025 < deriv (deriv (R (p.fit T))) x/2 := by
  let μ := p.source.map T
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hi : Integrable (fun v => v^2) μ := (signal_moment p.source_moment.1 ht.1).2.1
  exact q.sound (post_mono μ) (post_cont μ) (Real.sqrt_nonneg _) (post_growth hi)

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified
end
end
-- cpwork/stable/late/V14StableLater.lean 1746e97104dfeab2b685349a67a13ba75ba3187ddedcb9d436d878dabcc1e20d
section

/-! E.16 at the closed incoming and outgoing traces. In the public
LaterOnly predicate neither the previous jump nor membership in the
advance witness is assumed. Recover that information from Passage. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.LateCheck
open Parameters Reference Transfer Central Local Local.Low Trace Gain
open Packet PacketEstimate Saving.Near Adjacent Adjacent.OneSided MatrixProof
open Geo.OuterTrial.FineGate Adjacent.OneSided.LaterVerified
set_option maxHeartbeats 5500000
set_option maxRecDepth 26000
set_option autoImplicit false
set_option Elab.async false
variable {T : ℝ → ℝ} {a b c x y r s l q t z : ℝ}

theorem incoming_le (ht : T ∈ classical.canonical)
    (h : IncomingData T (R (classical.fit T)) r a)
    (j : IncomingData T (R (classical.fit T)) l a) : l ≤ r := by
  by_contra! hr
  have hl : l ∈ jumps T := by
    change leftSignal T l < T l
    linarith only [j.jump]
  obtain ⟨_,hp⟩ := h.profile
  obtain ⟨u,v,huv,hu,hv⟩ := positioned_tie ht hl
  have hside := (hp.2.2.2.2.2.2.1 l ⟨hr,by linarith only [(limits a).1,j.length.1]⟩).2
  have eu := (physical_branch ht (hside _ hu) hu).1
  have ev := (physical_branch ht (hside _ hv) hv).1
  exact huv.ne (eu.symm.trans ev)

theorem same_incoming (ht : T ∈ classical.canonical)
    (h : IncomingData T (R (classical.fit T)) r a)
    (j : IncomingData T (R (classical.fit T)) l a) : r = l :=
  le_antisymm (incoming_le ht j h) (incoming_le ht h j)

theorem same_outgoing (h : Step T (R (classical.fit T)) a q b)
    (j : Step T (R (classical.fit T)) a s c) : q = s := by
  have he := Geo.next_unique h.next j.next
  subst c
  have hx : a+q ∈ Icc a b := ⟨by linarith only [h.advance.1],
    by linarith only [(limits b).1,h.incoming.length.1]⟩
  exact add_left_cancel ((j.unique _ hx).mp ((h.unique _ hx).mpr rfl))

/-- A center with incoming data might still be the first exterior
center, since the numerical cutoff and the first-center range overlap. -/
theorem first_id (ht : T ∈ classical.canonical)
    (hw : |x| ≤ 4) (hj : Junction (R (classical.fit T)) x a l)
    (he : Geo.Exterior (R (classical.fit T)) T a b r)
    (hsep : PacketEstimate.Separated (R (classical.fit T)) x a l)
    (hl : 6.45 ≤ t) (hi : IncomingData T (R (classical.fit T)) t a) :
    t=l ∧ Preceded T (R (classical.fit T)) t a ∧
    inverseBranch (R (classical.fit T)) a t = T t := by
  have hk : classical.k^2=0.04 := by norm_num [classical]
  have htie : t ∈ jumps T := by
    change leftSignal T t < T t
    linarith only [hi.jump]
  have hl' : t = l := (hj.unique t ⟨by linarith only [hl,(abs_le.mp hw).2],
    by linarith only [hi.length.1,(limits a).1]⟩).mp (positioned_tie ht htie)
  subst t
  obtain ⟨u,hu,v,hv,huv,hall⟩ := hj.count
  have h₀ := (physical_branch ht hu ((hall u).mpr (Or.inl rfl))).1
  have h₁ := (physical_branch ht hv ((hall v).mpr (Or.inr rfl))).1
  have hlft := V13.Expansion.left_opt ht l
  have hrt := (Remote.canonical_policy ht).opt l
  rw [hk] at hlft hrt
  have hv' : leftSignal T l = u ∧ T l = v := by
    rcases (hall _).mp hlft with h|h <;> rcases (hall _).mp hrt with h'|h' <;>
      first | exact ⟨h,h'⟩ | linarith only [huv,h,h',hi.jump]
  refine ⟨rfl,Or.inl ⟨by linarith only [he.start.2],?_,?_⟩,h₁.trans hv'.2.symm⟩
  · linarith only [hsep.1,h₀,h₁,hv'.1,hv'.2]
  linarith only [hi.offset.1,hj.right.2]

theorem recovered_origin (ht : T ∈ classical.canonical) (h : Passage classical T)
    (hc : CarryLow classical T) (hl : 6.45 ≤ t) (hz : z ≤ 41)
    (hi : IncomingData T (R (classical.fit T)) t z) :
    Preceded T (R (classical.fit T)) t z := by
  obtain ⟨x,a,b,l,r,hw,hj,hr,_,hs,hen,hb,h₀,⟨_,_,_,H,hv⟩,_⟩ := h
  have ha := hj.pair.2.2.2 _ hi.center (show x < z by linarith only [hi.first,(abs_le.mp hw).2])
  rcases ha.eq_or_lt with he|he
  · subst z
    exact (first_id ht hw hj hr hs hl hi).2.1
  have hk : classical.k^2=0.04 := by norm_num [classical]
  obtain ⟨u,_,_,_,h₁,h₂,_⟩ := carry_state ht hk rfl hc H h₀
    (by linarith only [hr.start.1,hen.1.1]) (Or.inl ⟨hb.2,hen.2.2.1,hen.2.1.2⟩)
    hi.center (hr.incoming.next.2.2.2 _ hi.center he) (hz.trans_lt hv) hz
  exact same_incoming ht h₁ hi ▸ h₂

theorem high_of_low (ht : T ∈ classical.canonical)
    (hl : 6.45 ≤ t) (ha : a ≤ 41) (hi : IncomingData T (R (classical.fit T)) t a)
    (he : Preceded T (R (classical.fit T)) t a)
    (hs : Step T (R (classical.fit T)) a q b)
    (hL : LowBound (classical.fit T) (arc T a q) t (a+q)) :
    HighBound (classical.fit T) (arc T a q) t (a+q) := by
  have hk : classical.k^2=0.04 := by norm_num [classical]
  obtain ⟨heq,hc⟩ := later_complete ht hk rfl hi hs.reached hl hL
  have hb := (complete_step ht hk rfl hl ha hi he hs hL).1
  intro u hu
  rw [←heq hu]
  exact (hc.complete_iff ht).mp hb u hu

theorem later_iff_critical (ht : T ∈ classical.canonical) (h : Passage classical T) :
    LaterOnly classical T ↔ CriticalLow classical T := by
  have hk : classical.k^2=0.04 := by norm_num [classical]
  rw [←carry_iff ht hk]
  constructor
  · intro hh t a q b hl ha hi _ hs
    exact (hh hl ha hi hs).1
  intro hc t a q b hl ha hi hs
  have he := recovered_origin ht h hc hl ha hi
  have hL := hc hl ha hi he hs
  exact ⟨hL,high_of_low ht hl ha hi he hs hL⟩

/-- Alternative direct entry for the bootstrap rows in the paper.
Only the six lower updates and the initial outward cutoff are used here.
The upper estimates are supplied by the six verified outgoing rows. -/
theorem later_of_iteration (ht : T ∈ classical.canonical) (h : Passage classical T)
    (hc : ∀ {l a q b}, 6.45 ≤ l → a ≤ 41 →
      IncomingData T (R (classical.fit T)) l a →
      Preceded T (R (classical.fit T)) l a → Step T (R (classical.fit T)) a q b →
      LowerTests (centeredArc T a q) (centeredGrad (classical.fit T) a)
        (boundSlope a) (a-l) q) : LaterOnly classical T := by
  have hk : classical.k^2=0.04 := by norm_num [classical]
  apply (later_iff_critical ht h).mpr
  apply (carry_iff ht hk).mp
  intro l a q b hl ha hi he hs
  exact OneSided.actual_curvature ht hk hi hs.reached (hc hl ha hi he hs)

end Wits.Gaussian.V14.Inward.Reach.Joint.LateCheck
end
end
