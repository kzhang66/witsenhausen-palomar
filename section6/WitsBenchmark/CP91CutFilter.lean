/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP89CutSigned
public import WitsBenchmark.CP90CutSource
public import Wits.BoxTail
public import WitsBenchmark.PracODE
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

-- V14AdjacentExterior.lean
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



def exterior (ρ : Measure ℝ) (m a z : ℝ) := m/a*∫ v, |v| *exp (v*z-v^2/2) ∂ρ
def zeroth (ρ : Measure ℝ) (m a z : ℝ) := m/a*ratioF ρ z

theorem F_int (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (z : ℝ) :
    Integrable (fun v => exp (v*z-v^2/2)) ρ := by
  simp_rw [likelihood_split z]
  exact (Zint _ _).mul_const _

theorem D_int (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (z : ℝ) :
    Integrable (fun v => v*exp (v*z-v^2/2)) ρ := by
  simp_rw [likelihood_split z,← mul_assoc]
  exact (Mint _ _).mul_const _

theorem exterior_int (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (z : ℝ) :
    Integrable (fun v => |v| *exp (v*z-v^2/2)) ρ := by
  simpa only [abs_mul,abs_of_pos (Real.exp_pos _)] using (D_int ρ z).abs

omit [IsProbabilityMeasure ρ] in
theorem exterior_positive (ρ : Measure ℝ) (hm : 0 ≤ m) (ha : 0 < a) (z : ℝ) :
    0 ≤ exterior ρ m a z :=
  mul_nonneg (div_nonneg hm ha.le)
    (integral_nonneg (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le))

omit [IsProbabilityMeasure ρ] in
theorem exterior_signed (he : |e|=1) (hg : ∀ᵐ v ∂ρ, 4.2 ≤ e*v) (m a z : ℝ) :
    exterior ρ m a z = m/a*(e*ratioD ρ z) := by
  rw [exterior,ratioD]
  apply congrArg (fun t => m/a*t)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hg] with v hv
  rw [← mul_assoc,← abs_of_nonneg (show 0 ≤ e*v by linarith only [hv]),abs_mul,he,one_mul]

theorem zeroth_upper (hm : 0 ≤ m) (ha : 0 < a) (hg : ∀ᵐ v ∂ρ, 4.2 ≤ |v|) (z : ℝ) :
    4.2*zeroth ρ m a z ≤ exterior ρ m a z := by
  rw [zeroth,exterior,mul_left_comm,ratioF,← integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hm ha.le)
  apply integral_mono_ae ((F_int ρ z).const_mul _) (exterior_int _ _)
  filter_upwards [hg] with v hv using mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le

theorem exterior_transport (hm : 0 ≤ m) (ha : 0 < a) (he : |e|=1)
    (hg : ∀ᵐ v ∂ρ, 4.2 ≤ e*v) (hz : e*z ≤ e*y) :
    exterior ρ m a z ≤ exp (4.2*(e*z-e*y))*exterior ρ m a y := by
  rw [exterior,exterior,mul_left_comm _ (m/a)]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hm ha.le)
  rw [← integral_const_mul]
  apply integral_mono_ae (exterior_int _ _) ((exterior_int _ _).const_mul _)
  filter_upwards [hg] with v hv
  change |v| * exp (v*z-v^2/2) ≤ exp _ * (|v| * exp _)
  rw [mul_left_comm _ |v|,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonpos_right hv (sub_nonpos.mpr hz)
  have he' : e^2 = 1 := by rw [← sq_abs,he,one_pow]
  rw [show e*v*(e*z-e*y)=e^2*(v*z-v*y) by ring,he',one_mul] at hh
  linarith only [hh]

theorem D_post (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (z : ℝ) :
    ratioD ρ z=post ρ z * ratioF ρ z := by
  rw [← logarithmic,(F_deriv ρ z).deriv,div_mul_cancel₀ _ (F_positive ρ z).ne']

theorem Blend.split_lik (h : Blend μ ν ρ ξ a m n)
    (hr : ∀ᵐ v ∂ρ, 4.2 ≤ v) (hl : ∀ᵐ v ∂ξ, 4.2 ≤ -v) (z : ℝ) :
    ratioF μ z/a = ratioF ν z + zeroth ρ m a z + zeroth ξ n a z ∧
    post μ z*(ratioF μ z/a)=post ν z*ratioF ν z + exterior ρ m a z - exterior ξ n a z := by
  have hm : ratioF μ z = a*ratioF ν z + m*ratioF ρ z + n*ratioF ξ z :=
    h.split (F_int _ z) (F_int _ z) (F_int _ z)
  have hd : ratioD μ z = a*ratioD ν z + m*ratioD ρ z + n*ratioD ξ z :=
    h.split (D_int _ z) (D_int _ z) (D_int _ z)
  constructor
  · rw [hm,zeroth,zeroth]
    field_simp [h.mass.ne']
  rw [← mul_div_assoc,← D_post,← D_post,hd,
    exterior_signed (e:=1) (by norm_num) (by simpa using hr),
    exterior_signed (e:=-1) (by norm_num) (by simpa using hl)]
  field_simp [h.mass.ne']
  ring
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentPressure.lean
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

theorem tail_165 :
    0.049 < noise.real (Ici 1.65) ∧ 0.049 < noise.real (Iic (-1.65)) := by
  have hh : (49000000000000:ℤ) < TableBound.leftQ 165000 := by decide +kernel
  have hb : (49000000000000:ℝ) < (TableBound.leftQ 165000 : ℝ) := by exact_mod_cast hh
  have hn := hb.trans_le (TableBound.Q_right 165000).1
  rw [show TableBound.point 165000=1.65 by norm_num [TableBound.point,TableBound.unit],
    show (TableBound.P:ℝ)=1000000000000000 by norm_num [TableBound.P,TableBound.prec]] at hn
  have hm : noise.map (fun x => -x) = noise := Remote.reflect_map _
  have he : noise.real (Iic (-1.65)) = TableBound.Q 1.65 := by
    conv_lhs => rw [← hm]
    rw [Measure.real,Measure.map_apply (by fun_prop) measurableSet_Iic,
      show (fun x : ℝ => -x) ⁻¹' Iic (-1.65) = Ici 1.65 by ext;simp]
    rfl
  change 0.049 < TableBound.Q 1.65 ∧ _
  rw [he]
  constructor <;> linarith only [hn]

theorem observation_165 (hh : ∀ x, |post μ x| ≤ 2*|x|+11) (hr : R (post μ) 0 ≤ 0.30)
    (hx : |x| ≤ 1.65) : |post μ x| < 2.48 := by
  have hi := R_integrable (post_cont μ) (by norm_num : (0:ℝ) ≤ 11) hh 0
  have key (S : Set ℝ) (hs : MeasurableSet S) (hp : 0.049 < noise.real S)
      (h : ∀ z ∈ S, 2.48^2 ≤ (post μ z)^2) : False := by
    have he := setIntegral_le_integral (s:=S) hi (.of_forall fun _ => sq_nonneg _)
    have ht : (∫ _ in S, (2.48:ℝ)^2 ∂noise) ≤ R (post μ) 0 := by
      refine le_trans (setIntegral_mono_on (integrable_const _) hi.integrableOn hs ?_) he
      intro z hz
      simpa using h z hz
    rw [setIntegral_const,smul_eq_mul] at ht
    linarith only [ht,hr,hp]
  apply abs_lt.mpr
  constructor
  · by_contra! he
    apply key _ measurableSet_Iic tail_165.2
    intro z hz
    have hl := post_mono μ (le_trans (show z ≤ -1.65 from hz) (abs_le.mp hx).1)
    nlinarith
  by_contra! he
  apply key _ measurableSet_Ici tail_165.1
  intro z hz
  have hl := post_mono μ (le_trans (abs_le.mp hx).2 (show 1.65 ≤ z from hz))
  nlinarith

theorem exp_693 : exp (-4.2*1.65) ≤ 0.001 := by
  rw [show (-4.2:ℝ)*1.65= -6.93 by ring,Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
    (show 2.718 ≤ exp 1 by linarith [Real.exp_one_gt_d9]) 7
  rw [← Real.exp_nat_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show (0:ℝ) ≤ 0.93 by norm_num)
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (show 0.93 ≤ exp (-0.07) by
    linarith [Real.add_one_le_exp (-0.07)]) (Real.exp_pos _).le)
  rw [← Real.exp_add] at h₃
  norm_num at h₃
  linarith only [h₃]

theorem reflected_decay : exp (-8.4*1.65) ≤ 0.000001 := by
  rw [show (-8.4:ℝ)*1.65 = -4.2*1.65+ -4.2*1.65 by ring,Real.exp_add]
  exact (mul_le_mul exp_693 exp_693 (Real.exp_pos _).le (by norm_num)).trans_eq (by norm_num)
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentMotion.lean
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



theorem near_A (hz : |z| ≤ 1.65) : capA |z| ≤ 1.08 := by
  have hu := (Real.exp_le_exp.mpr (by linarith : 0.5*|z| ≤ 1)).trans Real.exp_one_lt_d9.le
  unfold capA
  norm_num
  linarith [abs_nonneg z]

theorem magnitude (h : Narrow ν 0.0102) (z : ℝ) : |post ν z| ≤ 0.5 :=
  abs_le.mpr ⟨(h.strip.mean z).1,by linarith only [(h.strip.mean z).2]⟩

theorem exterior_cost (hh : H ≤ 2.48) (h₀ : -0.5 ≤ t) (hF : 0 < F)
    (hU : F ≤ U) (hZ : 0 ≤ W)
    (hn : W=F+s+r) (hm : H*W=t*F+x-y)
    (hs : 4.2*s ≤ x) (hr : 4.2*r ≤ y) :
    (1-2.48/4.2)*x ≤ (2.48+0.5)*U+(1+2.48/4.2)*y := by
  norm_num
  linarith only [mul_le_mul_of_nonneg_right hh hZ,mul_le_mul_of_nonneg_right h₀ hF.le,hU,hn,hm,hs,hr]

theorem Blend.balance (h : Blend μ ν ρ ξ a m n) (hν : Narrow ν 0.0102)
    (hr : ∀ᵐ v ∂ρ, 4.2 ≤ v) (hl : ∀ᵐ v ∂ξ, 4.2 ≤ -v)
    (ha : exp (-40) ≤ a) (ht : R (post μ) 0 ≤ 0.30)
    (hz : |z| ≤ 1.65) :
    (1-2.48/4.2)*exterior ρ m a z ≤
      (2.48+0.5)*capA |z|+(1+2.48/4.2)*exterior ξ n a z ∧
    (1-2.48/4.2)*exterior ξ n a z ≤
      (2.48+0.5)*capA |z|+(1+2.48/4.2)*exterior ρ m a z := by
  have hh := abs_lt.mp (observation_165 (fun x => hν.global ha (h.major x).1) ht hz)
  have h₀ := abs_le.mp (magnitude hν z)
  have hp := (div_pos (F_positive μ z) h.mass).le
  have hs := zeroth_upper h.pos h.mass (ρ:=ρ)
    (by filter_upwards [hr] with v hv using hv.trans (le_abs_self v)) z
  have hn := zeroth_upper h.neg h.mass (ρ:=ξ)
    (by filter_upwards [hl] with v hv using hv.trans (neg_le_abs v)) z
  obtain ⟨hf,hm⟩ := h.split_lik hr hl z
  refine ⟨exterior_cost hh.2.le h₀.1 (F_positive _ _) (hν.upper z) hp hf hm hs hn,?_⟩
  exact exterior_cost (H:= -post μ z) (t:= -post ν z)
    (by linarith only [hh.1]) (by linarith only [h₀.2]) (F_positive _ _) (hν.upper z) hp
    (by linarith only [hf]) (by linarith only [hm]) hn hs

theorem exterior_caps (h : (1-2.48/4.2)*x ≤
      (2.48+0.5)*U+(1+2.48/4.2)*(exp (-8.4*1.65)*y))
    (j : (1-2.48/4.2)*y ≤
      (2.48+0.5)*U+(1+2.48/4.2)*(exp (-8.4*1.65)*x))
    (hu : U ≤ 1.08) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ≤ 8 ∧ y ≤ 8 := by
  have h1 := mul_le_mul_of_nonneg_right reflected_decay hx
  have h2 := mul_le_mul_of_nonneg_right reflected_decay hy
  norm_num at h j
  constructor <;> linarith only [h,j,h1,h2,hu]

theorem Blend.exterior_caps (h : Blend μ ν ρ ξ a m n) (hν : Narrow ν 0.0102)
    (hr : ∀ᵐ v ∂ρ, 4.2 ≤ v) (hl : ∀ᵐ v ∂ξ, 4.2 ≤ -v)
    (ha : exp (-40) ≤ a) (ht : R (post μ) 0 ≤ 0.30) :
    exterior ρ m a 1.65 ≤ 8 ∧ exterior ξ n a (-1.65) ≤ 8 := by
  have h1 := (h.balance hν hr hl ha ht (z:=1.65) (by norm_num [abs_le])).1
  have h2 := (h.balance hν hr hl ha ht (z:=-1.65) (by norm_num [abs_le])).2
  rw [abs_neg] at h2
  have h3 := exterior_transport (ρ:=ξ) (e:= -1) (z:=1.65) (y:=-1.65)
    h.neg h.mass (by norm_num) (by simpa using hl) (by norm_num)
  have h4 := exterior_transport (ρ:=ρ) (e:= 1) (z:=-1.65) (y:=1.65)
    h.pos h.mass (by norm_num) (by simpa using hr) (by norm_num)
  rw [show (4.2:ℝ)*(-1*1.65- -1* -1.65) = -8.4*1.65 by ring] at h3
  rw [show (4.2:ℝ)*(1* -1.65-1*1.65) = -8.4*1.65 by ring] at h4
  exact Adjacent.exterior_caps
    (h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 (by norm_num))))
    (h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by norm_num))))
    (near_A (by norm_num [abs_le])) (exterior_positive _ h.pos h.mass _) (exterior_positive _ h.neg h.mass _)

theorem Blend.transport (h : Blend μ ν ρ ξ a m n) (hν : Narrow ν 0.0102)
    (hr : ∀ᵐ v ∂ρ, 4.2 ≤ v) (hl : ∀ᵐ v ∂ξ, 4.2 ≤ -v)
    (ha : exp (-40) ≤ a) (ht : R (post μ) 0 ≤ 0.30) :
    (∀ z ≤ 1.65, exterior ρ m a z ≤ 8*exp (4.2*(z-1.65))) ∧
    (∀ z ≥ -1.65, exterior ξ n a z ≤ 8*exp (-4.2*(z+1.65))) := by
  obtain ⟨hr',hl'⟩ := h.exterior_caps hν hr hl ha ht
  constructor
  · intro z hz
    have he := exterior_transport (ρ:=ρ) (e:= 1) (z:=z) (y:=1.65)
      h.pos h.mass (by norm_num) (by simpa using hr) (by simpa using hz)
    rw [one_mul,one_mul] at he
    exact he.trans ((mul_le_mul_of_nonneg_left hr' (Real.exp_pos _).le).trans_eq (mul_comm _ _))
  intro z hz
  have he := exterior_transport (ρ:=ξ) (e:= -1) (z:=z) (y:= -1.65)
    h.neg h.mass (by norm_num) (by simpa using hl) (by linarith)
  rw [show (4.2:ℝ)*(-1*z- -1* -1.65) = -4.2*(z+1.65) by ring] at he
  exact he.trans ((mul_le_mul_of_nonneg_left hl' (Real.exp_pos _).le).trans_eq (mul_comm _ _))
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentPair.lean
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



def odds (r ℓ z : ℝ) := r*exp (ℓ*(z-ℓ/2))
def share (r F G : ℝ) := r*G/(F+r*G)
def mix (t x y : ℝ) := (1-t)*x+t*y
def doubleP (ν τ : Measure ℝ) (r ℓ z : ℝ) :=
  share (odds r ℓ z) (ratioF ν z) (ratioF τ (z-ℓ))
def doubleH (ν τ : Measure ℝ) (r ℓ z : ℝ) :=
  mix (doubleP ν τ r ℓ z) (post ν z) (ℓ + post τ (z-ℓ))

theorem odds_nn (hr : 0 ≤ r) (ℓ z : ℝ) : 0 ≤ odds r ℓ z := mul_nonneg hr (Real.exp_pos _).le

theorem share_in (hr : 0 ≤ r) (hF : 0 < F) (hG : 0 < G) :
    0 ≤ share r F G ∧ share r F G < 1 := by
  unfold share
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith only [hF])⟩

theorem share_odds (hr : 0 ≤ r) (hF : 0 < F) (hG : 0 < G) :
    share r F G / (1-share r F G) = r*G/F := by
  have hi := share_in hr hF hG
  rw [div_eq_iff (by linarith only [hi.2] : 1-share r F G ≠ 0)]
  unfold share
  field_simp; ring

theorem share_mono (hF : 0 < F) (hG : 0 < G) (hr : 0 ≤ r) (hs : r ≤ s) :
    share r F G ≤ share s F G := by
  have hp := hr.trans hs
  rw [share,share,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hs) (mul_pos hF hG).le]

theorem mix_bounds (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : a ≤ x) (hb : x ≤ b)
    (hc : a ≤ y) (hd : y ≤ b) : a ≤ mix t x y ∧ mix t x y ≤ b := by
  have hh := sub_nonneg.mpr ht'
  unfold mix
  constructor <;> linarith only [mul_le_mul_of_nonneg_left ha hh,mul_le_mul_of_nonneg_left hb hh,
    mul_le_mul_of_nonneg_left hc ht,mul_le_mul_of_nonneg_left hd ht]

theorem mix_exact (hr : 0 ≤ r) (hF : 0 < F) (hG : 0 < G) (x y : ℝ) :
    mix (share r F G) x y * (F+r*G)=x*F+r*y*G := by
  rw [mix,share]
  field_simp
  ring

theorem doubleP_in (ν τ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    (hr : 0 ≤ r) (ℓ z : ℝ) :
    0 ≤ doubleP ν τ r ℓ z ∧ doubleP ν τ r ℓ z < 1 :=
  share_in (odds_nn hr _ _) (F_positive _ _) (F_positive _ _)

theorem doubleP_odds (ν τ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    (hr : 0 ≤ r) (ℓ z : ℝ) :
    doubleP ν τ r ℓ z/(1-doubleP ν τ r ℓ z) =
      r*exp (ℓ*(z-ℓ/2))*ratioF τ (z-ℓ)/ratioF ν z :=
  share_odds (odds_nn hr _ _) (F_positive _ _) (F_positive _ _)

theorem doubleH_mono (hr : 0 ≤ r) (hs : r ≤ s)
    (hsep : post ν z ≤ ℓ+post τ (z-ℓ)) : doubleH ν τ r ℓ z ≤ doubleH ν τ s ℓ z := by
  have hp : doubleP ν τ r ℓ z ≤ doubleP ν τ s ℓ z := share_mono (F_positive _ _)
    (F_positive _ _) (odds_nn hr _ _) (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le)
  unfold doubleH mix
  linarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hsep)]

theorem doubleH_exact (ν τ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    (hr : 0 ≤ r) (ℓ z : ℝ) :
    doubleH ν τ r ℓ z*(ratioF ν z+odds r ℓ z*ratioF τ (z-ℓ)) =
      post ν z*ratioF ν z+odds r ℓ z*(ℓ+post τ (z-ℓ))*ratioF τ (z-ℓ) :=
  mix_exact (odds_nn hr _ _) (F_positive _ _) (F_positive _ _) _ _
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentSandwich.lean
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

def cab (ℓ : ℝ) := 1+(ℓ+0.5)/4.2

theorem cab_pos (hl : 0 ≤ ℓ) : 0 ≤ cab ℓ := by
  unfold cab
  positivity

theorem side_edge (hl : 0 ≤ ℓ) (ht : t ∈ Icc (-0.5) (ℓ+0.5)) (hr : 0 ≤ r)
    (hx : 4.2*r ≤ x) : 0 ≤ t*r+x ∧ t*r+x ≤ cab ℓ*x := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_right ht.1 hr,hx,hr]
  rw [cab,add_mul,one_mul,add_comm x,add_le_add_iff_right,div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right ht.2 hr,mul_le_mul_of_nonneg_left hx
    (show 0 ≤ ℓ+0.5 by linarith)]

theorem discarded (hl : 0 ≤ ℓ) (ht : t ∈ Icc (-0.5) (ℓ+0.5))
    (hr : 0 ≤ r) (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 4.2*u ≤ x) (hy : 4.2*v ≤ y)
    (hd : W = F+r*G+r*u+v) (hn : H*W=t*(F+r*G)+r*(ℓ*u+x)-y) :
    -cab ℓ*y ≤ (H-t)*W ∧ (H-t)*W ≤ r*cab ℓ*x := by
  have h1 := side_edge hl ht hv hy
  have h2 := side_edge hl (t:=ℓ-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩ hu hx
  have he : (H-t)*W=r*((ℓ-t)*u+x)-(t*v+y) := by
    rw [sub_mul,hn,hd];ring
  rw [he]
  constructor
  · linarith only [h1.2,mul_nonneg hr h2.1]
  linarith only [h1.1,mul_le_mul_of_nonneg_left h2.2 hr]

theorem mixed_price (hl : 0 ≤ ℓ) (hr : 0 ≤ r) (hF : 0.9949 ≤ F) (hG : 0.9949 ≤ G)
    (hW : F+r*G ≤ W) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : -cab ℓ*y ≤ (H-t)*W) (h2 : (H-t)*W ≤ r*cab ℓ*x) :
    t-cab ℓ*y/0.9949 ≤ H ∧ H ≤ t+share r F G*(cab ℓ*x/0.9949) := by
  have hC := cab_pos hl
  have hf : 0 < F := by linarith only [hF]
  have hg : 0 < G := by linarith only [hG]
  have hw : 0 < W := lt_of_lt_of_le (by positivity) hW
  have hm : 0.9949 ≤ W := hF.trans ((le_add_of_nonneg_right (mul_nonneg hr hg.le)).trans hW)
  constructor
  · have hu := (div_le_div_of_nonneg_left (mul_nonneg hC hy) (by norm_num) hm)
    have hs : t-H ≤ cab ℓ*y/W := (le_div_iff₀ hw).mpr (by linarith only [h1])
    linarith only [hs,hu]
  have h₁ : H-t ≤ r*cab ℓ*x/W := (le_div_iff₀ hw).mpr h2
  have h₂ := div_le_div_of_nonneg_left (show 0 ≤ r*cab ℓ*x by positivity) (by positivity) hW
  have h₃ : r*cab ℓ*x/(F+r*G)=share r F G*(cab ℓ*x/G) := by
    unfold share
    field_simp
  have h₄ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (mul_nonneg hC hx)
    (by norm_num) hG) (share_in hr hf hg).1
  linarith only [h₁,h₂,h₃,h₄]
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentShift.lean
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



def shifted (τ : Measure ℝ) (ℓ : ℝ) := τ.map (fun v => ℓ+v)

instance shifted_probability (τ : Measure ℝ) [IsProbabilityMeasure τ] (ℓ : ℝ) :
    IsProbabilityMeasure (shifted τ ℓ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_const.add measurable_id).aemeasurable).mpr inferInstance

theorem shifted_exp (v ℓ z : ℝ) :
    exp ((ℓ+v)*z-(ℓ+v)^2/2)=exp (ℓ*(z-ℓ/2))*exp (v*(z-ℓ)-v^2/2) := by
  rw [← Real.exp_add]
  ring_nf

theorem shifted_F (τ : Measure ℝ) (ℓ z : ℝ) :
    ratioF (shifted τ ℓ) z = exp (ℓ*(z-ℓ/2))*ratioF τ (z-ℓ) := by
  rw [ratioF,shifted,integral_map (by fun_prop) (by apply Continuous.aestronglyMeasurable;fun_prop),ratioF,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun v => shifted_exp v ℓ z)

theorem shifted_D (τ : Measure ℝ) [IsProbabilityMeasure τ] (ℓ z : ℝ) :
    ratioD (shifted τ ℓ) z = exp (ℓ*(z-ℓ/2))*(ℓ*ratioF τ (z-ℓ)+ratioD τ (z-ℓ)) := by
  rw [ratioD,shifted,integral_map (by fun_prop) (by apply Continuous.aestronglyMeasurable;fun_prop),ratioF,ratioD,← integral_const_mul ℓ,
    ← integral_add ((F_int τ _).const_mul _) (D_int τ _),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  rw [shifted_exp]
  ring

structure Four (μ ν τ ρ ξ : Measure ℝ) (ℓ a d m n : ℝ) : Prop where
  gap : 0 ≤ ℓ
  first : 0 < a
  second : 0 < d
  right : 0 ≤ m
  left : 0 ≤ n
  before : ∀ᵐ v ∂ξ, 4.2 ≤ -v
  after : ∀ᵐ v ∂ρ, 4.2 ≤ v
  eq : μ = ENNReal.ofReal a • ν+ENNReal.ofReal d • shifted τ ℓ+
    ENNReal.ofReal m • shifted ρ ℓ+ENNReal.ofReal n • ξ

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
  [IsProbabilityMeasure τ] [IsProbabilityMeasure ξ] in
theorem Four.split (h : Four μ ν τ ρ ξ ℓ a d m n)
    (h₁ : Integrable f ν) (h₂ : Integrable f (shifted τ ℓ))
    (h₃ : Integrable f (shifted ρ ℓ)) (h₄ : Integrable f ξ) :
    (∫ u, f u ∂μ) = a*(∫ u, f u ∂ν)+d*(∫ u, f u ∂shifted τ ℓ)+
      m*(∫ u, f u ∂shifted ρ ℓ)+n*(∫ u, f u ∂ξ) := by
  have ha := h₁.smul_measure (ENNReal.ofReal_ne_top (r := a))
  have hd := h₂.smul_measure (ENNReal.ofReal_ne_top (r := d))
  have hm := h₃.smul_measure (ENNReal.ofReal_ne_top (r := m))
  have hn := h₄.smul_measure (ENNReal.ofReal_ne_top (r := n))
  rw [h.eq,integral_add_measure ((ha.add_measure hd).add_measure hm) hn,
    integral_add_measure (ha.add_measure hd) hm,integral_add_measure ha hd]
  simp only [integral_smul_measure,ENNReal.toReal_ofReal h.first.le,ENNReal.toReal_ofReal h.second.le,
    ENNReal.toReal_ofReal h.left,ENNReal.toReal_ofReal h.right,smul_eq_mul]

omit [IsProbabilityMeasure μ] in
theorem Four.den (h : Four μ ν τ ρ ξ ℓ a d m n) (z : ℝ) :
    ratioF μ z/a=ratioF ν z+odds (d/a) ℓ z*ratioF τ (z-ℓ)+
      odds (d/a) ℓ z*zeroth ρ m d (z-ℓ)+zeroth ξ n a z := by
  have hf : ratioF μ z=a*ratioF ν z+d*ratioF (shifted τ ℓ) z+
      m*ratioF (shifted ρ ℓ) z+n*ratioF ξ z :=
    h.split (F_int _ z) (F_int _ z) (F_int _ z) (F_int _ z)
  rw [hf,shifted_F,shifted_F,odds,zeroth,zeroth]
  field_simp [h.first.ne',h.second.ne']

theorem Four.num (h : Four μ ν τ ρ ξ ℓ a d m n) (z : ℝ) :
    post μ z*(ratioF μ z/a)=doubleH ν τ (d/a) ℓ z*(ratioF ν z+odds (d/a) ℓ z*ratioF τ (z-ℓ))+
      odds (d/a) ℓ z*(ℓ*zeroth ρ m d (z-ℓ)+exterior ρ m d (z-ℓ))-exterior ξ n a z := by
  have hd : ratioD μ z=a*ratioD ν z+d*ratioD (shifted τ ℓ) z+
      m*ratioD (shifted ρ ℓ) z+n*ratioD ξ z :=
    h.split (D_int _ z) (D_int _ z) (D_int _ z) (D_int _ z)
  rw [← mul_div_assoc,← D_post,hd,shifted_D,shifted_D,D_post ν,D_post τ,
    doubleH_exact ν τ (div_nonneg h.second.le h.first.le),odds,zeroth,
    exterior_signed (ρ:=ρ) (e:=1) (by norm_num) (by simpa using h.after),
    exterior_signed (ρ:=ξ) (e:=-1) (by norm_num) (by simpa using h.before)]
  field_simp [h.first.ne',h.second.ne']
  ring
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentBetween.lean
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



theorem Narrow.plain (h : Narrow ν 0.0102) (z : ℝ) : 0.9949 ≤ ratioF ν z := by
  linarith only [h.lower z]

theorem doubleH_ranges (h₁ : Narrow ν 0.0102) (h₂ : Narrow τ 0.0102) (hr : 0 ≤ r)
    (hl : 0 ≤ ℓ) (z : ℝ) : doubleH ν τ r ℓ z ∈ Icc (-0.5) (ℓ+0.5) := by
  obtain ⟨hp,hq⟩ := doubleP_in ν τ hr ℓ z
  obtain ⟨h3,h4⟩ := abs_le.mp (magnitude h₁ z)
  obtain ⟨h5,h6⟩ := abs_le.mp (magnitude h₂ (z-ℓ))
  exact mix_bounds hp hq.le h3 (by linarith) (by linarith) (by linarith)

theorem capB_zero (hz : 0 ≤ z) : capB (-z)=capB 0 := by
  unfold capB
  rw [max_eq_right (neg_nonpos.mpr hz),max_self]

theorem doubleH_ceiling (h₁ : Narrow ν 0.0102) (h₂ : Narrow τ 0.0102) (hr : 0 ≤ r)
    (hz : 0 ≤ z) (ℓ : ℝ) :
    doubleP ν τ r ℓ z*(ℓ-capB (ℓ-z))-capB 0 ≤ doubleH ν τ r ℓ z ∧
    doubleH ν τ r ℓ z ≤ mix (doubleP ν τ r ℓ z) (capB z) (ℓ+capB (z-ℓ)) := by
  obtain ⟨hp,hq⟩ := doubleP_in ν τ hr ℓ z
  have hq' := sub_nonneg.mpr hq.le
  have hx := h₁.log_bound z
  have hy := h₂.log_bound (z-ℓ)
  rw [capB_zero hz] at hx
  rw [neg_sub] at hy
  unfold doubleH mix
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hx.1 hq',mul_le_mul_of_nonneg_left hy.1 hp,
      mul_nonneg hp (capB_pos 0)]
  linarith only [mul_le_mul_of_nonneg_left hx.2 hq',mul_le_mul_of_nonneg_left hy.2 hp]

theorem Four.raw (h : Four μ ν τ ρ ξ ℓ a d m n) (h₁ : Narrow ν 0.0102)
    (h₂ : Narrow τ 0.0102) (z : ℝ) :
    doubleH ν τ (d/a) ℓ z-cab ℓ*exterior ξ n a z/0.9949 ≤ post μ z ∧
    post μ z ≤ doubleH ν τ (d/a) ℓ z+
      doubleP ν τ (d/a) ℓ z*(cab ℓ*exterior ρ m d (z-ℓ)/0.9949) := by
  have hr := div_nonneg h.second.le h.first.le
  have hs := odds_nn hr ℓ z
  have hu : 0 ≤ zeroth ρ m d (z-ℓ) := mul_nonneg (div_nonneg h.right h.second.le)
    (F_positive _ _).le
  have hv : 0 ≤ zeroth ξ n a z := mul_nonneg (div_nonneg h.left h.first.le)
    (F_positive _ _).le
  have hx := zeroth_upper h.right h.second (ρ:=ρ)
    (by filter_upwards [h.after] with v hh using hh.trans (le_abs_self v)) (z-ℓ)
  have hy := zeroth_upper h.left h.first (ρ:=ξ)
    (by filter_upwards [h.before] with v hh using hh.trans (neg_le_abs v)) z
  have hh := discarded h.gap (doubleH_ranges h₁ h₂ hr h.gap z) hs hu hv hx hy
    (h.den z) (h.num z)
  have hw : ratioF ν z+odds (d/a) ℓ z*ratioF τ (z-ℓ) ≤ ratioF μ z/a := by
    rw [h.den]
    linarith only [mul_nonneg hs hu,hv]
  exact mixed_price h.gap hs (h₁.plain z) (h₂.plain (z-ℓ)) hw
    (exterior_positive _ h.right h.second _) (exterior_positive _ h.left h.first _) hh.1 hh.2

theorem Four.between (h : Four μ ν τ ρ ξ ℓ a d m n) (h₁ : Narrow ν 0.0102)
    (h₂ : Narrow τ 0.0102) (hz : 0 ≤ z) (hw : z ≤ ℓ+1.65)
    (hu : ∀ t ≤ 1.65, exterior ρ m d t ≤ 8*exp (4.2*(t-1.65)))
    (hv : ∀ t ≥ -1.65, exterior ξ n a t ≤ 8*exp (-4.2*(t+1.65))) :
    let P := doubleP ν τ (d/a) ℓ z
    max (P*(ℓ-capB (ℓ-z))-capB 0-8*cab ℓ*exp (-4.2*(z+1.65))/0.9949) 0 ≤ max (post μ z) 0 ∧
    max (post μ z) 0 ≤ (1-P)*capB z+P*(ℓ+capB (z-ℓ)+8*cab ℓ*exp (4.2*(z-ℓ-1.65))/0.9949) := by
  have hr := div_nonneg h.second.le h.first.le
  obtain ⟨hp,hq⟩ := doubleP_in ν τ hr ℓ z
  have hc := cab_pos h.gap
  have hx := (doubleH_ceiling h₁ h₂ hr hz ℓ)
  have hm := h.raw h₁ h₂ z
  have h₃ := mul_le_mul_of_nonneg_left (hv z (by linarith)) hc
  have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hu (z-ℓ) (by linarith)) hc) hp
  unfold mix at hx
  dsimp only
  refine ⟨max_le_max ?_ le_rfl,max_le ?_ ?_⟩
  · norm_num at hm h₃ ⊢
    linarith only [hx.1,hm.1,h₃]
  · norm_num at hm h₄ ⊢
    linarith only [hx.2,hm.2,h₄]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq.le) (capB_pos z))
    (mul_nonneg hp (add_nonneg (add_nonneg h.gap (capB_pos _)) (by positivity)))
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentUnknown.lean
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



def unknownPrice (z : ℝ) := max 4.2 (z+1)*exp ((z^2-(max (4.2-z) 0)^2)/2)

theorem unknown_positive (z : ℝ) : 0 ≤ unknownPrice z :=
  mul_nonneg ((show (0:ℝ) ≤ 4.2 by norm_num).trans (le_max_left _ _)) (Real.exp_pos _).le

theorem unknown_peak (hz : 0 ≤ z) (hv : 4.2 ≤ v) :
    |v| * exp (v*z-v^2/2) ≤ unknownPrice z := by
  let t := max 4.2 (extremum z 0 0)
  have hh := far_peak (b:=0) (c:=0) (y:=z) hv (t:=t) rfl
  simp only [add_zero,sub_zero,max_eq_left (by linarith : 0 ≤ v)] at hh
  rw [abs_of_nonneg (by linarith : 0 ≤ v)]
  refine hh.trans ?_
  obtain ⟨h1,h2,h3⟩ := extremum_eq z 0 0
  simp only [add_zero,sub_zero] at h2 h3
  have h4 : extremum z 0 0 ≤ z+1 := by
    by_contra! h
    nlinarith only [mul_lt_mul_of_pos_right (show 1 < extremum z 0 0-z by linarith) h2,h3,h,hz]
  have h5 : t ≤ max 4.2 (z+1) := max_le_max le_rfl h4
  have h6 : max (4.2-z) 0 ≤ t-z := max_le
    (sub_le_sub_right (le_max_left _ _) _) (by unfold t; linarith [le_max_right (4.2:ℝ) (extremum z 0 0)])
  exact mul_le_mul h5 (Real.exp_le_exp.mpr (by
    linarith only [pow_le_pow_left₀ (le_max_right _ _) h6 2])) (Real.exp_pos _).le
    ((show (0:ℝ) ≤ 4.2 by norm_num).trans (le_max_left _ _))

theorem exterior_unknown (ha : 0 < a) (hm : 0 ≤ m) (hr : m/a ≤ r)
    (h : ∀ᵐ v ∂ρ, 4.2 ≤ v) (hz : 0 ≤ z) : exterior ρ m a z ≤ r*unknownPrice z := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (unknown_positive z))
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hm ha.le)
  refine (integral_mono_ae (exterior_int ρ z) (integrable_const (unknownPrice z)) ?_).trans_eq
    (by simp)
  filter_upwards [h] with v hv using unknown_peak hz hv

theorem one_sided (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : -A ≤ t) (ht' : t ≤ B) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hW : W=F+u+v) (hF : 0.9949 ≤ F) (hm : H*W=t*F+x-y) :
    -A-y/0.9949 ≤ H ∧ H ≤ B+x/0.9949 := by
  have hfw : F ≤ W := by linarith
  have hwp := hF.trans hfw
  have hw : 0 < W := by linarith
  have hf : 0 ≤ F := by linarith
  constructor
  · have h1 : -A-H ≤ y/W := by
      rw [le_div_iff₀ hw]
      linarith only [hm,hx,mul_le_mul_of_nonneg_right ht hf,mul_le_mul_of_nonneg_left hfw hA]
    linarith only [h1,div_le_div_of_nonneg_left hy (by norm_num) hwp]
  have h2 : H-B ≤ x/W := by
    rw [le_div_iff₀ hw]
    linarith only [hm,hy,mul_le_mul_of_nonneg_right ht' hf,mul_le_mul_of_nonneg_left hfw hB]
  linarith only [h2,div_le_div_of_nonneg_left hx (by norm_num) hwp]

theorem Blend.unknown (h : Blend μ ν ρ ξ a m n) (hν : Narrow ν 0.0102)
    (hr : ∀ᵐ v ∂ρ, 4.2 ≤ v) (hl : ∀ᵐ v ∂ξ, 4.2 ≤ -v)
    (ha : exp (-40) ≤ a) (ht : R (post μ) 0 ≤ 0.30)
    (hm : m/a ≤ r) (hz : 0 ≤ z) :
    max (-post μ z) 0 ≤ capB 0 + 8*exp (-4.2*1.65)/0.9949 ∧
    max (post μ z) 0 ≤ min (2*z+11) (capB z+r*0.9949⁻¹*unknownPrice z) := by
  have hr' := (div_nonneg h.pos h.mass.le).trans hm
  have hn := hν.log_bound z
  rw [capB_zero hz] at hn
  have hh := h.split_lik hr hl z
  have hs := one_sided (exterior_positive ρ h.pos h.mass z) (exterior_positive ξ h.neg h.mass z)
    (u:=zeroth ρ m a z) (v:=zeroth ξ n a z)
    (mul_nonneg (div_nonneg h.pos h.mass.le) (F_positive _ _).le)
    (mul_nonneg (div_nonneg h.neg h.mass.le) (F_positive _ _).le)
    hn.1 hn.2 (capB_pos _) (capB_pos _) hh.1 (hν.plain z) hh.2
  have ht' := (h.transport hν hr hl ha ht).2 z (by linarith)
  have he : exterior ξ n a z ≤ 8*exp (-4.2*1.65) :=
    ht'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
  have hp := hν.global ha (h.major z).1
  rw [abs_of_nonneg hz] at hp
  refine ⟨max_le ?_ (add_nonneg (capB_pos _) (by positivity)),le_min
    (max_le ((le_abs_self _).trans hp) (by positivity)) (max_le ?_
    (add_nonneg (capB_pos _) (mul_nonneg (by positivity) (unknown_positive z))))⟩
  · linarith only [hs.1,div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 0.9949)]
  refine hs.2.trans (add_le_add le_rfl ((div_le_div_of_nonneg_right
    (exterior_unknown h.mass h.pos hm hr hz) (by norm_num)).trans_eq ?_))
  ring
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentHalf.lean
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



theorem loss_half (h : Blend μ ν ρ ξ a m n) (hν : Narrow ν 0.0102)
    (hr : ∀ᵐ v ∂ρ, 4.2 ≤ v) (hl : ∀ᵐ v ∂ξ, 4.2 ≤ -v)
    (ha : exp (-40) ≤ a) (ht : R (post μ) 0 ≤ 0.30) :
    (∫ z in Ici 0, (max (-post μ z) 0)^2 ∂noise) < 0.000059 := by
  have hq : capB 0+8*exp (-4.2*1.65)/0.9949 < 0.0108 := by
    have hh := exp_693
    have hu : capB 0 ≤ 0.00257 := by norm_num [capB,capD]
    rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by norm_num)]
    linarith only [hu,hh]
  have hf := post_cont μ
  have hi : IntegrableOn (fun z => max (-post μ z) 0 ^ 2) (Ici 0) noise := by
    refine (integrable_const ((0.0108:ℝ)^2)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_right _ _) ((h.unknown hν hr hl ha ht le_rfl hz).1.trans hq.le) 2
  have hh := setIntegral_mono_on hi (integrable_const ((0.0108:ℝ)^2)) measurableSet_Ici
    (fun z hz => pow_le_pow_left₀ (le_max_right _ _) ((h.unknown hν hr hl ha ht le_rfl hz).1.trans hq.le) 2)
  rw [setIntegral_const,smul_eq_mul,show noise.real (Ici 0)=1/2 from TableBound.Q_zero] at hh
  exact hh.trans_lt (by norm_num)

theorem positive_step (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Monotone (fun z => max (post μ z) 0 ^ 2) :=
  fun _ _ h => pow_le_pow_left₀ (le_max_right _ _) (max_le_max (post_mono μ h) le_rfl) _

theorem rectangles (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b : ℝ) :
    noise.real (Ioc a b)*(max (post μ a) 0)^2 ≤
      (∫ z in Ioc a b, (max (post μ z) 0)^2 ∂noise) ∧
    (∫ z in Ioc a b, (max (post μ z) 0)^2 ∂noise) ≤
      noise.real (Ioc a b)*(max (post μ b) 0)^2 := by
  have hf := post_cont μ
  have hi : IntegrableOn (fun z => (max (post μ z) 0)^2) (Ioc a b) noise :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  have h1 := setIntegral_mono_on (integrable_const ((max (post μ a) 0)^2)) hi measurableSet_Ioc
    (fun _ hz => positive_step μ hz.1.le)
  have h2 := setIntegral_mono_on hi (integrable_const ((max (post μ b) 0)^2)) measurableSet_Ioc
    (fun _ hz => positive_step μ hz.2)
  rw [setIntegral_const,smul_eq_mul] at h1 h2
  exact ⟨h1,h2⟩

theorem halves (hb : ∀ z, |post μ z| ≤ 2*|z|+11) :
    R (post μ) 0 = (∫ z in Ioi 0, (-post μ (-z))^2 ∂noise)+
      (∫ z in Ioi 0, (post μ z)^2 ∂noise) := by
  have hi := R_integrable (post_cont μ) (by norm_num) hb 0
  have h0 := post_cont μ
  have hh := (reflection (Continuous.measurable (by fun_prop)) hi).2
  simpa only [R,zero_add,zero_sub,neg_sq] using! hh
end Wits.Gaussian.V14.Adjacent

end
end
-- V14RankSearch.lean
section
/-! Initial state constraints for interval propagation. This combines
the signed tie test, position bounds, neighbouring widths, and the mass
obstruction at the incoming trace. The previous state is reflected only
for its geometry. The masses use the original orientation. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate Outer.Ranking
set_option maxRecDepth 50000
set_option maxHeartbeats 9700000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q r u v m y g D x z ℓ d k t : ℝ}

def observationMin (p g : ℝ) :=
  max (baseJump p g) (g - if 6.45 ≤ p then 0.11 else 0.5)

theorem observationMin_pos (p g : ℝ) : 4.2 ≤ observationMin p g := by
  apply le_max_of_le_left
  apply le_max_of_le_left
  split <;> norm_num

def preliminary (x : Outer.Ranking.State) :=
  startRange x ∧ (x.c ≤ 6.45 → closeRange x) ∧
  x.dr ≤ 5.96 ∧ (25 ≤ x.c → 2.5 ≤ x.dr) ∧
  x.L-x.dl ∈ Icc (1.9:ℝ) 6.32 ∧ x.R-x.dr ∈ Icc (2.05:ℝ) 6.01 ∧
  (6.45 ≤ x.c → -(7.075/baseJump x.c x.g+0.11)/2 < x.e ∧
    x.e < (7.075/baseJump x.c x.g+0.5)/2) ∧
  x.dl=x.g/2+x.e ∧ x.dr=x.g/2-x.e ∧
  priorRatio (x.c-x.L) x.c < traceCap (observationMin x.c x.g) x.g

theorem previous_geometry {x : Outer.Ranking.State} (h : EitherRay startRange x) :
    x.dr ∈ Icc (1.9:ℝ) 6.32 ∧ x.L ∈ Icc (4.2:ℝ) 11.86 := by
  rcases le_total 0 x.c with hc|hc
  · have h' := h.1 hc
    exact ⟨h'.2.2.2.1,h'.2.2.2.2.1⟩
  have h' := h.2 hc
  have hh : x.dr ∈ Icc (2.05:ℝ) 6.01 := h'.2.2.1
  exact ⟨⟨(by norm_num : (1.9:ℝ) ≤ 2.05).trans hh.1,hh.2.trans (by norm_num)⟩,h'.2.2.2.2.2⟩

theorem next_geometry {x : Outer.Ranking.State} (h : Forward startRange x) :
    x.dl ∈ Icc (2.05:ℝ) 6.01 := by
  rcases h with ⟨_,_,h⟩|⟨_,h⟩
  · exact h.2.2.1
  exact h

theorem actual_trace (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : MainAndOuter (R (classical.fit T)) T)
    (he : LaterOnly classical T)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    priorRatio a p < traceCap (observationMin p (μ T p q-μ T a p)) (μ T p q-μ T a p) := by
  obtain ⟨w,z⟩ := pair ht h hc he hw ha hp hq hn hm
  have hu := (quantitative ht h hc he (hw.1.trans hm.1.le) hw.2 hp hq hm).1 p
    (left_mem_Icc.mpr hm.1.le)
  rw [piece_inner hm.1] at hu
  have h₁ : μ T a p ≤ leftSignal T p := w.mean_limits.2.1
  have h₂ : T p ≤ μ T p q := z.mean_limits.1
  have h₃ : baseJump p (μ T p q-μ T a p) ≤ T p-leftSignal T p :=
    jump_box ht h hc he hw ha hp hq hn hm
  refine prior_trace_bound ht w hw.2 hu (observationMin_pos _ _) ?_ (sub_le_sub_right h₂ _)
  refine max_le (h₃.trans (sub_le_sub_left h₁ _)) ?_
  split_ifs with h₀
  · linarith only [z.tight_mean h₀]
  linarith only [z.deviation.1]

set_option backward.isDefEq.respectTransparency false in
theorem preliminary_stats (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    Actual preliminary := by
  intro T ht a p q hw ha hp hq hn hm
  have h := initial_stats ho hc he
  obtain ⟨h₀,hu,hv,hl,hr,_,_⟩ := h.neighbors ht ho hc he hw ha hp hq hn hm
  have h₁ := close_stats ho hc he T ht a p q hw ha hp hq hn hm
  have h₂ := right_box ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  have h₃ := actual_trace ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  refine ⟨h₀,h₁,h₂.1,h₂.2,?_,?_,?_,?_,?_,?_⟩
  · rw [hl,add_sub_cancel_left]
    exact (previous_geometry hu).1
  · rw [hr,add_sub_cancel_left]
    exact next_geometry hv
  · intro h'
    change 6.45 ≤ p at h'
    have h₄ := test_late ht (ho T ht).1 (hc _ ht) (he _ ht) ⟨h',hw.2⟩ ha hp hq hn hm
    simp only [stats,atCut,baseJump,if_pos h']
    exact h₄
  · simp only [stats,atCut]
    ring
  · simp only [stats,atCut]
    ring
  simpa only [stats,atCut,sub_sub_cancel] using h₃

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankEnvelope.lean
section
/-! Monotonicity estimates for checking blocks of source and gap cells.
The splitting location is a free witness. No rounding is done in Lean
before evaluating the upper and lower mass corners. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete Adjacent.Screened
open Real (exp)
set_option maxRecDepth 50000
set_option maxHeartbeats 8500000
set_option Elab.async false
set_option autoImplicit false
variable {a b c p q r u v m y g D x z ℓ d k t B J H G j L U l h : ℝ}

theorem forward_less (ha : a ≤ p) (hr : 0 ≤ r) (hu : a+r ≤ a+(q-p)) :
    ratioQ p q ≤ ratioQ a (a+r) := by
  have hh := ratio_weakens (p:=classical) rfl ha (le_refl (0:ℝ))
    (show r ≤ q-p by linarith only [hu]) (by linarith only [hr])
  rw [Adjacent.ratio,Adjacent.ratio,sub_zero,sub_zero,show p+(q-p)=q by ring] at hh
  exact hh

theorem backward_less (hc : p ≤ c) (hl : a ≤ p) (hu : p-a ≤ L) :
    Q₀ a/Q₀ p ≤ Q₀ (c-L)/Q₀ c := by
  have hh := ratio_weakens (p:=classical) rfl hc hu (le_refl (0:ℝ))
    (by linarith only [hl])
  rw [Adjacent.ratio,Adjacent.ratio,add_zero,add_zero,sub_sub_cancel,
    div_le_div_iff₀ (Geo.tpos _ _) (Geo.tpos _ _)] at hh
  rw [div_le_div_iff₀ (Geo.tpos classical _) (Geo.tpos classical _)]
  simpa only [Q₀,mul_comm] using hh

theorem prior_box (hp : p ∈ Icc l h) (hw : p-a ∈ Icc L U) (hl : 0 ≤ L) :
    priorRatio a p ∈ Icc (priorRatio (l-L) l) (priorRatio (h-U) h) := by
  have hm := backward_less hp.1 (sub_le_self l hl)
    (show l-(l-L) ≤ p-a by linarith only [hw.1])
  have hn := backward_less hp.2 (by linarith only [hw.1,hl] : a ≤ p) hw.2
  rw [show p-(p-a)=a by ring] at hm
  simp only [priorRatio,sub_div,div_self (Geo.tpos classical _).ne']
  exact ⟨sub_le_sub_right hm _,sub_le_sub_right hn _⟩

theorem next_box (hp : p ∈ Icc l h) (hw : q-p ∈ Icc L U) (hl : 0 ≤ L) :
    ratioQ p q ∈ Icc (ratioQ h (h+U)) (ratioQ l (l+L)) := by
  have hm := forward_less hp.2 (show 0 ≤ q-p from hl.trans hw.1)
    (show p+(q-p) ≤ p+(h+U-h) by linarith only [hw.2])
  rw [show p+(q-p)=q by ring] at hm
  exact ⟨hm,forward_less hp.1 hl (by linarith only [hw.1])⟩

def capKernel (x : ℝ) := bell x*(1+0.0441*exp (x/2))

theorem cap_shape (x : ℝ) : capKernel x =
    unitFactor*(exp (-(x^2/2))+0.0441*exp ((x-x^2)/2)) := by
  rw [capKernel,bell_eq,Quad.shape,show (x-x^2)/2= -(x^2/2)+x/2 by ring,Real.exp_add]
  ring

theorem cap_less (hx : 0.5 ≤ x) (hy : x ≤ y) : capKernel y ≤ capKernel x := by
  have h₀ := mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y+x-1 by linarith only [hx,hy])
  rw [cap_shape,cap_shape]
  apply mul_le_mul_of_nonneg_left _ norm_pos.le
  exact add_le_add (Real.exp_le_exp.mpr (by linarith only [h₀,hy]))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h₀])) (by norm_num))

def capSum (B J g H t : ℝ) := J*(H+1)*(t+0.5)/0.08 * capKernel (g-t) +
  B*(H+1)*(H-t+0.5)/0.08 * capKernel t

theorem cap_sum (hb : 0 ≤ b) (hj : 0 ≤ j) (hB : b ≤ B) (hJ : j ≤ J)
    (hg : G ∈ Icc g H) (ht : t ∈ Icc 0.5 (g-0.5)) :
    Screened.price j G t + Screened.price b G (G-t) ≤ capSum B J g H t := by
  have h₀ : 0 < t := by linarith only [ht.1]
  have h₁ : 0 < G := by linarith only [ht.1,ht.2,hg.1]
  have h₂ : 0 < G-t := by linarith only [ht.2,hg.1]
  have he (x : ℝ) : 0 ≤ capKernel x := by
    rw [cap_shape]
    exact mul_nonneg norm_pos.le (by positivity)
  rw [Screened.price,Screened.price,sub_sub_cancel,mul_assoc _ (bell _),mul_assoc _ (bell _),
    ←capKernel,←capKernel,capSum]
  refine add_le_add (mul_le_mul ?_ (cap_less (by linarith only [ht.2]) (sub_le_sub_right hg.1 _))
    (he _) ?_) (mul_le_mul_of_nonneg_right ?_ (he _))
  · have hJ₀ := hj.trans hJ
    gcongr
    exact hg.2
  · have hJ₀ := hj.trans hJ
    have hH₀ := h₁.trans_le hg.2
    positivity
  have h₃ : 0 < G-t+0.5 := by linarith only [h₂]
  have hB₀ := hb.trans hB
  have hH₀ := h₁.trans_le hg.2
  gcongr <;> exact hg.2

def farV (x : ℝ) := exp (-(x^2/24))
def farU (x : ℝ) := (x+1)*farV x

theorem far_order (hx : 8.4 ≤ x) (hy : x ≤ y) : farU y ≤ farU x ∧ farV y ≤ farV x := by
  have hp : 0 < x := by linarith only [hx]
  have hv : farV y ≤ farV x := Real.exp_le_exp.mpr
    (by linarith only [pow_le_pow_left₀ hp.le hy 2])
  refine ⟨?_,hv⟩
  have ha : 24 ≤ (x+1)*(y+x) := by
    have hh : (8.4+1:ℝ)*(8.4+8.4) ≤ (x+1)*(y+x) :=
      mul_le_mul (add_le_add hx le_rfl) (add_le_add (hx.trans hy) hx) (by norm_num) (by positivity)
    linarith only [hh]
  rw [farU,farU,farV,farV,←le_div_iff₀ (Real.exp_pos _),mul_div_assoc,←Real.exp_sub]
  linarith only [mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (-(x^2/24)- -(y^2/24))) (show 0 ≤ x+1 by positivity),
    mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hy)]

theorem far_shape (x : ℝ) : exp (-x^2/8)*farPolynomial (x+1) =
    farU x^3+7*farU x^2*farV x+24*farU x*farV x^2+37*farV x^3 := by
  rw [show exp (-x^2/8)=farV x^3 by unfold farV;rw [←Real.exp_nat_mul];congr 1;norm_num;ring]
  unfold farPolynomial farU
  ring

theorem omitted_less (hx : 8.4 ≤ x) (hy : x ≤ y) (h : u ≤ v) :
    omittedMass u y ≤ omittedMass v x := by
  have hp : 0 < x := by linarith only [hx]
  have hq := hp.trans_le hy
  have hv (d : ℝ) : 0 < farV d := Real.exp_pos _
  have hu (d : ℝ) (hd : 0 < d) : 0 < farU d := mul_pos (by positivity) (hv d)
  have hr := hu x hp
  have hs := hu y hq
  have h₁ := hv x
  have h₂ := hv y
  obtain ⟨h₃,h₄⟩ := far_order hx hy
  rw [omittedMass,omittedMass,mul_assoc _ (exp _),mul_assoc _ (exp _),far_shape,far_shape]
  gcongr

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankBlocks.lean
section
/-! Whole rectangles can be discarded by one pressure bound. This
test keeps the three external costs, the physical posterior restriction,
and the mass on the following interval. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete Adjacent.Screened
open Real (exp)
set_option maxRecDepth 50000
set_option maxHeartbeats 8200000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q l h g G H L U R₀ S M t d D u v r k : ℝ}

-- Same proof as V14SavingOuterEnvelopeTwo, without importing its numerical dependencies.
private theorem filter_tail_antitone (p : Parameters) : Antitone (Geo.tail p) :=
  fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)

theorem trace_weaker (hd : 4.2 ≤ d) (hD : d ≤ D) (hg : 4.2 ≤ g) (hG : g ≤ G) :
    traceCap D g ≤ traceCap d G := by
  have hu : 0 < 0.99449*(d-2.91) := by linarith only [hd]
  have h₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2.41) hu
    (show 0.99449*(d-2.91) ≤ 0.99449*(D-2.91) by linarith only [hD])
  have h₂ : g^2/2-1.65*g ≤ G^2/2-1.65*G := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hG)
      (show 0 ≤ G+g-3.3 by linarith only [hg,hG])]
  exact mul_le_mul h₁ (Real.exp_le_exp.mpr h₂) (Real.exp_pos _).le (div_nonneg (by norm_num) hu.le)

theorem observation_weaker (hp : l ≤ p) (hg : g ≤ G) :
    observationMin l g ≤ observationMin p G := by
  unfold observationMin baseJump
  refine max_le_max (max_le_max ?_ (sub_le_sub hg ?_)) (sub_le_sub hg ?_)
  all_goals split_ifs <;> linarith

def blockPrior (l h g H U : ℝ) :=
  min (7*10^6) (min (priorRatio (h-U) h) (traceCap (observationMin l g) H))

theorem traced_box (hp : p ∈ Icc l h) (hg : G ∈ Icc g H) (hg₀ : 4.2 ≤ g)
    (hL : p-a ∈ Icc L U) (hL₀ : 0 ≤ L)
    (hmax : priorRatio a p ≤ 7*10^6)
    (hcap : priorRatio a p < traceCap (observationMin p G) G) :
    priorRatio a p ∈ Icc (priorRatio (l-L) l) (blockPrior l h g H U) := by
  have hx := prior_box hp hL hL₀
  exact ⟨hx.1,le_min hmax (le_min hx.2 (hcap.le.trans (trace_weaker (observationMin_pos l g)
    (observation_weaker hp.1 hg.1) (hg₀.trans hg.1) hg.2)))⟩

def blockUpper (l h g H U R₀ S M t : ℝ) :=
  let b := blockPrior l h g H U
  let r := ratioQ h (h+S)
  let D := baseDistance g
  τ l-r*3.95 + capSum b (1-r) g H t +
    (omittedMass (Q₀ (h-M)/Q₀ h) D + omittedMass (1/Q₀ h) (D+4.2) +
      omittedMass (b*ratioQ l (l+R₀)) D)

theorem block_upper (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hP : p ∈ Icc l h) (hg : μ T p q-μ T a p ∈ Icc g H) (hg₀ : 4.2 ≤ g)
    (hM : p-leftN ht a ≤ M)
    (hL : p-a ∈ Icc L U) (hL₀ : 0 ≤ L)
    (hR : q-p ∈ Icc R₀ S) (hR₀ : 0 ≤ R₀)
    (ht₀ : t ∈ Icc 0.5 (g-0.5)) :
    μ T p q-p ≤ blockUpper l h g H U R₀ S M t := by
  have ht₁ : t ∈ Icc 0.5 (μ T p q-μ T a p-0.5) :=
    ⟨ht₀.1,ht₀.2.trans (sub_le_sub_right hg.1 _)⟩
  have h₁ := base_high ht ho hc he hw ha hp hq hn hm ht₁
  have h₂ := actual_trace ht (ho T ht).1 (hc T ht) (he T ht) hw ha hp hq hn hm
  have hB := coefficient_range (pair ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm).1 hw.2
  have h₃ := (traced_box hP hg hg₀ hL hL₀ hB.2 h₂).2
  have h₄ := next_box hP hR hR₀
  have h₅ := hB.1.le
  have h₆ : 0 ≤ ratioQ p q := (ratio_window classical hm.1.le).1.le
  have h₇ : 0 ≤ 1-ratioQ p q := sub_nonneg.mpr (ratio_window classical hm.1.le).2
  have h₈ := cap_sum h₅ h₇ h₃ (sub_le_sub_left h₄.1 1) hg ht₀
  have h₉ := backward_less hP.2 ((leftN_spec ht a).2.1.le.trans hn.1.le) hM
  have h₁₀ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
    (Geo.tpos classical h) (filter_tail_antitone classical hP.2)
  have h₁₁ := mul_le_mul h₃ h₄.2 h₆ (h₅.trans h₃)
  have hb : 8.4 ≤ baseDistance g := le_max_left _ _
  have hb' : baseDistance g ≤ baseDistance (μ T p q-μ T a p) :=
    max_le_max le_rfl (add_le_add_left hg.1 _)
  have hc' := omitted_less hb hb' h₉
  have hd' := omitted_less (by linarith only [hb] : 8.4 ≤ baseDistance g+4.2)
    (add_le_add_left hb' _) h₁₀
  have he' := omitted_less hb hb' h₁₁
  have hf' : τ p ≤ τ l := excess_mono (p:=classical) rfl hP.1
  dsimp only [blockUpper]
  linarith only [h₁,h₈,hc',hd',he',hf',h₄.1]

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankBlockFloor.lean
section
/-! The lower pressure test for a whole block has two one-dimensional
integral estimates, one at each endpoint of the preceding mass ratio. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete Adjacent.Screened
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b c j p q r l h g G H L U R₀ S M t d D u v k w m : ℝ}

def floorPoint (g H b j d k : ℝ) :=
  ∃ u v m, 1.1 ≤ u ∧ 1.1 ≤ g-v ∧ k ≤ m-contactLoss H b 1 d ∧
  ∀ {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    Narrow μ 0.0102 → Narrow ν 0.0102 → ∀ G ∈ Icc g H,
      Panels (realForce μ (Adjacent.turn ν G) b j) u v m

theorem contact_weaker (hd : 4.2 ≤ d) (hb : 0 ≤ b) (hg : g ≤ H) :
    contactLoss g b 1 d ≤ contactLoss H b 1 d := by
  have hv : 0 < d-0.26 := by linarith only [hd]
  have h₀ : 0 ≤ bell (d-0.26) := by
    simpa only [translated_bell,sub_zero] using gaussianPDFReal_nonneg 0 1 (d-0.26)
  unfold contactLoss
  gcongr

theorem exterior_weaker (hp : p ≤ h) (d : ℝ) :
    exteriorLoss p d ≤ exteriorLoss h d := by
  have hh : 0 ≤ bell (d-0.131) := by
    simpa only [translated_bell,sub_zero] using gaussianPDFReal_nonneg 0 1 (d-0.131)
  have hv : 0 ≤ (d-0.131)^2+3 := by positivity
  exact div_le_div_of_nonneg_left (by positivity) (Geo.tpos classical h)
    (filter_tail_antitone classical hp)

def nextMax (l h R₀ : ℝ) :=
  let A := 12.1+ratioQ (l+R₀) (l+R₀+4.2)*20.61
  if h ≤ 21 then A else if 21 < l then 20.61 else max A 20.61

theorem source_weaker (ht : T ∈ classical.canonical)
    (ho : Passage classical T) (hc : MainAndOuter (R (classical.fit T)) T) (he : LaterOnly classical T)
    (hw : p ∈ Icc (0:ℝ) 34.5) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T p q)
    (hP : p ∈ Icc l h) (hR : R₀ ≤ q-p) (hR₀ : 0 ≤ R₀) :
    ratioQ p q * sourceMax p q (rightN ht q) ≤ ratioQ l (l+R₀) * nextMax l h R₀ := by
  obtain ⟨hr,hm⟩ := rightN_spec ht q
  have h₁ := forward_less hP.1 hR₀ (show l+R₀ ≤ l+(q-p) by linarith only [hR])
  have h₂ : 0 ≤ ratioQ l (l+R₀) := (ratio_window classical (le_add_of_nonneg_right hR₀)).1.le
  have h₃ : 0 ≤ ratioQ q (rightN ht q) := (ratio_window classical hm.1.le).1.le
  apply mul_le_mul h₁ _ (by unfold sourceMax;split <;> positivity) h₂
  by_cases h₀ : p ≤ 21
  · rw [sourceMax,if_pos h₀]
    have h₅' : q ≤ 34.5 := by
      have hd := located ht ho hc he (hw.1.trans hn.1.le) hw.2 hp hq hn
      linarith only [hd.width,h₀]
    have v := located ht ho hc he (hw.1.trans (hn.1.le.trans hm.1.le)) h₅' hq hr hm
    have hx := forward_less (show l+R₀ ≤ q by linarith only [hR,hP.1]) (by norm_num : (0:ℝ) ≤ 4.2)
      (show l+R₀+4.2 ≤ l+R₀+(rightN ht q-q) by linarith only [v.growth])
    have hy := add_le_add (le_refl (12.1:ℝ))
      (mul_le_mul_of_nonneg_right hx (by norm_num : (0:ℝ) ≤ 20.61))
    refine hy.trans ?_
    dsimp only [nextMax]
    rw [if_neg (not_lt_of_ge (hP.1.trans h₀))]
    split
    · exact le_rfl
    exact le_max_left _ _
  rw [sourceMax,if_neg h₀]
  dsimp only [nextMax]
  rw [if_neg (show ¬h ≤ 21 from fun h' => h₀ (hP.2.trans h'))]
  split
  · exact le_rfl
  exact le_max_right _ _

theorem block_lower (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hP : p ∈ Icc l h) (hg : μ T p q-μ T a p ∈ Icc g H) (hg₀ : 4.2 ≤ g)
    (hL : p-a ∈ Icc L U) (hL₀ : 0 ≤ L) (hR : R₀ ≤ q-p) (hR₀ : 0 ≤ R₀)
    (h₀ : 0 < b) (h₁ : b ≤ priorRatio (l-L) l)
    (h₂ : blockPrior l h g H U ≤ c)
    (h₃ : 0 < j) (h₄ : j ≤ 1-ratioQ l (l+R₀))
    (h₅ : floorPoint g H b j (baseJump l g) k)
    (h₆ : floorPoint g H c j (baseJump l g) k) :
    k-exteriorLoss h (baseDistance g)+τ h-ratioQ l (l+R₀)*nextMax l h R₀ ≤ μ T p q-p := by
  obtain ⟨w,z⟩ := pair ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  have hcap := actual_trace ht (ho T ht).1 (hc T ht) (he T ht) hw ha hp hq hn hm
  have hB := traced_box hP hg hg₀ hL hL₀ (coefficient_range w hw.2).2 hcap
  have hbc : priorRatio a p ∈ Icc b c := ⟨h₁.trans hB.1,hB.2.trans h₂⟩
  have hc₀ := h₀.le.trans (hbc.1.trans hbc.2)
  have hj := h₄.trans (sub_le_sub_left (forward_less hP.1 hR₀
    (show l+R₀ ≤ l+(q-p) by linarith only [hR])) 1)
  have hd : 4.2 ≤ baseJump l g := le_max_of_le_left (by split <;> norm_num)
  have hd' : baseJump l g ≤ baseJump p (μ T p q-μ T a p) := by
    unfold baseJump
    refine max_le_max ?_ (sub_le_sub hg.1 ?_)
    all_goals split_ifs <;> linarith [hP.1]
  have hD : 8.4 ≤ baseDistance g := le_max_left _ _
  have hD' : baseDistance g ≤ baseDistance (μ T p q-μ T a p) :=
    max_le_max le_rfl (add_le_add_left hg.1 _)
  obtain ⟨l₁,r₁,m₁,hl₁,hr₁,hm₁,ha₁⟩ := h₅
  obtain ⟨l₂,r₂,m₂,hl₂,hr₂,hm₂,ha₂⟩ := h₆
  letI := w.probability ht
  letI := z.probability ht
  have hl := w.narrow ht
  have hr := narrow_turn_tight (z.narrow ht)
  have hmain := base_low ht ho hc he hw ha hp hq hn hm hd' hd hD' hD h₀ hbc h₃ hj
    (ha₁ hl hr _ hg) (ha₂ hl hr _ hg) hl₁ (by linarith only [hr₁,hg.1])
    hl₂ (by linarith only [hr₂,hg.1])
    (hm₁.trans (sub_le_sub_left (contact_weaker hd h₀.le hg.2) _))
    (hm₂.trans (sub_le_sub_left (contact_weaker hd hc₀ hg.2) _))
  have hsource := source_weaker ht (ho T ht).1 (hc _ ht) (he _ ht) hw hp hq hm hP hR hR₀
  have hτ : τ h ≤ τ p := excess_mono (p:=classical) rfl hP.2
  linarith only [hmain,hsource,hτ,exterior_weaker hP.2 (baseDistance g)]

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankBarCost.lean
section
/-! Closed upper costs for whole source bands. The only rounded
quantities are one-sided rational inequalities proved in this file. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete Adjacent.Screened
set_option maxRecDepth 50000
set_option maxHeartbeats 11500000
set_option Elab.async false
set_option autoImplicit false
variable {p c g t x B W : ℝ} {n m : ℕ}

theorem bar_mass (n : ℕ) (hc : 0 < c) (hp : p ≤ c) (hn : c^2/50 ≤ n)
    (hs : c+25/c ≤ 25*(0.3989/5/2.72^n)*W^2) :
    1/Q₀ p ≤ W^2 := by
  have h₀ : 0 < Q₀ c := Geo.tpos _ _
  have h₁ : 25*dens classical c ≤ (c+25/c)*Q₀ c := by
    have hx := excess_upper (p:=classical) rfl hc
    rw [Adjacent.excess,Geo.hazard,←mul_div_assoc] at hx
    exact (div_le_iff₀ h₀).mp (by linarith only [hx])
  have h₂ : Real.exp (c^2/50) ≤ 2.72^n := by
    have h := pow_le_pow_left₀ (Real.exp_pos _).le
      (show Real.exp 1 ≤ 2.72 by linarith only [Real.exp_one_lt_d9]) n
    rw [←Real.exp_nat_mul,mul_one] at h
    exact (Real.exp_le_exp.mpr hn).trans h
  have hv : 0.3989 ≤ unitFactor := by simpa [unitFactor] using Cert.normalizer.le
  have h₃ : 0.3989/5/2.72^n ≤ dens classical c := by
    rw [Geo.dens_exp (p:=classical) rfl,show (-(1/50):ℝ)*c^2=-(c^2/50) by ring,
      Real.exp_neg,←div_eq_mul_inv]
    exact div_le_div₀ (div_nonneg norm_pos.le (by norm_num))
      (by linarith only [hv]) (Real.exp_pos _) h₂
  have h₄ := (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 25)).trans h₁
  have h₅ : 1 ≤ W^2*Q₀ c := by
    apply le_of_mul_le_mul_left _ (show 0 < c+25/c by positivity)
    linarith only [hs,mul_le_mul_of_nonneg_right h₄ (sq_nonneg W)]
  apply (div_le_iff₀ (Geo.tpos classical p)).mpr
  exact h₅.trans (mul_le_mul_of_nonneg_left (filter_tail_antitone classical hp)
    (sq_nonneg W))

def wireExp (x : ℝ) (n : ℕ) := 1/(2.718^n*(1+(x-n)/16)^16)

theorem wire_exp (hn : (n:ℝ) ≤ x) : Real.exp (-x) ≤ wireExp x n := by
  have hu : 0 ≤ x-n := sub_nonneg.mpr hn
  have h₁ := exponential16 (show -1 ≤ x-n by linarith only [hu])
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
    (show 2.718 ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) n
  rw [←Real.exp_nat_mul,mul_one] at h₂
  have h₃ := mul_le_mul h₂ h₁ (by positivity) (Real.exp_pos _).le
  rw [←Real.exp_add,show (n:ℝ)+(x-n)=x by ring] at h₃
  rw [Real.exp_neg,←one_div,wireExp]
  exact one_div_le_one_div_of_le (by positivity) h₃

def wireKernel (x : ℝ) (n m : ℕ) := 0.4*(wireExp (x^2/2) n+0.0441*wireExp ((x^2-x)/2) m)

theorem wire_kernel (hn : (n:ℝ) ≤ x^2/2) (hm : (m:ℝ) ≤ (x^2-x)/2) :
    capKernel x ≤ wireKernel x n m := by
  have h₀ : unitFactor ≤ 0.4 := by
    have hu := TableBound.normal_box.2
    norm_num only [TableBound.prec,TableBound.cHigh] at hu
    linarith only [hu]
  rw [cap_shape,wireKernel,show (x-x^2)/2 = -((x^2-x)/2) by ring]
  exact mul_le_mul h₀ (add_le_add (wire_exp hn)
    (mul_le_mul_of_nonneg_left (wire_exp hm) (by norm_num))) (by positivity) (by norm_num)

def wireFar (W d : ℝ) (n : ℕ) := 8.84*W*wireExp (d^2/8) n*farPolynomial (d+1)

theorem wire_far (hW : 0 ≤ W) (hx : 0 ≤ x) (hn : (n:ℝ) ≤ x^2/8) :
    omittedMass (W^2) x ≤ wireFar W x n := by
  rw [omittedMass,Real.sqrt_sq hW,wireFar,show -x^2/8= -(x^2/8) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (wire_exp hn)
    (by positivity)) (by unfold farPolynomial;positivity)

def barPrice (g t B W : ℝ) :=
  capSum (B^2) 1 g 12.1 t +
    (omittedMass (W^2) (g+3.7) + omittedMass (W^2) (g+3.7+4.2) +
      omittedMass (B^2) (g+3.7))

def wirePrice (g t B W : ℝ) (i j k l m n : ℕ) :=
  1*(12.1+1)*(t+0.5)/0.08 * wireKernel (g-t) i j +
  B^2*(12.1+1)*(12.1-t+0.5)/0.08 * wireKernel t k l +
    (wireFar W (g+3.7) m + wireFar W (g+3.7+4.2) n + wireFar B (g+3.7) m)

theorem wire_price (i j k l m n : ℕ) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hg : 8.4 ≤ g) (ht : t ∈ Icc 0.5 (g-0.5)) (ht' : t ≤ 12.1)
    (h : (i:ℝ) ≤ (g-t)^2/2 ∧ (j:ℝ) ≤ ((g-t)^2-(g-t))/2 ∧
      (k:ℝ) ≤ t^2/2 ∧ (l:ℝ) ≤ (t^2-t)/2 ∧
      (m:ℝ) ≤ (g+3.7)^2/8 ∧ (n:ℝ) ≤ (g+3.7+4.2)^2/8) :
    barPrice g t B W ≤ wirePrice g t B W i j k l m n := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  have ht₀ : 0 ≤ t := by linarith only [ht.1]
  have ht₁ : 0 ≤ 12.1-t := sub_nonneg.mpr ht'
  have hg₀ : 0 ≤ g := by linarith only [hg]
  unfold barPrice capSum wirePrice
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (wire_kernel h₁ h₂) (by positivity))
    (mul_le_mul_of_nonneg_left (wire_kernel h₃ h₄) (by positivity)))
    (add_le_add (add_le_add (wire_far hW (by positivity) h₅) (wire_far hW (by positivity) h₆))
      (wire_far hB (by positivity) h₅))

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankBarTest.lean
section
/-! A sufficient test on two mass bounds and a single observation.
No discretization of the observations occurs in this upper test. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete Adjacent.Screened
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q c g t x B W Z : ℝ}

theorem remote_absorbed (hp : 1/Q₀ p ≤ W^2) (hB : priorRatio a p ≤ B^2)
    (hb : 0 ≤ priorRatio a p) (hq : p ≤ q)
    (hg : 8.4 ≤ g) (hG : g ≤ x) (b : ℝ) :
    omittedMass (Q₀ b/Q₀ p) (baseDistance x) +
    omittedMass (1/Q₀ p) (baseDistance x+4.2) +
    omittedMass (priorRatio a p*ratioQ p q) (baseDistance x) ≤
    omittedMass (W^2) (g+3.7) + omittedMass (W^2) (g+3.7+4.2) +
    omittedMass (B^2) (g+3.7) := by
  have h₀ : 8.4 ≤ g+3.7 := by linarith only [hg]
  have h₁ : g+3.7 ≤ baseDistance x :=
    le_max_of_le_right (by linarith only [hG])
  have h₂ : Q₀ b/Q₀ p ≤ W^2 :=
    (div_le_div_of_nonneg_right (show Q₀ b ≤ 1 from measureReal_le_one)
      (Geo.tpos classical p).le).trans hp
  have h₃ : priorRatio a p*ratioQ p q ≤ B^2 :=
    (mul_le_of_le_one_right hb (ratio_window classical hq).2).trans hB
  exact add_le_add (add_le_add (omitted_less h₀ h₁ h₂)
    (omitted_less (by linarith only [h₀]) (add_le_add h₁ le_rfl) hp))
    (omitted_less h₀ h₁ h₃)

theorem bar_exclude (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (6.45:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hW : 1/Q₀ p ≤ W^2) (hB : W^2 ≤ B^2 ∨ 7*10^6 ≤ B^2)
    (hg : 8.4 ≤ g) (hu : t ∈ Icc 0.5 (g-0.5))
    (hz : barPrice g t B W + τ p ≤ g/2-0.71) :
    μ T p q-μ T a p < g := by
  by_contra! hG
  have hw' : p ∈ Icc (0:ℝ) 34.5 := ⟨by linarith only [hw.1],hw.2⟩
  have h₁ : μ T p q-μ T a p ∈ Icc g 12.1 :=
    ⟨hG,(base_box ht (ho _ ht).1 (hc _ ht) (he _ ht) hw' ha hp hq hn hm).2.2.2.2⟩
  have h₂ := coefficient_range (pair ht (ho _ ht).1 (hc _ ht) (he _ ht) hw' ha hp hq hn hm).1 hw.2
  have hh : priorRatio a p ≤ B^2 := by
    rcases hB with hB|hB
    · have hv : Q₀ a-Q₀ p ≤ 1 := (sub_le_self _ (Geo.tpos classical p).le).trans measureReal_le_one
      exact (div_le_div_of_nonneg_right hv (Geo.tpos classical p).le).trans (hW.trans hB)
    exact h₂.2.trans hB
  have hj : 0 ≤ ratioQ p q := (ratio_window classical hm.1.le).1.le
  have hj' : 0 ≤ 1-ratioQ p q := sub_nonneg.mpr (ratio_window classical hm.1.le).2
  have h₃ := cap_sum h₂.1.le hj' hh (sub_le_self 1 hj) h₁ hu
  have h₄ := remote_absorbed hW hh h₂.1.le hm.1.le hg hG (leftN ht a)
  have hu' : t ∈ Icc 0.5 (μ T p q-μ T a p-0.5) :=
    ⟨hu.1,hu.2.trans (sub_le_sub_right hG _)⟩
  have h₅ : μ T p q-p-τ p+ratioQ p q*3.95 ≤ barPrice g t B W :=
    (base_high ht ho hc he hw' ha hp hq hn hm hu').trans (add_le_add h₃ h₄)
  have h₆ := (test_late ht (ho _ ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm).2
  let D := max (if 15.5 ≤ p then 4.6 else 4.2) (μ T p q-μ T a p-0.61)
  have hD : 7.79 ≤ D := le_max_of_le_right (by linarith only [hg,hG])
  have hv : 7.075/D ≤ 0.92 :=
    (div_le_iff₀ (show 0 < D by linarith only [hD])).mpr (by linarith only [hD])
  change p-(μ T p q+μ T a p)/2 < (7.075/D+0.5)/2 at h₆
  linarith only [hG,hv,h₆,h₅,hz,hj]

def barCell (c g : ℝ) :=
  ∃ B W t : ℝ, 0 < c ∧ 8.4 ≤ g ∧ t ∈ Icc 0.5 (g-0.5) ∧
    (∀ p ≤ c, 1/Q₀ p ≤ W^2) ∧ (W^2 ≤ B^2 ∨ 7*10^6 ≤ B^2) ∧
    barPrice g t B W + (if c ≤ 13.9 then 2.39 else 1.5) ≤ g/2-0.71

theorem bar_launch (c g B W t : ℝ) (r i j k l m n : ℕ)
    (hn : 0 ≤ B ∧ 0 ≤ W ∧ 0 < c ∧ 8.4 ≤ g ∧ t ∈ Icc 0.5 (g-0.5) ∧ t ≤ 12.1 ∧
      (W^2 ≤ B^2 ∨ 7*10^6 ≤ B^2) ∧ c^2/50 ≤ r ∧ c+25/c ≤ 25*(0.3989/5/2.72^r)*W^2)
    (hx : (i:ℝ) ≤ (g-t)^2/2 ∧ (j:ℝ) ≤ ((g-t)^2-(g-t))/2 ∧
      (k:ℝ) ≤ t^2/2 ∧ (l:ℝ) ≤ (t^2-t)/2 ∧
      (m:ℝ) ≤ (g+3.7)^2/8 ∧ (n:ℝ) ≤ (g+3.7+4.2)^2/8)
    (hu : wirePrice g t B W i j k l m n + (if c ≤ 13.9 then 2.39 else 1.5) ≤ g/2-0.71) :
    barCell c g := by
  obtain ⟨hB,hW,hc,hg,ht,ht',hb,hr,hw⟩ := hn
  exact ⟨B,W,t,hc,hg,ht,fun _ hp => bar_mass r hc hp hr hw,hb,
    (add_le_add (wire_price i j k l m n hB hW hg ht ht' hx) le_rfl).trans hu⟩

theorem bar_cell (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (6.45:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (h : barCell c g) (hu : p ≤ c) (hl : 13.9 < c → 13.9 ≤ p) :
    μ T p q-μ T a p < g := by
  obtain ⟨B,W,t,_,hg,ht',hW,hB,hz⟩ := h
  have hτ : τ p ≤ if c ≤ 13.9 then 2.39 else 1.5 := by
    split_ifs with hv
    · exact (excess_mono (p:=classical) rfl hw.1).trans (excess_limits (p:=classical) rfl).1.le
    exact (excess_mono (p:=classical) rfl (hl (lt_of_not_ge hv))).trans (excess_limits (p:=classical) rfl).2.le
  exact bar_exclude ht ho hc he hw ha hp hq hn hm (hW _ hu) hB hg ht'
    ((add_le_add le_rfl hτ).trans hz)

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankBarRows.lean
section
/-! The observation and two root bounds are constants on each of these
bands. Every rational comparison is checked with norm_num. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete Adjacent.Screened
set_option maxRecDepth 50000
set_option maxHeartbeats 24000000
set_option Elab.async false
set_option autoImplicit false

theorem bar800 : barCell 10 8.42 := by
  refine bar_launch 10 8.42 7 7 4.67 2 7 5 10 8 18 33 ?_ ?_ ?_
  · norm_num [Set.mem_Icc]
  · norm_num
  norm_num [wirePrice,wireKernel,wireFar,wireExp,farPolynomial]

theorem bar1112 : barCell 13.9 8.81 := by
  refine bar_launch 13.9 8.81 21 21 5.1 4 6 5 13 10 19 34 ?_ ?_ ?_
  · norm_num [Set.mem_Icc]
  · norm_num
  norm_num [wirePrice,wireKernel,wireFar,wireExp,farPolynomial]

theorem bar1384 : barCell 17.3 8.98 := by
  refine bar_launch 17.3 8.98 63 63 5.41 6 6 4 14 11 20 35 ?_ ?_ ?_
  · norm_num [Set.mem_Icc]
  · norm_num
  norm_num [wirePrice,wireKernel,wireFar,wireExp,farPolynomial]

theorem bar1600 : barCell 20 9.34 := by
  refine bar_launch 20 9.34 180 180 5.78 8 6 4 16 13 21 37 ?_ ?_ ?_
  · norm_num [Set.mem_Icc]
  · norm_num
  norm_num [wirePrice,wireKernel,wireFar,wireExp,farPolynomial]

theorem bar1788 : barCell 22.35 9.68 := by
  refine bar_launch 22.35 9.68 520 520 6.13 10 6 4 18 15 22 38 ?_ ?_ ?_
  · norm_num [Set.mem_Icc]
  · norm_num
  norm_num [wirePrice,wireKernel,wireFar,wireExp,farPolynomial]

theorem bar1956 : barCell 24.45 10 := by
  refine bar_launch 24.45 10 1450 1450 6.46 12 6 4 20 17 23 40 ?_ ?_ ?_
  · norm_num [Set.mem_Icc]
  · norm_num
  norm_num [wirePrice,wireKernel,wireFar,wireExp,farPolynomial]

theorem bar2400 : barCell 30 10.18 := by
  refine bar_launch 30 10.18 2650 35000 6.64 18 6 4 22 18 24 40 ?_ ?_ ?_
  · norm_num [Set.mem_Icc]
  · norm_num
  norm_num [wirePrice,wireKernel,wireFar,wireExp,farPolynomial]

theorem bar2760 : barCell 34.5 10.31 := by
  refine bar_launch 34.5 10.31 2650 750000 6.68 24 6 4 22 18 24 41 ?_ ?_ ?_
  · norm_num [Set.mem_Icc]
  · norm_num
  norm_num [wirePrice,wireKernel,wireFar,wireExp,farPolynomial]

theorem pressure_bins (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    Actual (fun x => ∃ i m j, coarseBin x i m j ∧ j ≤ pressureLast i) := by
  intro T ht a p q hw ha hp hq hn hm
  obtain ⟨i,m,j,h⟩ := gated_bins ho hc he T ht a p q hw ha hp hq hn hm
  refine ⟨i,m,j,h,?_⟩
  obtain ⟨hi,hm',hl,hr,_,hg,_,_,h₉⟩ := h
  change 5*(i:ℝ)+m ≤ 400*p at hl
  change 400*p ≤ 5*(i:ℝ)+m+1 at hr
  change 2100+(j:ℝ) ≤ 500*(μ T p q-μ T a p) at hg
  have hm₀ : (m:ℝ)+1 ≤ 5 := by exact_mod_cast hm'
  have hₚ : (i:ℝ) ≤ 80*p := by linarith only [hl,Nat.cast_nonneg (α:=ℝ) m]
  have hq' : 80*p ≤ (i:ℝ)+1 := by linarith only [hr,hm₀]
  unfold pressureLast
  split_ifs with h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  · simpa only [lastCandidate,if_pos h₀] using h₉
  all_goals
    have hₗ : 516 ≤ (i:ℝ) := by exact_mod_cast le_of_not_gt h₀
    have hw' : p ∈ Icc (6.45:ℝ) 34.5 := ⟨by linarith only [hₗ,hₚ],hw.2⟩
    have H {c g : ℝ} (hb : barCell c g) (hu : p ≤ c) (hv : 13.9 < c → 13.9 ≤ p) :=
      bar_cell ht ho hc he hw' ha hp hq hn hm hb hu hv
  · have hb : (i:ℝ)+1 ≤ 800 := by exact_mod_cast h₁
    have hgap := H bar800 (by linarith only [hb,hq']) (by intro h';linarith only [h'])
    have hⱼ : (j:ℝ) < 2110 := by linarith only [hgap,hg]
    have hⱼ' : j < 2110 := by exact_mod_cast hⱼ
    omega
  · have hb : (i:ℝ)+1 ≤ 1112 := by exact_mod_cast h₂
    have hgap := H bar1112 (by linarith only [hb,hq']) (by intro h';linarith only [h'])
    have hⱼ : (j:ℝ) < 2305 := by linarith only [hgap,hg]
    have hⱼ' : j < 2305 := by exact_mod_cast hⱼ
    omega
  · have hb : (i:ℝ)+1 ≤ 1384 := by exact_mod_cast h₃
    have hc' : 1112 ≤ (i:ℝ) := by exact_mod_cast le_of_not_gt h₂
    have hgap := H bar1384 (by linarith only [hb,hq']) (fun _ => by linarith only [hc',hₚ])
    have hⱼ : (j:ℝ) < 2390 := by linarith only [hgap,hg]
    have hⱼ' : j < 2390 := by exact_mod_cast hⱼ
    omega
  · have hb : (i:ℝ)+1 ≤ 1600 := by exact_mod_cast h₄
    have hc' : 1112 ≤ (i:ℝ) := by exact_mod_cast le_of_not_gt h₂
    have hgap := H bar1600 (by linarith only [hb,hq']) (fun _ => by linarith only [hc',hₚ])
    have hⱼ : (j:ℝ) < 2570 := by linarith only [hgap,hg]
    have hⱼ' : j < 2570 := by exact_mod_cast hⱼ
    omega
  · have hb : (i:ℝ)+1 ≤ 1788 := by exact_mod_cast h₅
    have hc' : 1112 ≤ (i:ℝ) := by exact_mod_cast le_of_not_gt h₂
    have hgap := H bar1788 (by linarith only [hb,hq']) (fun _ => by linarith only [hc',hₚ])
    have hⱼ : (j:ℝ) < 2740 := by linarith only [hgap,hg]
    have hⱼ' : j < 2740 := by exact_mod_cast hⱼ
    omega
  · have hb : (i:ℝ)+1 ≤ 1956 := by exact_mod_cast h₆
    have hc' : 1112 ≤ (i:ℝ) := by exact_mod_cast le_of_not_gt h₂
    have hgap := H bar1956 (by linarith only [hb,hq']) (fun _ => by linarith only [hc',hₚ])
    have hⱼ : (j:ℝ) < 2900 := by linarith only [hgap,hg]
    have hⱼ' : j < 2900 := by exact_mod_cast hⱼ
    omega
  · have hb : (i:ℝ)+1 ≤ 2400 := by exact_mod_cast h₇
    have hc' : 1112 ≤ (i:ℝ) := by exact_mod_cast le_of_not_gt h₂
    have hgap := H bar2400 (by linarith only [hb,hq']) (fun _ => by linarith only [hc',hₚ])
    have hⱼ : (j:ℝ) < 2990 := by linarith only [hgap,hg]
    have hⱼ' : j < 2990 := by exact_mod_cast hⱼ
    omega
  · have hb : (i:ℝ)+1 ≤ 2760 := by exact_mod_cast hi
    have hc' : 1112 ≤ (i:ℝ) := by exact_mod_cast le_of_not_gt h₂
    have hgap := H bar2760 (by linarith only [hb,hq']) (fun _ => by linarith only [hc',hₚ])
    have hⱼ : (j:ℝ) < 3055 := by linarith only [hgap,hg]
    have hⱼ' : j < 3055 := by exact_mod_cast hⱼ
    omega

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankPosterior.lean
section
/-! E.17 mean-risk calculation. Split the actual shifted Gaussian
signal law into the central packet and two exterior laws. Both exterior
bounds are consequences of the optimal-policy mean risk. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Adjacent.OneSided.LaterVerified.Restored
set_option maxRecDepth 50000
set_option maxHeartbeats 9300000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a p q z : ℝ}

def signal (T : ℝ → ℝ) (a p : ℝ) :=
  Adjacent.OneSided.LaterVerified.Restored.law classical T (μ T a p)
def past (T : ℝ → ℝ) (a p : ℝ) :=
  Adjacent.OneSided.LaterVerified.Restored.part classical T (μ T a p) (Iic a)
def future (T : ℝ → ℝ) (a p : ℝ) :=
  Adjacent.OneSided.LaterVerified.Restored.part classical T (μ T a p) (Ioi p)
def weight (a p : ℝ) := classical.source.real (Ioc a p)
def backMass (a : ℝ) := classical.source.real (Iic a)

theorem shift_mean_risk (ht : T ∈ classical.canonical) (a p : ℝ) :
    R (post (signal T a p)) 0=R (classical.fit T) (μ T a p) := by
  rw [signal,law_post ht]
  unfold R
  apply integral_congr_ae
  filter_upwards with z
  simp only [zero_add]
  ring

theorem early_mass (ha : a ≤ 34.5) (hp : 1 ≤ p) (h : 4.2 < p-a) :
    Real.exp (-40) ≤ weight a p := by
  let x := max 1 (a+1)
  have hx : 1 ≤ x := le_max_left ..
  have hx' : a+1 ≤ x := le_max_right ..
  have hx'' : x ≤ 35.5 := max_le (by norm_num) (by linarith only [ha])
  have hv : x ≤ p := max_le hp (by linarith only [h])
  have he : x^2/50+3 ≤ (80:ℝ)/2 := by
    linarith only [pow_le_pow_left₀ (by linarith only [hx] : 0 ≤ x) hx'' 2]
  have hm := cell_mass (p:=classical) (L:=x-a) (q:=p-x) rfl hx
    (by linarith only [hx']) (sub_nonneg.mpr hv) he
  rw [sub_sub_cancel,show x+(p-x)=p by ring,show (-80:ℝ)/2 = -40 by norm_num] at hm
  exact hm.le

theorem Window.exp_mass (w : Window T a p) (ha : a ≤ 34.5) (hp : 0 ≤ p) :
    Real.exp (-40) ≤ weight a p := by
  rcases le_or_gt 1 p with hh|hh
  · exact early_mass ha hh w.growth
  have he := reverse_int (p:=classical) rfl w.order (fun _ => 1)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at he
  unfold weight
  rw [←he]
  exact early_mass (by linarith only [hp]) (by linarith only [w.growth,hh])
    (by linarith only [w.growth])

theorem Window.mean_risk (w : Window T a p) (ht : T ∈ classical.canonical)
    (h : cheap T a p) :
    R (post (signal T a p)) 0 ≤ 0.30 := by
  obtain ⟨x,hx,hz⟩ := Outer.Debit.Late.realizes classical w.branch w.order
  rw [piece_mean] at hz
  have he := h x hx
  rw [hz] at he
  rw [shift_mean_risk ht,μ]
  exact he.le.trans (by norm_num)

theorem Window.tail_support (w : Window T a p) (ht : T ∈ classical.canonical)
    (ha : 4.2 < T a-leftSignal T a) :
    (∀ᵐ y ∂future T a p, 4.2 ≤ y) ∧ (∀ᵐ y ∂past T a p, 4.2 ≤ -y) := by
  have hm := ordered_policy ht
  have hs : Measurable (fun x => T x-μ T a p) := ht.1.sig.sub measurable_const
  constructor
  · apply (ae_map_iff hs.aemeasurable measurableSet_Ici).mpr
    filter_upwards [ae_cond_mem measurableSet_Ioi] with x hx
    change 4.2 ≤ T x-μ T a p
    unfold μ
    linarith only [w.jump,w.mean_limits.2.1,hm (le_of_lt hx)]
  have he : ∀ᵐ y ∂past T a p, y ≤ -4.2 := by
    apply (ae_map_iff hs.aemeasurable measurableSet_Iic).mpr
    have hx : ∀ᵐ x ∂classical.source, x ≠ a := by simp [ae_iff]
    filter_upwards [ae_cond_mem measurableSet_Iic,hx.filter_mono cond_absolutelyContinuous.ae_le]
      with x hx he'
    have hh : T x ≤ leftSignal T a := le_csSup (hm.map_bddAbove bddAbove_Iio)
      (mem_image_of_mem T (lt_of_le_of_ne hx he'))
    change T x-μ T a p ≤ -4.2
    unfold μ
    linarith only [ha,w.mean_limits.1,hh]
  exact he.mono fun _ hy => by linarith only [hy]

theorem Window.law_bounds (w : Window T a p) (ht : T ∈ classical.canonical)
    (ha : 4.2 < T a-leftSignal T a) (h₀ : a ≤ 34.5) (hp : 0 ≤ p)
    (h : cheap T a p) :
    (∀ z ≤ 1.65, exterior (future T a p) (Q₀ p) (weight a p) z ≤ 8*Real.exp (4.2*(z-1.65))) ∧
    (∀ z ≥ -1.65, exterior (past T a p) (backMass a) (weight a p) z ≤
        8*Real.exp (-4.2*(z+1.65))) ∧
    (∫ z in Ici 0, (max (-post (signal T a p) z) 0)^2 ∂noise) < 0.000059 ∧
    (∀ z, |post (signal T a p) z| ≤ 2*|z|+11) := by
  letI : IsProbabilityMeasure (signal T a p) :=
    (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (past T a p) :=
    part_probability ht (Saving.split_mass classical a).1 _
  letI : IsProbabilityMeasure (future T a p) :=
    part_probability ht (part_right classical p) _
  letI := w.probability ht
  have hm : Blend (signal T a p) (centered T a p) (future T a p) (past T a p)
      (weight a p) (Q₀ p) (backMass a) := part_blend ht w.order _
  obtain ⟨hr,hl⟩ := w.tail_support ht ha
  have hn := w.narrow ht
  have hb := w.exp_mass h₀ hp
  have hj := w.mean_risk ht h
  obtain ⟨h₁,h₂⟩ := hm.transport hn hr hl hb hj
  exact ⟨h₁,h₂,loss_half hm hn hr hl hb hj,fun z => hn.global hb (hm.major z).1⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankFour.lean
section
/-! Center each packet at its own signal mean, so the two central
conditional laws are independent of the observation. The opposite
estimate follows by reversing all four summands at the true mean gap. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Adjacent.OneSided.LaterVerified.Restored
set_option maxRecDepth 50000
set_option maxHeartbeats 9300000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a p q z g A D M N : ℝ}
variable {Φ U V ρ ξ : Measure ℝ}

theorem shift_part (ht : T ∈ classical.canonical) (l r : ℝ) (S : Set ℝ) :
    Adjacent.shifted (Adjacent.OneSided.LaterVerified.Restored.part classical T r S) (r-l) =
      Adjacent.OneSided.LaterVerified.Restored.part classical T l S := by
  unfold Adjacent.shifted Adjacent.OneSided.LaterVerified.Restored.part
  rw [Measure.map_map (by fun_prop) (ht.1.sig.fun_sub measurable_const)]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring

theorem four_cells (ht : T ∈ classical.canonical) (w : Window T a p) (v : Window T p q)
    (ha : 4.2 < T a-leftSignal T a) :
    Four (signal T a p) (centered T a p) (centered T p q) (future T p q) (past T a p)
      (μ T p q-μ T a p) (weight a p) (weight p q) (Q₀ q) (backMass a) := by
  have hs : Measurable (fun x => T x-μ T a p) := ht.1.sig.sub measurable_const
  refine ⟨(by norm_num : (0:ℝ) ≤ 4.2).trans (jump_gap w v).le,
    Outer.interval_mass_pos classical w.order,Outer.interval_mass_pos classical v.order,
    measureReal_nonneg,measureReal_nonneg,(w.tail_support ht ha).2,(v.tail_support ht w.jump).1,?_⟩
  unfold signal centered future past weight Q₀ Geo.tail backMass
  rw [shift_part ht,shift_part ht,part_rescale T _ (part_middle classical w.order) ht.1.sig,
    part_rescale T _ (part_middle classical v.order) ht.1.sig,part_rescale T _ (part_right classical q) ht.1.sig,
    part_rescale T _ (Saving.split_mass classical a).1 ht.1.sig,
    ←Measure.map_add _ _ hs,←Measure.map_add _ _ hs,←Measure.map_add _ _ hs,
    ←Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    Ioc_union_Ioc_eq_Ioc w.order.le v.order.le,
    ←Measure.restrict_union Ioc_disjoint_Ioi_same measurableSet_Ioi,
    Ioc_union_Ioi_eq_Ioi (w.order.trans v.order).le,
    ←compl_Ioi,Measure.restrict_add_restrict_compl measurableSet_Ioi]
  rfl

theorem shift_reversed (U : Measure ℝ) (g : ℝ) :
    Adjacent.turn (Adjacent.shifted U g) g = Adjacent.turn U 0 := by
  unfold Adjacent.turn Adjacent.shifted
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring

theorem reversed_shift (U : Measure ℝ) (g : ℝ) :
    Adjacent.turn U g = Adjacent.shifted (Adjacent.turn U 0) g := by
  unfold Adjacent.turn Adjacent.shifted
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring

theorem signal_reverse (ht : T ∈ classical.canonical) (a p q : ℝ) :
    Adjacent.turn (signal T a p) (μ T p q-μ T a p) = Adjacent.turn (signal T p q) 0 := by
  unfold Adjacent.turn signal Adjacent.OneSided.LaterVerified.Restored.law
  rw [Measure.map_map (by fun_prop) (ht.1.sig.fun_sub measurable_const),
      Measure.map_map (by fun_prop) (ht.1.sig.fun_sub measurable_const)]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring

theorem reversed_four (h : Four Φ U V ρ ξ g A D M N) :
    Four (Adjacent.turn Φ g) (Adjacent.turn V 0) (Adjacent.turn U 0)
      (Adjacent.turn ξ 0) (Adjacent.turn ρ 0) g D A N M := by
  refine ⟨h.gap,h.second,h.first,h.left,h.right,?_,?_,?_⟩
  · rw [Adjacent.turn,ae_map_iff (by fun_prop) (measurableSet_le measurable_const (by fun_prop))]
    filter_upwards [h.after] with x hx
    simpa using hx
  · rw [Adjacent.turn,ae_map_iff (by fun_prop) measurableSet_Ici]
    filter_upwards [h.before] with x hx
    simpa using hx
  have he (α β : Measure ℝ) : Adjacent.turn (α+β) g = Adjacent.turn α g+Adjacent.turn β g :=
    Measure.map_add _ _ (by fun_prop)
  have he' (m : ℝ) (α : Measure ℝ) :
      Adjacent.turn (ENNReal.ofReal m • α) g=ENNReal.ofReal m • Adjacent.turn α g := by
    unfold Adjacent.turn
    rw [Measure.map_smul _ (by fun_prop)]
  rw [h.eq,he,he,he,he',he',he',he',shift_reversed,shift_reversed,reversed_shift U,
    reversed_shift ξ]
  ac_rfl

theorem exterior_reverse (U : Measure ℝ) (m a z : ℝ) :
    exterior (Adjacent.turn U 0) m a z = exterior U m a (-z) := by
  rw [Adjacent.exterior,Adjacent.exterior,Adjacent.turn,integral_map (by fun_prop)
    (Continuous.aestronglyMeasurable (by fun_prop))]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [zero_sub,abs_neg,neg_sq,neg_mul,mul_neg]

theorem posterior_reverse (U : Measure ℝ) (z : ℝ) :
    post (Adjacent.turn U 0) z = -post U (-z) := by
  have hm : Wits.Gaussian.M (Adjacent.turn U 0) z = -Wits.Gaussian.M U (-z) := by
    rw [Wits.Gaussian.M,Wits.Gaussian.M,Adjacent.turn,integral_map (by fun_prop)
      (Continuous.aestronglyMeasurable (continuous_id'.fun_mul (Wcont z))),←integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    have hw : Wits.Gaussian.W z (-x)=Wits.Gaussian.W (-z) x := by
      simpa only [zero_sub,neg_neg] using turn_W (-z) x 0
    simp only [zero_sub,hw,neg_mul]
  have hz : Z (Adjacent.turn U 0) z = Z U (-z) := by
    simpa only [zero_sub,neg_neg] using turn_Z U (-z) 0
  rw [post,post,hm,hz,neg_div]

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankFacing.lean
section
/-! Both positive facing half-lines in the mean-risk table. The
second inequality uses a reversed observation and the reciprocal mass
ratio, not a symmetry assumption on the optimal policy. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Adjacent.OneSided.LaterVerified.Restored
set_option maxRecDepth 50000
set_option maxHeartbeats 9400000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a p q z g A D M N : ℝ}
variable {Φ U V ρ ξ : Measure ℝ}

def facingFloor (P g z : ℝ) :=
  max (P*(g-capB (g-z))-capB 0-8*cab g*Real.exp (-4.2*(z+1.65))/0.9949) 0

def facingRoof (P g z : ℝ) :=
  (1-P)*capB z+P*(g+capB (z-g)+8*cab g*Real.exp (4.2*(z-g-1.65))/0.9949)

def Facing (H : ℝ → ℝ) (ν τ : Measure ℝ) (r g : ℝ) :=
  ∀ z ∈ Icc (0:ℝ) (g+1.65),
    let P := doubleP ν τ r g z
    max (H z) 0 ∈ Icc (facingFloor P g z) (facingRoof P g z)

theorem both_facing [IsProbabilityMeasure Φ] [IsProbabilityMeasure U]
    [IsProbabilityMeasure V] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    (h : Four Φ U V ρ ξ g A D M N) (hu : Narrow U 0.0102) (hv : Narrow V 0.0102)
    (hr : ∀ t ≤ 1.65, exterior ρ M D t ≤ 8*Real.exp (4.2*(t-1.65)))
    (hl : ∀ t ≥ -1.65, exterior ξ N A t ≤ 8*Real.exp (-4.2*(t+1.65))) :
    Facing (post Φ) U V (D/A) g ∧
    Facing (post (Adjacent.turn Φ g)) (Adjacent.turn V 0) (Adjacent.turn U 0) (A/D) g := by
  refine ⟨fun _ hz => h.between hu hv hz.1 hz.2 hr hl,?_⟩
  intro z hz
  refine (reversed_four h).between (narrow_turn_tight hv) (narrow_turn_tight hu)
    hz.1 hz.2 ?_ ?_
  · intro t ht
    rw [exterior_reverse]
    have hm := hl (-t) (by linarith only [ht])
    rwa [show 4.2*(t-1.65) = (-4.2:ℝ)*(-t+1.65) by ring]
  intro t ht
  rw [exterior_reverse]
  have hm := hr (-t) (by linarith only [ht])
  rwa [show (-4.2:ℝ)*(t+1.65) = 4.2*(-t-1.65) by ring]

theorem physical_facing (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    let g := μ T p q-μ T a p
    let U := centered T a p
    let V := centered T p q
    let l := μ T a p
    let r := μ T p q
    Facing (fun z => classical.fit T (l+z)-l) U V (weight p q/weight a p) g ∧
    Facing (fun z => r-classical.fit T (r-z)) (Adjacent.turn V 0) (Adjacent.turn U 0)
      (weight a p/weight p q) g := by
  obtain ⟨w,v⟩ := pair ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  have hₐ := ray_jump ht ho hc he (hn.1.le.trans hw.2) (by linarith only [hw.1]) ha hp hn
  have hl := (quantitative ht (ho T ht).1 (hc _ ht) (he _ ht) hw.1
    (hn.1.le.trans hw.2) ha hp hn).1
  have hr := (quantitative ht (ho T ht).1 (hc _ ht) (he _ ht) (hw.1.trans hm.1.le) hw.2 hp hq hm).1
  have hu := (w.law_bounds ht hₐ (hn.1.le.trans hw.2) hw.1 hl).2.1
  have hv := (v.law_bounds ht w.jump hw.2 (hw.1.trans hm.1.le) hr).1
  letI : IsProbabilityMeasure (signal T a p) :=
    (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (past T a p) :=
    part_probability ht (Saving.split_mass classical a).1 _
  letI : IsProbabilityMeasure (future T p q) :=
    part_probability ht (part_right classical q) _
  letI := w.probability ht
  letI := v.probability ht
  have h := both_facing (four_cells ht w v hₐ) (w.narrow ht) (v.narrow ht) hv hu
  rw [signal_reverse ht] at h
  have hb : post (Adjacent.turn (signal T p q) 0) =
      fun z => μ T p q-classical.fit T (μ T p q-z) := by
    funext z
    rw [posterior_reverse,signal,law_post ht,neg_sub,sub_eq_add_neg (μ T p q) z]
  rw [hb,signal,law_post ht] at h
  exact h

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankHalfCost.lean
section
/-! Each directional half-risk is the positive posterior contribution
plus an omitted term strictly below 0.000059. The four omitted terms
enter the offset test in two differences, not as four absolute errors. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Adjacent.OneSided.LaterVerified.Restored
set_option maxRecDepth 50000
set_option maxHeartbeats 8600000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a p q g A M N : ℝ} {Φ U ρ ξ : Measure ℝ}

theorem reversed_blend (h : Blend Φ U ρ ξ A M N) :
    Blend (Adjacent.turn Φ 0) (Adjacent.turn U 0)
      (Adjacent.turn ξ 0) (Adjacent.turn ρ 0) A N M := by
  refine ⟨h.mass,h.neg,h.pos,?_⟩
  have hm : Measurable (fun x : ℝ => 0-x) := by fun_prop
  rw [Adjacent.turn,h.eq,Measure.map_add _ _ hm,Measure.map_add _ _ hm,
    Measure.map_smul,Measure.map_smul,Measure.map_smul]
  unfold Adjacent.turn
  ac_rfl
  all_goals exact Measurable.aemeasurable (by fun_prop)

theorem reversed_risk (Φ : Measure ℝ) [IsProbabilityMeasure Φ] :
    R (post (Adjacent.turn Φ 0)) 0=R (post Φ) 0 := by
  have hm : noise.map (fun x => -x) = noise := Remote.reflect_map _
  have hi : Continuous (fun z => (post Φ z)^2) := (post_cont _).pow _
  unfold R
  simp only [zero_add,zero_sub,neg_sq,posterior_reverse]
  unfold noise at hm
  conv_rhs => rw [←hm]
  rw [integral_map (by fun_prop) hi.aestronglyMeasurable]

theorem reversed_loss [IsProbabilityMeasure Φ] [IsProbabilityMeasure U]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    (h : Blend Φ U ρ ξ A M N) (hu : Narrow U 0.0102)
    (hr : ∀ᵐ y ∂ρ, 4.2 ≤ y) (hl : ∀ᵐ y ∂ξ, 4.2 ≤ -y)
    (ha : Real.exp (-40) ≤ A) (ht : R (post Φ) 0 ≤ 0.30) :
    (∫ z in Ici 0, (max (-post (Adjacent.turn Φ 0) z) 0)^2 ∂noise) < 0.000059 := by
  refine loss_half (reversed_blend h) (narrow_turn_tight hu) ?_ ?_ ha ?_
  · rw [Adjacent.turn,ae_map_iff (by fun_prop) measurableSet_Ici]
    filter_upwards [hl] with x hx
    simpa using hx
  · rw [Adjacent.turn,ae_map_iff (by fun_prop) (measurableSet_le measurable_const (by fun_prop))]
    filter_upwards [hr] with x hx
    simpa using hx
  rwa [reversed_risk]

def halfPaid (Φ : Measure ℝ) := ∫ z in Ioi 0, (max (post Φ z) 0)^2 ∂noise

def paidMean (T : ℝ → ℝ) (a p : ℝ) :=
  halfPaid (Adjacent.turn (signal T a p) 0) + halfPaid (signal T a p)

theorem positive_residual (Φ : Measure ℝ) [IsProbabilityMeasure Φ]
    (hg : ∀ z, |post Φ z| ≤ 2*|z|+11)
    (hl : (∫ z in Ici 0, (max (-post Φ z) 0)^2 ∂noise) < 0.000059) :
    (∫ z in Ioi 0, (post Φ z)^2 ∂noise)-halfPaid Φ ∈ Ico (0:ℝ) 0.000059 := by
  have hi : Integrable (fun z => (post Φ z)^2) noise := by
    simpa only [zero_add,zero_sub,neg_sq] using!
      R_integrable (post_cont Φ) (by norm_num : (0:ℝ) ≤ 11) hg 0
  have hn : Integrable (fun z => (max (-post Φ z) 0)^2) noise := by
    have hc := post_cont Φ
    refine hi.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    rcases le_total 0 (post Φ z) with h|h
    · rw [max_eq_right (neg_nonpos.mpr h),sq,zero_mul]
      exact sq_nonneg _
    rw [max_eq_left (neg_nonneg.mpr h),neg_sq]
  have he (z : ℝ) : (max (post Φ z) 0)^2=(post Φ z)^2-(max (-post Φ z) 0)^2 := by
    rcases le_total 0 (post Φ z) with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
      ring
    rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring
  unfold halfPaid
  simp_rw [he]
  rw [integral_sub hi.integrableOn hn.integrableOn,sub_sub_cancel]
  exact ⟨integral_nonneg (fun _ => sq_nonneg _),
    (integral_mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
      (.of_forall fun _ => sq_nonneg _) hn.integrableOn).trans_lt hl⟩

theorem Window.mean_residual (w : Window T a p) (ht : T ∈ classical.canonical)
    (ha : 4.2 < T a-leftSignal T a) (h₀ : a ≤ 34.5) (hp : 0 ≤ p)
    (h : cheap T a p) :
    R (classical.fit T) (μ T a p)-paidMean T a p ∈ Ico (0:ℝ) 0.000118 := by
  letI : IsProbabilityMeasure (signal T a p) :=
    (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (past T a p) :=
    part_probability ht (Saving.split_mass classical a).1 _
  letI : IsProbabilityMeasure (future T a p) :=
    part_probability ht (part_right classical p) _
  letI := w.probability ht
  have hm : Blend (signal T a p) (centered T a p) (future T a p) (past T a p)
      (weight a p) (Q₀ p) (backMass a) := part_blend ht w.order _
  obtain ⟨hr,hl⟩ := w.tail_support ht ha
  obtain ⟨_,_,hc,hg⟩ := w.law_bounds ht ha h₀ hp h
  have hs := reversed_loss hm (w.narrow ht) hr hl (w.exp_mass h₀ hp) (w.mean_risk ht h)
  have hg' (z : ℝ) : |post (Adjacent.turn (signal T a p) 0) z| ≤ 2*|z|+11 := by
    rw [posterior_reverse,abs_neg,←abs_neg z]
    exact hg _
  have h₁ := positive_residual _ hg hc
  have h₂ := positive_residual _ hg' hs
  have he := halves hg
  simp_rw [←posterior_reverse] at he
  rw [←shift_mean_risk ht,he,paidMean]
  exact ⟨by linarith only [h₁.1,h₂.1],by linarith only [h₁.2,h₂.2]⟩

theorem offset_from_halves (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    let g := μ T p q-μ T a p
    let e := p-(μ T a p+μ T p q)/2
    ∃ C ∈ creditRange classical a p p, ∃ D ∈ creditRange classical p q p,
      |0.08*g*e-(paidMean T p q-paidMean T a p+C-D)| < 0.000118 := by
  obtain ⟨w,v⟩ := pair ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  have hₐ := ray_jump ht ho hc he (hn.1.le.trans hw.2) (by linarith only [hw.1]) ha hp hn
  have hl := (quantitative ht (ho T ht).1 (hc _ ht) (he _ ht) hw.1
    (hn.1.le.trans hw.2) ha hp hn).1
  have hr := (quantitative ht (ho T ht).1 (hc _ ht) (he _ ht) (hw.1.trans hm.1.le) hw.2 hp hq hm).1
  have hu := w.mean_residual ht hₐ (hn.1.le.trans hw.2) hw.1 hl
  have hv := v.mean_residual ht w.jump hw.2 (hw.1.trans hm.1.le) hr
  obtain ⟨C,hC,D,hD,_,_,e⟩ := both_ties ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  refine ⟨C,hC,D,hD,abs_lt.mpr ?_⟩
  dsimp only [μ] at hu hv ⊢
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2,e]

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
