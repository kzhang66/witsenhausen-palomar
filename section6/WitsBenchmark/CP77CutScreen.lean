/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP66CutBase_T
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

-- V14RankShortcut.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.Screened
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open TableBound
/-! Bound the incident term at a freely chosen observation cut, using
the derivative integral rather than a full trapezoid sum. The proof
extends the old width estimate to any point between the two supports. -/
def price (j G t : ℝ) :=
  j*(G+1)*(t+0.5)/0.08 * bell (G-t)*(1+0.0441*exp ((G-t)/2))

theorem slope_positive (hy : y < t) (ht : t ≤ G-0.5)
    (hr : ∀ᵐ v ∂ν, |v-G| ≤ 0.5) :
    0 ≤ deriv (density ν) y := by
  rw [(first_deriv ν y).deriv]
  apply integral_nonneg_of_ae
  filter_upwards [hr] with v hv
  exact mul_nonneg (by linarith only [ht,hy,(abs_le.mp hv).1]) (gaussianPDFReal_nonneg ..)

theorem width (hg : 4.2 ≤ G) (hy : y < t) (ht : t ∈ Icc 0.5 (G-0.5))
    (hu : |u| ≤ 0.5) (hv : |v-G| ≤ 0.5) :
    poly (y-u) (v-y) ≤ (G+1)*(t+0.5)*(v-y) := by
  obtain ⟨h1,h2⟩ := abs_le.mp hu
  obtain ⟨h3,h4⟩ := abs_le.mp hv
  have hv' : 0 ≤ v-y := by linarith only [hy,ht.2,h3]
  have ht' : 0 ≤ t+0.5 := by linarith only [ht.1]
  rw [poly,mul_assoc (G+1)]
  exact mul_le_mul_of_nonneg_left
    ((sub_le_self _ zero_le_one).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hy,h1] : y-u ≤ t+0.5) hv'))
    (by linarith only [hg,h2,h3] : 0 ≤ y-u+(v-y)) |>.trans
      (mul_le_mul_of_nonneg_right (by linarith only [h1,h4] : y-u+(v-y) ≤ G+1)
        (mul_nonneg ht' hv'))

theorem numerator_upper (h : enclosed μ m) (k : enclosed ν m) (hg : 4.2 ≤ G)
    (hl : ∀ᵐ u ∂μ, |u| ≤ 0.5) (hr : ∀ᵐ v ∂ν, |v-G| ≤ 0.5)
    (hy : y < t) (ht : t ∈ Icc 0.5 (G-0.5)) :
    unitFactor*numerator μ ν y ≤ Z μ y*((G+1)*(t+0.5)*deriv (density ν) y) := by
  let F (w : ℝ × ℝ) := Wits.Gaussian.W y w.1*Wits.Gaussian.W y w.2*poly (y-w.1) (w.2-y)
  have hi : Integrable F (μ.prod ν) := compact_int (isCompact_Icc.prod isCompact_Icc)
    (h.prod k) (by unfold F Wits.Gaussian.W poly;fun_prop)
  have hx := h.int_real (f:=Wits.Gaussian.W y) (by unfold Wits.Gaussian.W;fun_prop)
  have hj := hx.mul_prod ((first_int ν y).const_mul ((G+1)*(t+0.5)))
  have he : numerator μ ν y = ∫ w, F w ∂μ.prod ν := (integral_prod_symm _ hi).symm
  rw [he,← integral_const_mul,(first_deriv ν y).deriv,← integral_const_mul]
  unfold Z
  rw [← integral_prod_mul]
  apply integral_mono_ae (hi.const_mul _) hj
  have hm : ∀ᵐ w ∂μ.prod ν, |w.1| ≤ 0.5 ∧ |w.2-G| ≤ 0.5 := by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_le measurable_fst.abs measurable_const).inter
      (measurableSet_le (measurable_snd.sub measurable_const).abs measurable_const))).mpr
    filter_upwards [hl] with u hu
    filter_upwards [hr] with v hv using ⟨hu,hv⟩
  filter_upwards [hm] with w hw
  change unitFactor*F w ≤ Wits.Gaussian.W y w.1*((G+1)*(t+0.5)*firstKernel y w.2)
  unfold F
  rw [firstKernel,Wits.Gaussian.normalize]
  have ha := mul_le_mul_of_nonneg_left (width hg hy ht hw.1 hw.2)
    (mul_nonneg norm_pos.le (mul_nonneg (Wpos y w.1).le (Wpos y w.2).le))
  linarith only [ha]

theorem price_at (h : Narrow μ 0.011) (ht : t ≤ G-0.5) :
    density (turn μ G) t ≤ bell (G-t)*(1+0.0441*exp ((G-t)/2)) := by
  have hp : 0 ≤ G-t := by linarith only [ht]
  refine le_trans (le_of_eq ?_) (h.outer_cost hp)
  rw [density,turn,integral_map (by fun_prop) (section_int _ _).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with v
  rw [translated_bell,←bell_neg (G-t-v),show t-(G-v)= -(G-t-v) by ring]

theorem left_point (h : enclosed μ m) (k : enclosed ν m)
    (hb : 0 < b) (hj : 0 < j) (hg : 4.2 ≤ G)
    (hl : ∀ᵐ u ∂μ, |u| ≤ 0.5) (hr : ∀ᵐ v ∂ν, |v-G| ≤ 0.5)
    (ht : t ∈ Icc 0.5 (G-0.5)) (hy : y < t) :
    max (realForce μ ν b j y) 0 ≤ j*(G+1)*(t+0.5)/0.08 * deriv (density ν) y := by
  have hc : 0 < G := by linarith
  have hd := slope_positive hy ht.2 hr
  have ht₀ : 0 < t := by linarith only [ht.1]
  have ha := numerator_upper h k hg hl hr hy ht
  have hu := Zpos μ y
  have hv := Zpos ν y
  refine max_le ?_ (by positivity)
  rw [realForce,div_le_iff₀ (by positivity)]
  rw [show unitFactor*b*j/0.08 * numerator μ ν y =
    b*j/0.08 * (unitFactor*numerator μ ν y) by ring]
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ b*j/0.08)).trans ?_
  rw [mul_add _ (b*Z μ y)]
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (by positivity))
  ring

theorem left_bound (hl : Narrow μ 0.011) (hr : Narrow ν 0.011)
    (hb : 0 < b) (hj : 0 < j) (hg : 4.2 ≤ G) (hh : G ≤ 12.1) (ht : t ∈ Icc 0.5 (G-0.5)) :
    (∫ y in Iio t, max (realForce μ (turn ν G) b j y) 0) ≤ price j G t := by
  have hh' : G ∈ Icc 0 12.1 := ⟨by linarith,hh⟩
  obtain ⟨h,k⟩ := signals_span hh' hl.limit (turn_limit hr G)
  have hi := ((derivative_int (turn ν G)).const_mul (j*(G+1)*(t+0.5)/0.08)).integrableOn
    (s:=Iio t)
  refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _) hi ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy using
      left_point h k hb hj hg hl.limit (turn_limit hr G) ht hy
  rw [integral_const_mul,derivative_mass,price,mul_assoc _ (bell _)]
  have hp : 0 < G := by linarith
  have ht₀ : 0 < t := by linarith only [ht.1]
  exact mul_le_mul_of_nonneg_left (price_at hr ht.2) (by positivity)

theorem right_bound (hl : Narrow μ 0.011) (hr : Narrow ν 0.011)
    (hb : 0 < b) (hj : 0 < j) (hg : 4.2 ≤ G) (hh : G ≤ 12.1) (ht : t ∈ Icc 0.5 (G-0.5)) :
    (∫ y in Ioi (G-t), max (realForce μ (turn ν G) b j y) 0) ≤ price b G t := by
  have hh' : G ∈ Icc 0 12.1 := ⟨by linarith,hh⟩
  obtain ⟨h,k⟩ := signals_span hh' hl.limit (turn_limit hr G)
  refine le_trans (le_of_eq ?_) (left_bound hr hl hj hb hg hh ht)
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Iio,
    ←integral_sub_left_eq_self _ volume G]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y < t
  · rw [indicator_of_mem (show G-y ∈ Ioi (G-t) from by rw [mem_Ioi];linarith),
      indicator_of_mem (mem_Iio.mpr hy),turn_force h k]
  rw [indicator_of_notMem (show G-y ∉ Ioi (G-t) from by rw [mem_Ioi];linarith),
    indicator_of_notMem (show y ∉ Iio t from hy)]

theorem whole (hl : Narrow μ 0.011) (hr : Narrow ν 0.011)
    (hb : 0 < b) (hj : 0 < j) (hg : G ∈ Icc (4.2:ℝ) 12.1) (ht : t ∈ Icc 0.5 (G-0.5))
    (hf : Integrable (realForce μ (turn ν G) b j)) :
    (∫ y, max (realForce μ (turn ν G) b j y) 0) ≤ price j G t + price b G (G-t) := by
  have hi : Integrable (fun y => max (realForce μ (turn ν G) b j y) 0) :=
    hf.sup (integrable_zero ..)
  have hh := right_bound hl hr hb hj hg.1 hg.2 (t:=G-t)
    ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  rw [sub_sub_cancel] at hh
  have hk := left_bound hl hr hb hj hg.1 hg.2 ht
  rw [Measure.restrict_congr_set Iio_ae_eq_Iic] at hk
  rw [← integral_add_compl (s:=Iic t) measurableSet_Iic hi,compl_Iic]
  exact add_le_add hk hh

end Wits.Gaussian.V14.Adjacent.Screened

end
end
-- V14RankFloor.lean
section
/-! E.17. A lower bound in the positive core before the Hermite estimates.
Tangent inequalities are applied separately to the two incident laws.
The resulting expression is concave in each prior mass. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.Screened
open Parameters Transfer Central Local TableBound
open Real (exp)
set_option maxHeartbeats 7600000
set_option maxRecDepth 30000
set_option Elab.async false
set_option autoImplicit false
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {u v y z t a b c d j x A B G : ℝ}

theorem poly_tangent (x y a : ℝ) (hy : 0 ≤ y) :
    poly a y + (2*a*y+y^2-1)*(x-a) ≤ poly x y := by
  unfold poly
  linarith only [mul_nonneg (sq_nonneg (x-a)) hy]

theorem poly_tangent_positive (ha : 0.6 ≤ a) (hy : 0.6 ≤ y) :
    0 ≤ 2*a*y+y^2-1 := by
  have hp : 0 ≤ (0.6:ℝ) := by norm_num
  linarith only [mul_le_mul ha hy hp (hp.trans ha),pow_le_pow_left₀ hp hy 2]

theorem one_population (h : Narrow μ 0.0102) (ha : 0.6 ≤ a) (hy : 0.6 ≤ y)
    (hx : a ≤ z-capB z) :
    Z μ z * poly a y ≤ ∫ u, Wits.Gaussian.W z u * poly (z-u) y ∂μ := by
  let C := 2*a*y+y^2-1
  have hp := poly_tangent_positive ha hy
  have ht : Wits.Gaussian.M μ z ≤ (z-a)*Z μ z := by
    rw [←div_le_iff₀ (Zpos _ _)]
    exact (h.log_bound z).2.trans (by linarith only [hx])
  have hh : enclosed μ 0 := by
    filter_upwards [h.limit] with u hu
    simpa only [sub_zero] using hu.trans (by norm_num : (0.5:ℝ) ≤ 13.1/2)
  have hi := hh.int_real (f:=fun u => Wits.Gaussian.W z u * poly (z-u) y)
    (by unfold Wits.Gaussian.W poly;fun_prop)
  have hj := (Zint μ z).const_mul (poly a y+C*(z-a))
  have hk := (Mint μ z).const_mul C
  have he : (∫ u, (poly a y+C*(z-a))*Wits.Gaussian.W z u - C*(u*Wits.Gaussian.W z u) ∂μ) ≤
      ∫ u, Wits.Gaussian.W z u * poly (z-u) y ∂μ := by
    apply integral_mono (hj.sub hk) hi
    intro u
    dsimp only [Pi.sub_apply,C]
    linarith only [mul_le_mul_of_nonneg_left (poly_tangent (z-u) y a
      (by linarith only [hy])) (Wpos z u).le]
  rw [integral_sub hj hk,integral_const_mul,integral_const_mul] at he
  change (poly a y+C*(z-a))*Z μ z-C*Wits.Gaussian.M μ z ≤ _ at he
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ C from hp)]) he

theorem numerator_lower (hl : Narrow μ 0.0102) (hr : Narrow ν 0.0102)
    (ha : 0.6 ≤ a) (hb : 0.6 ≤ b) (hz : a ≤ z-capB z)
    (ht : b ≤ G-z-capB (G-z)) (hv : 1.1 ≤ G-z) :
    Z μ z*Z ν (G-z)*poly a b ≤ numerator μ (turn ν G) z := by
  let F := fun p : ℝ × ℝ => Wits.Gaussian.W z p.2 * Wits.Gaussian.W (G-z) p.1 *
    poly (z-p.2) (G-z-p.1)
  have hu₀ : enclosed μ 0 := by
    filter_upwards [hl.limit] with u hu
    simpa only [sub_zero] using hu.trans (by norm_num : (0.5:ℝ) ≤ 13.1/2)
  have hv₀ : enclosed ν 0 := by
    filter_upwards [hr.limit] with v hw
    simpa only [sub_zero] using hw.trans (by norm_num : (0.5:ℝ) ≤ 13.1/2)
  have hi : Integrable F (ν.prod μ) :=
    compact_int (isCompact_Icc.prod isCompact_Icc) (hv₀.prod hu₀)
      (by unfold F Wits.Gaussian.W poly;fun_prop)
  have he : numerator μ (turn ν G) z = ∫ v, ∫ u, F (v,u) ∂μ ∂ν := by
    let K := fun p : ℝ × ℝ => Wits.Gaussian.W z p.2 * Wits.Gaussian.W z p.1 *
      poly (z-p.2) (p.1-z)
    have hk : Continuous K := by unfold K Wits.Gaussian.W poly;fun_prop
    have hm : StronglyMeasurable (fun v => ∫ u, K (v,u) ∂μ) :=
      hk.stronglyMeasurable.integral_prod_right'
    change (∫ v, ∫ u, K (v,u) ∂μ ∂turn ν G) = _
    rw [turn,integral_map (by fun_prop) hm.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with v
    apply integral_congr_ae
    filter_upwards with u
    dsimp only [F,K]
    rw [show Wits.Gaussian.W z (G-v)=Wits.Gaussian.W (G-z) v by
        simpa only [sub_sub_cancel] using turn_W (G-z) v G,
      show G-v-z=G-z-v by ring]
  rw [he,show poly a b=poly b a by unfold poly;ring,mul_assoc]
  have hk := one_population hr hb ha ht
  refine (mul_le_mul_of_nonneg_left hk (Zpos μ z).le).trans ?_
  rw [←integral_const_mul]
  have hh' := hv₀.int_real (f:=fun v => Wits.Gaussian.W (G-z) v * poly (G-z-v) a)
    (by unfold Wits.Gaussian.W poly;fun_prop)
  apply integral_mono_ae (hh'.const_mul _) hi.integral_prod_left
  filter_upwards [hr.limit] with v hv'
  have hm := one_population hl ha
    (show 0.6 ≤ G-z-v by linarith only [hv,(abs_le.mp hv').2]) hz
  have hu := mul_le_mul_of_nonneg_left hm (Wpos (G-z) v).le
  rw [← integral_const_mul] at hu
  refine le_trans (le_of_eq ?_) (hu.trans_eq ?_)
  · unfold poly;ring
  apply integral_congr_ae
  filter_upwards with u
  dsimp only [F]
  ring

def parallel (u v : ℝ) := u*v/(u+v)

theorem parallel_mono (hu : 0 < u) (hv : 0 < v) (ha : u ≤ a) (hb : v ≤ b) :
    parallel u v ≤ parallel a b := by
  have hp := hu.trans_le ha
  have hq := hv.trans_le hb
  rw [parallel,parallel,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (mul_nonneg hu.le hp.le) (sub_nonneg.mpr hb),
    mul_nonneg (mul_nonneg hv.le hq.le) (sub_nonneg.mpr ha)]

theorem plain_z (h : Narrow μ 0.0102) (x : ℝ) : 0.9949*exp (-x^2/2) ≤ Z μ x := by
  have he := h.lower x
  rw [F_eq] at he
  rw [show -x^2/2= -(x^2/2) by ring,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [he]

theorem coarse_lower (hl : Narrow μ 0.0102) (hr : Narrow ν 0.0102)
    (ha : 0.6 ≤ a) (hb : 0.6 ≤ b) (hab : 1 ≤ a*b) (hz : a ≤ z-capB z)
    (ht : b ≤ G-z-capB (G-z)) (hv : 1.1 ≤ G-z) (hA : 0 < A) (hB : 0 < B)
    (hu : 0 < u) (hU : u ≤ A*(0.9949*exp (-z^2/2)))
    (hw : 0 < v) (hV : v ≤ B*(0.9949*exp (-(G-z)^2/2))) :
    unitFactor/0.08 * parallel u v * poly a b ≤ realForce μ (turn ν G) A B z := by
  have hz₁ := Zpos μ z
  have hz₂ := Zpos ν (G-z)
  have hm := parallel_mono hu hw (hU.trans (mul_le_mul_of_nonneg_left (plain_z hl z) hA.le))
    (hV.trans (mul_le_mul_of_nonneg_left (plain_z hr (G-z)) hB.le))
  have hp : 0 ≤ poly a b :=
    mul_nonneg (by linarith only [ha,hb]) (sub_nonneg.mpr hab)
  have hc := norm_pos
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
    (show 0 ≤ unitFactor / 0.08 by positivity)) hp).trans ?_
  have h₀ : Z (turn ν G) z=Z ν (G-z) := by
    simpa only [sub_sub_cancel] using turn_Z ν (G-z) G
  rw [realForce,h₀,parallel]
  have h₁ := numerator_lower hl hr ha hb hz ht hv
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ unitFactor*A*B/0.08 by positivity)
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h₂ (by positivity))
  ring

end Wits.Gaussian.V14.Adjacent.Screened

end
end
-- V14RankPane.lean
section
/-! The lower screen needs only the two endpoints of each noise panel.
Convexity for the reciprocal weight is obtained from its tangents. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.Screened
open Parameters Transfer Central Local TableBound
open Real (exp)
set_option maxHeartbeats 7400000
set_option maxRecDepth 30000
set_option Elab.async false
set_option autoImplicit false
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {l r u v z t a b g G H A B C D k M : ℝ}

def inverseWeight (A B G z : ℝ) := exp (z^2/2)/A+exp ((G-z)^2/2)/B

theorem tangent_exp (x z : ℝ) : (1+x*(z-x))*exp (x^2/2) ≤ exp (z^2/2) := by
  have hh : 1+x*(z-x) ≤ exp (z^2/2-x^2/2) := (show 1+x*(z-x) ≤ (z^2/2-x^2/2)+1 by
    linarith only [sq_nonneg (z-x)]).trans (Real.add_one_le_exp _)
  rw [Real.exp_sub] at hh
  exact (le_div_iff₀ (Real.exp_pos _)).mp hh

theorem between_weights (hA : 0 < A) (hB : 0 < B) (hz : z ∈ Icc l r)
    (hl : inverseWeight A B H l ≤ M) (hr : inverseWeight A B H r ≤ M) :
    inverseWeight A B H z ≤ M := by
  let h := z*exp (z^2/2)/A-(H-z)*exp ((H-z)^2/2)/B
  have hh (x : ℝ) : inverseWeight A B H z + (x-z)*h ≤ inverseWeight A B H x := by
    have h₁ := div_le_div_of_nonneg_right (tangent_exp z x) hA.le
    have h₂ := div_le_div_of_nonneg_right (tangent_exp (H-z) (H-x)) hB.le
    unfold inverseWeight h
    convert add_le_add h₁ h₂ using 1
    ring
  rcases le_total 0 h with h₁|h₁
  · linarith only [mul_nonneg (sub_nonneg.mpr hz.2) h₁,hh r,hr]
  linarith only [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hz.1) h₁,hh l,hl]

theorem between_shapes (hz : z ∈ Icc l r) (ha : 0.6 ≤ l-C) (hb : 0.6 ≤ g-r-D)
    (hl : k ≤ poly (l-C) (g-l-D)) (hr : k ≤ poly (r-C) (g-r-D)) :
    k ≤ poly (z-C) (g-z-D) := by
  have hm : 0 ≤ g-C-D := by linarith only [hz.1,hz.2,ha,hb]
  unfold poly at *
  rcases le_total (z-C) (g-z-D) with hh|hh
  · linarith only [hl,mul_nonneg (mul_nonneg hm (sub_nonneg.mpr hz.1))
      (show 0 ≤ g-z-D-(l-C) by linarith only [hh,hz.1])]
  linarith only [hr,mul_nonneg (mul_nonneg hm (sub_nonneg.mpr hz.2))
    (show 0 ≤ z-C-(g-r-D) by linarith only [hh,hz.2])]

theorem capB_le {x y : ℝ} (h : x ≤ y) : capB x ≤ capB y := by
  unfold capB capD
  gcongr

theorem parallel_identity (hA : 0 < A) (hB : 0 < B) (G z : ℝ) :
    parallel (A*(0.9949*exp (-z^2/2))) (B*(0.9949*exp (-(G-z)^2/2))) =
      0.9949 / inverseWeight A B G z := by
  have ih : 0 < inverseWeight A B G z := by unfold inverseWeight;positivity
  rw [eq_div_iff ih.ne',parallel,show -z^2/2= -(z^2/2) by ring,
    show -(G-z)^2/2= -((G-z)^2/2) by ring,Real.exp_neg,Real.exp_neg,inverseWeight]
  field_simp
  ring

theorem inverse_le (hB : 0 < B) (hg : G ≤ H) (hz : z ≤ G) :
    inverseWeight A B G z ≤ inverseWeight A B H z := by
  have hw : 0 ≤ G-z := sub_nonneg.mpr hz
  unfold inverseWeight
  gcongr

theorem panel_lower (hl : Narrow μ 0.0102) (hr : Narrow ν 0.0102)
    (hA : 0 < A) (hB : 0 < B) (hg : G ∈ Icc g H) (hz : z ∈ Icc l r)
    (hc : capB r ≤ C) (hd : capB (H-l) ≤ D)
    (ha : 0.6 ≤ l-C) (hb : 0.6 ≤ g-r-D) (hv : 1.1 ≤ g-r) (hk : 0 ≤ k)
    (h₁ : k ≤ poly (l-C) (g-l-D)) (h₂ : k ≤ poly (r-C) (g-r-D))
    (h₃ : inverseWeight A B H l ≤ M) (h₄ : inverseWeight A B H r ≤ M) :
    unitFactor/0.08 * (0.9949 / M) * k ≤ realForce μ (turn ν G) A B z := by
  have h₅ := between_shapes hz ha hb h₁ h₂
  have h₆ := between_weights hA hB hz h₃ h₄
  have h₇ : 0 < inverseWeight A B G z := by unfold inverseWeight;positivity
  have h₈ : inverseWeight A B G z ≤ M :=
    (inverse_le hB hg.2 (by linarith only [hg.1,hz.2,hv])).trans h₆
  have h₉ : 0 < M := h₇.trans_le h₈
  have ha' : 0.6 ≤ z-C := by linarith only [hz.1,ha]
  have hb' : 0.6 ≤ g-z-D := by linarith only [hz.2,hb]
  have h₁₀ : 1 ≤ (z-C)*(g-z-D) := by
    by_contra! he
    have hh : poly (z-C) (g-z-D) < 0 := mul_neg_of_pos_of_neg
      (by linarith only [ha',hb']) (sub_neg.mpr he)
    exact (not_lt_of_ge (hk.trans h₅)) hh
  have h₁₁ := coarse_lower (G:=G) (z:=z) (u:=A*(0.9949*exp (-z^2/2)))
    (v:=B*(0.9949*exp (-(G-z)^2/2))) hl hr ha' hb' h₁₀
    (sub_le_sub_left ((capB_le hz.2).trans hc) z)
    (show g-z-D ≤ G-z-capB (G-z) from sub_le_sub (sub_le_sub hg.1 le_rfl)
      ((capB_le (sub_le_sub hg.2 hz.1)).trans hd))
    (by linarith only [hg.1,hz.2,hv]) hA hB
    (by positivity) le_rfl (by positivity) le_rfl
  rw [parallel_identity hA hB] at h₁₁
  have h₁₂ := norm_pos
  exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by norm_num) h₇ h₈) (by positivity)) h₅ hk (by positivity)) h₁₁

end Wits.Gaussian.V14.Adjacent.Screened

end
end
-- V14RankCore.lean
section
/-! Integrating a chain of exact panel prices. This charges the negative
part once for the entire noise line and leaves the unused positive part free. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.Screened
open Parameters Transfer Central Local TableBound
open Real (exp)
set_option maxHeartbeats 6000000
set_option maxRecDepth 36000
set_option Elab.async false
set_option autoImplicit false
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {l r u v z t a b g G H A B C D k M : ℝ} {F f : ℝ → ℝ}

inductive Panels (F : ℝ → ℝ) : ℝ → ℝ → ℝ → Prop where
  | piece {a b k : ℝ} (ha : a ≤ b) (hk : ∀ z ∈ Icc a b, k ≤ F z) :
      Panels F a b ((b-a)*k)
  | append {a b c k m : ℝ} (h₁ : Panels F a b k) (h₂ : Panels F b c m) :
      Panels F a c (k+m)
  | lower {a b k m : ℝ} (h : Panels F a b k) (hk : m ≤ k) : Panels F a b m

theorem Panels.ordered (h : Panels F a b k) : a ≤ b := by
  induction h with
  | piece ha _ => exact ha
  | append _ _ ha hb => exact ha.trans hb
  | lower _ _ ha => exact ha

theorem Panels.apply (h : Panels F a b k) (hi : Integrable f)
    (hle : ∀ z ∈ Icc a b, F z ≤ f z) : k ≤ ∫ z in a..b, f z := by
  induction h with
  | @piece a b k ha hk =>
    have hh := intervalIntegral.integral_mono_on ha
      (show IntervalIntegrable (fun _ => k) volume a b from intervalIntegrable_const) hi.intervalIntegrable
      (fun z hz => (hk _ hz).trans (hle z hz))
    rwa [intervalIntegral.integral_const,smul_eq_mul] at hh
  | @append a b c k m h₁ h₂ ih jh =>
    rw [←intervalIntegral.integral_add_adjacent_intervals
      (show IntervalIntegrable f volume a b from hi.intervalIntegrable)
      (show IntervalIntegrable f volume b c from hi.intervalIntegrable)]
    exact add_le_add (ih (fun z hz => hle _ ⟨hz.1,hz.2.trans h₂.ordered⟩))
      (jh (fun z hz => hle _ ⟨h₁.ordered.trans hz.1,hz.2⟩))
  | lower _ hk ih => exact hk.trans (ih hle)

theorem Panels.payment (h : Panels F a b k) (hi : Integrable f)
    (hle : ∀ z ∈ Icc a b, F z ≤ f z) :
    k-(∫ z, max (-f z) 0) ≤ ∫ z, f z := by
  have hk := h.apply hi hle
  rw [intervalIntegral.integral_of_le h.ordered] at hk
  have hn : Integrable (fun z => max (-f z) 0) := hi.neg.sup (integrable_zero ..)
  refine (sub_le_sub hk le_rfl).trans ?_
  rw [←integral_indicator measurableSet_Ioc,←integral_sub (hi.indicator measurableSet_Ioc) hn]
  apply integral_mono ((hi.indicator measurableSet_Ioc).sub hn) hi
  intro z
  change (Ioc a b).indicator f z-max (-f z) 0 ≤ f z
  by_cases hz : z ∈ Ioc a b
  · rw [indicator_of_mem hz]
    exact sub_le_self _ (le_max_right _ _)
  rw [indicator_of_notMem hz]
  linarith only [le_max_left (-f z) 0]

theorem panel (hl : Narrow μ 0.0102) (hr : Narrow ν 0.0102)
    (hA : 0 < A) (hB : 0 < B) (hg : G ∈ Icc g H) (hz : l ≤ r)
    (hc : capB r ≤ C) (hd : capB (H-l) ≤ D)
    (ha : 0.6 ≤ l-C) (hb : 0.6 ≤ g-r-D) (hv : 1.1 ≤ g-r) (hk : 0 ≤ k)
    (h₁ : k ≤ poly (l-C) (g-l-D)) (h₂ : k ≤ poly (r-C) (g-r-D))
    (h₃ : inverseWeight A B H l ≤ M) (h₄ : inverseWeight A B H r ≤ M) :
    Panels (realForce μ (turn ν G) A B) l r ((r-l)*(unitFactor/0.08 * (0.9949 / M) * k)) :=
  Panels.piece hz (fun _ hw => panel_lower hl hr hA hB hg hw hc hd ha hb hv hk h₁ h₂ h₃ h₄)

end Wits.Gaussian.V14.Adjacent.Screened

end
end
