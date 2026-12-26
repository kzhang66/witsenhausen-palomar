/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GeoArithmetic_M

@[expose] public section

/-! ### V14AdjacentTrace -/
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

def traceFloor (A r : ℝ) := max (A-(max (1-r*A) 0)^2/(0.734*r)) 0

theorem exp_quadratic (ht : 0 ≤ t) : exp (-t) ≤ 1-t+t^2/2 := by
  have h : 1+t+t^2/2 ≤ exp t := by
    have hu := Real.sum_le_exp_of_nonneg ht 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at hu
    linarith
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h0 : 0 ≤ 1-t+t^2/2 := by nlinarith [sq_nonneg (1-t)]
  linarith only [mul_le_mul_of_nonneg_left h h0,sq_nonneg (t^2)]

theorem exp_slope (hb : 0 ≤ b) (hr : 0 < r) (h : b ≤ A) :
    exp (r*b-1)+0.367*(r*A-r*b) ≤ exp (r*A-1) := by
  have hh : 0.367 ≤ exp (r*b-1) := by
    apply le_trans _ (Real.exp_le_exp.mpr (show -1 ≤ r*b-1 by nlinarith))
    rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith [Real.exp_one_lt_d9]
  have h₁ := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (mul_le_mul_of_nonneg_left h hr.le))
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r*A-r*b)) (Real.exp_pos (r*b-1)).le
  rw [← Real.exp_add,show r*b-1+(r*A-r*b)=r*A-1 by ring] at h₂
  linarith only [h₁,h₂]

theorem trace_exp (hr : 0 < r) (hx : r*A ≤ 1)
    (hb : 0 ≤ b) (h : b = A-(1-r*A)^2/(0.734*r)) :
    exp (r*b-1) ≤ r*A := by
  have h' : b ≤ A := by rw [h]; exact sub_le_self _ (by positivity)
  have h₁ := exp_slope hb hr h'
  have h₂ := exp_quadratic (sub_nonneg.mpr hx)
  rw [neg_sub] at h₂
  field_simp at h
  linarith only [h,h₁,h₂]

theorem trace_sup (hr : 0 < r) (ha : 0 ≤ A) (hv : 0 ≤ v) :
    (v+traceFloor A r)*exp (-r*v-v^2/2) ≤ A ∨ traceFloor A r = 0 := by
  have h₁ : exp (-r*v-v^2/2) ≤ exp (-(r*v)) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg v])
  have h₂ : 0 ≤ traceFloor A r := le_max_right _ _
  rcases h₂.eq_or_lt with h|h
  · exact Or.inr h.symm
  left
  apply (mul_le_mul_of_nonneg_left h₁ (add_nonneg hv h.le)).trans
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  rcases le_or_gt 1 (r*A) with h₃|h₃
  · rw [traceFloor,max_eq_right (by linarith : 1-r*A ≤ 0),zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_div,sub_zero,max_eq_left ha]
    linarith only [mul_le_mul_of_nonneg_right h₃ hv,
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r*v)) ha]
  have he : traceFloor A r = A-(1-r*A)^2/(0.734*r) := by
    unfold traceFloor at h ⊢
    rw [max_eq_left (by linarith : 0 ≤ 1-r*A)] at h ⊢
    exact max_eq_left (le_of_not_gt fun hn => by rw [max_eq_right hn.le] at h; exact lt_irrefl _ h)
  have h₄ := trace_exp hr h₃.le h.le he
  have hs := Real.add_one_le_exp (r*v+(r*traceFloor A r-1))
  rw [Real.exp_add] at hs
  apply (mul_le_mul_iff_of_pos_left hr).mp
  linarith only [hs,mul_le_mul_of_nonneg_left h₄ (Real.exp_pos (r*v)).le]
end Wits.Gaussian.V14.Adjacent
end
end

/-! ### V14GeoEffort -/
section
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

theorem weighted_decay (hp : p.σ=5) :
    Tendsto (fun x => x*dens p x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => 10*unitFactor/x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact mul_nonneg hx.le (gaussianPDFReal_nonneg ..)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Numbers.source_density hp,← mul_div_assoc,
    div_le_div_iff₀ (exp_pos _) hx]
  have he := Real.add_one_le_exp (x^2/50)
  linarith only [norm_pos,mul_le_mul_of_nonneg_left he norm_pos.le]

set_option backward.isDefEq.respectTransparency false in
theorem second_revenue (hp : p.σ=5) (r : ℝ) :
    (∫ x in Ioi r, x^2 ∂p.source) = 25*tail p r + 25*r*dens p r := by
  have hd (x : ℝ) : HasDerivAt (fun t => (-25)*(t*dens p t)) ((x^2-25)*dens p x) x := by
    convert ((hasDerivAt_id' x).mul (dens_diff hp x)).const_mul (-25) using 1
    ring
  have hi : Integrable (fun x => x^2-25) p.source :=
    p.source_moment.1.sub (integrable_const _)
  have hj : Integrable (fun x => (x^2-25)*dens p x) := by
    rw [source,gaussianReal_of_var_ne_zero _ p.Vpos,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
    simp only [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..),smul_eq_mul] at hi
    simpa only [dens,mul_comm] using hi
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := r) (fun x _ => hd x)
    hj.integrableOn ((weighted_decay hp).const_mul (-25))
  have hh : (∫ x in Ioi r, x^2-25 ∂p.source) = 25*r*dens p r := by
    have ht : (∫ x in Ioi r, (x^2-25)*dens p x) = 25*r*dens p r := by rw [he];ring
    rw [← ht,← integral_indicator measurableSet_Ioi,source,
      integral_gaussianReal_eq_integral_smul p.Vpos,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Ioi r <;> simp [hx,dens,mul_comm]
  rw [integral_sub p.source_moment.1.integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul] at hh
  unfold tail
  linarith only [hh]

theorem tail_square (hp : p.σ=5) (r w : ℝ) :
    (∫ x in Ioi r, (x-w)^2 ∂p.source) = (25+w^2)*tail p r + 25*dens p r*(r-2*w) := by
  have hi : Integrable (fun x : ℝ => x) p.source :=
    (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mpr p.source_moment.1
      |>.integrable (by norm_num)
  have hi' : Integrable (fun x => x^2-2*w*x) p.source := p.source_moment.1.sub (hi.const_mul _)
  rw [show (fun x => (x-w)^2)=(fun x => x^2-2*w*x+w^2) by funext x;ring,
    integral_add hi'.integrableOn (integrable_const _),
    integral_sub p.source_moment.1.integrableOn (hi.const_mul _).integrableOn,
    integral_const_mul,revenue hp,second_revenue hp,setIntegral_const,smul_eq_mul,tail]
  ring

theorem conditional_formula (p : Parameters) (r : ℝ) (F : ℝ → ℝ) :
    (∫ x, F x ∂ProbabilityTheory.cond p.source (Ioi r)) =
    (∫ x in Ioi r, F x ∂p.source)/tail p r := by
  rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    tail,Measure.real,div_eq_mul_inv,mul_comm]

theorem trial_effort (hp : p.σ=5) (r c : ℝ) :
    let w := r+c
    (∫ x, (x-r-c)^2 ∂ProbabilityTheory.cond p.source (Ioi r)) =
      25+w^2+25*dens p r*(r-2*w)/tail p r := by
  dsimp only
  simp_rw [sub_sub]
  rw [conditional_formula,tail_square hp,add_div,mul_div_cancel_right₀ _ (tpos p r).ne']

theorem trial_right (hp : p.σ=5) (r : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    let w := r+c
    (∫ x, max (x-r-c) 0 ^2 ∂ProbabilityTheory.cond p.source (Ioi r)) =
      ((25+w^2)*tail p w-25*w*dens p w)/tail p r := by
  dsimp only
  have he : (fun x => max (x-r-c) 0 ^2) = (Ioi (r+c)).indicator (fun x => (x-(r+c))^2) := by
    funext x
    rw [sub_sub]
    rcases lt_or_ge (r+c) x with h|h
    · rw [indicator_of_mem (show x ∈ Ioi (r+c) from h),max_eq_left (sub_nonneg.mpr h.le)]
    rw [indicator_of_notMem (show x ∉ Ioi (r+c) from not_lt.mpr h),max_eq_right (sub_nonpos.mpr h)]
    simp
  rw [conditional_formula,he,setIntegral_indicator measurableSet_Ioi,
    inter_eq_self_of_subset_right (Ioi_subset_Ioi (by linarith : r ≤ r+c)),tail_square hp]
  ring

end Wits.Gaussian.V14.Geo
end
end

/-! ### V14GeoMass -/
section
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

theorem decreasing (hp : p.σ=5) (hx : 0 ≤ x) (hy : x ≤ y) : dens p y ≤ dens p x := by
  rw [dens_exp hp,dens_exp hp]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg norm_pos.le (by norm_num))
  rw [exp_le_exp]
  linarith only [pow_le_pow_left₀ hx hy 2]

theorem source_lower (hp : p.σ=5) (hx : 0 ≤ x) (hy : x ≤ y) :
    (y-x)*dens p y ≤ tail p x-tail p y := by
  have he : (∫ z in Ioc x y, dens p z) = tail p x-tail p y := by
    rw [← span p hy]
    exact (translate p (a:=0) measurableSet_Ioc measurableSet_Ioc (S:=Ioc x y) (U:=Ioc x y)
      (by simp) |>.trans (by simp)).symm
  have h1 : (∫ _z in Ioc x y, dens p y) ≤ ∫ z in Ioc x y, dens p z :=
    setIntegral_mono_on (integrable_const _) (integrable_gaussianPDFReal _ _).integrableOn
      measurableSet_Ioc (fun _ hz => decreasing hp (hx.trans hz.1.le) hz.2)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hy,he] at h1
  exact h1

theorem slab_mass (hp : p.σ=5) (ha : a ∈ Icc (4:ℝ) 11.4) (hq : 1.5 ≤ q) :
    0.75*(dens p 12.15+dens p 12.9) ≤ p.source.real (Ioc a (a+q)) := by
  have hm := source_lower hp (show 0 ≤ a by linarith [ha.1])
    (show a ≤ a+0.75 by linarith)
  have hn := source_lower hp (show 0 ≤ a+0.75 by linarith [ha.1])
    (show a+0.75 ≤ a+1.5 by linarith)
  have hs := decreasing hp (show 0 ≤ a+0.75 by linarith [ha.1])
    (show a+0.75 ≤ 12.15 by linarith [ha.2])
  have ht := decreasing hp (show 0 ≤ a+1.5 by linarith [ha.1])
    (show a+1.5 ≤ 12.9 by linarith [ha.2])
  have hq' : tail p (a+q) ≤ tail p (a+1.5) :=
    measureReal_mono (Ioi_subset_Ioi (by linarith))
  rw [span p (by linarith)]
  linarith only [hm,hn,hs,ht,hq']

theorem exp_three : exp 3 ≤ 20.1 := by
  have hh := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
  rw [← Real.exp_nat_mul,show ((3:ℕ):ℝ)*1 = 3 by norm_num] at hh
  linarith only [hh]

theorem source_value (hp : p.σ=5) :
    0.005 < 0.75*(dens p 12.15 + dens p 12.9) := by
  have h1 : exp (12.15^2/50) ≤ 20.1 :=
    (Real.exp_le_exp.mpr (by norm_num : (12.15:ℝ)^2/50 ≤ 3)).trans exp_three
  have h2 : exp (12.9^2/50) ≤ 28.2 := by
    have h3 : exp (1/3) ≤ 1.4 := by
      apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 1.4)
      rw [← exp_nat_mul,show ((3:ℕ):ℝ)*(1/3) = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    apply le_trans (Real.exp_le_exp.mpr (by norm_num : (12.9:ℝ)^2/50 ≤ 3+1/3))
    rw [exp_add]
    exact (mul_le_mul exp_three h3 (exp_pos _).le (by norm_num)).trans (by norm_num)
  have h3 : 0.3989 ≤ unitFactor := by simpa [unitFactor] using Cert.normalizer.le
  have h4 := (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h3
    (by norm_num : (0:ℝ) ≤ 5)) (by norm_num : (0:ℝ) ≤ 20.1)).trans
    (div_le_div_of_nonneg_left (div_nonneg norm_pos.le (by norm_num)) (exp_pos _) h1)
  have h5 := (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h3
    (by norm_num : (0:ℝ) ≤ 5)) (by norm_num : (0:ℝ) ≤ 28.2)).trans
    (div_le_div_of_nonneg_left (div_nonneg norm_pos.le (by norm_num)) (exp_pos _) h2)
  rw [Numbers.source_density hp,Numbers.source_density hp]
  linarith only [h4,h5]

theorem negligible (hy : 1.5 ≤ y) : 5.59*bell (y+5.59) < 0.001*0.005*bell y := by
  have h1 : (2:ℝ)^23 ≤ exp (5.59*y+5.59^2/2) := by
    apply le_trans (pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.exp_one_gt_d9] : (2:ℝ) ≤ exp 1) 23)
    rw [← exp_nat_mul,exp_le_exp]
    norm_num
    linarith
  have h2 : bell y = bell (y+5.59)*exp (5.59*y+5.59^2/2) := by
    unfold bell
    rw [normalize,normalize,mul_assoc]
    unfold W
    rw [← exp_add]
    ring_nf
  rw [h2]
  have h3 : 0 < bell (y+5.59) := phi_pos 0 _
  linarith only [h3,mul_le_mul_of_nonneg_left h1 h3.le]

end Wits.Gaussian.V14.Geo
end
end
