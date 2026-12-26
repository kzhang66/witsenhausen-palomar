/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GeoWeights

@[expose] public section

/-! ### V14GeoArithmetic -/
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

theorem switching_arithmetic :
    (0.16:ℝ)+0.04*2.5^2 < 0.036*(6.193-2.5)^2 ∧
    (0.16:ℝ)+0.04*(7.222-4)^2 < 0.036*4^2 ∧
    (0.16:ℝ)+0.04*(7.222/2)^2 < 0.82 ∧
    (0.16:ℝ)+0.04*1.5^2 < 0.35 ∧
    (0.16:ℝ)+0.04*1.5^2 < 0.036*(4.6-1.5)^2 ∧
    (0.16:ℝ)+0.04*1.5^2 < 0.16+0.033*(4-1.5)^2 := by norm_num

theorem row_distances (hd : 3.2 ≤ d) (hu : 2*d ≤ a) (ha : a ≤ 7.222) :
    d ∈ Icc (3.2:ℝ) 4.022 ∧ a-d ∈ Icc (3.2:ℝ) 4.022 :=
  ⟨⟨hd,by linarith⟩,by constructor <;> linarith⟩

theorem source_hats (hr : r ≤ 11.4+4.2) :
    (0.04:ℝ)*0.1^2/4 = 0.0001 ∧ (0.977:ℝ) < 1-r*0.1/75-0.1^2/300 := by
  exact ⟨by norm_num,by linarith⟩

theorem signal_cell {i j α D : ℝ} (hd : 40*D ∈ Icc α (α+1))
    (he : 100*e ∈ Icc j (j+1)) :
    200*(D+e) ∈ Icc (5*α+2*j) (5*α+2*j+7) ∧
    0.04*(D+e-i/10)^2 = (20*i-200*(D+e))^2/10^6 :=
  ⟨by constructor <;> linarith [hd.1,hd.2,he.1,he.2],by ring⟩

theorem effort_cell {i j α D : ℝ} (hd : 40*D ∈ Icc α (α+1))
    (he : 100*e ∈ Icc j (j+1)) :
    (max 0 (max (5*α+2*j-20*i) (20*i-(5*α+2*j+7))))^2/10^6 ≤
    0.04*(D+e-i/10)^2 := by
  obtain ⟨⟨h1,h2⟩,he'⟩ := signal_cell (i:=i) hd he
  rw [he',← sq_abs (20*i-200*(D+e))]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine pow_le_pow_left₀ (le_max_left _ _) (max_le (abs_nonneg _) (max_le ?_ ?_)) _
  · linarith only [h1,neg_le_abs (20*i-200*(D+e))]
  linarith only [h2,le_abs_self (20*i-200*(D+e))]

theorem effort_past {D : ℝ} (hd : a ≤ D) (he : 5 ≤ e) :
    0.04*(max (a+5-s) 0)^2 ≤ 0.04*(D+e-s)^2 := by
  rw [← sq_abs (D+e-s)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
    (max_le (by linarith [le_abs_self (D+e-s)]) (abs_nonneg _)) _) (by norm_num)

theorem endpoints {D : ℝ} (he : e ∈ Icc a b) :
    e*(2*D+e) ≤ max (a*(2*D+a)) (b*(2*D+b)) := by
  rcases le_total (2*D+a+e) 0 with h|h
  · apply le_trans _ (le_max_left _ _)
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he.1) h]
  apply le_trans _ (le_max_right _ _)
  have hh : 0 ≤ 2*D+b+e := by linarith [he.1,he.2]
  linarith only [mul_nonneg (sub_nonneg.mpr he.2) hh]

theorem rounded_arithmetic :
    (2:ℝ)*(5/32)^17/(17:ℕ).factorial < 1/2^80 ∧
    (3.15:ℝ)^40/(40:ℕ).factorial < 1/2^90 ∧
    (36:ℝ)*1.002*(1/2000)^4/2880 < 1/10^13 ∧
    (1+5.59/0.5:ℝ)^2 < 150 ∧
    (6.193:ℝ)-0.52=5.673 ∧ (1-0.285:ℝ)/0.285 < 2.6 := by
  norm_num [Nat.factorial]

end Wits.Gaussian.V14.Geo
end
end

/-! ### V14GeoHazard -/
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

theorem dens_exp (hp : p.σ = 5) (x : ℝ) :
    dens p x = (unitFactor/5)*exp (-(1/50)*x^2) := by
  rw [Numbers.source_density hp,div_eq_mul_inv (unitFactor/5),← exp_neg]
  ring_nf

theorem dens_diff (hp : p.σ = 5) (x : ℝ) :
    HasDerivAt (dens p) (-x/25*dens p x) x := by
  rw [funext (dens_exp hp)]
  refine HasDerivAt.congr_deriv (((((hasDerivAt_id' x).fun_pow 2).const_mul (-(1/50:ℝ))).exp.const_mul (unitFactor/5))) (Eq.symm ?_)
  ring

theorem dens_decay (hp : p.σ=5) : Tendsto (dens p) atTop (𝓝 0) := by
  have hh : Tendsto (fun x : ℝ => x^2/50) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num)
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hh).const_mul (unitFactor/5)
  rw [mul_zero] at ht
  apply ht.congr
  intro x
  rw [dens_exp hp,Function.comp_apply]
  ring_nf

theorem revenue (hp : p.σ=5) (r : ℝ) :
    (∫ x in Ioi r, x ∂p.source) = 25*dens p r := by
  have hd (x : ℝ) : HasDerivAt (fun t => -25*dens p t) (x*dens p x) x := by
    convert (dens_diff hp x).const_mul (-25) using 1
    ring
  have hi : Integrable (fun x => x*dens p x) := by
    have hh := (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/50)).const_mul (unitFactor/5)
    convert hh using 1
    funext x
    rw [dens_exp hp]
    ring
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := r) (fun x _ => hd x)
    hi.integrableOn ((dens_decay hp).const_mul (-25))
  have hh : (∫ x in Ioi r, x*dens p x) = 25*dens p r := by rw [he]; ring
  rw [← hh,← integral_indicator measurableSet_Ioi,source,
    integral_gaussianReal_eq_integral_smul p.Vpos,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioi r <;> simp [hx,dens,mul_comm]

theorem strict_revenue (hp : p.σ=5) (r : ℝ) : r*tail p r < 25*dens p r := by
  have hi : Integrable (fun x : ℝ => x) p.source := by
    exact (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mpr p.source_moment.1 |>.integrable
      (by norm_num)
  have hu : Ioi r = Ioc r (r+1) ∪ Ioi (r+1) := by
    ext x
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · intro h
      rcases le_or_gt x (r+1) with h1|h1
      · exact Or.inl ⟨h,h1⟩
      exact Or.inr h1
    rintro (⟨h,_⟩|h) <;> linarith
  have hd : Disjoint (Ioc r (r+1)) (Ioi (r+1)) :=
    disjoint_left.mpr (fun _ hx hy => not_lt.mpr hx.2 hy)
  have h1 : (∫ _x in Ioc r (r+1), r ∂p.source) ≤ ∫ x in Ioc r (r+1), x ∂p.source :=
    setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Ioc
      (fun _ hx => hx.1.le)
  have h2 : (∫ _x in Ioi (r+1), r+1 ∂p.source) ≤ ∫ x in Ioi (r+1), x ∂p.source :=
    setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Ioi
      (fun _ hx => le_of_lt hx)
  rw [setIntegral_const,smul_eq_mul,span p (by linarith)] at h1
  rw [setIntegral_const,smul_eq_mul] at h2
  rw [← revenue hp,hu,setIntegral_union hd measurableSet_Ioi hi.integrableOn hi.integrableOn]
  change tail p (r+1)*(r+1) ≤ _ at h2
  linarith only [h1,h2,tpos p (r+1)]

theorem tail_interval (p : Parameters) (r : ℝ) :
    tail p r = tail p 0 - ∫ z in (0:ℝ)..r, dens p z := by
  have he (x y : ℝ) (h : x ≤ y) : (∫ z in x..y, dens p z) = tail p x - tail p y := by
    rw [intervalIntegral.integral_of_le h,← span p h]
    exact (translate p (a:=0) measurableSet_Ioc measurableSet_Ioc (S:=Ioc x y) (U:=Ioc x y)
      (by simp) |>.trans (by simp)).symm
  rcases le_total 0 r with h|h
  · rw [he 0 r h]; ring
  rw [intervalIntegral.integral_symm,he r 0 h]
  ring

theorem tail_diff (hp : p.σ=5) (x : ℝ) : HasDerivAt (tail p) (-dens p x) x := by
  rw [funext (tail_interval p)]
  have hc : Continuous (dens p) := continuous_iff_continuousAt.mpr
    (fun t => (dens_diff hp t).continuousAt)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_sub _

def hazard (p : Parameters) (x : ℝ) := dens p x / tail p x

theorem hazard_diff (hp : p.σ=5) (x : ℝ) :
    HasDerivAt (hazard p) (hazard p x * (hazard p x - x/25)) x := by
  unfold hazard
  convert (dens_diff hp x).div (tail_diff hp x) (tpos p x).ne' using 1
  field_simp [(tpos p x).ne']
  ring

theorem hazard_strict (hp : p.σ=5) (x : ℝ) : 0 < deriv (hazard p) x := by
  rw [(hazard_diff hp x).deriv,hazard]
  apply mul_pos (div_pos (gaussianPDFReal_pos _ _ _ p.Vpos) (tpos p x))
  rw [sub_pos,lt_div_iff₀ (tpos p x)]
  linarith only [strict_revenue hp x]

theorem hazard_mono (hp : p.σ=5) : StrictMono (hazard p) :=
  strictMono_of_deriv_pos (fun x => hazard_strict hp x)

theorem log_diff (hp : p.σ=5) (x : ℝ) :
    HasDerivAt (fun t => log (tail p t)) (-hazard p x) x := by
  simpa only [hazard,neg_div] using (tail_diff hp x).log (tpos p x).ne'

end Wits.Gaussian.V14.Geo
end
end

/-! ### V14GeoInitial -/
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
variable {A Q L U c : ℝ}

def piece (T : ℝ → ℝ) (r v : ℝ) : ℝ → ℝ :=
  (Iic r).indicator (fun x => φ (T x) v)

theorem piece_int (ht : Measurable T) (p : Parameters) (r v : ℝ) :
    Integrable (piece T r v) p.source := by
  apply Integrable.indicator _ measurableSet_Iic
  apply (integrable_const unitFactor).mono'
  · have hh : Continuous (fun z => φ z v) := by unfold φ gaussianPDFReal; fun_prop
    exact (hh.measurable.comp ht).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (phi_pos _ _).le,φ,normalize]
  exact mul_le_of_le_one_right norm_pos.le (Wle _ _)

theorem piece_nn (T : ℝ → ℝ) (r v x : ℝ) : 0 ≤ piece T r v x := by
  unfold piece
  exact indicator_nonneg (fun y _ => (phi_pos (T y) v).le) x

theorem prefix_integral (ht : Measurable T) (p : Parameters) (r v : ℝ) :
    Packet.P p.source (Iic r) T v = (∫ x, piece T r v x ∂p.source)/tail p r := by
  have h1 := (source_halves p r).1
  have h2 : p.source.real (Iic r) ≠ 0 := (ENNReal.toReal_pos h1 (measure_ne_top _ _)).ne'
  have hh : Continuous (fun z => φ z v) := by unfold φ gaussianPDFReal; fun_prop
  unfold φ at hh
  unfold Packet.P mass density kept
  rw [integral_map ht.aemeasurable hh.aestronglyMeasurable,ProbabilityTheory.cond,
    integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,piece,integral_indicator measurableSet_Iic,
    compl_Iic]
  unfold tail Measure.real φ
  unfold Measure.real at h2
  have h3 := tpos p r
  unfold tail Measure.real at h3
  field_simp [h2,h3.ne']

theorem piece_whole (T : ℝ → ℝ) (p : Parameters) (hc : r ≤ c) (v : ℝ) :
    (∫ x in Iic c, piece T r v x ∂p.source) = ∫ x, piece T r v x ∂p.source := by
  rw [piece,setIntegral_indicator measurableSet_Iic,
    inter_eq_self_of_subset_right (Iic_subset_Iic.mpr hc),integral_indicator measurableSet_Iic]

theorem bell_order (hx : 0 ≤ x) (hy : x ≤ y) : bell y ≤ bell x := by
  unfold bell
  rw [normalize,normalize]
  apply mul_le_mul_of_nonneg_left _ norm_pos.le
  unfold W
  rw [exp_le_exp]
  linarith only [pow_le_pow_left₀ hx hy 2]

theorem upper_φ (h : v-a ≤ c) (hy : y ≤ z) (hc : c ≤ y) :
    φ v (a+z) ≤ bell (y-c) := by
  have he : φ v (a+z) = bell (a+z-v) := by
    unfold φ bell
    rw [normalize,normalize]
    unfold W
    ring_nf
  rw [he]
  exact bell_order (sub_nonneg.mpr hc) (by linarith)

theorem lower_φ (h : -c ≤ v-a) (hu : v-a ≤ y) :
    bell (y+c) ≤ φ v (a+y) := by
  have he : φ v (a+y) = bell (a+y-v) := by
    unfold φ bell
    rw [normalize,normalize]
    unfold W
    ring_nf
  rw [he]
  exact bell_order (by linarith) (by linarith)

def accum (p : Parameters) (T : ℝ → ℝ) (r v z : ℝ) :=
  ∫ x in Iic z, piece T r v x ∂p.source

theorem increment (ht : Measurable T) (p : Parameters) (r v : ℝ) (hl : L ≤ U) :
    accum p T r v U - accum p T r v L = ∫ x in Ioc L U, piece T r v x ∂p.source := by
  have hu : Iic U = Iic L ∪ Ioc L U := by
    ext x
    simp only [mem_union,mem_Iic,mem_Ioc]
    constructor
    · intro h
      rcases le_or_gt x L with hx|hx
      · exact Or.inl hx
      exact Or.inr ⟨hx,h⟩
    exact fun h => h.elim (fun hx => hx.trans hl) And.right
  have hd : Disjoint (Iic L) (Ioc L U) :=
    disjoint_left.mpr (fun _ hx hy => not_lt.mpr hx hy.1)
  rw [accum,accum,hu,setIntegral_union hd measurableSet_Ioc
    (piece_int ht p r v).integrableOn (piece_int ht p r v).integrableOn,add_sub_cancel_left]

end Wits.Gaussian.V14.Geo
end
end
