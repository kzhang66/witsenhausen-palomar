/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP55MergedBoxes

@[expose] public section

-- V14AdjacentPeak.lean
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

def extremum (y b c : ℝ) := (y+c-b+Real.sqrt ((y-c+b)^2+4))/2

theorem extremum_eq (y b c : ℝ) :
    0 < extremum y b c-y ∧ 0 < extremum y b c+b-c ∧
    (extremum y b c-y)*(extremum y b c+b-c) = 1 := by
  have h1 := Real.sq_sqrt (show 0 ≤ (y-c+b)^2+4 by positivity)
  have h2 : |y-c+b| < Real.sqrt ((y-c+b)^2+4) := by
    apply (Real.lt_sqrt (abs_nonneg _)).mpr
    rw [sq_abs]
    linarith
  unfold extremum
  obtain ⟨h3,h4⟩ := abs_lt.mp h2
  exact ⟨by linarith,by linarith,by linarith only [h1]⟩

theorem far_peak (hj : G ≤ j) (hJ : t = max G (extremum y b c)) :
    max (j+b-c) 0*exp (j*y-j^2/2) ≤ (t+b-c)*exp (t*y-t^2/2) := by
  obtain ⟨h0,h1,h2⟩ := extremum_eq y b c
  have h3 : extremum y b c ≤ t := by rw [hJ]; exact le_max_right _ _
  have h4 : 0 < t+b-c := by linarith
  have h5 : 1 ≤ (t-y)*(t+b-c) := by
    rw [← h2]
    exact mul_le_mul (by linarith) (by linarith) h1.le (by linarith)
  have h6 : j-t ≤ (t-y)*(t+b-c)*(j-t) := by
    rcases le_total G (extremum y b c) with h|h
    · rw [hJ,max_eq_right h,h2,one_mul]
    exact le_mul_of_one_le_left (by rw [hJ,max_eq_left h]; linarith) h5
  have h7 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp
    (t*y-t^2/2-(j*y-j^2/2))) h4.le
  rw [Real.exp_sub,← mul_div_assoc] at h7
  rw [← le_div_iff₀ (Real.exp_pos _)]
  exact max_le (by linarith only [h7,h6,mul_nonneg h4.le (sq_nonneg (j-t))]) (by positivity)

theorem check_peak (hG : 0 ≤ G) (hM : 0 ≤ M) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hy : y ≤ U) (hz : L ≤ z) (hJ : t = max G (extremum U b c))
    (ht : M*(t+b-c)*exp (t*U-t^2/2) ≤ c*foot B L) :
    ∀ j ≥ G, M*max (j+b-c) 0*exp (j*y-j^2/2) ≤ c*foot B z := by
  intro j hj
  have h₁ := Real.exp_le_exp.mpr (sub_le_sub_right
    (mul_le_mul_of_nonneg_left hy (hG.trans hj)) (j^2/2))
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (le_max_right (j+b-c) 0)).trans (far_peak hj hJ)
  rw [mul_assoc]
  rw [mul_assoc] at ht
  refine ((mul_le_mul_of_nonneg_left h₂ hM).trans ht).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (min_le_min le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hz _) hB))) hc

theorem rise_anti (hw : 0 < w) (hp : 0 < P) (hq : P ≤ 1) (hD : 4.2 ≤ D)
    (hd : D ≤ d) (V v z : ℝ) : rise P d (2*w) V v z ≤ rise P D (2*w) V v z := by
  let g (x : ℝ) := (max x (z+1)+2*w)*exp (-((max (x-z) 0)^2)/2)
  have h : g d ≤ g D := by
    rcases le_total d (z+1) with h|h
    · unfold g
      rw [max_eq_right h,max_eq_right (hd.trans h)]
      have h1 := pow_le_pow_left₀ (le_max_right (D-z) 0)
        (max_le_max (sub_le_sub_right hd z) le_rfl) 2
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by linarith)
    have he : g d = (d+2*w)*Wits.Gaussian.W z d := by
      rw [Wits.Gaussian.W]
      unfold g
      rw [max_eq_left h,max_eq_left (by linarith : 0 ≤ d-z)]
    rw [he]
    exact Local.Scatter.kernel_peak hw hD hd z
  have he (x : ℝ) : rise P x (2*w) V v z =
      ((1-P)/P*exp (((|z|+v)^2+V)/2))*g x := by
    unfold g rise
    rw [mul_mul_mul_comm ((1-P)/P) (exp _) _ (exp _),← Real.exp_add]
    ring_nf
  rw [he,he]
  exact mul_le_mul_of_nonneg_left h
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hq) hp.le) (Real.exp_pos _).le)
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentGridPrior.lean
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

open Geo

def sourceWeight (a x : ℝ) := exp (-x*(2*a+x)/50)
def node (L : ℝ) (n : ℕ) := -L+n/100

theorem sourceWeight_decreases (ha : -a ≤ x) (hx : x ≤ y) :
    sourceWeight a y ≤ sourceWeight a x := by
  apply Real.exp_le_exp.mpr
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0 ≤ 2*a+x+y)]

theorem window_value (hp : p.σ=5) (hf : Continuous f) (a L q : ℝ) :
    window p a L q f = (∫ x in Ioc (-L) q, f x*sourceWeight a x)*
      (dens p a/p.source.real (Ioc (a-L) (a+q))) := by
  rw [← (window_pdf hp hf a L q).2, ←integral_mul_const,←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioc (-L) q
  · rw [pdf,indicator_of_mem hx,indicator_of_mem hx,shift_density hp,sourceWeight,
      show -a*x/25-x^2/50= -x*(2*a+x)/50 by ring];ring
  simp [pdf,indicator,hx]

theorem grid_partition (hf : Continuous f) (L : ℝ) (n : ℕ) :
    (∫ x in Ioc (-L) (node L n), f x) =
      ∑ i ∈ Finset.range n, ∫ x in Ioc (node L i) (node L (i+1)), f x := by
  induction n with
  | zero => simp [node]
  | succ n ih =>
    have ha : -L ≤ node L n := le_add_of_nonneg_right (by positivity)
    have hb : node L n ≤ node L (n+1) := by unfold node;push_cast;linarith
    rw [←Ioc_union_Ioc_eq_Ioc ha hb,setIntegral_union
      (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self),Finset.sum_range_succ,ih]

theorem prior_cell (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (ha : L ≤ a)
    (i : ℕ) (hm : ∀ t ∈ Ioc (node L i) (node L (i+1)), f t ≤ U) :
    (∫ x in Ioc (node L i) (node L (i+1)), f x*sourceWeight a x) ≤
      0.01*(U*sourceWeight a (node L i)) := by
  have he : node L (i+1)-node L i = 0.01 := by unfold node; push_cast;ring
  have hc : Continuous (sourceWeight a) := by unfold sourceWeight;fun_prop
  have hi : IntegrableOn (fun x => f x*sourceWeight a x) (Ioc (node L i) (node L (i+1))) :=
    ((hf.mul hc).integrableOn_Icc (a:=node L i)
    (b:=node L (i+1))).mono_set Ioc_subset_Icc_self
  have hl : -a ≤ node L i := le_trans (neg_le_neg ha) (le_add_of_nonneg_right (by positivity))
  have hh : (∫ x in Ioc (node L i) (node L (i+1)), f x*sourceWeight a x) ≤
      ∫ _ : ℝ in Ioc (node L i) (node L (i+1)), U*sourceWeight a (node L i) := by
    apply setIntegral_mono_on hi (integrable_const _) measurableSet_Ioc
    intro x hx
    exact mul_le_mul (hm x hx) (sourceWeight_decreases hl hx.1.le)
      (Real.exp_pos _).le ((hn x).trans (hm x hx))
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (by linarith),he] at hh
  exact hh

theorem prior_base_cell (ha : L ≤ a) (i : ℕ) :
    0.01*sourceWeight a (node L (i+1)) ≤
    ∫ x in Ioc (node L i) (node L (i+1)), sourceWeight a x := by
  have he : node L (i+1)-node L i = 0.01 := by unfold node; push_cast;ring
  have hc : Continuous (sourceWeight a) := by unfold sourceWeight;fun_prop
  have hl : -a ≤ node L i := le_trans (neg_le_neg ha) (le_add_of_nonneg_right (by positivity))
  have hh : (∫ _ : ℝ in Ioc (node L i) (node L (i+1)), sourceWeight a (node L (i+1))) ≤
      ∫ x in Ioc (node L i) (node L (i+1)), sourceWeight a x := by
    apply setIntegral_mono_on (integrable_const _)
      (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
    intro x hx
    exact sourceWeight_decreases (hl.trans hx.1.le) hx.2
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (by linarith),he] at hh
  exact hh
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentWindowGrid.lean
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

open Geo
theorem prior_grid (hp : p.σ=5) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (ha : L ≤ a) (hL : -L < q) (n : ℕ) (he : node L n=q) (u : ℕ → ℝ)
    (hm : ∀ i ∈ Finset.range n, ∀ t ∈ Ioc (node L i) (node L (i+1)), f t ≤ u i)
    (hU : 0 ≤ U) (h : (∑ i ∈ Finset.range n, u i*sourceWeight a (node L i)) ≤
        U*(∑ i ∈ Finset.range n, sourceWeight a (node L (i+1)))) :
    window p a L q f ≤ U := by
  have hc : Continuous (sourceWeight a) := by unfold sourceWeight;fun_prop
  have hi : (∫ x in Ioc (-L) q, f x*sourceWeight a x) ≤
      U*(∫ x in Ioc (-L) q, sourceWeight a x) := by
    erw [←he,grid_partition (hf.mul hc),grid_partition hc]
    refine le_trans (Finset.sum_le_sum fun i hi => prior_cell hf hn ha i (hm i hi)) ?_
    rw [← Finset.mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.01)) ?_
    rw [mul_left_comm,Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => prior_base_cell ha i) hU
  have hj := window_value hp (continuous_const (y:=(1:ℝ))) a L q
  simp only [one_mul,window_one p a hL] at hj
  rw [window_value hp hf]
  refine (mul_le_mul_of_nonneg_right hi (div_nonneg (gaussianPDFReal_nonneg ..)
    (zone_mass p a hL).le)).trans_eq ?_
  rw [mul_assoc]
  exact (congrArg (U * ·) hj.symm).trans (mul_one U)

def getEdge (L : ℝ) (left : Bool) (i : ℕ) := if left then node L i else node L (i+1)

theorem prior_edge (hp : p.σ=5) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (ha : L ≤ a) (hL : -L < q) (n : ℕ) (he : node L n=q) (left : Bool)
    (hm : if left then Antitone f else Monotone f)
    (hU : 0 ≤ U) (h : (∑ i ∈ Finset.range n, f (getEdge L left i)*sourceWeight a (node L i)) ≤
        U*(∑ i ∈ Finset.range n, sourceWeight a (node L (i+1)))) :
    window p a L q f ≤ U := by
  refine prior_grid hp hf hn ha hL n he (fun i => f (getEdge L left i)) ?_ hU h
  intro i _ t ht
  cases left
  · exact (show Monotone f from hm) ht.2
  exact (show Antitone f from hm) ht.1.le
end Wits.Gaussian.V14.Adjacent

end
end
-- V14StableCostTail.lean
section

/-! A positive-width outer interval past 10 is covered once for both
noise directions. All prices below use the full Gaussian law. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open V11.Swap
set_option maxHeartbeats 8500000
set_option maxRecDepth 50000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {f g : ℝ → ℝ}
variable {x y u v z a b q ℓ r m L P D V s θ w W e B G E : ℝ}

theorem cost_large (hw : 0 ≤ w) (hw' : w ≤ 1) (hD : 4.2 ≤ D) (he : e ≤ 2)
    (hf : ∀ z, f z ≤ 2*|z|+14) (hz : 10 ≤ z) :
    sideCost w D e 4.2 f z ≤ (2*z+14)*(z+z^2/2*(z+3)) := by
  have hz' : 0 ≤ z := by linarith only [hz]
  have h₁ : w^2/4.2 ≤ 1 := (div_le_iff₀ (by norm_num : (0:ℝ)<4.2)).mpr
    (by linarith only [pow_le_pow_left₀ hw hw' 2])
  have h₂ : 0 ≤ C z := by unfold C; nlinarith only [hz]
  have h₃ : C z ≤ z^2/2 := by unfold C;linarith
  have h₄ : -(z+3) ≤ D-e-w^2/4.2-z := by linarith only [h₁,hD,he]
  have h₅ : max (z-C z*(D-e-w^2/4.2-z)) 0 ≤ z+z^2/2*(z+3) := by
    apply max_le _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h₄ h₂,
      mul_le_mul_of_nonneg_right h₃ (show 0 ≤ z+3 by positivity)]
  have h₆ := hf z
  rw [abs_of_nonneg hz'] at h₆
  rw [sideCost,if_neg (by linarith only [hz] : ¬z<1),amount,mul_comm]
  exact mul_le_mul h₆ h₅ (le_max_right _ _) (by positivity)

theorem costs_tail (hw : 0 ≤ w) (hw' : w ≤ 1) (hD : 4.2 ≤ D) (he : e ≤ 2)
    (hG : 4.2 ≤ G) (hE : E ≤ 2) (hm : Measurable f) (hn : Measurable g)
    (hf : ∀ z, |f z| ≤ 2*|z|+14) (hg : ∀ z, |g z| ≤ 2*|z|+14) :
    (∫ z in Ioi 10, sideCost w D e 4.2 f z+sideCost w G E 4.2 g z ∂noise) < 10^(-12:ℤ) := by
  have hx : Ioi (10:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi (by norm_num)
  have hi := ((side_integrable hm hf w D e 4.2).mono_set hx).add
    ((side_integrable hn hg w G E 4.2).mono_set hx)
  have h : (∫ z in Ioi 10, sideCost w D e 4.2 f z+sideCost w G E 4.2 g z ∂noise) ≤
      ∫ z, 8*V11.Swap.high 9.5 z ∂noise := by
    rw [←integral_indicator measurableSet_Ioi]
    apply integral_mono ((integrable_indicator_iff measurableSet_Ioi).mpr hi) ((high_int _).const_mul _)
    intro z
    by_cases hz : z ∈ Ioi (10:ℝ)
    · rw [indicator_of_mem hz]
      have h₁ := cost_large hw hw' hD he (fun z => (le_abs_self _).trans (hf z)) (le_of_lt hz)
      have h₂ := cost_large hw hw' hG hE (fun z => (le_abs_self _).trans (hg z)) (le_of_lt hz)
      change sideCost w D e 4.2 f z+sideCost w G E 4.2 g z ≤ 8*V11.Swap.high 9.5 z
      linarith only [h₁,h₂,lower_debit_point (le_of_lt hz)]
    rw [indicator_of_notMem hz]
    exact mul_nonneg (by norm_num) (high_nn _ _)
  rw [integral_const_mul] at h
  have h' := fourth_small
  norm_num at h' ⊢
  linarith only [h,h']

theorem truncate_costs (hw : 0 ≤ w) (hw' : w ≤ 1) (hD : 4.2 ≤ D) (he : e ≤ 2)
    (hG : 4.2 ≤ G) (hE : E ≤ 2) (hm : Measurable f) (hn : Measurable g)
    (hf : ∀ z, |f z| ≤ 2*|z|+14) (hg : ∀ z, |g z| ≤ 2*|z|+14) :
    (∫ z in Ioi 0, sideCost w D e 4.2 f z ∂noise)+
      (∫ z in Ioi 0, sideCost w G E 4.2 g z ∂noise) <
    (∫ z in Ioc 0 10, sideCost w D e 4.2 f z+sideCost w G E 4.2 g z ∂noise)+10^(-12:ℤ) := by
  have hi := side_integrable hm hf w D e 4.2
  have hj := side_integrable hn hg w G E 4.2
  have ha : IntegrableOn (fun z => sideCost w D e 4.2 f z+sideCost w G E 4.2 g z) (Ioi 0) noise := hi.add hj
  rw [←integral_add hi hj,←Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 10),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (ha.mono_set (fun _ h => h.1))
      (ha.mono_set (Ioi_subset_Ioi (by norm_num)))]
  exact add_lt_add_right (costs_tail hw hw' hD he hG hE hm hn hf hg) _

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableQuadrature.lean
section

/-! Composite upper sums for both outer debit terms. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {f g : ℝ → ℝ}
variable {x y u v z a b q ℓ r m L P D V s θ w W e B G E : ℝ}

theorem positive_mass (hx : 0 ≤ x) (hy : x ≤ y) :
    noise.real (Ioc x y) ≤ (y-x)*TableBound.bell x := by
  have h : noise.real (Ioc x y) = ∫ z in Ioc x y, TableBound.bell z := by
    have hh : noise.real (Ioc x y) = ∫ _ in Ioc x y, (1:ℝ) ∂noise := by
      rw [setIntegral_const,smul_eq_mul,mul_one]
    rw [hh,←integral_indicator measurableSet_Ioc,noise,integral_gaussianReal_eq_integral_smul one_ne_zero,
      ←integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ Ioc x y <;> simp [hz,TableBound.bell]
  rw [h]
  have h₁ := setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
    (show IntegrableOn (fun _ : ℝ => TableBound.bell x) (Ioc x y) volume from
      continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    measurableSet_Ioc (fun _ hz => Geo.bell_order hx hz.1.le)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hy] at h₁
  exact h₁

def noiseNode (δ : ℝ) (i : ℕ) := δ*i

theorem noise_sum (hi : IntegrableOn f (Ioi 0) noise) {δ : ℝ} (hδ : 0 < δ)
    (n : ℕ) (c : ℕ → ℝ)
    (hc : ∀ i ∈ Finset.range n, 0 ≤ c i ∧
      ∀ z ∈ Ioc (noiseNode δ i) (noiseNode δ (i+1)), f z ≤ c i) :
    (∫ z in Ioc 0 (noiseNode δ n), f z ∂noise) ≤
      ∑ i ∈ Finset.range n, δ*TableBound.bell (noiseNode δ i)*c i := by
  induction n with
  | zero => simp [noiseNode]
  | succ n ih =>
    have h₀ : 0 ≤ noiseNode δ n := by unfold noiseNode;positivity
    have h₁ : noiseNode δ n ≤ noiseNode δ (n+1) := by
      unfold noiseNode
      rw [Nat.cast_succ,mul_add,mul_one]
      linarith only [hδ]
    have h₂ : Ioc (noiseNode δ n) (noiseNode δ (n+1)) ⊆ Ioi 0 :=
      fun _ hz => h₀.trans_lt hz.1
    have h₃ := hc n (Finset.mem_range.mpr (Nat.lt_succ_self _))
    have h₄ := setIntegral_mono_on (hi.mono_set h₂) (integrable_const (c n))
      measurableSet_Ioc h₃.2
    rw [setIntegral_const,smul_eq_mul] at h₄
    rw [Finset.sum_range_succ,←Ioc_union_Ioc_eq_Ioc h₀ h₁,setIntegral_union
      (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hi.mono_set (fun _ hz => hz.1)) (hi.mono_set h₂)]
    refine add_le_add (ih (fun i h => hc i (Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Finset.mem_range.mp h))))) (h₄.trans ?_)
    have h₅ := positive_mass h₀ h₁
    rw [show noiseNode δ (n+1)-noiseNode δ n=δ by unfold noiseNode;push_cast;ring] at h₅
    exact mul_le_mul_of_nonneg_right h₅ h₃.1

theorem costs_grid (hw : 0 ≤ w) (hw' : w ≤ 1) (hD : 4.2 ≤ D) (he : e ≤ 2)
    (hG : 4.2 ≤ G) (hE : E ≤ 2) (hm : Measurable f) (hn : Measurable g)
    (hf : ∀ z, |f z| ≤ 2*|z|+14) (hg : ∀ z, |g z| ≤ 2*|z|+14)
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (hN : noiseNode δ n = 10) (c : ℕ → ℝ)
    (hc : ∀ i ∈ Finset.range n, 0 ≤ c i ∧
      ∀ z ∈ Ioc (noiseNode δ i) (noiseNode δ (i+1)),
        sideCost w D e 4.2 f z+sideCost w G E 4.2 g z ≤ c i) :
    (∫ z in Ioi 0, sideCost w D e 4.2 f z ∂noise)+
      (∫ z in Ioi 0, sideCost w G E 4.2 g z ∂noise) <
      (∑ i ∈ Finset.range n, δ*TableBound.bell (noiseNode δ i)*c i)+10^(-12:ℤ) := by
  have hi : IntegrableOn
      (fun z => sideCost w D e 4.2 f z+sideCost w G E 4.2 g z) (Ioi 0) noise :=
    (side_integrable hm hf _ _ _ _).add (side_integrable hn hg _ _ _ _)
  have h := noise_sum hi hδ n c hc
  rw [hN] at h
  exact (truncate_costs hw hw' hD he hG hE hm hn hf hg).trans_le (add_le_add h le_rfl)

theorem debit_nodes : noiseNode 0.002 5000 = 10 := by norm_num [noiseNode]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableRangePrices.lean
section

/-! The exterior debit in one of the three center ranges is paid
at common upper bounds on the four prior statistics. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
set_option maxHeartbeats 9700000
set_option maxRecDepth 56000
set_option autoImplicit false
set_option Elab.async false
variable {x y u v z a b q ℓ r m L P D V s θ w W e B G E : ℝ}
variable {V' F F' m₁ m₂ n₁ n₂ U U' : ℝ}

theorem right_nn (hP : 0 < P) (hP' : P ≤ 1) (hD : 4.2 ≤ D) (hB : 0 ≤ B) (V v z : ℝ) :
    0 ≤ rightCost P D B V v z := by
  have hn := sub_nonneg.mpr hP'
  have ht : 0 ≤ max D (z+1) := le_max_of_le_left (by linarith only [hD])
  unfold rightCost rise
  exact le_min (by positivity)
    (mul_nonneg (mul_nonneg (div_nonneg hn hP.le) (add_nonneg ht hB)) (Real.exp_pos _).le)

theorem left_nn (hP : 0 < P) (hB : 0 ≤ B) (U t z : ℝ) :
    0 ≤ leftCost P B U t z := by
  unfold leftCost fallBound
  split
  · exact le_min (by positivity) (by positivity)
  positivity

theorem right_lin (P D B V v z : ℝ) : rightCost P D B V v z ≤ 2*|z|+14 :=
  min_le_left _ _

theorem left_lin (P B U t z : ℝ) : leftCost P B U t z ≤ 2*|z|+14 := by
  unfold leftCost
  split
  · exact min_le_left _ _
  exact le_rfl

theorem radius_le (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (h₁' : m₁ ≤ n₁) (h₂' : m₂ ≤ n₂)
    (x : ℝ) : max |x+m₁| |x-m₂| ≤ max |x+n₁| |x-n₂| := by
  have hL : -m₁ ∈ Icc (-n₁) n₂ := ⟨neg_le_neg h₁',by linarith only [h₁,h₂,h₂']⟩
  have hR : m₂ ∈ Icc (-n₁) n₂ := ⟨by linarith only [h₂,h₁,h₁'],h₂'⟩
  rw [←sub_neg_eq_add,abs_sub_comm x (-m₁),abs_sub_comm x m₂]
  exact max_le (center_bound hL x) (center_bound hR x)

theorem panel_anti (hD : 4.2 ≤ D) (hw : 0 ≤ w) (hW : 0 ≤ W) (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (h₁' : m₁ ≤ n₁) (h₂' : m₂ ≤ n₂) (hV : V ≤ V') (hF : F ≤ F') (a x : ℝ) :
    panel a w W x n₁ n₂ V' F' D ≤ panel a w W x m₁ m₂ V F D := by
  have hB := add_nonneg hw hW
  have hB' : 0 ≤ (w+W)/2 := by positivity
  obtain ⟨hP,hP'⟩ := fraction_range a
  have hx : 0 ≤ max (W-x) (x+w) := by
    rcases le_total x 0 with h|h
    · exact le_max_of_le_left (sub_nonneg.mpr (h.trans hW))
    exact le_max_of_le_right (add_nonneg h hw)
  have hR (z : ℝ) :=
    fraction_rise (z:=z) hP hP' hD hB le_rfl hV
      ((abs_nonneg _).trans (le_max_left _ _)) (radius_le h₁ h₂ h₁' h₂' x)
  have hL (z : ℝ) := fraction_fall (z:=z) (t:=max x 0) hP hB le_rfl
    (add_nonneg hw h₂) (add_le_add (le_refl w) h₂')
  refine sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left hF (by positivity)) _)
    (add_le_add ?_ ?_)
  · exact side_integral_raise hB' le_rfl le_rfl le_rfl (right_meas _ _ _ _ _)
      (right_meas _ _ _ _ _) (right_nn hP hP' hD hB _ _)
      (fun z => min_le_min le_rfl (hR z)) (right_lin _ _ _ _ _)
  refine side_integral_raise hB' le_rfl le_rfl (sub_le_sub_right h₂' x)
      (left_meas _ _ _ _) (left_meas _ _ _ _) (left_nn hP hB _ _) ?_ (left_lin _ _ _ _)
  intro z
  unfold leftCost
  split
  · exact min_le_min le_rfl (hL z)
  exact le_rfl

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StablePanels.lean
section

/-! For each center range the same four nonnegative ceilings may
be used in the debit comparisons of a given row. The source witnesses
need only be checked at the corresponding fixed corner windows. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
set_option maxHeartbeats 12000000
set_option maxRecDepth 56000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {x y u v z a b q ℓ r m L P D V s θ w W e B G E : ℝ}
variable {V' F F' m₁ m₂ n₁ n₂ U U' t : ℝ} {k : CenterRange} {i j : ℕ}

def Sources (p : Parameters) (k : CenterRange) (w W s θ U t n₁ n₂ V' F' : ℝ) :=
  ∀ i < k.columns, ∀ j < k.rows,
  let s' := min s (boundSlope k.start)
  let A := k.col i+1
  let α := k.col i
  let l := rowLength j
  let β := l+0.2
  ∃ m₁ m₂ v d V F,
    0 ≤ m₁ ∧ 0 ≤ m₂ ∧ 0 ≤ t+m₁ ∧
    m₁ ≤ n₁ ∧ m₂ ≤ n₂ ∧ V ≤ V' ∧ F ≤ F' ∧
    v ∈ Icc 0 (s'*l) ∧ d ∈ Icc 0 (s'*l) ∧
    min w (window p A β 2.3 (negative s' θ W)) ≤ m₁ ∧
    min W (window p α l 5.75 (positive s' θ W)) ≤ m₂ ∧
    varianceEnvelope p A l α β s' θ W v ≤ V ∧
    Real.exp (V/2)*fluxEnvelope p A l α β s' θ W w t U m₁ m₂ d ≤ F

theorem Sources.point (h : Sources p k w W s θ U t n₁ n₂ V' F')
    (hi : i < k.columns) (hj : j < k.rows) (hw : 0 ≤ w) (hW : 0 ≤ W)
    (hx : x ∈ Icc (-U) t) (hD : 4.2 ≤ D)
    (hm : m < panel k.start w W x n₁ n₂ V' F' D) : cornerPoint p k i j w W s θ x D m := by
  obtain ⟨m₁,m₂,v,d,V,F,h₁,h₂,hb,h₁',h₂',hV',hF',hv,hd,hm₁,hm₂,hV,hF⟩ := h i hi j hj
  exact ⟨m₁,m₂,U,t,v,d,V,F,h₁,h₂,hb,hx,hv,hd,hm₁,hm₂,hV,hF,
    hm.trans_le (panel_anti hD hw hW h₁ h₂ h₁' h₂' hV' hF' k.start x)⟩

inductive OutwardSum (k : CenterRange) (n₁ n₂ V F : ℝ) : ℝ → ℝ → ℝ → Prop
  | one {x y m : ℝ} (xy : x < y) (hx : 0 ≤ x) (hy : y ≤ 0.45)
      (estimate : ∀ z ∈ Icc x y,
        m < panel k.start 0.46 0.90 z n₁ n₂ V F (4.65-z)) :
      OutwardSum k n₁ n₂ V F x y (m*(y-x))
  | add {x y z v w : ℝ} (left : OutwardSum k n₁ n₂ V F x y v)
      (right : OutwardSum k n₁ n₂ V F y z w) : OutwardSum k n₁ n₂ V F x z (v+w)

theorem OutwardSum.sound (h : OutwardSum k n₁ n₂ V F x y v)
    (hs : Sources p k 0.46 0.90 0.093 0.20 0 0.45 n₁ n₂ V F)
    (hi : i < k.columns) (hj : j < k.rows) : OffsetSum p k i j x y v := by
  induction h with
  | one xy hx hy estimate =>
    refine .one xy ?_
    intro z hz
    exact hs.point hi hj (by norm_num) (by norm_num)
      ⟨by linarith only [hx,hz.1],hz.2.trans hy⟩ (by linarith only [hz.2,hy]) (estimate z hz)
  | add _ _ ih jh => exact .add ih jh

def RangeCase (p : Parameters) (k : CenterRange) (w W s θ m : ℝ) :=
  ∃ n₁ n₂ V F, Sources p k w W s θ w W n₁ n₂ V F ∧
    ∀ x ∈ Icc (-w) W, m < panel k.start w W x n₁ n₂ V F 4.2

theorem RangeCase.sound (h : RangeCase p k w W s θ m)
    (hi : i < k.columns) (hj : j < k.rows) (hw : 0 ≤ w) (hW : 0 ≤ W) :
    cornerRow p k i j w W s θ m := by
  obtain ⟨n₁,n₂,V,F,hs,hp⟩ := h
  exact fun x hx => hs.point hi hj hw hW hx le_rfl (hp x hx)

structure Seven (p : Parameters) (k : CenterRange) : Prop where
  start : ∃ n₁ n₂ V F v, Sources p k 0.46 0.90 0.093 0.20 0 0.45 n₁ n₂ V F ∧
    OutwardSum k n₁ n₂ V F 0 0.45 v ∧ 0.4934*0.45 ≤ v
  one : RangeCase p k 0.46 0.45 0.093 0.20 0.4830
  two : RangeCase p k 0.46 0.45 0.080 0.080 0.6157
  three : RangeCase p k 0.38 0.36 0.062 0.062 0.8090
  four : RangeCase p k 0.305 0.29 0.050 0.050 0.8916
  five : RangeCase p k 0.275 0.26 0.045 0.045 0.9139
  six : RangeCase p k 0.265 0.25 0.043 0.043 0.92068

theorem three_ranges (h : ∀ k : CenterRange, Seven p k) : Tables p := by
  intro k i hi j hj
  have H := h k
  refine ⟨?_,H.one.sound hi hj (by norm_num) (by norm_num),
    H.two.sound hi hj (by norm_num) (by norm_num),H.three.sound hi hj (by norm_num) (by norm_num),
    H.four.sound hi hj (by norm_num) (by norm_num),H.five.sound hi hj (by norm_num) (by norm_num),
    H.six.sound hi hj (by norm_num) (by norm_num)⟩
  obtain ⟨n₁,n₂,V,F,v,hs,hv,hv'⟩ := H.start
  exact ⟨v,hv.sound hs hi hj,hv'⟩

theorem later_from_seven {T : ℝ → ℝ} (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : ∀ k : CenterRange, Seven classical k) :
    LaterOnly classical T := later_from_tables ht h (three_ranges hc)

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableRiemann.lean
section

/-! Fixed-source upper sums with the original 1/100 mesh. All
denominator weights are taken at the right-hand rectangle endpoint. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
set_option maxHeartbeats 15000000
set_option maxRecDepth 50000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {x y u v z a b q ℓ r m L P D V s θ w W e B G E : ℝ}
variable {V' F F' m₁ m₂ n₁ n₂ U U' t d : ℝ} {k : CenterRange} {i j : ℕ}
variable {f : ℝ → ℝ} {left : Bool}

def MeshBound (a L q : ℝ) (left : Bool) (f : ℝ → ℝ) (U : ℝ) : Prop :=
  ∃ n : ℕ, node L n=q ∧ 0 ≤ U ∧
    (∑ i ∈ Finset.range n, f (getEdge L left i)*sourceWeight a (node L i)) ≤
    U*(∑ i ∈ Finset.range n, sourceWeight a (node L (i+1)))

theorem MeshBound.sound (h : MeshBound a L q left f U) (hp : p.σ=5)
    (ha : L ≤ a) (hL : -L < q) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hm : if left then Antitone f else Monotone f) :
    window p a L q f ≤ U := by
  obtain ⟨n,he,hU,hf'⟩ := h
  exact prior_edge hp hf hn ha hL n he left hm hU hf'

theorem MeshBound.mean_lower (h : MeshBound a L q true (negative s θ W) U)
    (hp : p.σ=5) (ha : L ≤ a) (hL : -L < q) (hs : 0 ≤ s) (ht : 0 ≤ θ) :
    window p a L q (negative s θ W) ≤ U :=
  h.sound hp ha hL ((displacement_cont s θ W).neg.max continuous_const) (fun _ => le_max_right _ _)
    (show Antitone (negative s θ W) from
      fun _ _ he => max_le_max (neg_le_neg (displacement_mono hs ht _ he)) le_rfl)

theorem MeshBound.mean_upper (h : MeshBound a L q false (positive s θ W) U)
    (hp : p.σ=5) (ha : L ≤ a) (hL : -L < q) (hs : 0 ≤ s) (ht : 0 ≤ θ) :
    window p a L q (positive s θ W) ≤ U :=
  h.sound hp ha hL ((displacement_cont s θ W).max continuous_const) (fun _ => le_max_right _ _)
    (show Monotone (positive s θ W) from
      fun _ _ he => max_le_max (displacement_mono hs ht _ he) le_rfl)

theorem MeshBound.square_lower (h : MeshBound a L q true (sqL s θ W d) U)
    (hp : p.σ=5) (ha : L ≤ a) (hL : -L < q) (hs : 0 ≤ s) (ht : 0 ≤ θ) :
    window p a L q (sqL s θ W d) ≤ U := by
  apply h.sound hp ha hL (sqL_cont ..) (fun _ => sq_nonneg _)
  change Antitone (sqL s θ W d)
  intro x y he
  exact pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_sub (neg_le_neg (displacement_mono hs ht W he)) le_rfl) le_rfl) 2

theorem sqR_increases (hs : 0 ≤ s) (ht : 0 ≤ θ) (W d : ℝ) : Monotone (sqR s θ W d) := by
  intro x y he
  exact pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (add_le_add (displacement_mono hs ht W he) le_rfl) le_rfl) 2

theorem MeshBound.square_upper (h : MeshBound a L q false (sqR s θ W d) U)
    (hp : p.σ=5) (ha : L ≤ a) (hL : -L < q) (hs : 0 ≤ s) (ht : 0 ≤ θ) :
    window p a L q (sqR s θ W d) ≤ U :=
  h.sound hp ha hL (sqR_cont ..) (fun _ => sq_nonneg _) (sqR_increases hs ht _ _)

theorem MeshBound.exp_upper (h : MeshBound a L q false (upsilon s θ W w t U m₁ m₂ d) U')
    (hp : p.σ=5) (ha : L ≤ a) (hL : -L < q) (hs : 0 ≤ s) (ht : 0 ≤ θ) (hb : 0 ≤ t+m₁) :
    window p a L q (upsilon s θ W w t U m₁ m₂ d) ≤ U' := by
  apply h.sound hp ha hL (upsilon_cont ..)
    (fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  change Monotone (upsilon s θ W w t U m₁ m₂ d)
  intro x y he
  have hv := cap_mono hb w U m₂ (displacement_mono hs ht W he)
  exact mul_le_mul (Real.exp_le_exp.mpr hv) (sqR_increases hs ht W d he)
    (sq_nonneg _) (Real.exp_pos _).le

def Rectangles (k : CenterRange) (w W s θ U t n₁ n₂ V' F' : ℝ) :=
  ∀ i < k.columns, ∀ j < k.rows,
  let s' := min s (boundSlope k.start)
  let A := k.col i+1
  let α := k.col i
  let l := rowLength j
  let β := l+0.2
  ∃ m₁ m₂ v d V F lo hi vl vr fl fr,
    0 ≤ m₁ ∧ 0 ≤ m₂ ∧ 0 ≤ t+m₁ ∧
    m₁ ≤ n₁ ∧ m₂ ≤ n₂ ∧ V ≤ V' ∧ F ≤ F' ∧
    v ∈ Icc 0 (s'*l) ∧ d ∈ Icc 0 (s'*l) ∧
    MeshBound A β 2.3 true (negative s' θ W) lo ∧ min w lo ≤ m₁ ∧
    MeshBound α l 5.75 false (positive s' θ W) hi ∧ min W hi ≤ m₂ ∧
    MeshBound A β 2.3 true (sqL s' θ W v) vl ∧
    MeshBound α l 5.75 false (sqR s' θ W v) vr ∧ vl+vr ≤ V ∧
    MeshBound A β 2.3 true (sqL s' θ W d) fl ∧
    MeshBound α l 5.75 false (upsilon s' θ W w t U m₁ m₂ d) fr ∧
    Real.exp (V/2)*(Real.exp (cap0 w t U m₁ m₂)*fl+fr) ≤ F

theorem Rectangles.sound (h : Rectangles k w W s θ U t n₁ n₂ V' F')
    (hp : p.σ=5) (hs : 0 ≤ s) (ht : 0 ≤ θ) : Sources p k w W s θ U t n₁ n₂ V' F' := by
  intro i hi j hj
  obtain ⟨m₁,m₂,v,d,V,F,lo,up,vl,vr,fl,fr,h₁,h₂,hb,hn₁,hn₂,hV,hF,hv,hd,
    hlo,hm₁,hup,hm₂,hvl,hvr,hv',hfl,hfr,hf'⟩ := h i hi j hj
  have hL : 0 ≤ rowLength j := by unfold rowLength;positivity
  have hA : 10 ≤ k.col i := by
    have hk : 10 ≤ k.start := by cases k <;> norm_num [CenterRange.start]
    exact hk.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hJ : j < 21 := hj.trans_le (by cases k <;> decide)
  have hJ' : (j:ℝ) < 21 := by exact_mod_cast hJ
  have hα : rowLength j ≤ k.col i := by unfold rowLength;linarith only [hA,hJ']
  have hβ : rowLength j+0.2 ≤ k.col i+1 := by linarith only [hα]
  have hx : -(rowLength j+0.2) < 2.3 := by linarith only [hL]
  have hy : -rowLength j < 5.75 := by linarith only [hL]
  have hs' := le_min hs (limits k.start).2.2.2.le
  refine ⟨m₁,m₂,v,d,V,F,h₁,h₂,hb,hn₁,hn₂,hV,hF,hv,hd,
    (min_le_min le_rfl (hlo.mean_lower hp hβ hx hs' ht)).trans hm₁,
    (min_le_min le_rfl (hup.mean_upper hp hα hy hs' ht)).trans hm₂,
    (add_le_add (hvl.square_lower hp hβ hx hs' ht) (hvr.square_upper hp hα hy hs' ht)).trans hv',?_⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hfl.square_lower hp hβ hx hs' ht) (Real.exp_pos _).le)
    (hfr.exp_upper hp hα hy hs' ht hb)) (Real.exp_pos _).le).trans hf'

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end

-- V14StableNoiseEnvelope.lean
section

/-! A rectangle bound for each of the two oriented pulls at both
signs of the noise. In the negative direction z₁ may be negative,
whereas H always bounds the absolute value. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
set_option maxHeartbeats 9000000
set_option maxRecDepth 55000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {f g : ℝ → ℝ}
variable {x y u v z a b q ℓ r m L P D V s θ w W e B G E : ℝ}
variable {U t t₀ l h D₀ D₁ e₀ z₁ H v₀ X Y m₁ m₂ : ℝ}

def rightRect (P D B V v z H : ℝ) :=
  min (2*H+14) ((1-P)/P*(max D (z+1)+B)*Real.exp (((H+v)^2+V-(max (D-z) 0)^2)/2))

def leftRect (P B U t z H : ℝ) :=
  if z ≤ 1.9+t then min (2*H+14) (fallBound P B U t z) else 2*H+14

theorem right_rect (hP : 0 < P) (hP' : P ≤ 1) (hB : 0 < B)
    (hD : 4.2 ≤ D₀) (hD' : D₀ ≤ D)
    (hv : 0 ≤ v) (hv' : v ≤ v₀) (hz : z ≤ z₁) (hz' : |z| ≤ H) :
    rightCost P D B V v z ≤ rightRect P D₀ B V v₀ z₁ H := by
  have h₁ := rise_anti (half_pos hB) hP hP' hD hD' V v z
  rw [show 2*(B/2)=B by ring] at h₁
  have h₂ : 0 ≤ (1-P)/P := div_nonneg (sub_nonneg.mpr hP') hP.le
  have h₃ : 0 ≤ max D₀ (z₁+1)+B :=
    add_nonneg (le_max_of_le_left (by linarith only [hD])) hB.le
  refine min_le_min (by linarith only [hz']) (h₁.trans ?_)
  unfold rise
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (add_le_add
      (max_le_max le_rfl (add_le_add hz le_rfl)) le_rfl) h₂
  · have hs := pow_le_pow_left₀ (add_nonneg (abs_nonneg z) hv) (add_le_add hz' hv') 2
    have ht := pow_le_pow_left₀ (le_max_right (D₀-z₁) 0)
      (max_le_max (sub_le_sub le_rfl hz) le_rfl) 2
    exact Real.exp_le_exp.mpr (by linarith only [hs,ht])
  · exact (Real.exp_pos _).le
  exact mul_nonneg h₂ h₃

theorem left_rect (hP : 0 < P) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (ht : t₀ ≤ t) (hz : z ≤ z₁) (hz' : |z| ≤ H) :
    leftCost P B U t z ≤ leftRect P B U t₀ z₁ H := by
  unfold leftRect
  split
  · rename_i h
    rw [leftCost,if_pos (show z ≤ 1.9+t by linarith only [hz,h,ht])]
    refine min_le_min (by linarith only [hz']) ?_
    unfold fallBound
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (add_le_add (by linarith only [hz,ht])
      (mul_le_mul_of_nonneg_left (max_le_max (by linarith only [hz,ht]) le_rfl) hU))
  exact (left_lin ..).trans (by linarith only [hz'])

theorem v_bound (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (hx : x ∈ Icc X Y) :
    max |x+m₁| |x-m₂| ≤ max |Y+m₁| |X-m₂| := by
  have hh : x+m₁ ≤ max |Y+m₁| |X-m₂| := (add_le_add hx.2 le_rfl).trans
    ((le_abs_self _).trans (le_max_left _ _))
  have hl : -(x-m₂) ≤ max |Y+m₁| |X-m₂| := (neg_le_neg (sub_le_sub hx.1 le_rfl)).trans
    ((neg_le_abs _).trans (le_max_right _ _))
  exact max_le (abs_le.mpr ⟨by linarith only [hl,h₁,h₂],hh⟩)
    (abs_le.mpr ⟨by linarith only [hl],by linarith only [hh,h₁,h₂]⟩)

theorem c_inc (hl : 0 ≤ l) (hz : z ∈ Ioc l h) :
    C l ≤ C z ∧ C z ≤ C h := by
  have hn := hl.trans hz.1.le
  unfold C
  exact ⟨by linarith only [pow_le_pow_left₀ hl hz.1.le 2],
    by linarith only [pow_le_pow_left₀ hn hz.2 2]⟩

def lowRect (w l h u v : ℝ) :=
  (2*h+2*|C l| *(2*w))*(u+v)+|C l| *(u^2+v^2)

def tallRect (w D e l h u : ℝ) :=
  let t := D-e-w^2/4.2-h
  max (h-min (C l*t) (C h*t)) 0 * u

theorem low_rect (hw : 0 ≤ w) (hl : 0 ≤ l) (hh : h ≤ 1)
    (hz : z ∈ Ioc l h) (hf : ∀ z, 0 ≤ f z) (hu : f z ≤ u) (hv : f (-z) ≤ v) :
    sideCost w D e 4.2 f z ≤ lowRect w l h u v := by
  have hn := hl.trans hz.1.le
  have hn' := hn.trans hz.2
  have h₁ : |C z| ≤ |C l| := by
    have hz' := hz.2.trans hh
    have h₂ : C z ≤ 0 := by unfold C; nlinarith only [hn,hz']
    rw [abs_of_nonpos h₂,abs_of_nonpos ((c_inc hl hz).1.trans h₂)]
    exact neg_le_neg (c_inc hl hz).1
  have h₂ := (hf z).trans hu
  have h₃ := (hf (-z)).trans hv
  have h₄ : (2*z+2*|C z| *(2*w))*(f z+f (-z))+|C z| *(f z^2+f (-z)^2) ≤ lowRect w l h u v := by
    apply add_le_add
    · exact mul_le_mul (add_le_add (by linarith only [hz.2])
        (mul_le_mul_of_nonneg_right (by linarith only [h₁]) (by positivity)))
        (add_le_add hu hv) (add_nonneg (hf _) (hf _)) (by positivity)
    exact mul_le_mul h₁ (add_le_add (pow_le_pow_left₀ (hf _) hu 2)
      (pow_le_pow_left₀ (hf _) hv 2)) (add_nonneg (sq_nonneg _) (sq_nonneg _)) (abs_nonneg _)
  unfold sideCost
  split
  · exact h₄
  rename_i hh'
  have he : z=1 := by linarith only [hh,hh',hz.2]
  refine le_trans ?_ h₄
  rw [he,amount,show C 1=0 by norm_num [C]]
  norm_num
  linarith only [hf 1,hf (-1)]

theorem tall_rect (hl : 1 ≤ l) (hz : z ∈ Ioc l h) (hD : D₀ ≤ D) (he : e ≤ e₀)
    (hf : 0 ≤ f z) (hu : f z ≤ u) :
    sideCost w D e 4.2 f z ≤ tallRect w D₀ e₀ l h u := by
  let t := D₀-e₀-w^2/4.2-h
  have hn := hl.trans hz.1.le
  have hc : 0 ≤ C z := by unfold C; nlinarith only [hn]
  have hi := c_inc (by linarith only [hl]) hz
  have hm : min (C l*t) (C h*t) ≤ C z*t := by
    rcases le_total 0 t with ht|ht
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hi.1 ht)
    exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hi.2 ht)
  have hv := hm.trans (mul_le_mul_of_nonneg_left
    (show t ≤ D-e-w^2/4.2-z by unfold t; linarith only [hD,he,hz.2]) hc)
  rw [sideCost,if_neg (not_lt_of_ge hn)]
  exact mul_le_mul (max_le_max (sub_le_sub hz.2 hv) le_rfl) hu hf (le_max_right _ _)

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableDebitRows.lean
section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
set_option maxHeartbeats 9000000
set_option maxRecDepth 55000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {f g : ℝ → ℝ}
variable {x y u v z a b q ℓ r m L P D V s θ w W e B G E : ℝ}
variable {U t t₀ l h D₀ D₁ e₀ z₁ H v₀ X Y m₁ m₂ : ℝ}

variable {F : ℝ}

/-- A joint bound both below and above the change of sign at unit noise. -/
def sideRect (w D e l h u v : ℝ) :=
  if h ≤ 1 then lowRect w l h u v else tallRect w D e l h u

theorem side_cell (hw : 0 ≤ w) (hl : 0 ≤ l) (hh : h ≤ 1 ∨ 1 ≤ l)
    (hz : z ∈ Ioc l h) (hD : D₀ ≤ D) (he : e ≤ e₀) (hf : ∀ z, 0 ≤ f z)
    (hu : f z ≤ u) (hv : f (-z) ≤ v) :
    sideCost w D e 4.2 f z ≤ sideRect w D₀ e₀ l h u v := by
  unfold sideRect
  split
  · rename_i ht
    exact low_rect hw hl ht hz hf hu hv
  rename_i ht
  exact tall_rect (hh.resolve_left ht) hz hD he (hf z) hu

def cellUpper (a w W X Y m₁ m₂ V D₀ l h : ℝ) :=
  let P := retainedFraction a
  let B := w+W
  let v₀ := max |Y+m₁| |X-m₂|
  let τ := max X 0
  let ru := rightRect P D₀ B V v₀ h h
  let rv := rightRect P D₀ B V v₀ (-l) h
  let lu := leftRect P B (w+m₂) τ h h
  let lv := leftRect P B (w+m₂) τ (-l) h
  sideRect (B/2) D₀ (Y+w) l h ru rv + sideRect (B/2) (outerGap a+τ) (m₂-X) l h lu lv

theorem cell_bound (hw : 0 < w) (hW : 0 ≤ W) (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (hx : x ∈ Icc X Y) (hD : 4.2 ≤ D₀) (hD' : D₀ ≤ D)
    (hl : 0 ≤ l) (hh : h ≤ 1 ∨ 1 ≤ l) (hz : z ∈ Ioc l h) :
    sideCost ((w+W)/2) D (x+w) 4.2
        (rightCost (retainedFraction a) D (w+W) V (max |x+m₁| |x-m₂|)) z+
      sideCost ((w+W)/2) (outerGap a+max x 0) (m₂-x) 4.2
        (leftCost (retainedFraction a) (w+W) (w+m₂) (max x 0)) z ≤
    cellUpper a w W X Y m₁ m₂ V D₀ l h := by
  obtain ⟨hP,hP'⟩ := fraction_range a
  have hB := add_pos_of_pos_of_nonneg hw hW
  have hB' := (half_pos hB).le
  have hv := v_bound h₁ h₂ hx
  have hv' : 0 ≤ max |x+m₁| |x-m₂| := le_max_of_le_left (abs_nonneg _)
  have hU := add_nonneg hw.le h₂
  have ht := max_le_max hx.1 (le_refl (0:ℝ))
  have hz₀ : |z| ≤ h := (abs_of_nonneg (hl.trans hz.1.le)).le.trans hz.2
  have hz₁ : |-z| ≤ h := (abs_neg z).le.trans hz₀
  exact add_le_add
    (side_cell hB' hl hh hz hD' (add_le_add hx.2 le_rfl)
      (right_nn hP hP' (hD.trans hD') hB.le _ _)
      (right_rect hP hP' hB hD hD' hv' hv hz.2 hz₀)
      (right_rect hP hP' hB hD hD' hv' hv (neg_le_neg hz.1.le) hz₁))
    (side_cell hB' hl hh hz (add_le_add le_rfl ht) (sub_le_sub le_rfl hx.1)
      (left_nn hP hB.le _ _)
      (left_rect hP hB.le hU ht hz.2 hz₀)
      (left_rect hP hB.le hU ht (neg_le_neg hz.1.le) hz₁))

theorem node_split (i : ℕ) :
    noiseNode 0.002 (i+1) ≤ 1 ∨ 1 ≤ noiseNode 0.002 i := by
  unfold noiseNode
  rcases lt_or_ge i 500 with h|h
  · left
    have hi : ((i+1:ℕ):ℝ) ≤ 500 := by exact_mod_cast (show i+1 ≤ 500 by omega)
    linarith only [hi]
  right
  have hi : (500:ℝ) ≤ i := by exact_mod_cast h
  linarith only [hi]

def cellPrice (a w W X Y m₁ m₂ V D₀ : ℝ) (i : ℕ) :=
  max (cellUpper a w W X Y m₁ m₂ V D₀ (noiseNode 0.002 i) (noiseNode 0.002 (i+1))) 0

def debit (a w W X Y m₁ m₂ V F D₀ : ℝ) :=
  1-(2+(w+W)*max (W-X) (Y+w))*F -
  ((∑ i ∈ Finset.range 5000, 0.002*TableBound.bell (noiseNode 0.002 i)*
      cellPrice a w W X Y m₁ m₂ V D₀ i)+10^(-12:ℤ))

theorem bounded_panel (hw : 0 < w) (hW : 0 ≤ W) (hB : w+W ≤ 2)
    (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (hF : 0 ≤ F)
    (hx : x ∈ Icc X Y) (hD : 4.2 ≤ D₀) (hD' : D₀ ≤ D)
    (he : Y+w ≤ 2) (hE : m₂-X ≤ 2) :
    debit a w W X Y m₁ m₂ V F D₀ < panel a w W x m₁ m₂ V F D := by
  obtain ⟨hP,hP'⟩ := fraction_range a
  have hB' := add_pos_of_pos_of_nonneg hw hW
  have hG : 4.2 ≤ outerGap a+max x 0 := le_add_of_le_of_nonneg
    (by unfold outerGap;split <;> norm_num) (le_max_right _ _)
  have hsub {A B C D : ℝ} (ab : A ≤ B) (cd : C < D) : A-D < B-C := by linarith only [ab,cd]
  refine hsub
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub le_rfl hx.1)
        (add_le_add hx.2 le_rfl)) hB'.le)) hF) _) ?_
  refine costs_grid (half_pos hB').le (by linarith only [hB]) (hD.trans hD')
    ((add_le_add hx.2 le_rfl).trans he) hG ((sub_le_sub le_rfl hx.1).trans hE)
    (right_meas _ _ _ _ _) (left_meas _ _ _ _) ?_ ?_ (by norm_num : (0:ℝ)<0.002) 5000
    debit_nodes (cellPrice a w W X Y m₁ m₂ V D₀) ?_
  · intro z
    rw [abs_of_nonneg (right_nn hP hP' (hD.trans hD') hB'.le _ _ _)]
    exact right_lin ..
  · intro z
    rw [abs_of_nonneg (left_nn hP hB'.le _ _ _)]
    exact left_lin ..
  intro i _
  exact ⟨le_max_right _ _,fun _ hz => (cell_bound hw hW h₁ h₂ hx hD hD'
    (by unfold noiseNode; positivity) (node_split i) hz).trans (le_max_left _ _)⟩

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableFiniteSeven.lean
section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
set_option maxHeartbeats 12000000
set_option maxRecDepth 56000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {x y u v z a b q ℓ r m L P D V s θ w W e B G E : ℝ}
variable {V' F F' m₁ m₂ n₁ n₂ U U' t : ℝ} {k : CenterRange} {i j : ℕ}

/-- Static prices. The seven rows below share the four upper bounds
over all source windows in a center range. -/
def StaticMesh (k : CenterRange) (w W s θ m : ℝ) (n : ℕ) :=
  ∃ n₁ n₂ V F, 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ n₂+w ≤ 2 ∧ 0 ≤ F ∧
    Rectangles k w W s θ w W n₁ n₂ V F ∧
    ∀ i < n,
      let X := -w+0.005*i
      m ≤ debit k.start w W X (X+0.005) n₁ n₂ V F 4.2

theorem StaticMesh.sound {n : ℕ} (hc : StaticMesh k w W s θ m n)
    (hp : p.σ=5) (hs : 0 ≤ s) (ht : 0 ≤ θ) (hw : 0 < w) (hW : 0 ≤ W)
    (hB : w+W ≤ 2) (hn : 0 < n) (he : W = -w+0.005*n) :
    RangeCase p k w W s θ m := by
  obtain ⟨n₁,n₂,V,F,h₁,h₂,hL,hF,hR,hc⟩ := hc
  refine ⟨n₁,n₂,V,F,hR.sound hp hs ht,?_⟩
  intro x hx
  obtain ⟨i,hi,hx'⟩ := mesh_cover x (-w) 0.005 n hn hx.1 (hx.2.trans_eq he)
  have hi' : (i:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hi)
  have he' : -w+0.005*i+0.005+w ≤ 2 := by linarith only [hi',he,hB]
  have hL' : n₂-(-w+0.005*i) ≤ 2 := by linarith only [Nat.cast_nonneg (α:=ℝ) i,hL]
  exact (hc i hi).trans_lt (bounded_panel hw hW hB h₁ h₂ hF hx' le_rfl le_rfl he' hL')

def startNode (i : ℕ) : ℝ := 0.005*i

def outgoing (k : CenterRange) (n₁ n₂ V F : ℝ) (i : ℕ) :=
  debit k.start 0.46 0.90 (startNode i) (startNode (i+1)) n₁ n₂ V F (4.65-startNode (i+1))

def StartMesh (k : CenterRange) :=
  ∃ n₁ n₂ V F, 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ n₂ ≤ 2 ∧ 0 ≤ F ∧
    Rectangles k 0.46 0.90 0.093 0.20 0 0.45 n₁ n₂ V F ∧
    0.4934*0.45 ≤ ∑ i ∈ Finset.range 90, outgoing k n₁ n₂ V F i*0.005

theorem start_cell (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂) (hL : n₂ ≤ 2) (hF : 0 ≤ F)
    (k : CenterRange) (V : ℝ) (hi : i < 90) :
    OutwardSum k n₁ n₂ V F (startNode i) (startNode (i+1))
      (outgoing k n₁ n₂ V F i*0.005) := by
  have h₀ : 0 ≤ startNode i := by unfold startNode; positivity
  have hinc : startNode (i+1)-startNode i=0.005 := by unfold startNode; push_cast; ring
  have h₉ : startNode (i+1) ≤ 0.45 := by
    have hi' : ((i+1:ℕ):ℝ) ≤ 90 := by exact_mod_cast (Nat.succ_le_iff.mpr hi)
    unfold startNode
    linarith only [hi']
  rw [←hinc]
  apply OutwardSum.one (by linarith only [hinc]) h₀ h₉
  intro z hz
  exact bounded_panel (by norm_num) (by norm_num) (by norm_num) h₁ h₂ hF hz
    (by linarith only [h₉]) (sub_le_sub le_rfl hz.2)
    (by linarith only [h₉]) (by linarith only [hL,h₀])

theorem start_sum {n : ℕ} (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂) (hL : n₂ ≤ 2) (hF : 0 ≤ F)
    (k : CenterRange) (V : ℝ) (hn : n < 90) :
    OutwardSum k n₁ n₂ V F 0 (startNode (n+1))
      (∑ i ∈ Finset.range (n+1), outgoing k n₁ n₂ V F i*0.005) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,zero_add]
    simpa only [show startNode 0 = 0 by norm_num [startNode]] using start_cell h₁ h₂ hL hF k V hn
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact .add (ih (by omega)) (start_cell h₁ h₂ hL hF k V hn)

structure FiniteSeven (k : CenterRange) : Prop where
  start : StartMesh k
  one : StaticMesh k 0.46 0.45 0.093 0.20 0.4830 182
  two : StaticMesh k 0.46 0.45 0.080 0.080 0.6157 182
  three : StaticMesh k 0.38 0.36 0.062 0.062 0.8090 148
  four : StaticMesh k 0.305 0.29 0.050 0.050 0.8916 119
  five : StaticMesh k 0.275 0.26 0.045 0.045 0.9139 107
  six : StaticMesh k 0.265 0.25 0.043 0.043 0.92068 103

theorem FiniteSeven.sound (h : FiniteSeven k) (hp : p.σ=5) : Seven p k := by
  refine ⟨?_,h.one.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    h.two.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    h.three.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    h.four.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    h.five.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    h.six.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)⟩
  obtain ⟨n₁,n₂,V,F,h₁,h₂,hL,hF,hR,havg⟩ := h.start
  have hsum := start_sum (n:=89) h₁ h₂ hL hF k V (by decide)
  rw [show startNode (89+1)=0.45 by norm_num [startNode]] at hsum
  exact ⟨n₁,n₂,V,F,_,hR.sound hp (by norm_num) (by norm_num),hsum,havg⟩

theorem later_from_finite {T : ℝ → ℝ} (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : ∀ k : CenterRange, FiniteSeven k) :
    LaterOnly classical T := later_from_seven ht h (fun k => (hc k).sound rfl)

theorem debit_count : (3:ℕ)*(90+182+182+148+119+107+103)*5000 = 13965000 := by decide

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableWideSources.lean
section

/-! Reuse a source estimate at every covered smaller source window.
The comparisons use the same fixed likelihood weights as the base grid. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
set_option maxHeartbeats 15000000
set_option maxRecDepth 50000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {x y u v z a b q ℓ r m L P D V s θ w W e B G E : ℝ}
variable {V' F F' m₁ m₂ n₁ n₂ U U' t d : ℝ} {k : CenterRange} {i j : ℕ}
variable {f : ℝ → ℝ} {left : Bool}

def WideSource (k : CenterRange) (w W s θ U t n₁ n₂ V' F' : ℝ) :=
  ∀ i < k.columns, ∀ j < k.rows,
  let s' := min s (boundSlope k.start)
  ∃ A α l β, α ≤ k.col i ∧ k.col i+1 ≤ A ∧
    0 ≤ l ∧ l ≤ rowLength j ∧ rowLength j+0.2 ≤ β ∧ β ≤ A ∧ l ≤ α ∧
  ∃ m₁ m₂ v d V F lo hi vl vr fl fr,
    0 ≤ m₁ ∧ 0 ≤ m₂ ∧ 0 ≤ t+m₁ ∧
    m₁ ≤ n₁ ∧ m₂ ≤ n₂ ∧ V ≤ V' ∧ F ≤ F' ∧
    v ∈ Icc 0 (s'*l) ∧ d ∈ Icc 0 (s'*l) ∧
    MeshBound A β 2.3 true (negative s' θ W) lo ∧ min w lo ≤ m₁ ∧
    MeshBound α l 5.75 false (positive s' θ W) hi ∧ min W hi ≤ m₂ ∧
    MeshBound A β 2.3 true (sqL s' θ W v) vl ∧
    MeshBound α l 5.75 false (sqR s' θ W v) vr ∧ vl+vr ≤ V ∧
    MeshBound A β 2.3 true (sqL s' θ W d) fl ∧
    MeshBound α l 5.75 false (upsilon s' θ W w t U m₁ m₂ d) fr ∧
    Real.exp (V/2)*(Real.exp (cap0 w t U m₁ m₂)*fl+fr) ≤ F

theorem WideSource.sound (h : WideSource k w W s θ U t n₁ n₂ V' F')
    (hp : p.σ=5) (hs : 0 ≤ s) (ht : 0 ≤ θ) : Sources p k w W s θ U t n₁ n₂ V' F' := by
  intro i hi j hj
  obtain ⟨A,α,l,β,ha,hA,hl,hL,hM,hβ,hα,m₁,m₂,v,d,V,F,lo,up,vl,vr,fl,fr,
    h₁,h₂,hb,hn₁,hn₂,hV,hF,hv,hd,hlo,hm₁,hup,hm₂,hvl,hvr,hv',hfl,hfr,hf'⟩ := h i hi j hj
  let s' := min s (boundSlope k.start)
  have hs' : 0 ≤ s' := le_min hs (limits k.start).2.2.2.le
  have hx : -β < 2.3 := by linarith only [hl,hL,hM]
  have hy : -l < 5.75 := by linarith only [hl]
  have hleft : Cell p (k.col i+1) (rowLength j+0.2) 2.3 A l α β :=
    ⟨hp,by linarith only [hl,hL],hl,hA,by linarith only [ha],hM,
      by linarith only [hL],le_rfl,by norm_num⟩
  have hright : Cell p (k.col i) (rowLength j) 5.75 A l α β :=
    ⟨hp,hl.trans hL,hl,by linarith only [hA],ha,by linarith only [hM],hL,by norm_num,le_rfl⟩
  have hneg : Antitone (negative s' θ W) :=
    fun _ _ he => max_le_max (neg_le_neg (displacement_mono hs' ht W he)) le_rfl
  have hpos : Monotone (positive s' θ W) :=
    fun _ _ he => max_le_max (displacement_mono hs' ht W he) le_rfl
  have hsL (v : ℝ) : Antitone (sqL s' θ W v) :=
    fun _ _ he => pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max (sub_le_sub (neg_le_neg (displacement_mono hs' ht W he)) le_rfl) le_rfl) 2
  have hUp : Monotone (upsilon s' θ W w t U m₁ m₂ d) := by
    intro x y he
    have hu := cap_mono hb w U m₂ (displacement_mono hs' ht W he)
    exact mul_le_mul (Real.exp_le_exp.mpr hu) (sqR_increases hs' ht W d he)
      (sq_nonneg _) (Real.exp_pos _).le
  have hsl := mul_le_mul_of_nonneg_left hL hs'
  refine ⟨m₁,m₂,v,d,V,F,h₁,h₂,hb,hn₁,hn₂,hV,hF,
    ⟨hv.1,hv.2.trans hsl⟩,⟨hd.1,hd.2.trans hsl⟩,?_,?_,?_,?_⟩
  · exact (min_le_min le_rfl ((hleft.low hneg
      ((displacement_cont s' θ W).neg.max continuous_const)).trans
      (hlo.mean_lower hp hβ hx hs' ht))).trans hm₁
  · exact (min_le_min le_rfl ((hright.high hpos
      ((displacement_cont s' θ W).max continuous_const)).trans
      (hup.mean_upper hp hα hy hs' ht))).trans hm₂
  · exact (add_le_add
      ((hleft.low (hsL v) (sqL_cont ..)).trans (hvl.square_lower hp hβ hx hs' ht))
      ((hright.high (sqR_increases hs' ht W v) (sqR_cont ..)).trans
        (hvr.square_upper hp hα hy hs' ht))).trans hv'
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ((hleft.low (hsL d) (sqL_cont ..)).trans
      (hfl.square_lower hp hβ hx hs' ht)) (Real.exp_pos _).le)
    ((hright.high hUp (upsilon_cont ..)).trans (hfr.exp_upper hp hα hy hs' ht hb)))
    (Real.exp_pos _).le).trans hf'

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableAdaptive.lean
section

/-! Unequal displacement intervals. The same finite debit estimates may
be used on large windows when the distance to the threshold allows it. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
set_option maxHeartbeats 12000000
set_option maxRecDepth 56000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {x y u v z a b q ℓ r m L P D V s θ w W e B G E : ℝ}
variable {V' F F' m₁ m₂ n₁ n₂ U U' t : ℝ} {k : CenterRange} {i j : ℕ}

inductive PriceTree (k : CenterRange) (w W m n₁ n₂ V F : ℝ) : ℝ → ℝ → Prop
  | leaf {x y : ℝ} (e : y+w ≤ 2) (E : n₂-x ≤ 2)
      (h : m ≤ debit k.start w W x y n₁ n₂ V F 4.2) :
      PriceTree k w W m n₁ n₂ V F x y
  | join {x y z : ℝ} (l : PriceTree k w W m n₁ n₂ V F x y)
      (r : PriceTree k w W m n₁ n₂ V F y z) : PriceTree k w W m n₁ n₂ V F x z

theorem PriceTree.sound (h : PriceTree k w W m n₁ n₂ V F x y)
    (hw : 0 < w) (hW : 0 ≤ W) (hB : w+W ≤ 2)
    (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂) (hF : 0 ≤ F) (hz : z ∈ Icc x y) :
    m < panel k.start w W z n₁ n₂ V F 4.2 := by
  induction h with
  | leaf e E h => exact h.trans_lt (bounded_panel hw hW hB h₁ h₂ hF hz le_rfl le_rfl e E)
  | @join x y t l r ih jh =>
    rcases le_total z y with hy|hy
    · exact ih ⟨hz.1,hy⟩
    exact jh ⟨hy,hz.2⟩

inductive AverageTree (k : CenterRange) (n₁ n₂ V F : ℝ) : ℝ → ℝ → ℝ → Prop
  | leaf {x y m : ℝ} (xy : x < y) (hx : 0 ≤ x) (hy : y ≤ 0.45)
      (h : m ≤ debit k.start 0.46 0.90 x y n₁ n₂ V F (4.65-y)) :
      AverageTree k n₁ n₂ V F x y (m*(y-x))
  | join {x y z v w : ℝ} (l : AverageTree k n₁ n₂ V F x y v)
      (r : AverageTree k n₁ n₂ V F y z w) : AverageTree k n₁ n₂ V F x z (v+w)

theorem AverageTree.sound (h : AverageTree k n₁ n₂ V F x y v)
    (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂) (he : n₂ ≤ 2) (hF : 0 ≤ F) :
    OutwardSum k n₁ n₂ V F x y v := by
  induction h with
  | leaf xy hx hy h =>
    refine .one xy hx hy ?_
    intro z hz
    exact h.trans_lt (bounded_panel (by norm_num) (by norm_num) (by norm_num) h₁ h₂ hF hz
      (by linarith only [hy]) (sub_le_sub le_rfl hz.2)
      (by linarith only [hy]) (by linarith only [he,hx]))
  | join _ _ ih jh => exact .add ih jh

def BranchTest (k : CenterRange) (w W s θ m : ℝ) :=
  ∃ n₁ n₂ V F, 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ 0 ≤ F ∧
    WideSource k w W s θ w W n₁ n₂ V F ∧ PriceTree k w W m n₁ n₂ V F (-w) W

theorem BranchTest.sound (hc : BranchTest k w W s θ m)
    (hp : p.σ=5) (hs : 0 ≤ s) (ht : 0 ≤ θ) (hw : 0 < w) (hW : 0 ≤ W) (hB : w+W ≤ 2) :
    RangeCase p k w W s θ m := by
  obtain ⟨n₁,n₂,V,F,h₁,h₂,hF,hR,hc⟩ := hc
  exact ⟨n₁,n₂,V,F,hR.sound hp hs ht,fun _ hx => hc.sound hw hW hB h₁ h₂ hF hx⟩

structure Adaptive (k : CenterRange) : Prop where
  start : ∃ n₁ n₂ V F v, 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ n₂ ≤ 2 ∧ 0 ≤ F ∧
    WideSource k 0.46 0.90 0.093 0.20 0 0.45 n₁ n₂ V F ∧
    AverageTree k n₁ n₂ V F 0 0.45 v ∧ 0.4934*0.45 ≤ v
  one : BranchTest k 0.46 0.45 0.093 0.20 0.4830
  two : BranchTest k 0.46 0.45 0.080 0.080 0.6157
  three : BranchTest k 0.38 0.36 0.062 0.062 0.8090
  four : BranchTest k 0.305 0.29 0.050 0.050 0.8916
  five : BranchTest k 0.275 0.26 0.045 0.045 0.9139
  six : BranchTest k 0.265 0.25 0.043 0.043 0.92068

theorem Adaptive.sound (h : Adaptive k) (hp : p.σ=5) : Seven p k := by
  refine ⟨?_,h.one.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    h.two.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    h.three.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    h.four.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    h.five.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    h.six.sound hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  obtain ⟨n₁,n₂,V,F,v,h₁,h₂,he,hF,hR,ha,havg⟩ := h.start
  exact ⟨n₁,n₂,V,F,v,hR.sound hp (by norm_num) (by norm_num),ha.sound h₁ h₂ he hF,havg⟩

theorem later_from_adaptive {T : ℝ → ℝ} (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : ∀ k : CenterRange, Adaptive k) :
    LaterOnly classical T := later_from_seven ht h (fun k => (hc k).sound rfl)

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
