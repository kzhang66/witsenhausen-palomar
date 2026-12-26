/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main88Combined_T
public import Wits.ResolutionMoment

@[expose] public section

/-! Every half-risk that faces another packet has a true mass ratio
and a true gap. At a negative cut the positive-direction pair is
obtained from the reflected policy, including the posterior law. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Adjacent.OneSided.LaterVerified.Restored
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option autoImplicit false
variable {Φ : Measure ℝ} {T S : ℝ → ℝ} {a p q g r : ℝ}

def facingPacket (Φ : Measure ℝ) (g r : ℝ) :=
  IsProbabilityMeasure Φ ∧ (∀ z, |post Φ z| ≤ 2*|z|+11) ∧
  ∃ U V : Measure ℝ, ∃ _ : IsProbabilityMeasure U, ∃ _ : IsProbabilityMeasure V,
    Narrow U 0.0102 ∧ Narrow V 0.0102 ∧ Facing (post Φ) U V r g

def absentPacket (Φ : Measure ℝ) (r : ℝ) :=
  IsProbabilityMeasure Φ ∧ (∀ z, |post Φ z| ≤ 2*|z|+11) ∧
  ∀ z ≥ 0, max (post Φ z) 0 ≤ min (2*z+11) (capB z+r*0.9949⁻¹*unknownPrice z)

theorem twin_packets (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5) (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    facingPacket (signal T a p) (μ T p q-μ T a p) (weight p q/weight a p) ∧
    facingPacket (Adjacent.turn (signal T p q) 0) (μ T p q-μ T a p) (weight a p/weight p q) ∧
    absentPacket (signal T p q) (Q₀ q/weight p q) := by
  obtain ⟨w,v⟩ := pair ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  have hₐ := ray_jump ht ho hc he (hn.1.le.trans hw.2) (by linarith only [hw.1]) ha hp hn
  have hl := (quantitative ht (ho T ht).1 (hc _ ht) (he _ ht) hw.1
    (hn.1.le.trans hw.2) ha hp hn).1
  have hr := (quantitative ht (ho T ht).1 (hc _ ht) (he _ ht) (hw.1.trans hm.1.le) hw.2 hp hq hm).1
  letI : IsProbabilityMeasure (signal T a p) :=
    (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (signal T p q) :=
    (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (past T a p) :=
    part_probability ht (Saving.split_mass classical a).1 _
  letI : IsProbabilityMeasure (past T p q) :=
    part_probability ht (Saving.split_mass classical p).1 _
  letI : IsProbabilityMeasure (future T p q) :=
    part_probability ht (part_right classical q) _
  letI := w.probability ht
  letI := v.probability ht
  obtain ⟨_,h₁,_,h₂⟩ := w.law_bounds ht hₐ (hn.1.le.trans hw.2) hw.1 hl
  obtain ⟨h₃,_,_,h₄⟩ := v.law_bounds ht w.jump hw.2 (hw.1.trans hm.1.le) hr
  obtain ⟨h₅,h₆⟩ := both_facing (four_cells ht w v hₐ) (w.narrow ht) (v.narrow ht) h₃ h₁
  rw [signal_reverse ht] at h₆
  refine ⟨⟨inferInstance,h₂,_,_,w.probability ht,v.probability ht,w.narrow ht,v.narrow ht,h₅⟩,
    ⟨inferInstance,?_,Adjacent.turn (centered T p q) 0,Adjacent.turn (centered T a p) 0,
      inferInstance,inferInstance,narrow_turn_tight (v.narrow ht),narrow_turn_tight (w.narrow ht),h₆⟩,
    inferInstance,h₄,?_⟩
  · intro z
    rw [posterior_reverse,abs_neg,←abs_neg z]
    exact h₄ _
  have hs : Blend (signal T p q) (centered T p q) (future T p q) (past T p q)
      (weight p q) (Q₀ q) (backMass p) := part_blend ht v.order _
  obtain ⟨hr',hl'⟩ := v.tail_support ht w.jump
  intro z hz
  exact (hs.unknown (v.narrow ht) hr' hl' (v.exp_mass hw.2 (hw.1.trans hm.1.le))
    (v.mean_risk ht hr) le_rfl hz).2

theorem weight_mirror (h : a < p) : weight (-p) (-a) = weight a p := by
  have hm := reverse_int (p:=classical) rfl h (fun _ => 1)
  simpa only [weight,setIntegral_const,smul_eq_mul,mul_one] using hm

theorem signal_mirror (ht : T ∈ classical.canonical) (hs : S ∈ classical.canonical)
    (he : flipLaw T =ᵐ[classical.source] S) (h : a < p) :
    signal S (-p) (-a) = Adjacent.turn (signal T a p) 0 := by
  unfold signal Adjacent.OneSided.LaterVerified.Restored.law
  rw [mirror_mean he h]
  have hm : classical.source.map (fun x => -x) = classical.source := Remote.reflect_map _
  conv_lhs => rw [←hm]
  rw [Adjacent.turn,Measure.map_map (hs.1.sig.fun_sub measurable_const) measurable_neg,
    Measure.map_map (by fun_prop) (ht.1.sig.fun_sub measurable_const)]
  apply Measure.map_congr
  have hv : flipLaw T =ᵐ[classical.source.map (fun x => -x)] S := by rwa [hm]
  filter_upwards [ae_of_ae_map measurable_neg.aemeasurable hv] with x hx
  simp only [flipLaw,neg_neg] at hx
  simp only [Function.comp_apply,←hx]
  ring

theorem previous_packet (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (-34.5:ℝ) 34.5) (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    facingPacket (Adjacent.turn (signal T p q) 0) (μ T p q-μ T a p) (weight a p/weight p q) := by
  rcases le_total 0 p with h|h
  · exact (twin_packets ht ho hc he ⟨h,hw.2⟩ ha hp hq hn hm).2.1
  obtain ⟨hu,hf⟩ := side_valid ht false
  have hj (x : ℝ) (hx : x ∈ jumps T) : -x ∈ jumps (sideLaw false T) := by
    rwa [jump_reflect ht hu hf,neg_neg]
  have h₁ := (twin_packets hu ho hc he ⟨neg_nonneg.mpr h,by linarith only [hw.1]⟩
    (hj q hq) (hj p hp) (hj a ha) (mirror_next ht hu hf hm) (mirror_next ht hu hf hn)).1
  rw [signal_mirror ht hu hf hm.1,mirror_mean hf hn.1,mirror_mean hf hm.1,neg_sub_neg,
    weight_mirror hn.1,weight_mirror hm.1] at h₁
  exact h₁

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end


/-! Sharp endpoint bounds for the odds ratio. The lower exponent is
the smaller endpoint of a concave quadratic. The upper exponent uses
the distance from the knot to the closed interval of mean gaps. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option autoImplicit false
variable {U V : Measure ℝ} {A B C : Span} {x y z g r f F b d : ℝ}

def oddsBox (A B : Span) (z : ℝ) : Span :=
  ⟨B.lo*Real.exp (min (A.lo*(z-A.lo/2)) (A.hi*(z-A.hi/2))),
    B.hi*Real.exp ((z^2-(max 0 (max (A.lo-z) (z-A.hi)))^2)/2)⟩

theorem odds_range (hg : A.has g) (hr : B.has r) (hp : 0 ≤ B.lo) (z : ℝ) :
    (oddsBox A B z).has (odds r g z) := by
  have hp' := hp.trans hr.1
  constructor
  · refine mul_le_mul hr.1 (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hp'
    rcases le_total z ((A.lo+A.hi)/2) with h|h
    · apply min_le_of_right_le
      have h₁ : 0 ≤ g+A.hi-2*z := by linarith only [h,hg.1]
      linarith only [mul_nonneg (sub_nonneg.mpr hg.2) h₁]
    apply min_le_of_left_le
    have h₁ : 0 ≤ 2*z-(A.lo+g) := by linarith only [h,hg.2]
    linarith only [mul_nonneg (sub_nonneg.mpr hg.1) h₁]
  refine mul_le_mul hr.2 (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (hp'.trans hr.2)
  have hd : max 0 (max (A.lo-z) (z-A.hi)) ≤ |z-g| := by
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact le_trans (by linarith only [hg.1] : A.lo-z ≤ -(z-g)) (neg_le_abs _)
    exact (sub_le_sub_left hg.2 _).trans (le_abs_self _)
  have h := pow_le_pow_left₀ (le_max_left _ _) hd 2
  rw [sq_abs] at h
  linarith only [h]

theorem capA_increases (hx : 0 ≤ x) (hy : x ≤ y) : capA x ≤ capA y := by
  have h₁ := Real.add_one_le_exp (0.5*x)
  have h₂ := Real.add_one_le_exp (0.5*(y-x))
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (0.5*x)).le
  rw [←Real.exp_add,show 0.5*x+0.5*(y-x)=0.5*y by ring] at h₃
  unfold capA
  refine add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by norm_num))
  linarith only [h₃,mul_le_mul_of_nonneg_right
    (show 1 ≤ Real.exp (0.5*x) by linarith only [hx,h₁]) (sub_nonneg.mpr hy)]

theorem capB_increases (hy : x ≤ y) : capB x ≤ capB y := by
  have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (max_le_max hy (le_refl (0:ℝ))) (by norm_num : (0:ℝ) ≤ 0.5))
  unfold capB
  apply min_le_min_left
  unfold capD
  gcongr

theorem share_bounds (hx : 0 ≤ x) (hy : x ≤ y) (hf : 0 < f) (hF : f ≤ F)
    (hb : 0 < b) (hd : b ≤ d) : share x F b ≤ share y f d := by
  have h₁ := hf.trans_le hF
  have h₂ := hb.trans_le hd
  have h₃ := hx.trans hy
  have h₄ := mul_le_mul hy hd hb.le h₃
  rw [Adjacent.share,Adjacent.share,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul h₄ hF hf.le (mul_nonneg h₃ h₂.le)]

def shareBox (A B : Span) (z : ℝ) : Span :=
  ⟨share (oddsBox A B z).lo (capA z) 0.9949,
    share (oddsBox A B z).hi 0.9949 (capA (max (A.hi-z) (z-A.lo)))⟩

theorem share_range [IsProbabilityMeasure U] [IsProbabilityMeasure V]
    (hg : A.has g) (hr : B.has r) (hp : 0 ≤ B.lo) (hz : 0 ≤ z)
    (hu : Narrow U 0.0102) (hv : Narrow V 0.0102) :
    (shareBox A B z).has (doubleP U V r g z) := by
  have h := odds_range hg hr hp z
  have h₁ : |z-g| ≤ max (A.hi-z) (z-A.lo) := by
    rw [abs_le]
    exact ⟨by linarith only [hg.2,le_max_left (A.hi-z) (z-A.lo)],
      (sub_le_sub_left hg.1 _).trans (le_max_right _ _)⟩
  have h₂ := hu.upper z
  rw [abs_of_nonneg hz] at h₂
  exact ⟨share_bounds (mul_nonneg hp (Real.exp_pos _).le) h.1 (F_positive U z)
    h₂ (by norm_num) (hv.plain _),share_bounds (odds_nn (hp.trans hr.1) _ _) h.2
    (by norm_num) (hu.plain z) (F_positive V _) ((hv.upper _).trans (capA_increases (abs_nonneg _) h₁))⟩

def coreFacing (A B : Span) (z : ℝ) : Span :=
  let P := shareBox A B z
  ⟨max (P.lo*(A.lo-capB (A.hi-z))-capB 0-8*cab A.hi*Real.exp (-4.2*(z+1.65))/0.9949) 0,
  (1-P.hi)*capB z+P.hi*(A.hi+capB (z-A.lo)+8*cab A.hi*Real.exp (4.2*(z-A.lo-1.65))/0.9949)⟩

theorem core_encloses (hg : A.has g) (hl : 4.2 ≤ A.lo) (z : ℝ)
    (hp : (shareBox A B z).has x) (hn : 0 ≤ x)
    (h : y ∈ Icc (facingFloor x g z) (facingRoof x g z)) :
    (coreFacing A B z).has y := by
  have h₁ : 0 ≤ g := (by norm_num : (0:ℝ)≤4.2).trans (hl.trans hg.1)
  have h₂ : cab g ≤ cab A.hi := by unfold cab; exact add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add hg.2 le_rfl) (by norm_num))
  constructor
  · refine le_trans ?_ h.1
    apply max_le_max _ le_rfl
    have hu : 0 ≤ A.lo-capB (A.hi-z) :=
      sub_nonneg.mpr ((min_le_left _ _).trans ((by norm_num : (0.5:ℝ)≤4.2).trans hl))
    exact sub_le_sub (sub_le_sub_right (mul_le_mul hp.1
      (sub_le_sub hg.1 (capB_increases (sub_le_sub_right hg.2 _))) hu hn) _)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₂ (by norm_num)) (Real.exp_pos _).le) (by norm_num))
  refine h.2.trans ?_
  let Y := A.hi+capB (z-A.lo)+8*cab A.hi*Real.exp (4.2*(z-A.lo-1.65))/0.9949
  have h₃ : 0 ≤ 8*cab A.hi*Real.exp (4.2*(z-A.lo-1.65))/0.9949 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (cab_pos (h₁.trans hg.2)))
      (Real.exp_pos _).le) (by norm_num)
  have hu : capB z ≤ Y := by
    unfold Y
    have h' : capB z ≤ 0.5 := min_le_left _ _
    linarith only [h',hl,hg.1,hg.2,capB_pos (z-A.lo),h₃]
  have hv : g+capB (z-g)+8*cab g*Real.exp (4.2*(z-g-1.65))/0.9949 ≤ Y := by
    refine add_le_add (add_le_add hg.2 (capB_increases (sub_le_sub_left hg.1 _))) ?_
    exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num))
      (Real.exp_le_exp.mpr (by linarith only [hg.1])) (Real.exp_pos _).le
      (mul_nonneg (by norm_num) (cab_pos (h₁.trans hg.2)))) (by norm_num)
  change (1-x)*capB z+x*_ ≤ (1-(shareBox A B z).hi)*capB z+(shareBox A B z).hi*Y
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hn)) ?_
  linarith only [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hu)]

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end




/-! Endpoint quadrature of each positive half-risk, with an analytic
tail bound. The endpoint data used for weighing a whole row are common
to the two incident directions. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option autoImplicit false
variable {Φ : Measure ℝ} {A B : Span} {n : ℕ} {z : ℝ} {D : ℕ → Span}

def posPost (Φ : Measure ℝ) (z : ℝ) := (max (post Φ z) 0)^2

theorem paid_integrable [IsProbabilityMeasure Φ] (h : ∀ z, |post Φ z| ≤ 2*|z|+11) :
    Integrable (posPost Φ) noise := by
  have hi : Integrable (fun z => (post Φ z)^2) noise := by
    simpa only [zero_add,zero_sub,neg_sq] using!
      R_integrable (post_cont Φ) (by norm_num : (0:ℝ) ≤ 11) h 0
  have hc := post_cont Φ
  refine hi.mono' (Continuous.aestronglyMeasurable (by unfold posPost;fun_prop)) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,posPost,abs_of_nonneg (sq_nonneg _)]
  rcases le_total 0 (post Φ z) with hz|hz
  · rw [max_eq_left hz]
  rw [max_eq_right hz]
  simpa using sq_nonneg (post Φ z)

theorem bell_eight : bell 8 ≤ 1e-13 := by
  have hx : (10^13:ℝ) ≤ Real.exp (8^2/2) := by
    calc
      _ ≤ (2.7:ℝ)^32 := by norm_num
      _ ≤ Real.exp 1 ^ 32 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
      _ = _ := by rw [← Real.exp_nat_mul];norm_num
  rw [bell_eq,Quad.shape,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith only [V13.Fin.factor,hx]

theorem paid_tail [IsProbabilityMeasure Φ] (h : ∀ z, |post Φ z| ≤ 2*|z|+11) :
    (∫ z in Ioi (8:ℝ), posPost Φ z ∂noise) ≤ 1e-11 := by
  have hi : Integrable (fun z : ℝ => 12*(z^2-1)) noise :=
    ((noise_int 2).sub (integrable_const 1)).const_mul _
  have hu (z : ℝ) (hz : z ∈ Ioi (8:ℝ)) : posPost Φ z ≤ 12*(z^2-1) := by
    have h₀ : 0 ≤ z := (by norm_num : (0:ℝ) ≤ 8).trans (le_of_lt hz)
    have h₁ := h z
    rw [abs_of_nonneg h₀] at h₁
    refine le_trans (pow_le_pow_left₀ (le_max_right _ _) (max_le
      ((le_abs_self _).trans h₁) (by linarith only [h₀])) 2) ?_
    nlinarith only [sq_nonneg (z-8),show (8:ℝ)<z from hz]
  have he := setIntegral_mono_on (paid_integrable h).integrableOn hi.integrableOn measurableSet_Ioi hu
  letI : NullSingletonClass noise := ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton y)⟩
  have he₁ := Resolution.tail_two 8
  rw [integral_Ici_eq_integral_Ioi] at he₁
  rw [integral_const_mul,he₁] at he
  linarith only [he,bell_eight]

def noiseKnot (i : ℕ) := (i:ℝ)/200
def noiseStrip (i : ℕ) := noise.real (Ioc (noiseKnot i) (noiseKnot (i+1)))
def halfLower (D : ℕ → Span) (n : ℕ) :=
  ∑ i ∈ Finset.range n, noiseStrip i * (D i).lo^2
def halfUpper (D : ℕ → Span) (n : ℕ) :=
  ∑ i ∈ Finset.range n, noiseStrip i * (D (i+1)).hi^2

theorem pay_rows [IsProbabilityMeasure Φ] (h : ∀ z, |post Φ z| ≤ 2*|z|+11)
    (hh : ∀ i ≤ n, 0 ≤ (D i).lo ∧ (D i).has (max (post Φ (noiseKnot i)) 0)) :
    (∫ z in Ioc 0 (noiseKnot n), posPost Φ z ∂noise) ∈
      Icc (halfLower D n) (halfUpper D n) := by
  induction n with
  | zero => simp [halfLower,halfUpper,noiseKnot]
  | succ n ih =>
      have hs := ih (fun i hi => hh i (by omega))
      have h₁ := hh n (by omega)
      have h₂ := hh (n+1) le_rfl
      have hf := paid_integrable h
      have h₃ := rectangles Φ (noiseKnot n) (noiseKnot (n+1))
      have h₄ : 0 ≤ noiseStrip n := measureReal_nonneg
      have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁.1 h₁.2.1 2) h₄
      have h₆ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) h₂.2.2 2) h₄
      have h₇ : 0 ≤ noiseKnot n := by unfold noiseKnot;positivity
      have h₈ : noiseKnot n ≤ noiseKnot (n+1) := by unfold noiseKnot;push_cast;linarith
      rw [← Ioc_union_Ioc_eq_Ioc h₇ h₈,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc hf.integrableOn hf.integrableOn]
      simp only [halfLower,halfUpper,Finset.sum_range_succ]
      exact ⟨add_le_add hs.1 (h₅.trans h₃.1),add_le_add hs.2 (h₃.2.trans h₆)⟩

def halfTotal (D : ℕ → Span) : Span := ⟨halfLower D 1600,halfUpper D 1600 + 1e-11⟩

theorem pay_half [IsProbabilityMeasure Φ] (h : ∀ z, |post Φ z| ≤ 2*|z|+11)
    (hh : ∀ i ≤ 1600, 0 ≤ (D i).lo ∧ (D i).has (max (post Φ (noiseKnot i)) 0)) :
    (halfTotal D).has (halfPaid Φ) := by
  have h₀ := pay_rows h hh
  rw [show noiseKnot 1600=8 by norm_num [noiseKnot]] at h₀
  have h₁ := paid_integrable h
  have h₂ : 0 ≤ ∫ z in Ioi (8:ℝ), posPost Φ z ∂noise :=
    integral_nonneg fun _ => sq_nonneg _
  change (∫ z in Ioi 0, posPost Φ z ∂noise) ∈ Icc (halfLower D 1600) (halfUpper D 1600+1e-11)
  rw [←Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 8),setIntegral_union
    Ioc_disjoint_Ioi_same measurableSet_Ioi h₁.integrableOn h₁.integrableOn]
  exact ⟨h₀.1.trans (le_add_of_nonneg_right h₂),add_le_add h₀.2 (paid_tail h)⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end


/-! Independent finite expressions for the facing and outward
half-risk bounds. The relevant data are two endpoints of a gap and
two endpoints of a positive mass ratio. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option autoImplicit false
variable {Φ : Measure ℝ} {A B : Span} {r g t z : ℝ}

def faceEdge (A B : Span) (z : ℝ) : Span :=
  if z ≤ A.lo+1.65 then coreFacing A B z else ⟨0,2*z+11⟩

def outerEdge (t z : ℝ) : Span :=
  ⟨0,min (2*z+11) (capB z+t*0.9949⁻¹*unknownPrice z)⟩

def faceCharge (A B : Span) := halfTotal (fun i => faceEdge A B (noiseKnot i))
def outerCharge (t : ℝ) := halfTotal (fun i => outerEdge t (noiseKnot i))

theorem face_covered (h : facingPacket Φ g r) (hg : A.has g) (hl : 4.2 ≤ A.lo)
    (hr : B.has r) (hp : 0 ≤ B.lo) (hz : 0 ≤ z) :
    0 ≤ (faceEdge A B z).lo ∧ (faceEdge A B z).has (max (post Φ z) 0) := by
  obtain ⟨_,h₀,U,V,hU,hV,hu,hv,h⟩ := h
  letI := hU
  letI := hV
  unfold faceEdge
  split
  · next h₁ =>
      have h₂ := h z ⟨hz,h₁.trans (add_le_add hg.1 le_rfl)⟩
      exact ⟨le_max_right _ _,core_encloses hg hl z (share_range hg hr hp hz hu hv)
        (doubleP_in U V (hp.trans hr.1) g z).1 h₂⟩
  have hu' := h₀ z
  rw [abs_of_nonneg hz] at hu'
  exact ⟨le_rfl,le_max_right _ _,max_le ((le_abs_self _).trans hu') (show 0 ≤ 2*z+11 by linarith only [hz])⟩

theorem face_paid (h : facingPacket Φ g r) (hg : A.has g) (hl : 4.2 ≤ A.lo)
    (hr : B.has r) (hp : 0 ≤ B.lo) : (faceCharge A B).has (halfPaid Φ) := by
  letI := h.1
  refine pay_half h.2.1 ?_
  intro i _
  exact face_covered h hg hl hr hp (by unfold noiseKnot;positivity)

theorem outer_paid (h : absentPacket Φ r) (ht : r ≤ t) :
    (outerCharge t).has (halfPaid Φ) := by
  letI := h.1
  refine pay_half h.2.1 ?_
  intro i _
  refine ⟨le_rfl,le_max_right _ _,le_trans (h.2.2 _ (by unfold noiseKnot;positivity)) ?_⟩
  exact min_le_min le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht (by norm_num)) (unknown_positive _)))

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end
