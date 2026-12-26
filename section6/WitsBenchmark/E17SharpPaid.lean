/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17SharpEdge

@[expose] public section

/-! E.17, sharp half-line risk, steps 2 and 3: the facing packets of three consecutive jumps with a
bound `v` for the two variances, and the enclosure of the half-line risk by finite sums on any
increasing sequence of knots from 0 to 8. The ratio is one-sided, the gap lies in a cell. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Adjacent.OneSided.LaterVerified.Restored
open Wits.Gaussian.V14.Outer (interval_mass_pos)
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option autoImplicit false
variable {Φ U V ρ ξ : Measure ℝ} {A B : Span} {T S : ℝ → ℝ} {x : ℕ → ℝ} {n : ℕ}
  {a p q v g r t s z D C M N : ℝ}

/-! ### Packets -/
/-- The posterior mean lies between the pair mean minus and plus the two remote terms. -/
def RawFacing (H : ℝ → ℝ) (U V : Measure ℝ) (r g : ℝ) :=
  ∀ z ∈ Icc (0:ℝ) (g+1.65),
    H z ∈ Icc (doubleH U V r g z-8*cab g*Real.exp (-4.2*(z+1.65))/0.9949)
      (doubleH U V r g z+8*cab g*Real.exp (4.2*(z-g-1.65))/0.9949)

def sharpPacket (v : ℝ) (Φ : Measure ℝ) (g r : ℝ) :=
  IsProbabilityMeasure Φ ∧ (∀ z, |post Φ z| ≤ 2*|z|+11) ∧ 0 ≤ r ∧
  ∃ U V : Measure ℝ, ∃ _ : IsProbabilityMeasure U, ∃ _ : IsProbabilityMeasure V,
    Narrow U v ∧ Narrow V v ∧ RawFacing (post Φ) U V r g

theorem raw_one [IsProbabilityMeasure Φ] [IsProbabilityMeasure U]
    [IsProbabilityMeasure V] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    (h : Four Φ U V ρ ξ g C D M N) (hu : Narrow U 0.0102) (hv : Narrow V 0.0102)
    (hr : ∀ t ≤ 1.65, exterior ρ M D t ≤ 8*Real.exp (4.2*(t-1.65)))
    (hl : ∀ t ≥ -1.65, exterior ξ N C t ≤ 8*Real.exp (-4.2*(t+1.65))) :
    RawFacing (post Φ) U V (D/C) g := by
  intro z hz
  obtain ⟨h₁,h₂⟩ := h.raw hu hv z
  have hc := cab_pos h.gap
  have hp := (doubleP_in U V (div_nonneg h.second.le h.first.le) g z).2.le
  have h₃ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hl z (by linarith only [hz.1])) hc)
    (by norm_num : (0:ℝ) ≤ 0.9949)
  have h₄ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hr (z-g) (by linarith only [hz.2])) hc) (by norm_num : (0:ℝ) ≤ 0.9949)
  have h₅ : 0 ≤ cab g*exterior ρ M D (z-g)/0.9949 := div_nonneg
    (mul_nonneg hc (exterior_positive _ h.right h.second _)) (by norm_num)
  have h₆ := mul_le_mul_of_nonneg_right hp h₅
  have e₁ : cab g*(8*Real.exp (-4.2*(z+1.65)))/0.9949 = 8*cab g*Real.exp (-4.2*(z+1.65))/0.9949 := by ring
  have e₂ : cab g*(8*Real.exp (4.2*(z-g-1.65)))/0.9949 = 8*cab g*Real.exp (4.2*(z-g-1.65))/0.9949 := by ring
  rw [e₁] at h₃
  rw [e₂] at h₄
  exact ⟨by linarith only [h₁,h₃],by linarith only [h₂,h₄,h₆]⟩

theorem raw_facing [IsProbabilityMeasure Φ] [IsProbabilityMeasure U]
    [IsProbabilityMeasure V] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    (h : Four Φ U V ρ ξ g C D M N) (hu : Narrow U 0.0102) (hv : Narrow V 0.0102)
    (hr : ∀ t ≤ 1.65, exterior ρ M D t ≤ 8*Real.exp (4.2*(t-1.65)))
    (hl : ∀ t ≥ -1.65, exterior ξ N C t ≤ 8*Real.exp (-4.2*(t+1.65))) :
    RawFacing (post Φ) U V (D/C) g ∧
    RawFacing (post (Adjacent.turn Φ g)) (Adjacent.turn V 0) (Adjacent.turn U 0) (C/D) g := by
  refine ⟨raw_one h hu hv hr hl,raw_one (reversed_four h) (narrow_turn_tight hv)
    (narrow_turn_tight hu) ?_ ?_⟩
  · intro t ht
    rw [exterior_reverse]
    have hm := hl (-t) (by linarith only [ht])
    rwa [show 4.2*(t-1.65) = (-4.2:ℝ)*(-t+1.65) by ring]
  intro t ht
  rw [exterior_reverse]
  have hm := hr (-t) (by linarith only [ht])
  rwa [show (-4.2:ℝ)*(t+1.65) = 4.2*(-t-1.65) by ring]

theorem turn_moment (ν : Measure ℝ) : rawMoment (Adjacent.turn ν 0) 2 = rawMoment ν 2 := by
  rw [rawMoment,Adjacent.turn,integral_map (by fun_prop)
    (show Measurable (fun t : ℝ => t^2) by fun_prop).aestronglyMeasurable]
  simp only [zero_sub,neg_sq,rawMoment]

theorem narrow_level (h : Narrow U 0.0102) (hv : rawMoment U 2 ≤ v) : Narrow U v :=
  ⟨h.strip,h.zero,hv⟩

theorem twin_sharp (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5) (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (v₁ : rawMoment (centered T a p) 2 ≤ v) (v₂ : rawMoment (centered T p q) 2 ≤ v) :
    sharpPacket v (signal T a p) (μ T p q-μ T a p) (weight p q/weight a p) ∧
    sharpPacket v (Adjacent.turn (signal T p q) 0) (μ T p q-μ T a p) (weight a p/weight p q) := by
  obtain ⟨w,x⟩ := pair ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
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
  letI : IsProbabilityMeasure (future T p q) :=
    part_probability ht (part_right classical q) _
  letI := w.probability ht
  letI := x.probability ht
  obtain ⟨_,h₁,_,h₂⟩ := w.law_bounds ht hₐ (hn.1.le.trans hw.2) hw.1 hl
  obtain ⟨h₃,_,_,h₄⟩ := x.law_bounds ht w.jump hw.2 (hw.1.trans hm.1.le) hr
  obtain ⟨h₅,h₆⟩ := raw_facing (four_cells ht w x hₐ) (w.narrow ht) (x.narrow ht) h₃ h₁
  rw [signal_reverse ht] at h₆
  have m₁ : 0 < weight a p := interval_mass_pos classical w.order
  have m₂ : 0 < weight p q := interval_mass_pos classical x.order
  refine ⟨⟨inferInstance,h₂,(div_pos m₂ m₁).le,_,_,w.probability ht,x.probability ht,
      narrow_level (w.narrow ht) v₁,narrow_level (x.narrow ht) v₂,h₅⟩,
    inferInstance,?_,(div_pos m₁ m₂).le,Adjacent.turn (centered T p q) 0,Adjacent.turn (centered T a p) 0,
      inferInstance,inferInstance,narrow_level (narrow_turn_tight (x.narrow ht)) ?_,
      narrow_level (narrow_turn_tight (w.narrow ht)) ?_,h₆⟩
  · intro z
    rw [posterior_reverse,abs_neg,←abs_neg z]
    exact h₄ _
  · rwa [turn_moment]
  rwa [turn_moment]

theorem raw_variance (ht : T ∈ classical.canonical) (a b : ℝ) :
    rawMoment (centered T a b) 2 =
      (∫ x in Ioc a b, (T x-μ T a b)^2 ∂classical.source)/weight a b := by
  rw [rawMoment,centered,OneSided.LaterVerified.Restored.part,
    integral_map (ht.1.sig.fun_sub measurable_const).aemeasurable
      (show Measurable (fun t : ℝ => t^2) by fun_prop).aestronglyMeasurable,
    ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,weight,
    Measure.real,div_eq_mul_inv,mul_comm]

theorem moment_mirror (ht : T ∈ classical.canonical) (hs : S ∈ classical.canonical)
    (he : flipLaw T =ᵐ[classical.source] S) (h : a < p) :
    rawMoment (centered S (-p) (-a)) 2 = rawMoment (centered T a p) 2 := by
  rw [raw_variance ht,raw_variance hs,weight_mirror h,mirror_mean he h]
  congr 1
  rw [←reverse_int (p:=classical) rfl h (fun x => (T x-μ T a p)^2)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae he] with x hx
  rw [←hx,flipLaw]
  ring

theorem previous_sharp (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (-34.5:ℝ) 34.5) (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (v₁ : rawMoment (centered T a p) 2 ≤ v) (v₂ : rawMoment (centered T p q) 2 ≤ v) :
    sharpPacket v (Adjacent.turn (signal T p q) 0) (μ T p q-μ T a p) (weight a p/weight p q) := by
  rcases le_total 0 p with h|h
  · exact (twin_sharp ht ho hc he ⟨h,hw.2⟩ ha hp hq hn hm v₁ v₂).2
  obtain ⟨hu,hf⟩ := side_valid ht false
  have hj (x : ℝ) (hx : x ∈ jumps T) : -x ∈ jumps (sideLaw false T) := by
    rwa [jump_reflect ht hu hf,neg_neg]
  have h₁ := (twin_sharp hu ho hc he ⟨neg_nonneg.mpr h,by linarith only [hw.1]⟩
    (hj q hq) (hj p hp) (hj a ha) (mirror_next ht hu hf hm) (mirror_next ht hu hf hn)
    (v:=v) (by rwa [moment_mirror ht hu hf hm.1]) (by rwa [moment_mirror ht hu hf hn.1])).1
  rw [signal_mirror ht hu hf hm.1,mirror_mean hf hn.1,mirror_mean hf hm.1,neg_sub_neg,
    weight_mirror hn.1,weight_mirror hm.1] at h₁
  exact h₁

/-- The general level .0102 holds for all consecutive jumps up to 34.5 on both sides. -/
theorem centered_small (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (-34.5:ℝ) 34.5) (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    rawMoment (centered T a p) 2 ≤ 0.0102 ∧ rawMoment (centered T p q) 2 ≤ 0.0102 := by
  rcases le_total 0 p with h|h
  · obtain ⟨w,x⟩ := pair ht (ho T ht).1 (hc _ ht) (he _ ht) ⟨h,hw.2⟩ ha hp hq hn hm
    exact ⟨(w.narrow ht).variance,(x.narrow ht).variance⟩
  obtain ⟨hu,hf⟩ := side_valid ht false
  have hj (x : ℝ) (hx : x ∈ jumps T) : -x ∈ jumps (sideLaw false T) := by
    rwa [jump_reflect ht hu hf,neg_neg]
  obtain ⟨w,x⟩ := pair hu (ho _ hu).1 (hc _ hu) (he _ hu) ⟨neg_nonneg.mpr h,by linarith only [hw.1]⟩
    (hj q hq) (hj p hp) (hj a ha) (mirror_next ht hu hf hm) (mirror_next ht hu hf hn)
  have h₁ : rawMoment (centered (sideLaw false T) (-q) (-p)) 2 ≤ 0.0102 := (w.narrow hu).variance
  have h₂ : rawMoment (centered (sideLaw false T) (-p) (-a)) 2 ≤ 0.0102 := (x.narrow hu).variance
  rw [moment_mirror ht hu hf hm.1] at h₁
  rw [moment_mirror ht hu hf hn.1] at h₂
  exact ⟨h₂,h₁⟩

/-! ### Edges at every observation -/
theorem cab_order {x y : ℝ} (h : x ≤ y) : cab x ≤ cab y :=
  add_le_add_right (div_le_div_of_nonneg_right (add_le_add_left h _) (by norm_num)) 1

def upEdge (v : ℝ) (A : Span) (t z : ℝ) : ℝ :=
  if z ≤ A.lo+1.65 then
    sharpHigh v A t z+8*cab A.hi*Real.exp (4.2*(z-A.lo-1.65))/0.9949 else 2*z+11
def lowEdge (v : ℝ) (A : Span) (t z : ℝ) : ℝ :=
  if z ≤ A.lo+1.65 then
    max (sharpLow v A t z-8*cab A.hi*Real.exp (-4.2*(z+1.65))/0.9949) 0 else 0

theorem up_covered (h : sharpPacket v Φ g r) (hv : v < 2) (hg : A.has g) (hl : 1 ≤ A.lo)
    (hr : r ≤ t) (hz : 0 ≤ z) : max (post Φ z) 0 ≤ upEdge v A t z := by
  obtain ⟨_,h₀,r₀,U,V,hU,hV,hu,hw,h⟩ := h
  letI := hU
  letI := hV
  have g₀ : 0 ≤ g := zero_le_one.trans (hl.trans hg.1)
  have hc : cab g ≤ cab A.hi := cab_order hg.2
  have hc' := cab_pos g₀
  unfold upEdge
  split_ifs with h₁
  · have h₂ := (h z ⟨hz,h₁.trans (add_le_add hg.1 le_rfl)⟩).2
    have h₃ := double_high hu hw hv hg hl r₀ hr hz
    have h₄ : 8*cab g*Real.exp (4.2*(z-g-1.65))/0.9949 ≤ 8*cab A.hi*Real.exp (4.2*(z-A.lo-1.65))/0.9949 :=
      div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num))
        (Real.exp_le_exp.mpr (by linarith only [hg.1])) (Real.exp_pos _).le
        (mul_nonneg (by norm_num) (hc'.trans hc))) (by norm_num)
    refine max_le (by linarith only [h₂,h₃,h₄]) (add_nonneg ?_ ?_)
    · exact sharpHigh_nonneg hu.pos hv (zero_le_one.trans hl) (hg.1.trans hg.2) (r₀.trans hr) z
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hc'.trans hc)) (Real.exp_pos _).le) (by norm_num)
  have hu' := h₀ z
  rw [abs_of_nonneg hz] at hu'
  exact max_le ((le_abs_self _).trans hu') (by linarith only [hz])

theorem low_covered (h : sharpPacket v Φ g r) (hv : v < 2) (hg : A.has g) (hl : 1 ≤ A.lo)
    (hs : 0 ≤ s) (hr : s ≤ r) (hz : 0 ≤ z) :
    0 ≤ lowEdge v A s z ∧ lowEdge v A s z ≤ max (post Φ z) 0 := by
  obtain ⟨_,h₀,r₀,U,V,hU,hV,hu,hw,h⟩ := h
  letI := hU
  letI := hV
  have hc : cab g ≤ cab A.hi := cab_order hg.2
  unfold lowEdge
  split_ifs with h₁
  · refine ⟨le_max_right _ _,max_le_max ?_ le_rfl⟩
    have h₂ := (h z ⟨hz,h₁.trans (add_le_add hg.1 le_rfl)⟩).1
    have h₃ := double_low hu hw hv hg hl hs hr hz
    have h₄ : 8*cab g*Real.exp (-4.2*(z+1.65))/0.9949 ≤ 8*cab A.hi*Real.exp (-4.2*(z+1.65))/0.9949 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by norm_num)) (Real.exp_pos _).le) (by norm_num)
    linarith only [h₂,h₃,h₄]
  exact ⟨le_rfl,le_max_right _ _⟩

/-! ### Quadrature on arbitrary knots -/
structure Knots (x : ℕ → ℝ) (n : ℕ) : Prop where
  first : x 0 = 0
  step : ∀ i < n, x i ≤ x (i+1)
  last : x n = 8

theorem Knots.nonneg (h : Knots x n) : ∀ i ≤ n, 0 ≤ x i := by
  intro i
  induction i with
  | zero => intro _;exact h.first.ge
  | succ i ih => intro hi;exact (ih (by omega)).trans (h.step i (by omega))

def cellMass (x : ℕ → ℝ) (i : ℕ) := noise.real (Ioc (x i) (x (i+1)))
def gridUpper (x : ℕ → ℝ) (n : ℕ) (E : ℝ → ℝ) :=
  ∑ i ∈ Finset.range n, cellMass x i*(E (x (i+1)))^2+1e-11
def gridLower (x : ℕ → ℝ) (n : ℕ) (E : ℝ → ℝ) :=
  ∑ i ∈ Finset.range n, cellMass x i*(E (x i))^2

theorem grid_rows [IsProbabilityMeasure Φ] (h : ∀ z, |post Φ z| ≤ 2*|z|+11) (hx : Knots x n) :
    ∀ k ≤ n, (∫ z in Ioc 0 (x k), posPost Φ z ∂noise) ∈
      Icc (∑ i ∈ Finset.range k, cellMass x i*(max (post Φ (x i)) 0)^2)
        (∑ i ∈ Finset.range k, cellMass x i*(max (post Φ (x (i+1))) 0)^2) := by
  intro k
  induction k with
  | zero => intro _;simp [hx.first]
  | succ k ih =>
      intro hk
      have hs := ih (by omega)
      have h₃ := rectangles Φ (x k) (x (k+1))
      have hf := paid_integrable h
      rw [←Ioc_union_Ioc_eq_Ioc (hx.nonneg k (by omega)) (hx.step k (by omega)),
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hf.integrableOn hf.integrableOn]
      simp only [Finset.sum_range_succ]
      exact ⟨add_le_add hs.1 h₃.1,add_le_add hs.2 h₃.2⟩

theorem half_split [IsProbabilityMeasure Φ] (h : ∀ z, |post Φ z| ≤ 2*|z|+11) :
    (∫ z in Ioc 0 8, posPost Φ z ∂noise) ≤ halfPaid Φ ∧
    halfPaid Φ ≤ (∫ z in Ioc 0 8, posPost Φ z ∂noise)+1e-11 := by
  have h₁ := paid_integrable h
  have h₂ : 0 ≤ ∫ z in Ioi (8:ℝ), posPost Φ z ∂noise := integral_nonneg fun _ => sq_nonneg _
  have e : halfPaid Φ = (∫ z in Ioc 0 8, posPost Φ z ∂noise)+∫ z in Ioi (8:ℝ), posPost Φ z ∂noise := by
    change (∫ z in Ioi 0, posPost Φ z ∂noise) = _
    rw [←Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 8),setIntegral_union
      Ioc_disjoint_Ioi_same measurableSet_Ioi h₁.integrableOn h₁.integrableOn]
  rw [e]
  exact ⟨le_add_of_nonneg_right h₂,add_le_add le_rfl (paid_tail h)⟩

theorem grid_upper [IsProbabilityMeasure Φ] (h : ∀ z, |post Φ z| ≤ 2*|z|+11) (hx : Knots x n)
    {E : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → max (post Φ z) 0 ≤ E z) : halfPaid Φ ≤ gridUpper x n E := by
  have h₁ := (grid_rows h hx n le_rfl).2
  rw [hx.last] at h₁
  refine (half_split h).2.trans (add_le_add (h₁.trans (Finset.sum_le_sum ?_)) le_rfl)
  intro i hi
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
    (hE _ (hx.nonneg _ (Finset.mem_range.mp hi))) 2) measureReal_nonneg

theorem grid_lower [IsProbabilityMeasure Φ] (h : ∀ z, |post Φ z| ≤ 2*|z|+11) (hx : Knots x n)
    {E : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → 0 ≤ E z ∧ E z ≤ max (post Φ z) 0) : gridLower x n E ≤ halfPaid Φ := by
  have h₁ := (grid_rows h hx n le_rfl).1
  rw [hx.last] at h₁
  refine le_trans (le_trans (Finset.sum_le_sum ?_) h₁) (half_split h).1
  intro i hi
  have h₂ := hE _ (hx.nonneg _ (Finset.mem_range.mp hi).le)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂.1 h₂.2 2) measureReal_nonneg

/-! ### Step 3 -/
def sharpHi (x : ℕ → ℝ) (n : ℕ) (v : ℝ) (A : Span) (t : ℝ) := gridUpper x n (upEdge v A t)
def sharpLo (x : ℕ → ℝ) (n : ℕ) (v : ℝ) (A : Span) (s : ℝ) := gridLower x n (lowEdge v A s)

theorem sharp_upper (h : sharpPacket v Φ g r) (hv : v < 2) (hx : Knots x n) (hg : A.has g)
    (hl : 1 ≤ A.lo) (hr : r ≤ t) : halfPaid Φ ≤ sharpHi x n v A t := by
  letI := h.1
  exact grid_upper h.2.1 hx fun z hz => up_covered h hv hg hl hr hz

theorem sharp_lower (h : sharpPacket v Φ g r) (hv : v < 2) (hx : Knots x n) (hg : A.has g)
    (hl : 1 ≤ A.lo) (hs : 0 ≤ s) (hr : s ≤ r) : sharpLo x n v A s ≤ halfPaid Φ := by
  letI := h.1
  exact grid_lower h.2.1 hx fun z hz => low_covered h hv hg hl hs hr hz

def even250 (i : ℕ) : ℝ := (i:ℝ)/250
theorem even_knots : Knots even250 2000 :=
  ⟨by norm_num [even250],fun i _ => by unfold even250;push_cast;linarith only,by norm_num [even250]⟩

/-- The sharp counterpart of `faceCharge`, with the 250 knots per unit of the program. -/
def sharpCharge (v : ℝ) (A B : Span) : Span :=
  ⟨sharpLo even250 2000 v A B.lo,sharpHi even250 2000 v A B.hi⟩

theorem sharp_paid (h : sharpPacket v Φ g r) (hv : v < 2) (hg : A.has g) (hl : 1 ≤ A.lo)
    (hr : B.has r) (hp : 0 ≤ B.lo) : (sharpCharge v A B).has (halfPaid Φ) :=
  ⟨sharp_lower h hv even_knots hg hl hp hr.1,sharp_upper h hv even_knots hg hl hr.2⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end
