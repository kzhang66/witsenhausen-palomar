/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP55MergedStages
public import WitsBenchmark.PracDefect_M

@[expose] public section

-- V14AdjacentRight.lean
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

def rise (P D B V v z : ℝ) :=
  (1-P)/P*(max D (z+1)+B)*exp (((|z|+v)^2+V-(max (D-z) 0)^2)/2)

theorem center_bound {m₁ m₂ : ℝ} (hm : m ∈ Icc (-m₁) m₂) (x : ℝ) :
    |m-x| ≤ max |x+m₁| |x-m₂| := by
  apply abs_le.mpr
  constructor
  · linarith [hm.1,le_max_left |x+m₁| |x-m₂|,le_abs_self (x+m₁)]
  linarith [hm.2,le_max_right |x+m₁| |x-m₂|,neg_le_abs (x-m₂)]

theorem Separated.peak (he : Separated ρ ν 1 D G) (hs : Strip ν w b) (hD : 4.2 ≤ D) (z : ℝ) :
    distance ρ 1 z (post ν z) ≤
      (max D (z+1)+2*w)*exp (-((max (D-z) 0)^2)/2) := by
  rw [distance_id]
  refine le_trans (integral_mono_ae (distance_int _ _ _ _)
    (integrable_const (μ := ρ) ((max D (z+1)+2*w)*exp (-((max (D-z) 0)^2)/2))) ?_)
      (le_of_eq (by simp))
  filter_upwards [he.outside] with u hu
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Wpos _ _).le)
    (kernel_peak hs.pos hD (show D ≤ u by simpa using hu.1) z)
  linarith only [(abs_le.mp (hs.abs_mean z)).1]

theorem Strip.density_floor (hs : Strip ν w b) (hm : t = ∫ x, x ∂ν)
    (hv : (∫ x, (x-t)^2 ∂ν) ≤ V) (ht : |t| ≤ v) (z : ℝ) :
    exp (-((|z|+v)^2+V)/2) ≤ Z ν z := by
  refine le_trans ?_ (hs.density hm hv z)
  rw [Wits.Gaussian.W,← Real.exp_add,Real.exp_le_exp]
  have hh := pow_le_pow_left₀ (abs_nonneg (t-z)) (show |t-z| ≤ |z|+v by
    linarith [abs_sub t z]) 2
  rw [sq_abs] at hh
  linarith

theorem Blend.right (h : Blend μ ν ρ ξ a m n)
    (he : Separated ρ ν 1 D G) (hs : Strip ν w b) (hD : 4.2 ≤ D)
    (hm : t = ∫ x, x ∂ν) (hv : (∫ x, (x-t)^2 ∂ν) ≤ V) (ht : |t| ≤ v)
    (hp : 0 < P) (hq : P ≤ 1) (hr : m ≤ (1-P)/P*a) (z : ℝ) :
    pull μ ν ρ m 1 z ≤ rise P D (2*w) V v z := by
  let B := max D (z+1)+2*w
  have hB : 0 ≤ B := by unfold B; linarith [hs.pos,le_max_left D (z+1)]
  have hr' : 0 ≤ rise P D (2*w) V v z :=
    mul_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hq) hp.le) hB) (Real.exp_pos _).le
  rw [pull,div_le_iff₀ (Zpos μ z)]
  refine le_trans (mul_le_mul_of_nonneg_left (he.peak hs hD z) h.pos) ?_
  refine (mul_le_mul_of_nonneg_right hr (mul_nonneg hB (Real.exp_pos _).le)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (hs.density_floor hm hv ht z) h.mass.le).trans (h.major z).1) hr')
  rw [rise,mul_mul_mul_comm _ (exp _) a (exp _),← Real.exp_add]
  unfold B
  ring_nf
end Wits.Gaussian.V14.Adjacent

end
end
-- V14StableTraceLaw.lean
section

/-! E.16. In physical coordinates the common denominator is the
suffix probability at the incoming cut, for every tested signal. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
set_option maxHeartbeats 9600000
set_option maxRecDepth 50000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {x y u v a b q ℓ r m L P D V : ℝ}

def retainedFraction (a : ℝ) : ℝ :=
  if a < 13 then 0.865 else if a < 20 then 0.914 else 0.971

theorem fraction_range (a : ℝ) : 0 < retainedFraction a ∧ retainedFraction a ≤ 1 := by
  unfold retainedFraction
  split_ifs <;> norm_num

theorem fraction_actual (hp : p.σ=5) (hi : IncomingData T (R (p.fit T)) ℓ a)
    (hs : Step T (R (p.fit T)) a q b) :
    retainedFraction a * Geo.tail p ℓ ≤ p.source.real (Ioc ℓ (a+q)) ∧
    p.source.real (Ioi (a+q)) ≤ (1-retainedFraction a)/retainedFraction a *
      p.source.real (Ioc ℓ (a+q)) := by
  have hl := (limits a).1.trans hi.length.1
  have hq : 2.3 ≤ q := by linarith only [hs.advance.1]
  obtain ⟨h₁,h₂,h₃⟩ := fractions (a:=a) hp hl hq
  have hr : retainedFraction a ≤ 1-ratio p a (a-ℓ) q := by
    unfold retainedFraction
    split_ifs
    · exact h₁ (by linarith only [hi.first])
    · exact h₂ (by linarith)
    exact h₃ (by linarith)
  rw [ratio,sub_sub_cancel] at hr
  have h₄ := (div_le_iff₀ (Geo.tpos p ℓ)).mp
    (show Geo.tail p (a+q)/Geo.tail p ℓ ≤ 1-retainedFraction a by linarith only [hr])
  rw [Geo.span p (by linarith only [hl,hq] : ℓ ≤ a+q)]
  change _ ∧ Geo.tail p (a+q) ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ (fraction_range a).1]
  constructor <;> linarith only [h₄]

theorem law_risk (ht : T ∈ p.canonical) (u x : ℝ) :
    R (post (law p T u)) (x-u) = R (p.fit T) x := by
  rw [law_post ht]
  unfold R
  apply integral_congr_ae
  filter_upwards with z
  rw [show u+(x-u+z)=x+z by ring,sub_sub_sub_cancel_right]

theorem law_second (ht : T ∈ p.canonical) (u : ℝ) :
    Integrable (fun x => x^2) (law p T u) := by
  have hm : Measurable (fun x => T x-u) := ht.1.sig.sub measurable_const
  have hi := (memLp_two_iff_integrable_sq ht.1.sig.aestronglyMeasurable).mpr
    (signal_moment p.source_moment.1 ht.1).1
  have hs := hi.sub (memLp_const u)
  apply (integrable_map_measure (by fun_prop) hm.aemeasurable).mpr
  exact (memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mp hs

theorem law_prefix (ht : T ∈ p.canonical) (hi : IncomingData T (R (p.fit T)) ℓ a)
    (u : ℝ) :
    (∀ᵐ x ∂(law p T u).restrict (Iio (T ℓ-u)), 4.2 ≤ T ℓ-u-x) ∧
    (law p T u).real (Ici (T ℓ-u)) = Geo.tail p ℓ := by
  let g := fun x => T x-u
  have hm : Monotone T := (Gain.target ht).inc.monotone
  have hg : Measurable g := ht.1.sig.sub measurable_const
  have h₁ (x : ℝ) (hx : x < ℓ) : g x ≤ T ℓ-u-4.2 := by
    have hh : T x ≤ leftSignal T ℓ := le_csSup (hm.map_bddAbove bddAbove_Iio)
      (mem_image_of_mem T hx)
    unfold g
    linarith only [hh,hi.jump]
  have h₂ (x : ℝ) (hx : ℓ ≤ x) : T ℓ-u ≤ g x := sub_le_sub_right (hm hx) _
  have he : g ⁻¹' Ici (T ℓ-u) = Ici ℓ := by
    ext x
    exact ⟨fun hx => le_of_not_gt (fun he => by
      have hh : T ℓ-u ≤ g x := hx
      exact not_le.mpr (sub_lt_self _ (by norm_num : (0:ℝ)<4.2)) (hh.trans (h₁ x he))),h₂ x⟩
  constructor
  · have hs : ∀ᵐ x ∂p.source.map g, x ∈ Iic (T ℓ-u-4.2) ∪ Ici (T ℓ-u) := by
      apply (ae_map_iff hg.aemeasurable (measurableSet_Iic.union measurableSet_Ici)).mpr
      filter_upwards with x
      exact (lt_or_ge x ℓ).imp (h₁ x) (h₂ x)
    filter_upwards [ae_restrict_of_ae hs,ae_restrict_mem measurableSet_Iio] with x hx hx'
    have hn : x ∉ Ici (T ℓ-u) := not_le.mpr (mem_Iio.mp hx')
    have hv : x ≤ T ℓ-u-4.2 := hx.resolve_right hn
    linarith only [hv]
  change (p.source.map g).real (Ici (T ℓ-u)) = p.source.real (Ioi ℓ)
  rw [measureReal_congr Ioi_ae_eq_Ici (μ:=p.source)]
  simp only [Measure.real,Measure.map_apply hg measurableSet_Ici,he]

def mean (ν : Measure ℝ) := ∫ x, x ∂ν
def variance (ν : Measure ℝ) := ∫ x, (x-mean ν)^2 ∂ν
def flux (ν : Measure ℝ) (c : ℝ) :=
  Real.exp (variance ν / 2) *
    ∫ x, (x-c)^2*Real.exp ((x-mean ν)*(0-mean ν)) ∂ν

theorem flux_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hs : Strip ν x y) (c : ℝ) : (∫ z, deriv (post ν) z ∂noise) ≤ flux ν c := by
  simpa only [zero_add] using! hs.prior (m:=mean ν) (V:=variance ν) rfl le_rfl c 0

theorem mean_of_offset {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hs : Strip ν x y) (t : ℝ) : (∫ z, z-t ∂ν) = mean ν - t := by
  rw [integral_sub (hs.int continuous_id') (integrable_const _),integral_const,
    probReal_univ,one_smul,mean]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end

-- V14StableEnvelopes.lean
section

/-! E.16. Only the prior on the current branch enters the two real
functions below. The mass ratio is computed from the source. Both
exterior laws disappear after these estimates. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {x y u v a b q ℓ r m L P D V : ℝ}

def rightCost (P D B V v z : ℝ) := min (2*|z|+14) (rise P D B V v z)
def leftCost (P B U t z : ℝ) :=
  if z ≤ 1.9+t then min (2*|z|+14) (fallBound P B U t z) else 2*|z|+14

theorem right_meas (P D B V v : ℝ) : Measurable (rightCost P D B V v) := by
  unfold rightCost rise
  fun_prop

theorem left_meas (P B U t : ℝ) : Measurable (leftCost P B U t) := by
  unfold leftCost
  apply Measurable.ite (show MeasurableSet (Iic (1.9+t)) from measurableSet_Iic)
  · unfold fallBound
    fun_prop
  fun_prop

theorem side_mono {f g : ℝ → ℝ} {w D e G : ℝ}
    (hw : 0 ≤ w) (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, f z ≤ g z) (hx : 0 ≤ x) :
    sideCost w D e G f x ≤ sideCost w D e G g x := by
  unfold sideCost
  split
  · exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hg _) (hg _)) (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add
        (pow_le_pow_left₀ (hf _) (hg _) 2) (pow_le_pow_left₀ (hf _) (hg _) 2)) (abs_nonneg _))
  exact mul_le_mul_of_nonneg_left (hg _) (le_max_right _ _)

theorem price_mono {f g : ℝ → ℝ} {w D e G : ℝ}
    (hw : 0 ≤ w) (hm : Measurable f) (hn : Measurable g)
    (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, f z ≤ g z) (hu : ∀ z, g z ≤ 2*|z|+14) :
    (∫ z in Ioi 0, sideCost w D e G f z ∂noise) ≤
      ∫ z in Ioi 0, sideCost w D e G g z ∂noise := by
  apply integral_mono_ae
    (side_integrable hm (fun z => by rw [abs_of_nonneg (hf z)];exact (hg z).trans (hu z)) _ _ _ _)
    (side_integrable hn (fun z => by rw [abs_of_nonneg ((hf z).trans (hg z))]; exact hu z) _ _ _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using
    side_mono hw hf hg (le_of_lt hz)

def branchPrice (p : Parameters) (T : ℝ → ℝ) (ℓ a q u c : ℝ) :=
  let r := a+q
  let w := halfWidth T ℓ r
  let h := u-T ℓ
  let ν := part p T u (Ioc ℓ r)
  let P := retainedFraction a
  let f := rightCost P (T r-u) (2*w) (variance ν) |mean ν|
  let g := leftCost P (2*w) (mean ν-(T ℓ-u)) h
  1-(2+2*w*max (2*w-h) h)*flux ν c -
    ((∫ z in Ioi 0, sideCost w (T r-u) h 4.2 f z ∂noise)+
     (∫ z in Ioi 0, sideCost w (u-leftSignal T ℓ) (mean ν) 4.2 g z ∂noise))

theorem right_pull (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hu : u ∈ Icc (T ℓ) (leftSignal T (a+q))) (z : ℝ) :
    let r := a+q
    let ν := part p T u (Ioc ℓ r)
    pull (law p T u) ν (part p T u (Ioi r)) (p.source.real (Ioi r)) 1 z ≤
      rightCost (retainedFraction a) (T r-u) (2*halfWidth T ℓ r) (variance ν) |mean ν| z := by
  obtain ⟨hl,hw,hw',hm⟩ := branch_data hp ha hi hs
  letI : IsProbabilityMeasure (law p T u) :=
    (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI := part_probability ht (part_middle p hl) u
  letI := part_probability ht (part_right p (a+q)) u
  letI := part_probability ht (Saving.split_mass p ℓ).1 u
  have hb := part_blend ht hl u
  have hs' := strip_at ht hw hu
  have hf := (outer_parts ht hw hu hi.jump hs.incoming.jump hl).1
  have hD : 4.2 ≤ T (a+q)-u := by linarith only [hu.2,hs.incoming.jump]
  obtain ⟨hZ,hP,_,hL,_⟩ := hb.major z
  exact le_min (tall_pull hs' hw' hm hZ hb.pos hL hP hf.unit)
    (hb.right hf hs' hD (t:=mean _) rfl le_rfl le_rfl (fraction_range a).1
      (fraction_range a).2 (fraction_actual hp hi hs).2 z)

theorem left_pull (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hu : u ∈ Icc (T ℓ) (leftSignal T (a+q))) (z : ℝ) :
    let r := a+q
    let ν := part p T u (Ioc ℓ r)
    pull (law p T u) ν (part p T u (Iic ℓ)) (p.source.real (Iic ℓ)) (-1) (-z) ≤
      leftCost (retainedFraction a) (2*halfWidth T ℓ r) (mean ν-(T ℓ-u)) (u-T ℓ) z := by
  obtain ⟨hl,hw,hw',hm⟩ := branch_data hp ha hi hs
  letI : IsProbabilityMeasure (law p T u) :=
    (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI := part_probability ht (part_middle p hl) u
  letI := part_probability ht (part_right p (a+q)) u
  letI := part_probability ht (Saving.split_mass p ℓ).1 u
  have hb := part_blend ht hl u
  have hs' := strip_at ht hw hu
  have hg := (outer_parts ht hw hu hi.jump hs.incoming.jump hl).2
  obtain ⟨hZ,_,hP,_,hL⟩ := hb.major (-z)
  have h₁ := tall_pull hs' hw' hm hZ hb.neg hL hP hg.unit
  rw [abs_neg] at h₁
  dsimp only [leftCost]
  split
  · rename_i hz
    obtain ⟨hlaw,he⟩ := law_prefix ht hi u
    have h₂ : ∀ᵐ x ∂part p T u (Iic ℓ), 4.2 ≤ T ℓ-u-x := by
      filter_upwards [hg.outside] with x hx
      linarith only [hx.1,hi.jump]
    have h₃ : ∀ᵐ x ∂part p T u (Ioc ℓ (a+q)),
        x ∈ Icc (T ℓ-u) (T ℓ-u+2*halfWidth T ℓ (a+q)) := by
      filter_upwards [hs'.span] with x hx
      exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    exact le_min h₁ (hb.left hs' (law_second ht u) hlaw h₂ h₃
      (show u-T ℓ ≤ -(T ℓ-u) by linarith) (mean_of_offset hs' _).le
      (by rw [he]; exact Geo.tpos _ _) (by rw [law_risk ht]; exact hi.traceRisk.le)
      (fraction_range a).1 (by rw [he];exact (fraction_actual hp hi hs).1) hz)
  exact h₁

theorem source_price (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hu : u ∈ Icc (T ℓ) (leftSignal T (a+q))) (c : ℝ) :
    branchPrice p T ℓ a q u c ≤ price p T ℓ (a+q) u := by
  obtain ⟨hl,hw,_,_⟩ := branch_data hp ha hi hs
  letI : IsProbabilityMeasure (law p T u) :=
    (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI := part_probability ht (part_middle p hl) u
  letI := part_probability ht (part_right p (a+q)) u
  letI := part_probability ht (Saving.split_mass p ℓ).1 u
  have hb := part_blend ht hl u
  have hs' := strip_at ht hw hu
  obtain ⟨hf,hg⟩ := outer_parts ht hw hu hi.jump hs.incoming.jump hl
  have hw' := hs'.pos.le
  have hh : 0 ≤ max (2*halfWidth T ℓ (a+q)-(u-T ℓ)) (u-T ℓ) :=
    hs'.back.trans (le_max_right _ _)
  refine sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left (flux_bound hs' c)
    (by positivity)) _) (add_le_add ?_ ?_)
  · exact price_mono hw' (pull_measurable _ _ _ _ _) (right_meas _ _ _ _ _)
      (fun z => hf.pull_nn hb.pos z) (right_pull ht hp ha hi hs hu) (fun _ => min_le_left _ _)
  refine price_mono hw' ((pull_measurable _ _ _ _ _).comp measurable_neg) (left_meas _ _ _ _)
      (fun z => hg.pull_nn hb.neg (-z)) (left_pull ht hp ha hi hs hu) ?_
  intro z
  unfold leftCost
  split
  · exact min_le_left _ _
  exact le_rfl

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end

-- V14AdjacentBracket.lean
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

theorem window_mono (hp : p.σ=5) (hl : -L < q) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ x ∈ Icc (-L) q, f x ≤ g x) :
    window p a L q f ≤ window p a L q g := by
  rw [← (window_pdf hp hf a L q).2,← (window_pdf hp hg a L q).2]
  apply integral_mono (window_pdf hp hf a L q).1 (window_pdf hp hg a L q).1
  intro x
  by_cases hx : x ∈ Ioc (-L) q
  · exact mul_le_mul_of_nonneg_right (h x (Ioc_subset_Icc_self hx)) (pdf_pos p a hl _)
  simp [pdf,indicator,hx]

theorem window_plus (hp : p.σ=5) (hf : Continuous f) (hg : Continuous g) :
    window p a L q (fun ξ => f ξ+g ξ) = window p a L q f+window p a L q g := by
  rw [← (window_pdf hp (hf.fun_add hg) a L q).2,← (window_pdf hp hf a L q).2,
    ← (window_pdf hp hg a L q).2]
  simp_rw [add_mul]
  rw [integral_add (window_pdf hp hf a L q).1 (window_pdf hp hg a L q).1]

theorem window_neg (p : Parameters) (a L q : ℝ) (f : ℝ → ℝ) :
    window p a L q (fun ξ => -f ξ) = -window p a L q f := integral_neg _

theorem window_mul (p : Parameters) (a L q c : ℝ) (f : ℝ → ℝ) :
    window p a L q (fun ξ => c*f ξ) = c*window p a L q f := integral_const_mul _ _

structure Cell (p : Parameters) (a L q A ℓ α β : ℝ) : Prop where
  std : p.σ=5
  pos : 0 ≤ L
  left : 0 ≤ ℓ
  cap : a ≤ A
  floor : α ≤ a
  capL : L ≤ β
  floorL : ℓ ≤ L
  len : 2.3 ≤ q
  upper : q ≤ 5.75

theorem Cell.low (h : Cell p a L q A ℓ α β) (hm : Antitone f) (hf : Continuous f) :
    window p a L q f ≤ window p A β 2.3 f := by
  have hs := stochastic h.std h.cap h.capL h.len (by linarith [h.pos,h.capL])
    (by linarith [h.pos,h.len]) (f:=fun x => -f x) (fun _ _ he => neg_le_neg (hm he)) hf.neg
  rwa [window_neg,window_neg,neg_le_neg_iff] at hs

theorem Cell.high (h : Cell p a L q A ℓ α β) (hm : Monotone f) (hf : Continuous f) :
    window p a L q f ≤ window p α ℓ 5.75 f :=
  stochastic h.std h.floor h.floorL h.upper (by linarith [h.pos,h.len])
    (by linarith [h.left]) hm hf

theorem Cell.len_pos (h : Cell p a L q A ℓ α β) : -L < q := by linarith [h.pos,h.len]
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentSplit.lean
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

variable {m₁ m₂ : ℝ}
def negative (s θ W x : ℝ) := max (-displacement s θ W x) 0
def positive (s θ W x : ℝ) := max (displacement s θ W x) 0
def sqL (s θ W d x : ℝ) := (max (-displacement s θ W x-d) 0)^2
def sqR (s θ W d x : ℝ) := (max (displacement s θ W x+d) 0)^2
def upsilon (s θ W w b U m₁ m₂ d x : ℝ) :=
  exp (capY w b U m₁ m₂ (displacement s θ W x)) * sqR s θ W d x

theorem Cell.mean (h : Cell p a L q A ℓ α β) (hs : Slopes f s θ w W L q)
    (hf : Continuous f) :
    window p a L q f ∈ Icc
      (-min w (window p A β 2.3 (negative s θ W)))
      (min W (window p α ℓ 5.75 (positive s θ W))) := by
  have hY := displacement_mono hs.s_pos.le hs.right W
  have hN : Antitone (negative s θ W) := fun _ _ he => max_le_max (neg_le_neg (hY he)) le_rfl
  have hP : Monotone (positive s θ W) := fun _ _ he => max_le_max (hY he) le_rfl
  have hcN : Continuous (negative s θ W) := (displacement_cont s θ W).neg.max continuous_const
  have hcP : Continuous (positive s θ W) := (displacement_cont s θ W).max continuous_const
  constructor
  · rw [neg_le,le_min_iff]
    constructor
    · have h1 := window_mono (a:=a) h.std h.len_pos (continuous_const (y:=-w)) hf
        (fun x hx => (hs.span x hx).1)
      rw [window_one p a h.len_pos] at h1
      exact neg_le.mp h1
    have h1 := window_mono (a:=a) h.std h.len_pos (f:=fun x => -negative s θ W x) hcN.neg hf
      (fun x hx => (hs.parts hx).1)
    rw [window_neg] at h1
    exact (neg_le.mp h1).trans (h.low hN hcN)
  exact le_min ((window_mono h.std h.len_pos hf continuous_const
    (fun x hx => (hs.span x hx).2)).trans_eq (window_one p a h.len_pos W))
    ((window_mono h.std h.len_pos hf hcP (fun x hx => (hs.parts hx).2)).trans (h.high hP hcP))

theorem Slopes.squares (h : Slopes f s θ w W L q) (hd : d ∈ Icc 0 (s*L))
    (hx : x ∈ Icc (-L) q) :
    (f x-f (-d/s))^2 ≤ sqL s θ W d x + sqR s θ W d x := by
  have he := sq_le_sq.mpr (h.center hd hx)
  unfold sqL sqR
  rcases le_total (displacement s θ W x+d) 0 with h1|h1
  · rw [max_eq_right h1,max_eq_left (show 0 ≤ -displacement s θ W x-d by linarith)]
    linarith
  rw [max_eq_left h1,max_eq_right (show -displacement s θ W x-d ≤ 0 by linarith)]
  linarith

theorem Slopes.tilted (h : Slopes f s θ w W L q) (hd : d ∈ Icc 0 (s*L))
    (hm : m ∈ Icc (-m₁) m₂) (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (hw : 0 ≤ w) (hb : 0 ≤ b+m₁) (hx : x ∈ Icc (-U) b) (ht : t ∈ Icc (-L) q) :
    (f t-f (-d/s))^2*exp ((f t-m)*(x-m)) ≤
      exp (cap0 w b U m₁ m₂)*sqL s θ W d t + upsilon s θ W w b U m₁ m₂ d t := by
  have hY := cap_bound hm h₁ h₂ hw hb ⟨(h.span t ht).1,(h.parts ht).2⟩ hx
  refine (mul_le_mul (h.squares hd ht) (Real.exp_le_exp.mpr hY) (Real.exp_pos _).le
    (by unfold sqL sqR; positivity)).trans ?_
  rw [add_mul,upsilon,mul_comm (sqR ..),mul_comm (sqL ..)]
  rcases le_total (displacement s θ W t) 0 with he|he
  · rw [cap_neg hb he]
  simp [sqL,max_eq_right (show -displacement s θ W t-d ≤ 0 by linarith [hd.1])]
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentPriorGrid.lean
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

variable {m₁ m₂ : ℝ}

def varianceEnvelope (p : Parameters) (A ℓ α β s θ W d : ℝ) :=
  window p A β 2.3 (sqL s θ W d)+window p α ℓ 5.75 (sqR s θ W d)

def fluxEnvelope (p : Parameters) (A ℓ α β s θ W w b U m₁ m₂ d : ℝ) :=
  exp (cap0 w b U m₁ m₂)*window p A β 2.3 (sqL s θ W d)+
    window p α ℓ 5.75 (upsilon s θ W w b U m₁ m₂ d)

theorem sqL_cont (s θ W d : ℝ) : Continuous (sqL s θ W d) := by
  unfold sqL displacement
  fun_prop

theorem sqR_cont (s θ W d : ℝ) : Continuous (sqR s θ W d) := by
  unfold sqR displacement
  fun_prop

theorem upsilon_cont (s θ W w b U m₁ m₂ d : ℝ) : Continuous (upsilon s θ W w b U m₁ m₂ d) := by
  unfold upsilon capY sqR displacement
  fun_prop

theorem sqL_anti (hs : Slopes f s θ w W L q) (d : ℝ) : Antitone (sqL s θ W d) := by
  intro x y he
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub
    (neg_le_neg (displacement_mono hs.s_pos.le hs.right W he)) le_rfl) le_rfl) 2

theorem sqR_mono (hs : Slopes f s θ w W L q) (d : ℝ) : Monotone (sqR s θ W d) := by
  intro x y he
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (add_le_add
    (displacement_mono hs.s_pos.le hs.right W he) le_rfl) le_rfl) 2

theorem upsilon_mono (hs : Slopes f s θ w W L q) (hb : 0 ≤ b+m₁) (U m₂ d : ℝ) :
    Monotone (upsilon s θ W w b U m₁ m₂ d) := by
  intro x y he
  have hv := cap_mono hb w U m₂ (displacement_mono hs.s_pos.le hs.right W he)
  exact mul_le_mul (Real.exp_le_exp.mpr hv) (sqR_mono hs d he)
    (sq_nonneg _) (Real.exp_pos _).le

theorem Cell.variance (h : Cell p a L q A ℓ α β) (hs : Slopes f s θ w W L q)
    (hf : Continuous f) (hd : d ∈ Icc 0 (s*L)) :
    window p a L q (fun t => (f t-f (-d/s))^2) ≤ varianceEnvelope p A ℓ α β s θ W d := by
  have h1 := window_mono (a:=a) h.std h.len_pos ((hf.sub continuous_const).pow 2)
    ((sqL_cont s θ W d).add (sqR_cont s θ W d)) (fun x hx => hs.squares hd hx)
  erw [window_plus h.std (sqL_cont ..) (sqR_cont ..)] at h1
  exact h1.trans (add_le_add (h.low (sqL_anti hs d) (sqL_cont ..))
    (h.high (sqR_mono hs d) (sqR_cont ..)))

theorem Cell.flux (h : Cell p a L q A ℓ α β) (hs : Slopes f s θ w W L q)
    (hf : Continuous f) (hd : d ∈ Icc 0 (s*L)) (hm : m ∈ Icc (-m₁) m₂)
    (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (hw : 0 ≤ w) (hb : 0 ≤ b+m₁)
    (hx : x ∈ Icc (-U) b) :
    window p a L q (fun t => (f t-f (-d/s))^2*exp ((f t-m)*(x-m))) ≤
      fluxEnvelope p A ℓ α β s θ W w b U m₁ m₂ d := by
  have hN := (continuous_const (y:=exp (cap0 w b U m₁ m₂))).mul (sqL_cont s θ W d)
  have hP := upsilon_cont s θ W w b U m₁ m₂ d
  have h1 := window_mono (a:=a) h.std h.len_pos
    (show Continuous (fun t => (f t-f (-d/s))^2*exp ((f t-m)*(x-m))) by fun_prop)
    (hN.add hP) (fun t ht => hs.tilted hd hm h₁ h₂ hw hb hx ht)
  erw [window_plus h.std hN hP,window_mul] at h1
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left (h.low (sqL_anti hs d) (sqL_cont ..))
    (Real.exp_pos _).le) (h.high (upsilon_mono hs hb U m₂ d) hP))
end Wits.Gaussian.V14.Adjacent

end
end
-- V14StablePriorMoments.lean
section

/-! Replace the actual conditional signal moments by the scalar
source windows of the E.16 arithmetic proof. The extension of the arc
is constant outside the closed interval and uses the left trace at
the outgoing cut. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
set_option maxHeartbeats 9900000
set_option maxRecDepth 49000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T f g : ℝ → ℝ} {x y u v a b q ℓ r m L P D V : ℝ}
variable {A α β l s θ w W d U t m₁ m₂ : ℝ}

def closedArc (T : ℝ → ℝ) (ℓ a q x : ℝ) :=
  centeredArc T a q (max (-(a-ℓ)) (min q x))

theorem closedArc_eq (T : ℝ → ℝ) (hx : x ∈ Icc (-(a-ℓ)) q) :
    closedArc T ℓ a q x = centeredArc T a q x := by
  rw [closedArc,min_eq_right hx.2,max_eq_right hx.1]

theorem closedArc_cont (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b) :
    Continuous (closedArc T ℓ a q) := by
  have hl : -(a-ℓ) ≤ q := by linarith only [hi.length.1,(limits a).1,hs.advance.1]
  have hc := (centered_row ht hk hi hs.reached).cont
  unfold closedArc
  exact hc.comp_continuous (by fun_prop) (fun x => ⟨le_max_left _ _,max_le hl (min_le_left _ _)⟩)

theorem closedArc_slopes (h : Slopes (centeredArc T a q) s θ w W (a-ℓ) q) :
    Slopes (closedArc T ℓ a q) s θ w W (a-ℓ) q := by
  have hl := neg_nonpos.mpr h.hL
  have hx (x : ℝ) (hh : x ∈ Icc (-(a-ℓ)) 0) : x ∈ Icc (-(a-ℓ)) q :=
    ⟨hh.1,hh.2.trans h.hq⟩
  refine ⟨h.s_pos,h.right,h.hW,h.hL,h.hq,(closedArc_eq _ ⟨hl,h.hq⟩).trans h.zero,
    fun x hh y hy he => ?_,fun x hh y hy => ?_,fun x hh => ?_,fun x hh => ?_⟩
  · rw [closedArc_eq _ hh,closedArc_eq _ hy]
    exact h.mono hh hy he
  · rw [closedArc_eq _ (hx _ hh),closedArc_eq _ (hx _ hy)]
    exact h.left _ hh _ hy
  · rw [closedArc_eq _ hh]
    exact h.span _ hh
  rw [closedArc_eq _ (show x ∈ Icc (-(a-ℓ)) q from ⟨hl.trans hh.1,hh.2⟩)]
  exact h.slope _ hh

theorem window_part (ht : T ∈ p.canonical) (ℓ a q u : ℝ) (hg : Continuous g) :
    window p a (a-ℓ) q (fun x => g (closedArc T ℓ a q x)) =
      ∫ z, g (z-(a-u)) ∂part p T u (Ioc ℓ (a+q)) := by
  have hs : Measurable (fun x => T x-u) := ht.1.sig.sub measurable_const
  rw [window,zone,sub_sub_cancel,part,
    integral_map hs.aemeasurable (show Continuous (fun z => g (z-(a-u))) by fun_prop).aestronglyMeasurable]
  have hn : ∀ᵐ x ∂p.source, x ≠ a+q := by simp [ae_iff]
  apply integral_congr_ae
  filter_upwards [ae_cond_mem measurableSet_Ioc,hn.filter_mono cond_absolutelyContinuous.ae_le]
    with x hx he
  have hy : x-a ∈ Icc (-(a-ℓ)) q :=
    ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  rw [closedArc_eq _ hy,centeredArc,show a+(x-a)=x by ring,arc,if_neg he,
    sub_sub_sub_cancel_right]

theorem variance_min {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : Strip ν w b) (c : ℝ) :
    variance ν ≤ ∫ z, (z-c)^2 ∂ν := by
  let k := mean ν
  have hi := h.int (show Continuous (fun z => (z-k)^2) by fun_prop)
  have hj := h.int (show Continuous (fun z => z-k) by fun_prop)
  have he : (fun z => (z-c)^2) =
      fun z => (z-k)^2+2*(k-c)*(z-k)+(k-c)^2 := by funext;ring
  have ih : Integrable (fun z => (z-k)^2+2*(k-c)*(z-k)) ν := hi.add (hj.const_mul (2*(k-c)))
  rw [he,integral_add ih (integrable_const _),
    integral_add hi (hj.const_mul _),integral_const_mul,mean_of_offset h,
    integral_const,probReal_univ,one_smul]
  unfold k variance
  rw [sub_self,mul_zero,add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem prior_mean (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hh : Slopes (centeredArc T a q) s θ w W (a-ℓ) q)
    (hc : Cell p a (a-ℓ) q A l α β)
    (hu : u ∈ Icc (T ℓ) (leftSignal T (a+q))) (ha : a ≤ 41) :
    mean (part p T u (Ioc ℓ (a+q)))-(a-u) ∈ Icc
      (-min w (window p A β 2.3 (negative s θ W)))
      (min W (window p α l 5.75 (positive s θ W))) := by
  obtain ⟨hl,hw,_,_⟩ := branch_data hc.std ha hi hs
  letI := part_probability ht (part_middle p hl) u
  have h := hc.mean (closedArc_slopes hh) (closedArc_cont ht hk hi hs)
  have he := window_part ht ℓ a q u continuous_id'
  rw [mean_of_offset (strip_at ht hw hu)] at he
  exact he ▸ h

theorem prior_variance (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hh : Slopes (centeredArc T a q) s θ w W (a-ℓ) q)
    (hc : Cell p a (a-ℓ) q A l α β)
    (hu : u ∈ Icc (T ℓ) (leftSignal T (a+q))) (ha : a ≤ 41)
    (hd : d ∈ Icc 0 (s*(a-ℓ))) :
    variance (part p T u (Ioc ℓ (a+q))) ≤ varianceEnvelope p A l α β s θ W d := by
  obtain ⟨hl,hw,_,_⟩ := branch_data hc.std ha hi hs
  letI := part_probability ht (part_middle p hl) u
  have h := hc.variance (closedArc_slopes hh) (closedArc_cont ht hk hi hs) hd
  let c := closedArc T ℓ a q (-d/s)
  have he := window_part ht ℓ a q u (show Continuous (fun z => (z-c)^2) by fun_prop)
  refine (variance_min (strip_at ht hw hu) (a-u+c)).trans ?_
  rw [show (fun z => (z-(a-u)-c)^2)=(fun z => (z-(a-u+c))^2) by funext;ring] at he
  exact he.ge.trans h

theorem prior_flux (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hh : Slopes (centeredArc T a q) s θ w W (a-ℓ) q)
    (hc : Cell p a (a-ℓ) q A l α β)
    (hd : d ∈ Icc 0 (s*(a-ℓ)))
    (hm : mean (part p T u (Ioc ℓ (a+q)))-(a-u) ∈ Icc (-m₁) m₂)
    (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (hw : 0 ≤ w) (hb : 0 ≤ t+m₁)
    (hx : u-a ∈ Icc (-U) t)
    (hv : variance (part p T u (Ioc ℓ (a+q))) ≤ V) :
    flux (part p T u (Ioc ℓ (a+q))) (a-u+closedArc T ℓ a q (-d/s)) ≤
      Real.exp (V/2)*fluxEnvelope p A l α β s θ W w t U m₁ m₂ d := by
  let ν := part p T u (Ioc ℓ (a+q))
  let c := closedArc T ℓ a q (-d/s)
  let m := mean ν-(a-u)
  have h := hc.flux (closedArc_slopes hh) (closedArc_cont ht hk hi hs) hd hm h₁ h₂ hw hb hx
  have he := window_part ht ℓ a q u
    (show Continuous (fun z => (z-c)^2*Real.exp ((z-m)*(u-a-m))) by fun_prop)
  have hfun : (fun z => (z-(a-u)-c)^2*Real.exp ((z-(a-u)-m)*(u-a-m))) =
      (fun z => (z-(a-u+c))^2*Real.exp ((z-mean ν)*(0-mean ν))) := by
    funext z
    unfold m
    ring_nf
  rw [hfun] at he
  unfold flux
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [hv]))
    (he.ge.trans h) (integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
    (Real.exp_pos _).le

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end

-- V14StableScalar.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
set_option maxHeartbeats 11500000
set_option maxRecDepth 50000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T f g : ℝ → ℝ} {x y u v a b q ℓ r m L P D V : ℝ}
variable {A B α β l s θ w W d U t m₁ m₂ F G : ℝ}

theorem side_raise {D' e e' : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ W) (hD : D' ≤ D) (he : e ≤ e')
    (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, f z ≤ g z) (hx : 0 ≤ x) :
    sideCost w D e 4.2 f x ≤ sideCost W D' e' 4.2 g x := by
  refine le_trans (side_mono hw hf hg hx) ?_
  have hn (z : ℝ) := (hf z).trans (hg z)
  unfold sideCost
  split
  · exact add_le_add (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [hw']) (by positivity)))
      (add_nonneg (hn _) (hn _))) le_rfl
  rename_i hh
  have hc : 0 ≤ C x := by unfold C; nlinarith only [le_of_not_gt hh]
  have ht : D'-e'-W^2/4.2-x ≤ D-e-w^2/4.2-x := by
    exact sub_le_sub (sub_le_sub (sub_le_sub hD he)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hw hw' 2) (by norm_num))) le_rfl
  exact mul_le_mul_of_nonneg_right
    (max_le_max (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left ht hc)) le_rfl) (hn _)

theorem side_integral_raise {D' e e' : ℝ}
    (hw : 0 ≤ w) (hw' : w ≤ W) (hD : D' ≤ D) (he : e ≤ e')
    (hm : Measurable f) (hn : Measurable g)
    (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, f z ≤ g z) (hu : ∀ z, g z ≤ 2*|z|+14) :
    (∫ z in Ioi 0, sideCost w D e 4.2 f z ∂noise) ≤
      ∫ z in Ioi 0, sideCost W D' e' 4.2 g z ∂noise := by
  apply integral_mono_ae
    (side_integrable hm (fun z => by rw [abs_of_nonneg (hf z)];exact (hg z).trans (hu z)) _ _ _ _)
    (side_integrable hn (fun z => by rw [abs_of_nonneg ((hf z).trans (hg z))];exact hu z) _ _ _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using
    side_raise hw hw' hD he hf hg (le_of_lt hz)

theorem fraction_rise {P B B' D V V' v v' z : ℝ} (hp : 0 < P) (hq : P ≤ 1)
    (hD : 4.2 ≤ D) (hB : 0 ≤ B) (hB' : B ≤ B') (hV : V ≤ V')
    (hv : 0 ≤ v) (hv' : v ≤ v') :
    rise P D B V v z ≤ rise P D B' V' v' z := by
  have ht : 0 ≤ (1-P)/P := div_nonneg (sub_nonneg.mpr hq) hp.le
  have hmax : 0 ≤ max D (z+1) := le_max_of_le_left (by linarith)
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hB') ht
  · exact Real.exp_le_exp.mpr (by
      linarith only [hV,pow_le_pow_left₀ (add_nonneg (abs_nonneg z) hv)
        (add_le_add (le_refl |z|) hv') 2])
  · exact (Real.exp_pos _).le
  exact mul_nonneg ht (add_nonneg hmax (hB.trans hB'))

theorem fraction_fall {P B B' U U' t z : ℝ} (hp : 0 < P)
    (hB : 0 ≤ B) (hB' : B ≤ B') (hU : 0 ≤ U) (hU' : U ≤ U') :
    fallBound P B U t z ≤ fallBound P B' U' t z := by
  have hB'' := hB.trans hB'
  unfold fallBound
  apply mul_le_mul
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right hB' (by norm_num))) (by norm_num)) hp.le
  · exact Real.exp_le_exp.mpr (add_le_add le_rfl
      (mul_le_mul hU' (max_le_max (by linarith only [hB']) le_rfl)
        (le_max_right _ _) (hU.trans hU')))
  · exact (Real.exp_pos _).le
  positivity

def outerGap (a : ℝ) : ℝ := if a < 13 then 5.05 else 4.2

def panel (a w W x m₁ m₂ V F D : ℝ) :=
  let P := retainedFraction a
  let B := w+W
  let U := w+m₂
  let τ := max x 0
  let v := max |x+m₁| |x-m₂|
  let f := rightCost P D B V v
  let g := leftCost P B U τ
  1-(2+B*max (W-x) (x+w))*F -
    ((∫ z in Ioi 0, sideCost (B/2) D (x+w) 4.2 f z ∂noise)+
     (∫ z in Ioi 0, sideCost (B/2) (outerGap a+τ) (m₂-x) 4.2 g z ∂noise))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableActiveBounds.lean
section

/-! The active prior branch can be bounded by a rectangular scalar
cell. The abstract width bounds enter only through endpoint
differences. The same formula applies in the initial average. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
set_option maxHeartbeats 13000000
set_option maxRecDepth 48000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {x y u v a b q ℓ r m L P D V : ℝ}
variable {A B α β l s θ w W d U t m₁ m₂ F G : ℝ}

theorem left_entry_gap (he : Preceded T (R (p.fit T)) ℓ a)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hu : T ℓ ≤ u) :
    outerGap a + max (u-a) 0 ≤ u-leftSignal T ℓ := by
  have hm : max (u-a) 0 ≤ u-T ℓ :=
    max_le (by linarith only [hi.offset.1]) (sub_nonneg.mpr hu)
  unfold outerGap
  split
  · rename_i h
    linarith only [he.gap.2 (by linarith only [h]),hm]
  linarith only [he.gap.1,hm]

theorem cut_width (hh : Slopes (centeredArc T a q) s θ w W (a-ℓ) q)
    (hq : 0 < q) : a-T ℓ ≤ w ∧ leftSignal T (a+q)-a ≤ W := by
  have he : -(a-ℓ) ≤ q := (neg_nonpos.mpr hh.hL).trans hh.hq
  have hl := (hh.span _ (left_mem_Icc.mpr he)).1
  have hr := (hh.span _ (right_mem_Icc.mpr he)).2
  rw [centeredArc,show a+ -(a-ℓ)=ℓ by ring,
    arc_left hq (show ℓ ≤ a by linarith only [hh.hL])] at hl
  rw [centeredArc,arc,if_pos rfl] at hr
  exact ⟨by linarith only [hl],hr⟩

theorem active_right (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hu : u ∈ Icc (T ℓ) (leftSignal T (a+q))) (hh : 2*halfWidth T ℓ (a+q) ≤ B)
    (hD : 4.2 ≤ D) (hD' : D ≤ T (a+q)-u)
    (hv : variance (part p T u (Ioc ℓ (a+q))) ≤ V)
    (hm : mean (part p T u (Ioc ℓ (a+q)))-(a-u) ∈ Icc (-m₁) m₂) (z : ℝ) :
    let r := a+q
    let ν := part p T u (Ioc ℓ r)
    pull (law p T u) ν (part p T u (Ioi r)) (p.source.real (Ioi r)) 1 z ≤
      rightCost (retainedFraction a) D B V (max |u-a+m₁| |u-a-m₂|) z := by
  obtain ⟨hl,hw,hw',hM⟩ := branch_data hp ha hi hs
  let ν := part p T u (Ioc ℓ (a+q))
  letI : IsProbabilityMeasure (law p T u) :=
    (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI := part_probability ht (part_middle p hl) u
  letI := part_probability ht (part_right p (a+q)) u
  letI := part_probability ht (Saving.split_mass p ℓ).1 u
  have hb := part_blend ht hl u
  have hs' := strip_at ht hw hu
  have hf := (outer_parts ht hw hu hi.jump hs.incoming.jump hl).1
  have hf' : Separated (part p T u (Ioi (a+q))) ν 1 D 4.2 := by
    refine ⟨hf.unit,hf.gap,?_⟩
    filter_upwards [hf.outside] with x hx
    exact ⟨hD'.trans hx.1,hx.2⟩
  have hξ := center_bound hm (u-a)
  rw [show mean ν-(a-u)-(u-a) = mean ν by ring] at hξ
  obtain ⟨hZ,hP,_,hL,_⟩ := hb.major z
  have h₀ := hb.right hf' hs' hD (t:=mean ν) rfl hv hξ (fraction_range a).1
    (fraction_range a).2 (fraction_actual hp hi hs).2 z
  exact le_min (tall_pull hs' hw' hM hZ hb.pos hL hP hf.unit)
    (h₀.trans (fraction_rise (fraction_range a).1 (fraction_range a).2 hD
      (by linarith only [hs'.pos]) hh le_rfl ((abs_nonneg _).trans (le_max_left _ _)) le_rfl))

theorem active_left (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hu : u ∈ Icc (T ℓ) (leftSignal T (a+q))) (hh : 2*halfWidth T ℓ (a+q) ≤ B)
    (hℓ : a-T ℓ ≤ w) (hm : mean (part p T u (Ioc ℓ (a+q)))-(a-u) ≤ m₂)
    (z : ℝ) :
    let r := a+q
    let ν := part p T u (Ioc ℓ r)
    pull (law p T u) ν (part p T u (Iic ℓ)) (p.source.real (Iic ℓ)) (-1) (-z) ≤
      leftCost (retainedFraction a) B (w+m₂) (max (u-a) 0) z := by
  obtain ⟨hl,hw,hw',hM⟩ := branch_data hp ha hi hs
  letI : IsProbabilityMeasure (law p T u) :=
    (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI := part_probability ht (part_middle p hl) u
  letI := part_probability ht (part_right p (a+q)) u
  letI := part_probability ht (Saving.split_mass p ℓ).1 u
  have hb := part_blend ht hl u
  have hs' := strip_at ht hw hu
  have hg := (outer_parts ht hw hu hi.jump hs.incoming.jump hl).2
  obtain ⟨hZ,_,hP,_,hL⟩ := hb.major (-z)
  have h₁ := tall_pull hs' hw' hM hZ hb.neg hL hP hg.unit
  rw [abs_neg] at h₁
  dsimp only [leftCost]
  split
  · rename_i hz
    obtain ⟨hlaw,he⟩ := law_prefix ht hi u
    have h₂ : ∀ᵐ x ∂part p T u (Iic ℓ), 4.2 ≤ T ℓ-u-x := by
      filter_upwards [hg.outside] with x hx
      linarith only [hx.1,hi.jump]
    have h₃ : ∀ᵐ x ∂part p T u (Ioc ℓ (a+q)),
        x ∈ Icc (T ℓ-u) (T ℓ-u+2*halfWidth T ℓ (a+q)) := by
      filter_upwards [hs'.span] with x hx
      exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    have ht' : max (u-a) 0 ≤ -(T ℓ-u) :=
      max_le (by linarith only [hi.offset.1]) (by linarith only [hu.1])
    have h₄ : (∫ x, x-(T ℓ-u) ∂part p T u (Ioc ℓ (a+q))) ≤ w+m₂ := by
      rw [mean_of_offset hs']
      linarith only [hℓ,hm]
    have h₅ : 0 ≤ w+m₂ := (integral_nonneg_of_ae (h₃.mono
      (fun _ hx => sub_nonneg.mpr hx.1))).trans h₄
    have h₆ := hb.left hs' (law_second ht u) hlaw h₂ h₃ ht' h₄
      (by rw [he];exact Geo.tpos _ _) (by rw [law_risk ht];exact hi.traceRisk.le)
      (fraction_range a).1 (by rw [he];exact (fraction_actual hp hi hs).1) hz
    exact le_min h₁ (h₆.trans (fraction_fall (fraction_range a).1
      (by linarith only [hs'.pos]) hh h₅ le_rfl))
  exact h₁

theorem panel_price (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (he : Preceded T (R (p.fit T)) ℓ a)
    (hs : Step T (R (p.fit T)) a q b)
    (hu : u ∈ Icc (T ℓ) (leftSignal T (a+q)))
    (hℓ : a-T ℓ ≤ w) (hr : leftSignal T (a+q)-a ≤ W)
    (hD : 4.2 ≤ D) (hD' : D ≤ T (a+q)-u)
    (hv : variance (part p T u (Ioc ℓ (a+q))) ≤ V)
    (hm : mean (part p T u (Ioc ℓ (a+q)))-(a-u) ∈ Icc (-m₁) m₂)
    (hf' : (∫ z, deriv (post (part p T u (Ioc ℓ (a+q)))) z ∂noise) ≤ F) :
    panel a w W (u-a) m₁ m₂ V F D ≤ price p T ℓ (a+q) u := by
  obtain ⟨hl,hw,_,_⟩ := branch_data hp ha hi hs
  letI : IsProbabilityMeasure (law p T u) :=
    (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI := part_probability ht (part_middle p hl) u
  letI := part_probability ht (part_right p (a+q)) u
  letI := part_probability ht (Saving.split_mass p ℓ).1 u
  have hb := part_blend ht hl u
  have hs' := strip_at ht hw hu
  obtain ⟨hf,hg⟩ := outer_parts ht hw hu hi.jump hs.incoming.jump hl
  have h₀ := hs'.pos.le
  have h₁ : 2*halfWidth T ℓ (a+q) ≤ w+W := by unfold halfWidth; linarith only [hℓ,hr]
  have h₂ : halfWidth T ℓ (a+q) ≤ (w+W)/2 := by linarith only [h₁]
  have h₃ : u-T ℓ ≤ u-a+w := by linarith only [hℓ]
  have h₄ : (∫ z, z ∂part p T u (Ioc ℓ (a+q))) ≤ m₂-(u-a) := by
    change mean _ ≤ _
    linarith only [hm.2]
  have h₅ : 0 ≤ max (2*halfWidth T ℓ (a+q)-(u-T ℓ)) (u-T ℓ) :=
    hs'.back.trans (le_max_right _ _)
  have h₆ : max (2*halfWidth T ℓ (a+q)-(u-T ℓ)) (u-T ℓ) ≤ max (W-(u-a)) (u-a+w) :=
    max_le_max (by unfold halfWidth;linarith only [hr]) h₃
  have h₇ := mul_le_mul h₁ h₆ h₅ (by linarith only [h₀,h₁])
  refine sub_le_sub (sub_le_sub_left (mul_le_mul
      (add_le_add (le_refl (2:ℝ)) h₇) hf'
      (integral_nonneg (fun _ => (hs'.var_bounds _).1))
      (by linarith only [h₇,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h₀) h₅]))
    _) (add_le_add ?_ ?_)
  · exact side_integral_raise h₀ h₂ hD' h₃ (pull_measurable _ _ _ _ _) (right_meas _ _ _ _ _)
      (fun z => hf.pull_nn hb.pos z) (active_right ht hp ha hi hs hu h₁ hD hD' hv hm)
      (fun _ => min_le_left _ _)
  refine side_integral_raise h₀ h₂ (left_entry_gap he hi hu.1) h₄
    ((pull_measurable _ _ _ _ _).comp measurable_neg) (left_meas _ _ _ _)
    (fun z => hg.pull_nn hb.neg (-z)) (active_left ht hp ha hi hs hu h₁ hℓ hm.2) ?_
  intro z
  unfold leftCost
  split
  · exact min_le_left _ _
  exact le_rfl

theorem panel_from_cell (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (he : Preceded T (R (p.fit T)) ℓ a)
    (hs : Step T (R (p.fit T)) a q b)
    (hh : Slopes (centeredArc T a q) s θ w W (a-ℓ) q)
    (hc : Cell p a (a-ℓ) q A l α β)
    (hu : u ∈ Icc (T ℓ) (leftSignal T (a+q)))
    (hD : 4.2 ≤ D) (hD' : D ≤ T (a+q)-u)
    (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (hb : 0 ≤ t+m₁)
    (hx : u-a ∈ Icc (-U) t) (hv : v ∈ Icc 0 (s*(a-ℓ))) (hd : d ∈ Icc 0 (s*(a-ℓ)))
    (hm₁ : min w (window p A β 2.3 (negative s θ W)) ≤ m₁)
    (hm₂ : min W (window p α l 5.75 (positive s θ W)) ≤ m₂)
    (hV : varianceEnvelope p A l α β s θ W v ≤ V)
    (hF : Real.exp (V/2)*fluxEnvelope p A l α β s θ W w t U m₁ m₂ d ≤ F) :
    panel a w W (u-a) m₁ m₂ V F D ≤ price p T ℓ (a+q) u := by
  obtain ⟨hℓ,hr⟩ := cut_width hh (by linarith only [hs.advance.1])
  obtain ⟨hl,hw,_,_⟩ := branch_data hc.std ha hi hs
  letI := part_probability ht (part_middle p hl) u
  have hm := prior_mean ht hk hi hs hh hc hu ha
  have hm' : mean (part p T u (Ioc ℓ (a+q)))-(a-u) ∈ Icc (-m₁) m₂ :=
    ⟨(neg_le_neg hm₁).trans hm.1,hm.2.trans hm₂⟩
  have hv' := (prior_variance ht hk hi hs hh hc hu ha hv).trans hV
  have hf' := prior_flux ht hk hi hs hh hc hd hm' h₁ h₂
    (by linarith only [hi.offset.1,hℓ]) hb hx hv'
  exact panel_price ht hc.std ha hi he hs hu hℓ hr hD hD' hv' hm'
    ((flux_bound (strip_at ht hw hu) _).trans (hf'.trans hF))

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableScalarStages.lean
section

/-! E.16 scalar tests. The price comparisons in this file have
no argument for a signal law, receiver, posterior or optimizer.
The only integrals concern the scalar Gaussian source and noise. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Trace Saving.Near
open Geo.OuterTrial.FineGate
set_option maxHeartbeats 13500000
set_option maxRecDepth 52000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {x y u v a b q ℓ r m L P D V : ℝ}
variable {A B α β l s θ w W d U t m₁ m₂ F G : ℝ}

def scalarPoint (p : Parameters) (a L q w W s θ x D m : ℝ) : Prop :=
  ∃ A l α β m₁ m₂ U t v d V F,
    Cell p a L q A l α β ∧ 0 ≤ m₁ ∧ 0 ≤ m₂ ∧ 0 ≤ t+m₁ ∧
    x ∈ Icc (-U) t ∧ v ∈ Icc 0 (s*L) ∧ d ∈ Icc 0 (s*L) ∧
    min w (window p A β 2.3 (negative s θ W)) ≤ m₁ ∧
    min W (window p α l 5.75 (positive s θ W)) ≤ m₂ ∧
    varianceEnvelope p A l α β s θ W v ≤ V ∧
    Real.exp (V/2)*fluxEnvelope p A l α β s θ W w t U m₁ m₂ d ≤ F ∧
    m < panel a w W x m₁ m₂ V F D

def scalarRow (p : Parameters) (a L q w W s θ m : ℝ) :=
  ∀ x ∈ Icc (-w) W, scalarPoint p a L q w W (min s (boundSlope a)) θ x 4.2 m

inductive scalarSum (p : Parameters) (a L q : ℝ) : ℝ → ℝ → ℝ → Prop
  | one {x y m : ℝ} (xy : x < y)
      (estimate : ∀ z ∈ Icc x y,
        scalarPoint p a L q 0.46 0.90 (min 0.093 (boundSlope a)) 0.20
          (z-a) (4.65-(z-a)) m) : scalarSum p a L q x y (m*(y-x))
  | add {x y z v w : ℝ} (left : scalarSum p a L q x y v) (right : scalarSum p a L q y z w) :
      scalarSum p a L q x z (v+w)

structure ScalarStages (p : Parameters) (a L q : ℝ) : Prop where
  start : ∃ v, scalarSum p a L q a (a+0.45) v ∧ 0.4934*0.45 ≤ v
  one : scalarRow p a L q 0.46 0.45 0.093 0.20 0.4830
  two : scalarRow p a L q 0.46 0.45 0.080 0.080 0.6157
  three : scalarRow p a L q 0.38 0.36 0.062 0.062 0.8090
  four : scalarRow p a L q 0.305 0.29 0.050 0.050 0.8916
  five : scalarRow p a L q 0.275 0.26 0.045 0.045 0.9139
  six : scalarRow p a L q 0.265 0.25 0.043 0.043 0.92068

def Arithmetic (p : Parameters) : Prop :=
  ∀ a ∈ Icc (10:ℝ) 41, ∀ L ∈ Icc (minLength a) (maxLength a),
    ∀ q ∈ Icc (2.3:ℝ) 5.75, ScalarStages p a L q

theorem point_sound (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (he : Preceded T (R (p.fit T)) ℓ a)
    (hs : Step T (R (p.fit T)) a q b)
    (hh : Slopes (centeredArc T a q) s θ w W (a-ℓ) q)
    (hu : u ∈ Icc (T ℓ) (leftSignal T (a+q)))
    (hD : 4.2 ≤ D) (hD' : D ≤ T (a+q)-u)
    (h : scalarPoint p a (a-ℓ) q w W s θ (u-a) D m) :
    m < price p T ℓ (a+q) u := by
  obtain ⟨A,l,α,β,m₁,m₂,U,t,v,d,V,F,hc,h₁,h₂,hb,hx,hv,hd,hm₁,hm₂,hV,hF,h⟩ := h
  exact h.trans_le (panel_from_cell ht hk ha hi he hs hh hc hu hD hD'
    h₁ h₂ hb hx hv hd hm₁ hm₂ hV hF)

theorem scalarSum.order (h : scalarSum p a L q x y v) : x < y := by
  induction h with
  | one h _ => exact h
  | add _ _ hl hr => exact hl.trans hr

theorem scalarSum.sound (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (he : Preceded T (R (p.fit T)) ℓ a)
    (hs : Step T (R (p.fit T)) a q b)
    (h : scalarSum p a (a-ℓ) q x y v)
    (hl : a ≤ x) (hr : y ≤ a+0.45) (hh : a+0.45 ≤ leftSignal T (a+q)) :
    Costs p T ℓ (a+q) x y v := by
  induction h with
  | @one x y m hxy h =>
    refine .one hxy ?_
    intro z hz
    exact point_sound ht hk ha hi he hs (input_bound ht hk hi hs.reached)
      ⟨by linarith only [hz.1.1,hl,hi.offset.1],hz.1.2.trans (hr.trans hh)⟩
      (by linarith only [hz.1.2,hr]) (by linarith only [hs.incoming.jump,hh]) (h z hz.1)
  | add h₁ h₂ ih jh =>
    exact .add (ih hl (h₂.order.le.trans hr)) (jh (hl.trans h₁.order.le) hr)

theorem row_sound (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (he : Preceded T (R (p.fit T)) ℓ a)
    (hs : Step T (R (p.fit T)) a q b)
    (h : scalarRow p a (a-ℓ) q w W s θ m) : stage p T ℓ a q w W s θ m := by
  intro hh z hz
  obtain ⟨hℓ,hr⟩ := cut_width hh (by linarith only [hs.advance.1])
  have hx : z-a ∈ Icc (-w) W :=
    ⟨by linarith only [hz.1.1,hℓ],by linarith only [hz.1.2,hr]⟩
  exact point_sound ht hk ha hi he hs hh hz.1 le_rfl
    (by linarith only [hz.1.2,hs.incoming.jump]) (h _ hx)

theorem scalar_sound (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (he : Preceded T (R (p.fit T)) ℓ a)
    (hs : Step T (R (p.fit T)) a q b)
    (h : ScalarStages p a (a-ℓ) q) : Stages p T ℓ a q := by
  refine ⟨?_,row_sound ht hk ha hi he hs h.one,row_sound ht hk ha hi he hs h.two,
    row_sound ht hk ha hi he hs h.three,row_sound ht hk ha hi he hs h.four,
    row_sound ht hk ha hi he hs h.five,row_sound ht hk ha hi he hs h.six⟩
  intro hh
  obtain ⟨v,hv,hv'⟩ := h.start
  exact ⟨v,hv.sound ht hk ha hi he hs le_rfl le_rfl hh,hv'⟩

theorem later_from_arithmetic (ht : T ∈ classical.canonical) (h : Passage classical T)
    (hc : Arithmetic classical) : LaterOnly classical T := by
  refine later_by_prices ht h ?_
  intro ℓ a q b _ ha hi he hs
  exact scalar_sound ht (by norm_num [classical]) ha hi he hs
    (hc a ⟨by linarith only [hi.first],ha⟩ _ hi.length q
      ⟨by linarith only [hs.advance.1],hs.advance.2.le⟩)

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end

-- V14StableBoxes.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Trace Saving.Near
open Geo.OuterTrial.FineGate
set_option maxHeartbeats 8500000
set_option maxRecDepth 50000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {x y u v a b q ℓ r m L P D V s θ w W : ℝ}

inductive CenterRange
  | early
  | middle
  | late

def CenterRange.start : CenterRange → ℝ
  | .early => 10
  | .middle => 13
  | .late => 20

def CenterRange.columns : CenterRange → ℕ
  | .early => 3
  | .middle => 7
  | .late => 21

def CenterRange.rows : CenterRange → ℕ
  | .early | .middle => 15
  | .late => 21

def CenterRange.col (k : CenterRange) (i : ℕ) : ℝ := k.start+i
def rowLength (j : ℕ) : ℝ := 1.9+0.2*j

structure Box (k : CenterRange) (i j : ℕ) (a L : ℝ) : Prop where
  center : a ∈ Icc (k.col i) (k.col i+1)
  size : L ∈ Icc (rowLength j) (rowLength j+0.2)
  slope : boundSlope a = boundSlope k.start
  fraction : retainedFraction a = retainedFraction k.start
  gap : outerGap a = outerGap k.start

theorem mesh_cover (x a t : ℝ) (n : ℕ) (hn : 0 < n) (hx : a ≤ x) (hu : x ≤ a+t*n) :
    ∃ i < n, x ∈ Icc (a+t*i) (a+t*i+t) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one] at hu
    by_cases h : a+t*n ≤ x
    · exact ⟨n,Nat.lt_succ_self _,h,by linarith only [hu]⟩
    have h₀ : 0 < n := by
      by_contra! h'
      have he : n=0 := Nat.eq_zero_of_le_zero h'
      subst n
      simp only [Nat.cast_zero,mul_zero,add_zero] at h
      exact h hx
    obtain ⟨i,hi,hx'⟩ := ih h₀ (le_of_not_ge h)
    exact ⟨i,by omega,hx'⟩

theorem choose_range (ha : a ∈ Icc (10:ℝ) 41)
    (hL : L ∈ Icc (minLength a) (maxLength a)) :
    ∃ k : CenterRange,
      k.start ≤ a ∧ a ≤ k.start+1*k.columns ∧ L ≤ 1.9+0.2*k.rows ∧
      boundSlope a = boundSlope k.start ∧
      retainedFraction a = retainedFraction k.start ∧
      outerGap a = outerGap k.start := by
  rcases lt_or_ge a 13 with h|h
  · have h' : a < 20 := by linarith only [h]
    have h₁ : L ≤ 4.78 := by simpa only [maxLength,if_pos h'.le] using hL.2
    refine ⟨.early,?_⟩
    norm_num [CenterRange.start,CenterRange.columns,CenterRange.rows,boundSlope,
      retainedFraction,outerGap,h,h']
    constructor <;> first | constructor <;> linarith only [ha.1,h,h₁] | linarith only [ha.1,h,h₁]
  rcases lt_or_ge a 20 with h'|h'
  · have h₁ : L ≤ 4.78 := by simpa only [maxLength,if_pos h'.le] using hL.2
    refine ⟨.middle,?_⟩
    norm_num [CenterRange.start,CenterRange.columns,CenterRange.rows,boundSlope,
      retainedFraction,outerGap,not_lt.mpr h,h']
    constructor <;> first | constructor <;> linarith only [h,h',h₁] | linarith only [h,h',h₁]
  have h₁ := hL.2.trans (limits a).2.1
  refine ⟨.late,?_⟩
  norm_num [CenterRange.start,CenterRange.columns,CenterRange.rows,boundSlope,
    retainedFraction,outerGap,not_lt.mpr h,not_lt.mpr h']
  constructor <;> first | constructor <;> linarith only [h',ha.2,h₁] | linarith only [h',ha.2,h₁]

theorem choose_box (ha : a ∈ Icc (10:ℝ) 41)
    (hL : L ∈ Icc (minLength a) (maxLength a)) :
    ∃ (k : CenterRange) (i j : ℕ), i < k.columns ∧ j < k.rows ∧ Box k i j a L := by
  obtain ⟨k,h₁,h₂,h₃,h₄,h₅,h₆⟩ := choose_range ha hL
  obtain ⟨i,hi,he⟩ := mesh_cover a k.start 1 k.columns (by cases k <;> decide) h₁ h₂
  obtain ⟨j,hj,hf⟩ := mesh_cover L 1.9 0.2 k.rows (by cases k <;> decide)
    ((limits a).1.trans hL.1) h₃
  exact ⟨k,i,j,hi,hj,by simpa only [one_mul,CenterRange.col] using he,hf,h₄,h₅,h₆⟩

theorem Box.cell {k : CenterRange} {i j : ℕ} (h : Box k i j a L) (hp : p.σ=5)
    (hq : q ∈ Icc (2.3:ℝ) 5.75) :
    Cell p a L q (k.col i+1) (rowLength j) (k.col i) (rowLength j+0.2) := by
  have hn : 0 ≤ rowLength j := by unfold rowLength; positivity
  exact ⟨hp,hn.trans h.size.1,hn,h.center.2,h.center.1,h.size.2,h.size.1,hq.1,hq.2⟩

theorem Box.panel_eq {k : CenterRange} {i j : ℕ} (h : Box k i j a L)
    (w W x m₁ m₂ V F D : ℝ) : panel a w W x m₁ m₂ V F D = panel k.start w W x m₁ m₂ V F D := by
  unfold panel
  rw [h.fraction,h.gap]

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableFiniteBands.lean
section

/-! The source comparisons need only be performed at these fixed
corner windows. The displacement arithmetic remains a one-variable
estimate on each row. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Trace Saving.Near
open Geo.OuterTrial.FineGate
set_option maxHeartbeats 12500000
set_option maxRecDepth 54000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {x y u v a b q ℓ r m L P D V s θ w W : ℝ}
variable {k : CenterRange} {i j : ℕ}

def cornerPoint (p : Parameters) (k : CenterRange) (i j : ℕ)
    (w W s θ x D m : ℝ) : Prop :=
  let s' := min s (boundSlope k.start)
  let A := k.col i+1
  let α := k.col i
  let l := rowLength j
  let β := l+0.2
  ∃ m₁ m₂ U t v d V F,
    0 ≤ m₁ ∧ 0 ≤ m₂ ∧ 0 ≤ t+m₁ ∧
    x ∈ Icc (-U) t ∧ v ∈ Icc 0 (s'*l) ∧ d ∈ Icc 0 (s'*l) ∧
    min w (window p A β 2.3 (negative s' θ W)) ≤ m₁ ∧
    min W (window p α l 5.75 (positive s' θ W)) ≤ m₂ ∧
    varianceEnvelope p A l α β s' θ W v ≤ V ∧
    Real.exp (V/2)*fluxEnvelope p A l α β s' θ W w t U m₁ m₂ d ≤ F ∧
    m < panel k.start w W x m₁ m₂ V F D

theorem corner_sound (h : Box k i j a L) (hp : p.σ=5) (hq : q ∈ Icc (2.3:ℝ) 5.75)
    (hs : 0 ≤ s) (hc : cornerPoint p k i j w W s θ x D m) :
    scalarPoint p a L q w W (min s (boundSlope a)) θ x D m := by
  rw [h.slope]
  have ht := mul_le_mul_of_nonneg_left h.size.1 (le_min hs (limits k.start).2.2.2.le)
  obtain ⟨m₁,m₂,U,t,v,d,V,F,h₁,h₂,hb,hx,hv,hd,hm₁,hm₂,hV,hF,hm⟩ := hc
  exact ⟨_,_,_,_,m₁,m₂,U,t,v,d,V,F,h.cell hp hq,h₁,h₂,hb,hx,
    ⟨hv.1,hv.2.trans ht⟩,⟨hd.1,hd.2.trans ht⟩,hm₁,hm₂,hV,hF,
    by rw [h.panel_eq];exact hm⟩

inductive OffsetSum (p : Parameters) (k : CenterRange) (i j : ℕ) : ℝ → ℝ → ℝ → Prop
  | one {x y m : ℝ} (xy : x < y)
      (estimate : ∀ z ∈ Icc x y, cornerPoint p k i j 0.46 0.90 0.093 0.20 z (4.65-z) m) :
      OffsetSum p k i j x y (m*(y-x))
  | add {x y z v w : ℝ} (left : OffsetSum p k i j x y v) (right : OffsetSum p k i j y z w) :
      OffsetSum p k i j x z (v+w)

theorem OffsetSum.sound (h : Box k i j a L) (hp : p.σ=5) (hq : q ∈ Icc (2.3:ℝ) 5.75)
    (hc : OffsetSum p k i j x y v) : scalarSum p a L q (a+x) (a+y) v := by
  induction hc with
  | @one x y m hxy hh =>
    rw [show y-x=(a+y)-(a+x) by ring]
    refine .one (by linarith only [hxy]) ?_
    intro z hz
    exact corner_sound h hp hq (by norm_num)
      (hh (z-a) ⟨by linarith only [hz.1],by linarith only [hz.2]⟩)
  | add _ _ ih jh => exact .add ih jh

def cornerRow (p : Parameters) (k : CenterRange) (i j : ℕ) (w W s θ m : ℝ) :=
  ∀ x ∈ Icc (-w) W, cornerPoint p k i j w W s θ x 4.2 m

theorem corner_row_sound (h : Box k i j a L) (hp : p.σ=5) (hq : q ∈ Icc (2.3:ℝ) 5.75)
    (hs : 0 ≤ s) (hc : cornerRow p k i j w W s θ m) : scalarRow p a L q w W s θ m :=
  fun _ hx => corner_sound h hp hq hs (hc _ hx)

structure CornerStages (p : Parameters) (k : CenterRange) (i j : ℕ) : Prop where
  start : ∃ v, OffsetSum p k i j 0 0.45 v ∧ 0.4934*0.45 ≤ v
  one : cornerRow p k i j 0.46 0.45 0.093 0.20 0.4830
  two : cornerRow p k i j 0.46 0.45 0.080 0.080 0.6157
  three : cornerRow p k i j 0.38 0.36 0.062 0.062 0.8090
  four : cornerRow p k i j 0.305 0.29 0.050 0.050 0.8916
  five : cornerRow p k i j 0.275 0.26 0.045 0.045 0.9139
  six : cornerRow p k i j 0.265 0.25 0.043 0.043 0.92068

def Tables (p : Parameters) :=
  ∀ k : CenterRange, ∀ i < k.columns, ∀ j < k.rows, CornerStages p k i j

theorem tables_sound (hp : p.σ=5) (hc : Tables p) : Arithmetic p := by
  intro a ha L hL q hq
  obtain ⟨k,i,j,hi,hj,h⟩ := choose_box ha hL
  have H := hc k i hi j hj
  refine ⟨?_,corner_row_sound h hp hq (by norm_num) H.one,
    corner_row_sound h hp hq (by norm_num) H.two,corner_row_sound h hp hq (by norm_num) H.three,
    corner_row_sound h hp hq (by norm_num) H.four,corner_row_sound h hp hq (by norm_num) H.five,
    corner_row_sound h hp hq (by norm_num) H.six⟩
  obtain ⟨v,hv,hv'⟩ := H.start
  exact ⟨v,by simpa only [add_zero] using hv.sound h hp hq,hv'⟩

theorem source_count : CenterRange.early.columns*CenterRange.early.rows+
    CenterRange.middle.columns*CenterRange.middle.rows+
    CenterRange.late.columns*CenterRange.late.rows = 591 := by decide

theorem later_from_tables {T : ℝ → ℝ} (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : Tables classical) : LaterOnly classical T :=
  later_from_arithmetic ht h (tables_sound rfl hc)

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
