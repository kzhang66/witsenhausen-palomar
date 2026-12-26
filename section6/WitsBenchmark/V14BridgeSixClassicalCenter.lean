/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeSixStripMoments

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {u x y z : ℝ}

variable {Y : ℝ → ℝ} {D : Bool → Fin 6 → Set ℝ}
def mid := outsideᶜ
def aligned (T Y : ℝ → ℝ) := mid.indicator (fun x => I94 x - T (Y x))

/-- The hypotheses on the central branches. All probability
and moment estimates for the displacement itself follow from 'cover'. -/
structure Center (T Y : ℝ → ℝ) (D : Bool → Fin 6 → Set ℝ) : Prop where
  cover : Cover Y D
  close : rms classical.source (aligned T Y) ≤
    Real.sqrt 2.001*1.47e-9 + 0.04*Real.sqrt (∫ x, (x-Y x)^2 ∂classical.source)
  ranges : ∀ᵐ x ∂classical.source, x ∈ mid →
    |I94 x| ≤ 46 ∧ |T (Y x)| ≤ 46 ∧ (x ≠ Y x →
    |I94 x-T x| ≤ 10 ∧ |T x-T (Y x)| ≤ 10 ∧
    R (classical.fit T) (T x) ≤ 1.5^2 ∧ R (classical.fit T) (T (Y x)) ≤ 1.5^2)

theorem mid_meas : MeasurableSet mid := outside_meas.compl

theorem Center.delta (H : Center T Y D) (ht : T ∈ classical.canonical) :
    Bound classical.source (aligned T Y) 2.1e-9 := by
  have hm : Measurable (aligned T Y) :=
    (reference_meas.sub (ht.1.sig.comp H.cover.meas)).indicator mid_meas
  have hi : Integrable (fun x => aligned T Y x ^ 2) classical.source := by
    apply (integrable_const (92^2:ℝ)).mono' (hm.pow_const _).aestronglyMeasurable
    filter_upwards [H.ranges] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    by_cases h : x ∈ mid
    · rw [aligned,indicator_of_mem h]
      exact (abs_sub _ _).trans (by linarith only [(hx h).1,(hx h).2.1])
    rw [aligned,indicator_of_notMem h,abs_zero];norm_num
  have h0 := H.cover.budgets.2.2.2
  have h1 : Real.sqrt (∫ x, (x-Y x)^2 ∂classical.source) ≤ 4.6e-14 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [h0]⟩
  have h2 : Real.sqrt 2.001 ≤ 1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h3 := H.close
  unfold rms at h3
  exact ⟨hm,hi,(Real.sqrt_le_iff.mp (show Real.sqrt
    (∫ x, aligned T Y x ^ 2 ∂classical.source) ≤ 2.1e-9 by linarith only [h1,h2,h3])).2⟩

theorem Center.cost (H : Center T Y D) (ht : T ∈ classical.canonical) :
    classical.cost I94 (classical.fit T)-classical.optimum ≤
      4000*(2.1e-9)^2 + 0.8*1.67e-19 + 6e-19 := by
  let f := fun x => row (classical.k^2) (R (classical.fit T)) x (I94 x)
  let g := fun x => row (classical.k^2) (R (classical.fit T)) x (T x)
  let q := fun x => 4000*aligned T Y x^2+0.8*|x-Y x|
  have hf : Integrable f classical.source := row_int (feasible_cross ht) _
  have hg : Integrable g classical.source := row_int ht.1 _
  have hd := H.delta ht
  obtain ⟨_,hy,h1,_⟩ := H.cover.budgets
  have hq : Integrable q classical.source := (hd.int.const_mul 4000).add (hy.const_mul 0.8)
  have h2 : (∫ x, f x - g x ∂classical.source) ≤
      ∫ x, q x + outside.indicator f x ∂classical.source := by
    apply integral_mono_ae (hf.sub hg) (hq.add (hf.indicator outside_meas))
    filter_upwards [H.ranges] with x hx
    change f x - g x ≤ q x + outside.indicator f x
    by_cases h : x ∈ outside
    · rw [indicator_of_mem h]
      have hg0 : 0 ≤ g x := add_nonneg (mul_nonneg classical.Kpos.le (sq_nonneg _)) (R_nn _ _)
      have hq0 : 0 ≤ q x := by unfold q;positivity
      linarith only [hg0,hq0]
    have hm : x ∈ mid := h
    rw [indicator_of_notMem h,add_zero]
    unfold q aligned
    rw [indicator_of_mem hm]
    exact shifted ht (hx hm).1 (hx hm).2.1 (fun h' => ((hx hm).2.2 h').1)
  have he : (∫ x, f x - g x ∂classical.source) =
      classical.cost I94 (classical.fit T) - classical.optimum := by
    rw [integral_sub hf hg,← ht.2.1,Parameters.cost,J_row (feasible_cross ht),J_row ht.1]
  rw [he,integral_add hq (hf.indicator outside_meas),integral_indicator outside_meas] at h2
  apply h2.trans
  apply add_le_add _ (cross_tail ht).le
  unfold q
  rw [integral_add (hd.int.const_mul _) (hy.const_mul _),integral_const_mul,integral_const_mul]
  linarith only [h1,hd.sq]

theorem Center.observation (H : Center T Y D) (ht : T ∈ classical.canonical) :
    Bound Reference.law (obsDiff (classical.fit T)) 1.34e-7 ∧
    rms Reference.law (obsDiff (classical.fit T)) < 1.34e-7 := by
  have ha := feasible_cross ht
  have h0 := H.cost ht
  have hs : (∫ w, (obsDiff (classical.fit T) w)^2 ∂Reference.law) =
      classical.cost I94 (classical.fit T)-benchmark :=
    shared_projection classical.source_moment.1 ha _
  have he : (∫ w, (obsDiff (classical.fit T) w)^2 ∂Reference.law) < (1.34e-7)^2 := by
    linarith only [hs,h0,eq_6_4_left]
  have hm : Measurable (obsDiff (classical.fit T)) := by
    have hh := ha.recv
    have hd := (reference_feasible classical).recv
    have hi := ha.sig
    unfold obsDiff executed;fun_prop
  refine ⟨⟨hm,diffSq_int ha (reference_feasible classical),he.le⟩,?_⟩
  exact Real.sqrt_lt' (by norm_num) |>.mpr he

end Wits.Gaussian.V14.ClassicalBounds
