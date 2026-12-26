/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14BridgeCoreMass

@[expose] public section

/-! ### V14BridgeCoreProbe -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference ClassicalBounds Central
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {a b A : ℝ} {T P : ℝ → ℝ}

def slope (T : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Ioo a b, DifferentiableAt ℝ T x ∧ |deriv T x| ≤ 0.042

theorem slope.diff (h : slope T a b) {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    |T x - T y| ≤ 0.042 * |x-y| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Ioo a b).norm_image_sub_le_of_norm_deriv_le (f:=T) (C:=0.042)
      (fun z hz => (h z hz).1) (fun z hz => by rw [Real.norm_eq_abs];exact (h z hz).2) hy hx

def cellError (T P : ℝ → ℝ) (a b : ℝ) :=
  ∫ x in Ioc a b, (T x-P x)^2 ∂classical.source

theorem cell_integrable (ht : T ∈ classical.canonical) (hp : Continuous P) :
    IntegrableOn (fun x => (T x-P x)^2) (Ioc a b) classical.source := by
  have hu := (signal_moment classical.source_moment.1 ht.1).1.integrableOn (s:=Ioc a b)
  have hv : IntegrableOn (fun x => P x ^ 2) (Ioc a b) classical.source :=
    (hp.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  apply ((hu.add hv).const_mul 2).mono' ((ht.1.sig.sub hp.measurable).pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Pi.add_apply]
  try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply]
  linarith only [sq_nonneg (T x+P x)]

theorem probe (ht : T ∈ classical.canonical) (hp : Continuous P)
    (hw : 0.2 < b-a) (hc : |(a+b)/2| ≤ 36.9)
    (he : cellError T P a b ≤ (3.65e-10:ℝ)^2) :
    ∃ y ∈ middle a b, |T y-P y| < 0.01 := by
  have sub : middle a b ⊆ Ioc a b := by
    intro x hx
    rcases hx with ⟨h,h'⟩
    exact ⟨by linarith, by linarith⟩
  by_contra! hn
  have hi := cell_integrable (a:=a) (b:=b) ht hp
  have h0 : IntegrableOn (fun _ => (0.01:ℝ)^2) (middle a b) classical.source :=
    (integrable_const _).integrableOn
  have h1 := setIntegral_mono_on h0 (hi.mono_set sub) (show MeasurableSet (middle a b) from measurableSet_Icc)
    (fun x hx => by simpa only [sq_abs] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.01) (hn x hx) 2)
  have h2 := integral_mono_measure (Measure.restrict_mono sub le_rfl)
    (Filter.Eventually.of_forall fun x => sq_nonneg _) hi
  rw [setIntegral_const,smul_eq_mul] at h1
  unfold cellError at he
  linarith only [h1,h2,he,mass_middle hc]

/-- No integration or tabulation of the polynomial on subintervals is
    needed once its envelope, the slope and the one cell norm are known. -/
theorem uniform_interior (ht : T ∈ classical.canonical) (hp : Continuous P)
    (hw : 0.2 < b-a) (hb : b-a ≤ 8.5) (hc : |(a+b)/2| ≤ 36.9)
    (hs : slope T a b) (he : cellError T P a b ≤ (3.65e-10:ℝ)^2)
    (hA : ∀ y ∈ middle a b, |P y-A| ≤ 0.168) :
    ∀ x ∈ Ioo a b, |T x-T ((a+b)/2)| ≤ 0.179 ∧ |T x-A| < 0.361 := by
  obtain ⟨y,hy,hy'⟩ := probe ht hp hw hc he
  have hm : (a+b)/2 ∈ Ioo a b := ⟨by linarith,by linarith⟩
  have hi : y ∈ Ioo a b := ⟨by linarith only [hy.1,hw],by linarith only [hy.2,hw]⟩
  intro x hx
  have hm' : |x-(a+b)/2| ≤ 4.25 := by
    rw [abs_le]; constructor <;> linarith only [hb,hx.1,hx.2]
  have hu : |x-y| ≤ 4.35 := by
    rw [abs_le];constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hb]
  constructor
  · exact (hs.diff hx hm).trans (by linarith only [hm'])
  · apply lt_of_le_of_lt (abs_sub_le _ (T y) _)
    linarith only [hs.diff hx hi,hu,hy',hA y hy,abs_sub_le (T y) (P y) A]

end Wits.Gaussian.V14.Inward.Reach
end
end

/-! ### V14BridgeCoreRatio -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference ClassicalBounds Central
set_option maxHeartbeats 3800000
set_option maxRecDepth 6000
variable {r m : ℝ}

theorem tail_indicator (r : ℝ) :
    Integrable ((Ici r).indicator (dens classical)) ∧
    (∫ x, (Ici r).indicator (dens classical) x) = classical.source.real (Ici r) := by
  have hi : Integrable ((Ici r).indicator (fun _ => (1:ℝ))) classical.source :=
    (integrable_const _).indicator measurableSet_Ici
  obtain ⟨hf,he⟩ := Gain.to_density (p := classical) hi
  have h : (fun x => dens classical x * (Ici r).indicator (fun _ => (1:ℝ)) x) =
      (Ici r).indicator (dens classical) := by
    funext x;by_cases hh : x ∈ Ici r <;> simp [hh]
  rw [h] at hf he
  rw [show (∫ x, (Ici r).indicator (fun _ => (1:ℝ)) x ∂classical.source)
    = classical.source.real (Ici r) by rw [integral_indicator measurableSet_Ici,
      setIntegral_const,smul_eq_mul,mul_one]] at he
  exact ⟨hf,he⟩

/-- Translating the right tail to the left gives a lower bound for the
    mass ratio without evaluating either extreme Gaussian probability. -/
theorem shift_ratio {c : ℝ} (h : c ≤ r) :
    (Real.exp ((r^2-c^2)/50)-1) * classical.source.real (Ici r) ≤
      classical.source.real (Ico c r) := by
  let B := Real.exp ((r^2-c^2)/50)
  have ht : B * classical.source.real (Ici r) ≤ classical.source.real (Ici c) := by
    rw [← (tail_indicator c).2,← (tail_indicator r).2,←integral_const_mul,
      ←integral_add_right_eq_self (fun x => B*(Ici r).indicator (dens classical) x) (r-c)]
    refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg
      (Real.exp_pos _).le (indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg ..) _))
      (tail_indicator c).1 ?_
    filter_upwards with x
    by_cases hx : c ≤ x
    · have hh : x + (r-c) ∈ Ici r := by rw [mem_Ici];linarith
      rw [indicator_of_mem hh,indicator_of_mem (show x ∈ Ici c from hx),
        density_identity,density_identity,show classical.σ = 5 by rfl,mul_left_comm,
        show B = Real.exp ((r^2-c^2)/50) by rfl,←Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx)]
    · have hh : x + (r-c) ∉ Ici r := by rw [mem_Ici];linarith
      rw [indicator_of_notMem hh,indicator_of_notMem (show x ∉ Ici c from hx),mul_zero]
  rw [←Set.Ico_union_Ici_eq_Ici h,measureReal_union (show Disjoint (Ico c r) (Ici r) from disjoint_left.mpr fun _ hx hy =>
    not_le.mpr hx.2 hy) measurableSet_Ici] at ht
  change (B-1)*_ ≤ _
  linarith only [ht]

def Ratio (r : ℝ) (n : ℕ) :=
  (n:ℝ)*classical.source.real (Ici r) ≤ classical.source.real (Ico 40.4 r)

theorem ratio_lo (hr : 48.5 ≤ r) : Ratio r 1750000 := by
  refine le_trans ?_ (shift_ratio (c:=40.4) (by linarith : (40.4:ℝ) ≤ r))
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  have h := (exp_window (z:=14.4018) 14 (x:=0.401) (y:=1)
    (by norm_num) le_rfl (by norm_num) (by norm_num)).1
  have e := h.trans (Real.exp_le_exp.mpr (show 14.4018 ≤ (r^2-40.4^2)/50 by
    linarith only [pow_le_pow_left₀ (by norm_num) hr 2]))
  have hb : (1750001:ℝ) ≤ lowExp 14 0.401 := by norm_num [lowExp]
  push_cast; linarith only [hb,e]

theorem ratio_hi (hr : 49.05 ≤ r) : Ratio r 5200000 := by
  refine le_trans ?_ (shift_ratio (c:=40.4) (by linarith : (40.4:ℝ) ≤ r))
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  have h := (exp_window (z:=15.47485) 15 (x:=0.474) (y:=1)
    (by norm_num) le_rfl (by norm_num) (by norm_num)).1
  have e := h.trans (Real.exp_le_exp.mpr (show 15.47485 ≤ (r^2-40.4^2)/50 by
    linarith only [pow_le_pow_left₀ (by norm_num) hr 2]))
  have hb : (5200001:ℝ) ≤ lowExp 15 0.474 := by norm_num [lowExp]
  push_cast; linarith only [hb,e]

end Wits.Gaussian.V14.Inward.Reach
end
end
