/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreProbe_M
public import WitsBenchmark.V14BridgeCoreExit
public import Wits.TracePosterior

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference Trace Parameters
set_option maxHeartbeats 3400000
set_option maxRecDepth 6000
variable {T h : ℝ → ℝ} {c u r v z w L t : ℝ} {m : ℕ}

/-- Any additional source mass to the left of the observed packet
    contributes with the favourable sign. -/
theorem packet (hs : Start T c u) (hb : Best T h) (e : Exit T h c u r v)
    {x : ℝ} (hx : x < r) :
    T x ≤ 45.16 ∧ (40.4 < x → 44.49 ≤ T x) := by
  have hc : c < r := by linarith only [hs.near.2,e.where_at.1]
  obtain ⟨y,hy,hyr⟩ := exists_between (max_lt hx hc)
  have hm := mono_choice (by norm_num : (0:ℝ)<0.04) hb.selected
  have hxy := hm ((le_max_left x c).trans hy.le)
  have hyt := e.before y ⟨lt_of_le_of_lt (le_max_right _ _) hy,hyr⟩
  refine ⟨by linarith only [hxy,hyt.2,hs.anchor.2],fun h' => ?_⟩
  exact hs.anchor.1.trans (e.before x ⟨by linarith only [hs.near.2,h'],hx⟩).1

theorem suffix (ht : v ≤ t) (hw : 0 ≤ w) (hg : 1 ≤ -z*w) :
    -w ≤ term v z w t := by
  have he := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (-(t-v)*z+(t-v)^2/2)) hw
  have hz : t-v+w ≤ w*Real.exp (-(t-v)*z+(t-v)^2/2) := by
    linarith only [he,mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr ht),
      mul_nonneg hw (sq_nonneg (t-v))]
  rw [term_exp,show -(v-t)*z-(v-t)^2/2 = -(-(t-v)*z+(t-v)^2/2) by ring,Real.exp_neg,
    ←div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith only [hz]

theorem packet_term (ht : 44.49 ≤ t) (ht' : t ≤ 45.16) (hv : 49.99 ≤ v)
    (hz : -3.5 ≤ z) (hL : v-44.49 ≤ L) (hw : w ≤ v-45.16) :
    (v-45.16-w)*Real.exp (-L*(L/2+z)) ≤ term v z w t := by
  rw [term_exp]
  refine mul_le_mul (by linarith only [ht']) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    (by linarith only [hw,ht'])
  have hp : 0 ≤ L-(v-t) := by linarith only [ht,hL]
  have hq : 0 ≤ L+(v-t)+2*z := by linarith only [hv,hL,ht',hz]
  linarith only [mul_nonneg hp hq]

theorem post_lower (hm : Measurable T) (hs : Start T c u)
    (hb : Best T (classical.fit T)) (e : Exit T (classical.fit T) c u r v)
    (hr : Ratio r m) (hz : -3.5 ≤ z) (hL : v-44.49 ≤ L)
    (hw : 0 ≤ w) (hg : 1 ≤ -z*w) (hw' : w ≤ v-45.16)
    (ho : w ≤ (v-45.16-w)*Real.exp (-L*(L/2+z))*m) :
    w ≤ v-classical.fit T (v+z) := by
  let H := (v-45.16-w)*Real.exp (-L*(L/2+z))
  have hp : 0 ≤ H := mul_nonneg (by linarith only [hw']) (Real.exp_pos _).le
  have hv : 49.99 ≤ v := by linarith only [hs.anchor.1,e.high]
  have ht := term_formula (μ:=classical.source) hm v z w
  have h₀ : ∀ᵐ x ∂classical.source, x ≠ (40.4:ℝ) := by simp [ae_iff]
  have h₁ : ∀ᵐ x ∂classical.source, x ≠ r := by simp [ae_iff]
  have h₂ : Integrable ((Ico 40.4 r).indicator (fun _ => H)) classical.source :=
    (integrable_const H).indicator measurableSet_Ico
  have h₃ : Integrable ((Ici r).indicator (fun _ => w)) classical.source :=
    (integrable_const w).indicator measurableSet_Ici
  have hi : 0 ≤ ∫ x, term v z w (T x) ∂classical.source := by
    refine le_trans ?_ (integral_mono_ae (h₂.sub h₃) ht.1 ?_)
    · rw [integral_sub' h₂ h₃,integral_indicator measurableSet_Ico,integral_indicator measurableSet_Ici,
        setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul]
      change w ≤ H*m at ho
      unfold Ratio at hr
      linarith only [mul_le_mul_of_nonneg_right ho
        (measureReal_nonneg (μ:=classical.source) (s:=Ici r)),mul_le_mul_of_nonneg_left hr hp]
    · filter_upwards [h₀,h₁] with x h₀' h₁'
      rw [Pi.sub_apply]
      rcases lt_or_gt_of_ne h₁' with hx|hx
      · rw [indicator_of_notMem (show x ∉ Ici r from not_le.mpr hx),sub_zero]
        have hh := packet hs hb e hx
        by_cases ha : x ∈ Ico 40.4 r
        · rw [indicator_of_mem ha]
          exact packet_term (hh.2 (lt_of_le_of_ne ha.1 h₀'.symm)) hh.1 hv hz hL hw'
        · rw [indicator_of_notMem ha,term_exp]
          exact mul_nonneg (by linarith only [hh.1,hw']) (Real.exp_pos _).le
      · rw [indicator_of_notMem (show x ∉ Ico 40.4 r from fun hx' => not_le_of_gt hx hx'.2.le),
          indicator_of_mem (show x ∈ Ici r from hx.le),zero_sub]
        exact suffix (e.after x hx) hw hg
  rw [ht.2] at hi
  letI : IsProbabilityMeasure (classical.source.map T) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have ha := nonneg_of_mul_nonneg_left ((le_div_iff₀ (Wpos z 0)).mp hi |>.trans'
    (by rw [zero_mul])) (Zpos (classical.source.map T) (v+z))
  change 0 ≤ v-w-classical.fit T (v+z) at ha
  linarith only [ha]

end Wits.Gaussian.V14.Inward.Reach
