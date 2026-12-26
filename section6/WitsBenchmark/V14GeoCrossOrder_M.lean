/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GeoAverage

@[expose] public section

/-! ### V14GeoCrossOrder -/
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

def excessPdf (p : Parameters) (r z : ℝ) := dens p (r+z)/tail p r
def crossAt (p : Parameters) (a b : ℝ) :=
  (log (hazard p b)-log (hazard p a))*25/(b-a)

theorem excess_log (hp : p.σ=5) (r z : ℝ) :
    log (excessPdf p r z) = log (hazard p r) - r*z/25-z^2/50 := by
  have hh : 0 < hazard p r := div_pos (gaussianPDFReal_pos _ _ _ p.Vpos) (tpos p r)
  rw [show excessPdf p r z = hazard p r*exp (-r*z/25-z^2/50) by
    unfold excessPdf hazard
    rw [shift_density hp]
    ring,Real.log_mul hh.ne' (exp_pos _).ne',Real.log_exp]
  ring

theorem post_cross (hp : p.σ=5) (hab : a < b) :
    excessPdf p b z ≤ excessPdf p a z ↔ crossAt p a b ≤ z := by
  have hh (r : ℝ) : 0 < excessPdf p r z :=
    div_pos (gaussianPDFReal_pos _ _ _ p.Vpos) (tpos p r)
  rw [← Real.log_le_log_iff (hh b) (hh a),excess_log hp,excess_log hp,crossAt,
    div_le_iff₀ (sub_pos.mpr hab)]
  constructor <;> intro h <;> linarith only [h]

theorem cond_center (p : Parameters) (r : ℝ) (f : ℝ → ℝ) (c : ℝ)
    (hi : Integrable (fun x => f (x-r)) p.source) :
    Integrable (fun z => (f z-c)*excessPdf p r z) ∧
    (∫ z in Ioi (0:ℝ), (f z-c)*excessPdf p r z) =
      (∫ x, f (x-r) ∂ProbabilityTheory.cond p.source (Ioi r)) - c := by
  have hv := source_integrable p (f:=fun x => f (x-r)-c) (hi.sub (integrable_const _))
  have hs := (((measurePreserving_add_left volume r).integrable_comp
    hv.aestronglyMeasurable).mpr hv).div_const (tail p r)
  constructor
  · simpa only [Function.comp_apply,Function.comp_def,add_sub_cancel_left,mul_div_assoc,excessPdf]
      using hs
  have he : (∫ z in Ioi (0:ℝ), (f z-c)*dens p (r+z)) =
      (∫ x in Ioi r, f (x-r)-c ∂p.source) := by
    symm
    rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,source,
      integral_gaussianReal_eq_integral_smul p.Vpos,← integral_add_left_eq_self _ r]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : 0 < z <;> simp [indicator,hz,dens,mul_comm]
  simp_rw [excessPdf,← mul_div_assoc]
  rw [integral_div,he,integral_sub hi.integrableOn (integrable_const _),setIntegral_const,
    smul_eq_mul,conditional_formula,sub_div,mul_comm (p.source.real _),
    show p.source.real (Ioi r) = tail p r from rfl,mul_div_cancel_right₀ _ (tpos p r).ne']

theorem cond_increase (hp : p.σ=5) (hab : a ≤ b) (hm : Monotone f)
    (ha : Integrable (fun x => f (x-a)) p.source) (hb : Integrable (fun x => f (x-b)) p.source) :
    (∫ x, f (x-b) ∂ProbabilityTheory.cond p.source (Ioi b)) ≤
      ∫ x, f (x-a) ∂ProbabilityTheory.cond p.source (Ioi a) := by
  rcases hab.eq_or_lt with rfl|hab
  · exact le_rfl
  obtain ⟨ia,ea⟩ := cond_center p a f (f (crossAt p a b)) ha
  obtain ⟨ib,eb⟩ := cond_center p b f (f (crossAt p a b)) hb
  have ht : (∫ z in Ioi (0:ℝ), (f z-f (crossAt p a b))*excessPdf p b z) ≤
      ∫ z in Ioi (0:ℝ), (f z-f (crossAt p a b))*excessPdf p a z := by
    apply integral_mono ib.integrableOn ia.integrableOn
    intro z
    rcases le_or_gt (crossAt p a b) z with h|h
    · exact mul_le_mul_of_nonneg_left ((post_cross hp hab).mpr h) (sub_nonneg.mpr (hm h))
    exact mul_le_mul_of_nonpos_left (le_of_not_ge (mt (post_cross hp hab).mp (not_le.mpr h)))
      (sub_nonpos.mpr (hm h.le))
  rw [ea,eb] at ht
  exact (sub_le_sub_iff_right _).mp ht

end Wits.Gaussian.V14.Geo
end
end

/-! ### V14GeoSourceTable -/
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

def costAt (p : Parameters) (T : ℝ → ℝ) (z : ℝ) :=
  row 0.04 (R (p.fit T)) z (T z)

theorem cost_interp (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    {q : ℕ → ℝ} (hq : ∀ i ≤ 80, q i ≤ costAt p T (sourceKnot r i)) :
    Interpolates (costAt p T) r q := by
  have ho := (Remote.canonical_policy ht).opt
  rw [hk] at ho
  have hl (i : ℕ) (hi : i ≤ 80) (v : ℝ) :
      q i ≤ row 0.04 (R (p.fit T)) (sourceKnot r i) v := (hq i hi).trans (ho _ v)
  intro i hi z hz
  let t := (z-sourceKnot r i)/0.1
  have h1 : t ∈ Icc (0:ℝ) 1 := by
    unfold t
    constructor
    · exact div_nonneg (sub_nonneg.mpr hz.1) (by norm_num)
    rw [div_le_one (by norm_num : (0:ℝ)<0.1)]
    linarith only [hz.2]
  have h2 : sourceKnot r (i+1)-sourceKnot r i ∈ Icc (0:ℝ) 0.1 := by
    rw [next_knot,add_sub_cancel_left]
    norm_num
  have h3 := row_interpolation h1 h2 (hl i hi.le) (hl (i+1) hi) (T z)
  have he : (1-t)*sourceKnot r i+t*sourceKnot r (i+1) = z := by
    rw [next_knot]
    unfold t
    ring
  rw [he] at h3
  exact h3

theorem source_table (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc a b) (hd : r ∈ Icc (0:ℝ) (11.4+4.2))
    {q : ℕ → ℝ} (hq : ∀ i ≤ 80, q i ∈ Icc (0:ℝ) (costAt p T (sourceKnot r i))) :
    lowerTable p a b q ≤
      ∫ z, row 0.04 (R (p.fit T)) z (T z) ∂ProbabilityTheory.cond p.source (Ioi r) :=
  lower_average hp (row_int ht.1 0.04)
    (fun _ => add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (R_nn _ _)) hr hd
    (fun _ hi => (hq _ hi).1) (cost_interp ht hk (fun _ hi => (hq _ hi).2))

end Wits.Gaussian.V14.Geo
end
end
