/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows40Shift

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Harm
open Parameters Local Local.Low TableBound Trace Packet Central Saving
open Saving.Hard.Price.Acc Saving.Hard.Price.Acc.Rows60Binary
set_option maxHeartbeats 35000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {V W d a x : ℝ}
variable {r lo hi u v : ℝ}
def rebateEnvelope (a d x : ℝ) :=
  0.08*(a+0.01)*x + 0.065*rightPiece (d+a-0.05) x

theorem rebatePoint (he : lo ≤ x) (hf : x ≤ hi) (hs : hi ≤ lo + 0.05) (hl : lo < hi)
    (hu : u ≤ bound a d lo) (hv : v ≤ bound a d hi) :
    Saving.chord lo hi u v x ≤ rebateEnvelope a d x := by
  have ht : rightPiece (d+a) hi ≤ rightPiece (d+a-0.05) x := by
    apply pow_le_pow_left₀ (le_max_right _ _) (max_le_max _ le_rfl)
    linarith only [he,hs]
  have h₀ : 0 ≤ rightPiece (d+a-0.05) x := sq_nonneg _
  have hd := (rightUp (d+a) hl.le).trans ht
  have h₁ : u ≤ 0.08*(a+0.01)*lo + 0.065*rightPiece (d+a-0.05) x := by
    unfold bound at hu;linarith only [hu,hd,h₀]
  have h₂ : v ≤ 0.08*(a+0.01)*hi + 0.065*rightPiece (d+a-0.05) x := by
    unfold bound at hv;linarith only [hv,ht,h₀]
  unfold Saving.chord rebateEnvelope
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (div_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hl.le)))
    (mul_le_mul_of_nonneg_left h₂ (div_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hl.le)))) ?_
  apply le_of_eq
  have hn := (sub_pos.mpr hl).ne'
  field_simp
  ring


theorem tailPoint (ha : 1.20 ≤ a) (hd : d+a ≤ 4) (hv : V ≤ 0.48) (hx : 16 ≤ x) :
    V+0.04*x^2 ≤ rebateEnvelope a d x := by
  have hh : x-4 ≤ max (x-(d+a-0.05)) 0 :=
    le_max_of_le_left (by linarith only [hd])
  have hp := pow_le_pow_left₀ (by linarith only [hx]) hh 2
  have hu := mul_le_mul_of_nonneg_right ha (by linarith only [hx] : 0 ≤ x)
  unfold rebateEnvelope rightPiece
  linarith only [hp,hu,hv,hx,sq_nonneg (x-16)]


private theorem id_int (p : Parameters) : Integrable (fun x : ℝ => x) p.source :=
  ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    p.source_moment.1).integrable (by norm_num)

private theorem whole (p : Parameters) (r a d : ℝ) :
    Integrable (fun x => rebateEnvelope a d (x-r)) p.source :=
  (((id_int p).sub (integrable_const r)).const_mul _).add
    ((right_integrable p r (d+a-0.05)).const_mul _)

theorem shifted_upper (hp : p.σ=5) (ha : 0 ≤ a) (ha' : a ≤ 8)
    (hv : V ≤ proxy d a+0.1664) (r : ℝ) (n : ℕ) :
    Saving.hats p r (savedCeil false V d (costs (proxy d a) (d-0.4))) n +
      (∫ x in Ioi (r+Saving.knot n), rebateEnvelope a (d-0.4) (x-r) ∂p.source) ≤
      ∫ x in Ioi r, rebateEnvelope a (d-0.4) (x-r) ∂p.source := by
  induction n with
  | zero => simp [Saving.hats,Saving.knot]
  | succ n ih =>
    have hl : Saving.knot n < Saving.knot (n+1) := by unfold Saving.knot;push_cast;linarith
    have hs : Saving.knot (n+1) ≤ Saving.knot n + 0.05 := by
      unfold Saving.knot;push_cast;linarith
    obtain ⟨hc,he⟩ := Saving.hat_integral hp r
      (savedCeil false V d (costs (proxy d a) (d-0.4)) n)
      (savedCeil false V d (costs (proxy d a) (d-0.4)) (n+1)) hl.le
    have hh := whole p r a (d-0.4)
    rw [Saving.split_tail hh (show r+Saving.knot n ≤ r+Saving.knot (n+1) by linarith only [hl])] at ih
    rw [Saving.hats,Finset.sum_range_succ,add_assoc,←he]
    refine le_trans (add_le_add le_rfl (add_le_add ?_ le_rfl)) ih
    apply setIntegral_mono_on hc.integrableOn hh.integrableOn measurableSet_Ioc
    intro x hx
    exact rebatePoint (by linarith only [hx.1]) (by linarith only [hx.2]) hs hl
      (harmonic_knot ha ha' hv _) (harmonic_knot ha ha' hv _)

theorem shifted_average (hp : p.σ=5) (ha : 1.20 ≤ a) (ha' : a ≤ 8) (hd : d-0.4+a ≤ 4)
    (hd' : 0.05 ≤ d-0.4+a) (hV : V ≤ 0.48) (hv : V ≤ proxy d a+0.1664)
    (r : ℝ) :
    Saving.Aupper p r V (savedCeil false V d (costs (proxy d a) (d-0.4))) ≤
      0.08*(a+0.01)*(Calc.rate p r-r) + 0.065*rightEffort p r (d-0.4+a-0.05) := by
  have hh := shifted_upper hp (by linarith only [ha] : 0 ≤ a) ha' hv r 320
  rw [show Saving.knot 320 = 16 by norm_num [Saving.knot]] at hh
  obtain ⟨hi,he⟩ := after_integral hp r V
  have hz : after p r V ≤ ∫ x in Ioi (r+16), rebateEnvelope a (d-0.4) (x-r) ∂p.source := by
    rw [←he]
    apply setIntegral_mono_on hi.integrableOn (whole p r a (d-0.4)).integrableOn measurableSet_Ioi
    intro x hx
    exact tailPoint ha hd hV (by linarith only [mem_Ioi.mp hx])
  unfold Saving.Aupper
  refine (div_le_div_of_nonneg_right ((add_le_add le_rfl hz).trans hh) (tpos p r).le).trans ?_
  have ht := trial_right hp r (sub_nonneg.mpr hd')
  rw [conditional_formula] at ht
  have ha₁ : Integrable (fun x => x-r) p.source := (id_int p).sub (integrable_const r)
  have ha₂ := right_integrable p r (d-0.4+a-0.05)
  unfold rebateEnvelope
  rw [integral_add (ha₁.const_mul _).integrableOn (ha₂.const_mul _).integrableOn,
    integral_const_mul,integral_const_mul,add_div,mul_div_assoc (0.08*(a+0.01):ℝ),mul_div_assoc (0.065:ℝ)]
  apply add_le_add _ (mul_le_mul_of_nonneg_left ht.le (by norm_num))
  rw [integral_sub (id_int p).integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul,revenue hp]
  have hn := (tpos p r).ne'
  unfold Calc.rate
  change 0.08*(a+0.01)*((25*dens p r-tail p r*r)/tail p r) ≤ _
  rw [sub_div,mul_div_cancel_left₀ _ hn]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Harm
