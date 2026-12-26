/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP45Trace_M
public import WitsBenchmark.V14SavingOuterCharge

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {d a x V lo hi r u v : ℝ} {i j : ℕ} {next : Bool}

/-- A single integrable envelope for all interpolating chords and the
unbounded tail. The shift 0.05 pays for either endpoint of a chord. -/
def envelope (a d x : ℝ) :=
  0.08*(a+0.01)*x + 0.20*rightPiece (d+a-0.05) x

theorem point (he : lo ≤ x) (hf : x ≤ hi) (hs : hi ≤ lo + 0.05) (hl : lo < hi)
    (hu : u ≤ bound a d lo) (hv : v ≤ bound a d hi) :
    Saving.chord lo hi u v x ≤ envelope a d x := by
  have ht : rightPiece (d+a) hi ≤ rightPiece (d+a-0.05) x := by
    apply pow_le_pow_left₀ (le_max_right _ _) (max_le_max _ le_rfl)
    linarith only [he,hs]
  have h₀ : 0 ≤ rightPiece (d+a-0.05) x := sq_nonneg _
  have hd := (rightUp (d+a) hl.le).trans ht
  have h₁ : u ≤ 0.08*(a+0.01)*lo + 0.20*rightPiece (d+a-0.05) x := by
    unfold bound at hu;linarith only [hu,hd,h₀]
  have h₂ : v ≤ 0.08*(a+0.01)*hi + 0.20*rightPiece (d+a-0.05) x := by
    unfold bound at hv;linarith only [hv,ht,h₀]
  unfold Saving.chord envelope
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (div_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hl.le)))
    (mul_le_mul_of_nonneg_left h₂ (div_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hl.le)))) ?_
  apply le_of_eq
  have hn := (sub_pos.mpr hl).ne'
  field_simp
  ring

theorem tail_point (ha : 0 ≤ a) (hd : d+a ≤ 8) (hv : V ≤ 1.60) (hx : 16 ≤ x) :
    V+0.04*x^2 ≤ envelope a d x := by
  have hh : x/2 ≤ max (x-(d+a-0.05)) 0 := le_max_of_le_left (by linarith only [hd,hx])
  have hp := pow_le_pow_left₀ (by linarith only [hx]) hh 2
  have hq := pow_le_pow_left₀ (by norm_num) hx 2
  have hn := mul_nonneg (show 0 ≤ a+0.01 by positivity) (show 0 ≤ x by linarith only [hx])
  unfold envelope rightPiece
  linarith only [hp,hq,hn,hv]

private theorem id_int (p : Parameters) : Integrable (fun x : ℝ => x) p.source :=
  ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    p.source_moment.1).integrable (by norm_num)

private theorem whole (p : Parameters) (r a d : ℝ) :
    Integrable (fun x => envelope a d (x-r)) p.source :=
  (((id_int p).sub (integrable_const r)).const_mul _).add
    ((right_integrable p r (d+a-0.05)).const_mul _)

theorem sum_upper (hp : p.σ=5) (ha : 0 ≤ a) (ha' : a ≤ 8)
    (hv : V+0.000001 ≤ price d a) (next : Bool) (r : ℝ) (n : ℕ) :
    Saving.hats p r (savedCeil next V d (costs V d)) n +
      (∫ x in Ioi (r+Saving.knot n), envelope a d (x-r) ∂p.source) ≤
      ∫ x in Ioi r, envelope a d (x-r) ∂p.source := by
  induction n with
  | zero => simp [Saving.hats,Saving.knot]
  | succ n ih =>
    have hl : Saving.knot n < Saving.knot (n+1) := by unfold Saving.knot;push_cast;linarith
    have hs : Saving.knot (n+1) ≤ Saving.knot n + 0.05 := by
      unfold Saving.knot;push_cast;linarith
    obtain ⟨hc,he⟩ := Saving.hat_integral hp r
      (savedCeil next V d (costs V d) n)
      (savedCeil next V d (costs V d) (n+1)) hl.le
    have hh := whole p r a d
    rw [Saving.split_tail hh (show r+Saving.knot n ≤ r+Saving.knot (n+1) by linarith only [hl])] at ih
    rw [Saving.hats,Finset.sum_range_succ,add_assoc,←he]
    refine le_trans (add_le_add le_rfl (add_le_add ?_ le_rfl)) ih
    apply setIntegral_mono_on hc.integrableOn hh.integrableOn measurableSet_Ioc
    intro x hx
    exact point (by linarith only [hx.1]) (by linarith only [hx.2]) hs hl
      (knot_bound next ha ha' hv _) (knot_bound next ha ha' hv _)

theorem average (hp : p.σ=5) (ha : 0 ≤ a) (ha' : a ≤ 8) (hd : d+a ≤ 8)
    (hd' : 0.05 ≤ d+a) (hV : V ≤ 1.60) (hv : V+0.000001 ≤ price d a)
    (next : Bool) (r : ℝ) :
    Saving.Aupper p r V (savedCeil next V d (costs V d)) ≤
      0.08*(a+0.01)*(Calc.rate p r-r) + 0.20*rightEffort p r (d+a-0.05) := by
  have hh := sum_upper hp ha ha' hv next r 320
  rw [show Saving.knot 320 = 16 by norm_num [Saving.knot]] at hh
  obtain ⟨hi,he⟩ := after_integral hp r V
  have hz : after p r V ≤ ∫ x in Ioi (r+16), envelope a d (x-r) ∂p.source := by
    rw [←he]
    apply setIntegral_mono_on hi.integrableOn (whole p r a d).integrableOn measurableSet_Ioi
    intro x hx
    exact tail_point ha hd hV (by linarith only [mem_Ioi.mp hx])
  unfold Saving.Aupper
  refine (div_le_div_of_nonneg_right ((add_le_add le_rfl hz).trans hh) (tpos p r).le).trans ?_
  have ht := trial_right hp r (sub_nonneg.mpr hd')
  rw [conditional_formula] at ht
  have ha₁ : Integrable (fun x => x-r) p.source := (id_int p).sub (integrable_const r)
  have ha₂ := right_integrable p r (d+a-0.05)
  unfold envelope
  rw [integral_add (ha₁.const_mul _).integrableOn (ha₂.const_mul _).integrableOn,
    integral_const_mul,integral_const_mul,add_div,mul_div_assoc (0.08*(a+0.01):ℝ),mul_div_assoc (0.20:ℝ)]
  apply add_le_add _ (mul_le_mul_of_nonneg_left ht.le (by norm_num))
  rw [integral_sub (id_int p).integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul,revenue hp]
  have hn := (tpos p r).ne'
  unfold Calc.rate
  change 0.08*(a+0.01)*((25*dens p r-tail p r*r)/tail p r) ≤ _
  rw [sub_div,mul_div_cancel_left₀ _ hn]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain
