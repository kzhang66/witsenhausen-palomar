/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GainAverage
public import WitsBenchmark.V14EarlyKnot

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows60Second
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 5800000
set_option maxRecDepth 28000
set_option Elab.async false
variable {p : Parameters} {d a x V lo hi r u v : ℝ} {m n : ℕ}

/-- In pass two the short saving chords have a direct quadratic bound. -/
def early (x : ℝ) := 0.004*rightPiece 0 x+0.00008

theorem early_nonneg (x : ℝ) : 0 ≤ early x := by
  unfold early rightPiece
  positivity

theorem first_point {z : ℝ} (hz : 0 ≤ z) (he : z ≤ x+0.05)
    (hu : u ≤ 0.04*0.087*z^2) : u ≤ early x := by
  have hs := pow_le_pow_left₀ hz
    (show z ≤ max (x-0) 0+0.05 by linarith only [he,le_max_left (x-0) 0]) 2
  unfold early rightPiece
  linarith only [hs,hu,sq_nonneg (max (x-0) 0 - 87/260)]

theorem short_chord (he : lo ≤ x) (hf : x ≤ hi) (hs : hi ≤ lo+0.05)
    (hl : lo < hi) (hz : 0 ≤ lo)
    (hu : u ≤ 0.04*0.087*lo^2) (hv : v ≤ 0.04*0.087*hi^2) :
    Saving.chord lo hi u v x ≤ early x := by
  have h₁ := first_point hz (show lo ≤ x+0.05 by linarith only [he]) hu
  have h₂ := first_point (hz.trans hl.le) (show hi ≤ x+0.05 by linarith only [he,hs]) hv
  unfold Saving.chord
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (div_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hl.le)))
    (mul_le_mul_of_nonneg_left h₂ (div_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hl.le)))) ?_
  apply le_of_eq
  have hn := (sub_pos.mpr hl).ne'
  field_simp
  ring

theorem id_int (p : Parameters) : Integrable (fun x : ℝ => x) p.source :=
  ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    p.source_moment.1).integrable (by norm_num)

theorem whole (p : Parameters) (r a d : ℝ) :
    Integrable (fun x => envelope a d (x-r)) p.source :=
  (((id_int p).sub (integrable_const r)).const_mul _).add
    ((right_integrable p r (d+a-0.05)).const_mul _)

theorem early_int (p : Parameters) (r : ℝ) :
    Integrable (fun x => early (x-r)) p.source :=
  ((right_integrable p r 0).const_mul _).add (integrable_const _)

theorem rise (n : ℕ) : Saving.knot n < Saving.knot (n+1) := by
  unfold Saving.knot;push_cast;linarith

theorem span (n : ℕ) : Saving.knot (n+1) ≤ Saving.knot n + 0.05 := by
  unfold Saving.knot;push_cast;linarith

theorem short_upper (B : ℕ → ℤ) (V : ℝ) (hn : Saving.knot n ≤ d) :
    savedCeil true V d B n ≤ 0.04*0.087*(Saving.knot n)^2 := by
  unfold savedCeil
  dsimp only
  rw [if_pos (show true = true ∧ Saving.knot n ≤ d from ⟨rfl,hn⟩)]
  exact min_le_right _ _

theorem prefix_sum (hp : p.σ=5) (B : ℕ → ℤ) (V r : ℝ) (hn : Saving.knot n ≤ d) :
    Saving.hats p r (savedCeil true V d B) n +
      (∫ x in Ioi (r+Saving.knot n), early (x-r) ∂p.source) ≤
      ∫ x in Ioi r, early (x-r) ∂p.source := by
  induction n with
  | zero => simp [Saving.hats,Saving.knot]
  | succ n ih =>
    have hl := rise n
    have hn' := hl.le.trans hn
    have hi := ih hn'
    obtain ⟨hc,he⟩ := Saving.hat_integral hp r
      (savedCeil true V d B n)
      (savedCeil true V d B (n+1)) hl.le
    have hh := early_int p r
    rw [Saving.split_tail hh (show r+Saving.knot n ≤ r+Saving.knot (n+1) by linarith only [hl])] at hi
    rw [Saving.hats,Finset.sum_range_succ,add_assoc,←he]
    refine le_trans (add_le_add le_rfl (add_le_add ?_ le_rfl)) hi
    apply setIntegral_mono_on hc.integrableOn hh.integrableOn measurableSet_Ioc
    intro x hx
    exact short_chord (by linarith only [hx.1]) (by linarith only [hx.2]) (span n) hl
      (by unfold Saving.knot;positivity) (short_upper B V hn') (short_upper B V hn)

theorem suffix (hp : p.σ=5) (ha : 0 ≤ a) (ha' : a ≤ 8)
    (hv : V+0.000001 ≤ price d a) (r : ℝ) (hm : m ≤ n) :
    Saving.hats p r (savedCeil true V d (costs V d)) n +
      (∫ x in Ioi (r+Saving.knot n), envelope a d (x-r) ∂p.source) ≤
    Saving.hats p r (savedCeil true V d (costs V d)) m +
      ∫ x in Ioi (r+Saving.knot m), envelope a d (x-r) ∂p.source := by
  induction n,hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    have hl := rise n
    obtain ⟨hc,he⟩ := Saving.hat_integral hp r
      (savedCeil true V d (costs V d) n)
      (savedCeil true V d (costs V d) (n+1)) hl.le
    have hh := whole p r a d
    rw [Saving.split_tail hh (show r+Saving.knot n ≤ r+Saving.knot (n+1) by linarith only [hl])] at ih
    rw [Saving.hats,Finset.sum_range_succ,add_assoc,←he]
    refine le_trans (add_le_add le_rfl (add_le_add ?_ le_rfl)) ih
    apply setIntegral_mono_on hc.integrableOn hh.integrableOn measurableSet_Ioc
    intro x hx
    exact point (by linarith only [hx.1]) (by linarith only [hx.2]) (span n) hl
      (knot_bound true ha ha' hv _) (knot_bound true ha ha' hv _)

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows60Second

end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows60Second
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 6900000
set_option maxRecDepth 28000
set_option Elab.async false
variable {p : Parameters} {d a x V r u v : ℝ} {m n : ℕ}

theorem early_mean (hp : p.σ=5) (r : ℝ) :
    (∫ x in Ioi r, early (x-r) ∂p.source)/tail p r =
      0.004*rightEffort p r 0+0.00008 := by
  have ht := trial_right hp r (le_refl (0:ℝ))
  rw [conditional_formula] at ht
  unfold early
  rw [integral_add ((right_integrable p r 0).const_mul _).integrableOn (integrable_const _),
    integral_const_mul,add_div,mul_div_assoc,setIntegral_const,smul_eq_mul]
  change 0.004*((∫ x in Ioi r, rightPiece 0 (x-r) ∂p.source)/tail p r)+
      tail p r*0.00008/tail p r = _
  change (∫ x in Ioi r, rightPiece 0 (x-r) ∂p.source)/tail p r = rightEffort p r 0 at ht
  rw [mul_div_cancel_left₀ _ (tpos p r).ne',ht]

def late (p : Parameters) (r s : ℝ) :=
  (Calc.rate p s-r)*(tail p s/tail p r)

theorem moment (hp : p.σ=5) (r s : ℝ) :
    (∫ x in Ioi s, x-r ∂p.source)/tail p r = late p r s := by
  rw [integral_sub (id_int p).integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul,revenue hp]
  change (25*dens p s-tail p s*r)/tail p r = _
  unfold late Calc.rate
  have hs := tpos p s
  have hr := tpos p r
  field_simp


theorem late_mean (hp : p.σ=5) (hs : r ≤ u) (hd : 0.05 ≤ d+a) :
    (∫ x in Ioi u, envelope a d (x-r) ∂p.source)/tail p r ≤
      0.08*(a+0.01)*late p r u + 0.20*rightEffort p r (d+a-0.05) := by
  have ht := trial_right hp r (sub_nonneg.mpr hd)
  rw [conditional_formula] at ht
  change (∫ x in Ioi r, rightPiece (d+a-0.05) (x-r) ∂p.source)/tail p r =
    rightEffort p r (d+a-0.05) at ht
  have ha₁ : Integrable (fun x => x-r) p.source := (id_int p).sub (integrable_const r)
  have ha₂ := right_integrable p r (d+a-0.05)
  unfold envelope
  rw [integral_add (ha₁.const_mul _).integrableOn (ha₂.const_mul _).integrableOn,
    integral_const_mul,integral_const_mul,add_div,mul_div_assoc (0.08*(a+0.01):ℝ),
    mul_div_assoc (0.20:ℝ),moment hp]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ ht.le
  apply div_le_div_of_nonneg_right _ (tpos p r).le
  rw [Saving.split_tail ha₂ hs]
  exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

/-- On the early subinterval only a quadratic is paid. The linear term
starts at a selected knot in the second pass. -/
theorem average (hp : p.σ=5) (ha : 0 ≤ a) (ha' : a ≤ 8) (hd : d+a ≤ 8)
    (hd' : 0.05 ≤ d+a) (hV : V ≤ 1.60) (hv : V+0.000001 ≤ price d a)
    (r : ℝ) (hm : m ≤ 320) (he : Saving.knot m ≤ d) :
    Saving.Aupper p r V (savedCeil true V d (costs V d)) ≤
      (0.004*rightEffort p r 0+0.00008) +
      (0.08*(a+0.01)*late p r (r+Saving.knot m) + 0.20*rightEffort p r (d+a-0.05)) := by
  have hh := suffix hp ha ha' hv r hm
  rw [show Saving.knot 320 = 16 by norm_num [Saving.knot]] at hh
  obtain ⟨hi,he'⟩ := after_integral hp r V
  have hz : after p r V ≤ ∫ x in Ioi (r+16), envelope a d (x-r) ∂p.source := by
    rw [←he']
    apply setIntegral_mono_on hi.integrableOn (whole p r a d).integrableOn measurableSet_Ioi
    intro x hx
    exact tail_point ha hd hV (by linarith only [mem_Ioi.mp hx])
  have hp₁ := prefix_sum hp (costs V d) V r he
  have hp₂ : Saving.hats p r (savedCeil true V d (costs V d)) m ≤
      ∫ x in Ioi r, early (x-r) ∂p.source :=
    (le_add_of_nonneg_right (integral_nonneg fun _ => early_nonneg _)).trans hp₁
  have hp₃ := ((add_le_add le_rfl hz).trans hh).trans (add_le_add hp₂ le_rfl)
  unfold Saving.Aupper
  apply (div_le_div_of_nonneg_right hp₃ (tpos p r).le).trans
  rw [add_div,early_mean hp]
  exact add_le_add le_rfl (late_mean hp (le_add_of_nonneg_right (by unfold Saving.knot;positivity)) hd')

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows60Second

end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Early.Rows60Extras
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 6900000
set_option maxRecDepth 27000
set_option Elab.async false
variable {p : Parameters} {n m d k : ℕ} {b : Band} {x y lo hi u v : ℝ}

def envelope (b : Band) (x : ℝ) :=
  0.0008*x+quad b*rightPiece 0 x+(slack b+0.000025)+0.10*rightPiece 8 x

theorem whole (p : Parameters) (b : Band) (r : ℝ) :
    Integrable (fun x => envelope b (x-r)) p.source :=
  (((((Rows60Second.id_int p).sub (integrable_const r)).const_mul _).add
    ((right_integrable p r 0).const_mul _)).add (integrable_const _)).add
    ((right_integrable p r 8).const_mul _)

theorem chord_quad (hl : lo < hi) (a c t : ℝ) :
    Saving.chord lo hi (a*lo+c*lo^2+t) (a*hi+c*hi^2+t) x =
      a*x+c*(x^2+(x-lo)*(hi-x))+t := by
  unfold Saving.chord
  have hn := (sub_pos.mpr hl).ne'
  field_simp
  ring

theorem point (hb : Paid b) (he : lo ≤ x) (hf : x ≤ hi)
    (hs : hi ≤ lo+0.05) (hl : lo < hi) (hx : 0 ≤ x)
    (hu : u ≤ top b lo) (hv : v ≤ top b hi) :
    Saving.chord lo hi u v x ≤ envelope b x := by
  have ht : rightPiece 8.05 hi ≤ rightPiece 8 x := by
    apply pow_le_pow_left₀ (le_max_right _ _) (max_le_max _ le_rfl)
    linarith only [he,hs]
  have hd := (rightUp 8.05 hl.le).trans ht
  have hz : 0 ≤ rightPiece 8 x := sq_nonneg _
  let t := slack b+0.10*rightPiece 8 x
  have h₁ : u ≤ 0.0008*lo+quad b*lo^2+t := by
    unfold top at hu;unfold t;linarith only [hu,hd,hz]
  have h₂ : v ≤ 0.0008*hi+quad b*hi^2+t := by
    unfold top at hv;unfold t;linarith only [hv,ht,hz]
  have h₃ : Saving.chord lo hi u v x ≤
      Saving.chord lo hi (0.0008*lo+quad b*lo^2+t) (0.0008*hi+quad b*hi^2+t) x :=
    add_le_add
     (mul_le_mul_of_nonneg_left h₁ (div_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hl.le)))
     (mul_le_mul_of_nonneg_left h₂ (div_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hl.le)))
  rw [chord_quad hl] at h₃
  have h₄ : (x-lo)*(hi-x) ≤ 0.000625 := by
    linarith only [sq_nonneg (x-lo-0.025),mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hs)]
  have hq : quad b ≤ 0.04 := by
    have hw := Nat.cast_le (α:=ℝ) |>.mpr hb.2.2.1
    push_cast at hw
    unfold quad
    linarith only [hw]
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ quad b by unfold quad;positivity)
  rw [envelope,show rightPiece 0 x=x^2 by rw [rightPiece,sub_zero,max_eq_left hx]]
  unfold t at h₃
  linarith only [h₅,hq,h₃]

theorem sum_upper (hp : p.σ=5) (hb : Paid b) (hd : b.L ≤ d) (hd' : 2 ≤ d) (hk : k < b.K)
    (next : Bool) (r : ℝ) (n : ℕ) :
    Saving.hats p r (savedCeil next (((k:ℝ)+1)/100) ((d:ℝ)/40) (costs b)) n +
      (∫ x in Ioi (r+Saving.knot n), envelope b (x-r) ∂p.source) ≤
      ∫ x in Ioi r, envelope b (x-r) ∂p.source := by
  induction n with
  | zero => simp [Saving.hats,Saving.knot]
  | succ n ih =>
    have hl := Rows60Second.rise n
    obtain ⟨hc,he⟩ := Saving.hat_integral hp r
      (savedCeil next (((k:ℝ)+1)/100) ((d:ℝ)/40) (costs b) n)
      (savedCeil next (((k:ℝ)+1)/100) ((d:ℝ)/40) (costs b) (n+1)) hl.le
    have hh := whole p b r
    rw [Saving.split_tail hh (show r+Saving.knot n ≤ r+Saving.knot (n+1) by linarith only [hl])] at ih
    rw [Saving.hats,Finset.sum_range_succ,add_assoc,←he]
    refine le_trans (add_le_add le_rfl (add_le_add ?_ le_rfl)) ih
    apply setIntegral_mono_on hc.integrableOn hh.integrableOn measurableSet_Ioc
    intro x hx
    have hz : 0 ≤ Saving.knot n := by unfold Saving.knot;positivity
    exact point hb (by linarith only [hx.1]) (by linarith only [hx.2])
      (Rows60Second.span n) hl (by linarith only [hx.1,hz])
      (knot_bound hb hd hd' hk next _) (knot_bound hb hd hd' hk next _)

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Early.Rows60Extras

end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Early.Rows60Extras
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 7200000
set_option maxRecDepth 25000
set_option Elab.async false
variable {p : Parameters} {d k : ℕ} {b : Band} {x V : ℝ}

theorem tail_point (hq : 2000 ≤ b.Q) (hv : V ≤ 0.35) (hx : 16 ≤ x) :
    V+0.04*x^2 ≤ envelope b x := by
  have hl : 0.02 ≤ quad b := by
    have hp := Nat.cast_le (α:=ℝ) |>.mpr hq
    push_cast at hp
    unfold quad
    linarith only [hp]
  have hw := pow_le_pow_left₀ (by norm_num) hx 2
  have hh : x/2 ≤ max (x-8) 0 := le_max_of_le_left (by linarith only [hx])
  have hp := pow_le_pow_left₀ (by linarith only [hx]) hh 2
  rw [envelope,show rightPiece 0 x=x^2 by rw [rightPiece,sub_zero,max_eq_left (by linarith only [hx])]]
  unfold rightPiece
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg x),hp,hw,hv,hx,
    show 0 ≤ slack b by unfold slack;positivity]

theorem mean (hp : p.σ=5) (b : Band) (r : ℝ) :
    (∫ x in Ioi r, envelope b (x-r) ∂p.source)/tail p r =
      0.0008*(Calc.rate p r-r)+quad b*rightEffort p r 0+(slack b+0.000025)+
        0.10*rightEffort p r 8 := by
  have he := trial_right hp r (le_refl (0:ℝ))
  have ht := trial_right hp r (by norm_num : (0:ℝ) ≤ 8)
  rw [conditional_formula] at ht he
  change (∫ x in Ioi r, rightPiece 0 (x-r) ∂p.source)/tail p r = rightEffort p r 0 at he
  change (∫ x in Ioi r, rightPiece 8 (x-r) ∂p.source)/tail p r = rightEffort p r 8 at ht
  have ha : Integrable (fun x => 0.0008*(x-r)) p.source :=
    ((Rows60Second.id_int p).sub (integrable_const r)).const_mul _
  have hb := (right_integrable p r 0).const_mul (quad b)
  have hc := integrable_const (μ:=p.source) (slack b+0.000025)
  have hd := (right_integrable p r 8).const_mul (0.10:ℝ)
  have hab : Integrable (fun x => 0.0008*(x-r)+quad b*rightPiece 0 (x-r)) p.source :=
    ha.add hb
  have habc : Integrable (fun x => 0.0008*(x-r)+quad b*rightPiece 0 (x-r)+(slack b+0.000025)) p.source :=
    hab.add hc
  unfold envelope
  rw [integral_add habc.integrableOn hd.integrableOn,
    integral_add hab.integrableOn hc.integrableOn,
    integral_add ha.integrableOn hb.integrableOn,integral_const_mul,integral_const_mul,
    integral_const_mul,setIntegral_const,smul_eq_mul,add_div,add_div,add_div,
    mul_div_assoc (0.0008:ℝ),mul_div_assoc (quad b),mul_div_assoc (0.10:ℝ),he,ht,
    Rows60Second.moment hp,Rows60Second.late,div_self (tpos p r).ne',mul_one]
  change 0.0008*(Calc.rate p r-r)+quad b*rightEffort p r 0+tail p r*(slack b+0.000025)/tail p r+
        0.10*rightEffort p r 8 = _
  rw [mul_div_cancel_left₀ _ (tpos p r).ne']

theorem average (hp : p.σ=5) (hb : Paid b) (hq : 2000 ≤ b.Q) (hd : b.L ≤ d)
    (hd' : 2 ≤ d) (hk : k < b.K) (next : Bool) (r : ℝ) :
    Saving.Aupper p r (((k:ℝ)+1)/100) (savedCeil next (((k:ℝ)+1)/100) ((d:ℝ)/40) (costs b)) ≤
      0.0008*(Calc.rate p r-r)+quad b*rightEffort p r 0+(slack b+0.000025)+
        0.10*rightEffort p r 8 := by
  have hh := sum_upper hp hb hd hd' hk next r 320
  rw [show Saving.knot 320 = 16 by norm_num [Saving.knot]] at hh
  have hv : ((k:ℝ)+1)/100 ≤ 0.35 := by
    have ht : (k:ℝ) ≤ 34 := by exact_mod_cast (show k ≤ 34 from by have := hb.1;omega)
    linarith only [ht]
  obtain ⟨hi,he⟩ := after_integral hp r (((k:ℝ)+1)/100)
  have hz : after p r (((k:ℝ)+1)/100) ≤ ∫ x in Ioi (r+16), envelope b (x-r) ∂p.source := by
    rw [←he]
    apply setIntegral_mono_on hi.integrableOn (whole p b r).integrableOn measurableSet_Ioi
    intro x hx
    exact tail_point hq hv (by linarith only [mem_Ioi.mp hx])
  unfold Saving.Aupper
  exact (div_le_div_of_nonneg_right ((add_le_add le_rfl hz).trans hh) (tpos p r).le).trans
    (mean hp b r).le

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Early.Rows60Extras

end
