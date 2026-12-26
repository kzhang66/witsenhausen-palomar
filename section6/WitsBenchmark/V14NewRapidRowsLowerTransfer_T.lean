/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14NewRapidRowsLowerDebit_T
public import WitsBenchmark.BP_V14NewRapidRows60Pack5_M

@[expose] public section

/- Transfer -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 25000000
set_option maxRecDepth 55000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

set_option Elab.async false

theorem right_charge_two (hm : Antitone f) (hf : ∀ z, 0 < f z) (hg : 3.5 ≤ g)
    (ht : 0.025 ≤ t) (ht' : t ≤ 2) (hl : 1/16 < l) (hz : 5 ≤ z)
    (hb : f 5 ≤ 10.4*3.01*exp (-3.5*5.8)) : charge f g l t z < 0.01*t := by
  have h := (hm hz).trans (hb.trans exp_twenty.le)
  have h₁ : t^2/g ≤ t := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h₂ : max (1/l-1/ratio t z) 0 ≤ 16 := by
    have h₃ : 0 < ratio t z := Real.exp_pos _
    exact max_le ((sub_le_self _ (by positivity)).trans
      ((div_le_iff₀ (by linarith : 0 < l)).mpr (by linarith))) (by norm_num)
  apply lt_of_le_of_lt (bill_linear _ _ _ _ _)
  unfold linearBill
  have h₄ := mul_le_mul_of_nonneg_left h₁ (hf z).le
  have h₅ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (f z))
  have h₆ := pow_le_pow_left₀ (hf z).le h 2
  linarith only [ht,h₄,h₅,h₆,mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ t)]

theorem W_tail_two (hm : Antitone f) (hf : ∀ z, 0 < f z) (hg : 3.5 ≤ g)
    (ht : 0.025 ≤ t) (ht' : t ≤ 2) (hl : 1/16 < l)
    (h₀ : exp (-2.74*t) < l) (hl₁ : l ≤ 1)
    (hb : f 5 ≤ 10.4*3.01*exp (-3.5*5.8)) :
    (∫ z, φ 0 z * charge f g l t z) <
    (∫ z in Ioc (-5:ℝ) 5, φ 0 z * charge f g l t z) + 1/10^6*t := by
  have ht₀ : 0 < t := by linarith
  have hi := charge_int hf hm ht₀ (by linarith : 0 < l) (by linarith : 0 < g)
  have h₁ := side_integral measurableSet_Iic hi (fun z hz => (left_charge ht₀ h₀ hl₁ hz f g).le)
    (by positivity) tail_prob.2
  have h₂ := side_integral measurableSet_Ioi hi
    (fun z hz => (right_charge_two hm hf hg ht ht' hl (mem_Ioi.mp hz).le hb).le)
    (by positivity) tail_prob.1
  have hd : Disjoint (Iic (-5:ℝ)) (Ioi 5) := disjoint_left.mpr
    (fun _ h g => not_lt_of_ge ((mem_Iic.mp h).trans (by norm_num)) (mem_Ioi.mp g))
  rw [← integral_add_compl (show MeasurableSet (Ioc (-5:ℝ) 5) from measurableSet_Ioc) hi,
    compl_Ioc,setIntegral_union hd measurableSet_Ioi hi.integrableOn hi.integrableOn]
  linarith only [h₁,h₂,ht₀]

theorem sum_payment_two (hm : Antitone f) (hf : ∀ z, 0 < f z) (hg : 3.5 ≤ g)
    (ht : 0.025 ≤ t) (ht' : t ≤ 2) (hl : 1/16 < l)
    (h₀ : exp (-2.74*t) < l) (hl₁ : l ≤ 1)
    (hb : f 5 ≤ 10.4*3.01*exp (-3.5*5.8)) (P U : ℕ → ℝ)
    (hP : ∀ i < 2000, ∀ z ∈ Ioc (node i) (node (i+1)), φ 0 z ≤ P i)
    (hU : ∀ i < 2000, f (node i) ≤ U i) :
    (∫ z, φ 0 z * charge f g l t z) < Wsum g l t P U + 1/10^6*t := by
  have ht₀ : 0 < t := by linarith
  have hg₀ : 0 < g := by linarith
  have hl₀ : 0 < l := by linarith
  apply lt_of_lt_of_le (W_tail_two hm hf hg ht ht' hl h₀ hl₁ hb)
  refine add_le_add ?_ le_rfl
  have hi := charge_int hf hm ht₀ hl₀ hg₀
  have hh : ∀ i < 2000, IntervalIntegrable (fun z => φ 0 z * charge f g l t z)
      volume (node i) (node (i+1)) := fun _ _ => hi.intervalIntegrable
  have he := intervalIntegral.sum_integral_adjacent_intervals hh
  rw [show node 0 = -5 by norm_num [node],show node 2000 = 5 by norm_num [node],
    intervalIntegral.integral_of_le (by norm_num)] at he
  rw [← he,Wsum]
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.mem_range.mp hi
  simpa only [(span i).2] using interval_payment hf hm ht₀ hg₀ hl₀ (span i).1 (hP i h) (hU i h)

theorem must_propagate_two (hT : Trace.pair p T) (ho : Wits.Opt (p.k^2) (R (p.fit T)) r u)
    (hg : 3.5 ≤ g) (hg' : g ≤ 10.4) (hgap : g ≤ u-leftSignal T r) (hv : R (p.fit T) u ≤ V)
    (ht : 0 < t) (ht' : t ≤ 2) (hl₁ : l ≤ 1) (h : WCell g V l t 1999 w) :
    Trace.U p.source (Iic r) T u 5 ≤ 10.4*3.01*exp (-3.5*5.8) := by
  rcases h with ⟨hb,_⟩|⟨j,k,hj,_,_⟩
  · rw [show node (1999+1) = 5 by norm_num [node],ratio] at hb
    have he := Real.one_le_exp_iff.mpr (show 0 ≤ t*5-t^2/2 by nlinarith)
    exact False.elim ((not_lt.mpr (hl₁.trans he)) hb)
  obtain ⟨ha,ha'⟩ := weight_domain j
  have hz := (z_bounds k).1.2
  have hh := propagate_right hT ho (by linarith) hgap j k hv hj
    (by linarith only [hz] : zTrial k ≤ 5)
  exact last_trial (f:=Trace.U p.source (Iic r) T u) hg hg' ha ha'.le hz hh.le

open Central

theorem rounded_gain_two (hT : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (ho : Wits.Opt (p.k^2) (R (p.fit T)) r u)
    (hgap : g ≤ u-leftSignal T r) (hg : 3.5 ≤ g)
    (ha : a ≤ r) (hb : r ≤ b) (hd : 0 ≤ u-r) (hD : u-r ≤ D) (hD' : D ≤ 32)
    (hv : v ≤ R (p.fit T) u) (hV : R (p.fit T) u ≤ V)
    (ht : 0.025 ≤ t) (ht' : t ≤ 2) (hl : 1/16 < l)
    (h₀ : exp (-2.74*t) < l) (hl₁ : l ≤ 1)
    (h₅ : Trace.U p.source (Iic r) T u 5 ≤ 10.4*3.01*exp (-3.5*5.8))
    (B P U : ℕ → ℝ)
    (hP : ∀ i < 2000, ∀ z ∈ Ioc (node i) (node (i+1)), φ 0 z ≤ P i)
    (hU : ∀ i < 2000, Trace.U p.source (Iic r) T u (node i) ≤ U i)
    (hB : ∀ i ≤ 320, A (R (p.fit T)) T r u (knot i) ≤ B i) :
    gainCell p a b v V D t g l B P U ≤ 0 := by
  have hx := pair hT
  have ht₀ : 0 < t := by linarith
  have hl₀ : 0 < l := by linarith
  have hg₀ : 0 < g := by linarith
  have h₁ := gain_necessary hx hk hgap ho ht₀ hl₀ hg₀
  obtain ⟨hpos,hanti⟩ := U_anti (p:=p) hx.1.sig (switch_order hx ho hgap).1 hg₀
  have h₂ := sum_payment_two hanti hpos hg ht ht' hl h₀ hl₁ h₅ P U hP hU
  have h₃ := lower_mean hp hb
  have hq := (Remote.canonical_policy hT).opt
  rw [hk] at hq ho
  have hm : Measurable (R (p.fit T)) := (actual hT).diff.continuous.measurable
  have h₄ := saved hp (R_nn _) hm hx.1.sig hq ho ha hd (hD.trans hD') hV B hB
  exact (endpoints hl₁ ht₀.le hv hD h₃ h₂.le h₄).trans h₁

theorem finite_gain_two (hT : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (ho : Wits.Opt (p.k^2) (R (p.fit T)) r u)
    (hgap : g ≤ u-leftSignal T r) (hg : 3.5 ≤ g) (hg' : g ≤ 10.4)
    (ha : a ≤ r) (hb : r ≤ b) (hd : 0 ≤ u-r) (hD : u-r ≤ D) (hD' : D ≤ 32)
    (hv : v ≤ R (p.fit T) u) (hV : R (p.fit T) u ≤ V)
    (ht : 0.025 ≤ t) (ht' : t ≤ 2) (hl : 1/16 < l)
    (h₀ : exp (-2.74*t) < l) (hl₁ : l ≤ 1)
    (B P W : ℕ → ℝ)
    (hP : ∀ i < 2000, ∀ z ∈ Ioc (node i) (node (i+1)), φ 0 z ≤ P i)
    (hW : ∀ i < 2000, WCell g V l t i (W i))
    (hB : ∀ i ≤ 320, A (R (p.fit T)) T r u (knot i) ≤ B i) :
    (1-l)*v-(upperMass P W+1/10^6*t)-0.08*t*(D-(25*dens p b/Geo.tail p b-b))-
      0.04*t^2-Aupper p a V B ≤ 0 := by

  have h₁ := must_propagate_two (pair hT) ho hg hg' hgap hV (by linarith) ht' hl₁
    (hW 1999 (by decide))
  have h₂ := finite_price (pair hT) ho (by linarith) hgap hV (by linarith) hP hW
  have h₃ := rounded_gain_two hT hp hk ho hgap hg ha hb hd hD hD' hv hV ht ht'
    hl h₀ hl₁ h₁ B P (fun i => Trace.U p.source (Iic r) T u (node i)) hP
    (fun _ _ => le_rfl) hB
  unfold gainCell at h₃
  linarith only [h₂,h₃]

namespace Hard.Price.Acc
theorem positive_bound80 {n : ℕ} (h : n ≤ 20000000) :
    exp ((n:ℝ)/2000000) ≤ readQ (positiveExp n) := by
  unfold positiveExp
  split
  next he =>
    have hn : (n:ℝ) ≤ 20000000 := by exact_mod_cast h
    have hN : n < 4294967296 := by omega
    rw [loE,if_pos hN] at he
    have hh := (exp_bounds n).2
    rw [hiE,if_pos hN,he,zero_add] at hh
    have hb := (Real.exp_le_exp.mpr (show -10 ≤ -(n:ℝ)/2000000 by linarith only [hn])).trans hh
    have ht : exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    have hx : exp 10 ≤ 59049 := by
      have h1 := pow_le_pow_left₀ (Real.exp_pos _).le ht 10
      rw [←Real.exp_nat_mul] at h1
      norm_num at h1
      exact h1
    rw [Real.exp_neg,←one_div] at hb
    have hf : (1:ℝ)/59049 ≤ readQ error :=
      (one_div_le_one_div_of_le (Real.exp_pos _) hx).trans hb
    norm_num [readQ,error,Q] at hf
  next he =>
    have hh : 0 < readQ (loE n) := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)) qpos
    have hf := (exp_bounds n).1
    rw [neg_div,Real.exp_neg] at hf
    apply le_trans _ (floor_up _ _ (Nat.pos_of_ne_zero he))
    have hf' := inv_anti₀ hh hf
    rw [inv_inv] at hf'
    push_cast
    refine hf'.trans (le_of_eq ?_)
    have hq := qpos
    unfold readQ
    field_simp

theorem ratio_bound80 (j i : ℕ) (hj : j ≤ 80) (hi : i < 2000) :
    ratio ((j:ℝ)/40) (node (i+1)) ≤ readQ (ratioHi j i) := by
  let a := 250*j*i
  let b := 250*j*999 + 625*j*j
  have he : (j:ℝ)/40*node (i+1)-((j:ℝ)/40)^2/2 = ((a:ℝ)-b)/2000000 := by
    unfold node a b
    push_cast
    ring
  unfold ratio
  rw [he]
  by_cases hh : a ≤ b
  · change _ ≤ readQ (if a ≤ b then hiE (b-a) else positiveExp (a-b))
    rw [if_pos hh]
    convert (exp_bounds (b-a)).2 using 2
    rw [Nat.cast_sub hh]
    ring
  change _ ≤ readQ (if a ≤ b then hiE (b-a) else positiveExp (a-b))
  rw [if_neg hh,← Nat.cast_sub (Nat.le_of_not_le hh)]
  apply positive_bound80
  have h₁ : 250*j ≤ 20000 := by omega
  have h₂ : a ≤ 20000*i := Nat.mul_le_mul_right _ h₁
  unfold b
  have h₃ : a-250*j*999 = 250*j*(i-999) := (Nat.mul_sub _ _ _).symm
  have h₄ := Nat.mul_le_mul_right (i-999) h₁
  omega

end Hard.Price.Acc
end Wits.Gaussian.V14.Saving
end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 29000000
variable {p : Parameters} {T : ℝ → ℝ} {r a q u m L β ξ c : ℝ} {s i j k : ℕ}

/-- The cost and the debit are eliminated by comparing *both* with the
    same bill. Saving and gain witnesses may be chosen independently. -/
def GainLimitTwo (p : Parameters) (lo hi d g v V : ℝ) (B : ℕ → ℝ) : Prop :=
  3.5 ≤ g → g ≤ 10.4 →
  ∀ (t l : ℝ), 0.025 ≤ t → t ≤ 2 → 1/16 < l → Real.exp (-2.74*t) < l → l ≤ 1 →
  ∀ P W : ℕ → ℝ,
    (∀ n < 2000, ∀ z ∈ Ioc (Saving.node n) (Saving.node (n+1)), φ 0 z ≤ P n) →
    (∀ n < 2000, Saving.WCell g V l t n (W n)) →
    (1-l)*v-(Saving.upperMass P W+1/10^6*t)-0.08*t*(d-(25*dens p hi/tail p hi-hi))-
      0.04*t^2-Saving.Aupper p lo V B ≤ 0

def SavingLimitTwo (p : Parameters) (next : Bool) (lo hi d D g v V y : ℝ) : Prop :=
  0 ≤ d → D ≤ 32 → (next → V ≤ 0.35) →
  ∀ B : ℕ → ℤ,
    (∀ n < 800, ∃ t > 0, (B n:ℝ)/10^9 ≤ entryFloor next V d D t n) →
    let U := savedCeil next V d B
    v + trunk p lo hi d D - Saving.Aupper p lo V U ≤ y ∧
      GainLimitTwo p lo hi D g v V U

/-- The Bool guard is the only route to the improved price and slope. -/
theorem saving_limitTwo (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (ho : Opt 0.04 (R (p.fit T)) r u)
    {lo hi d D g v V : ℝ} {next : Bool}
    (hr : r ∈ Icc lo hi) (hd : u-r ∈ Icc d D)
    (hv : R (p.fit T) u ∈ Icc v V) (hg : g ≤ u-leftSignal T r)
    (hm : next → SecondData T (R (p.fit T)) r u) :
    SavingLimitTwo p next lo hi d D g v V
      (∫ x, costAt p T x ∂ProbabilityTheory.cond p.source (Ioi r)) := by
  intro hn hu hV B hB
  have hkn := fun n (hn' : n ≤ 320) =>
    knot_cap ht hk ho hv.2 hn hd (next:=next) (fun h => ⟨hm h,hV h⟩) B hB hn'
  refine ⟨from_savings ht hp hk ho hr hd hn hu hr.1 hv.1 hv.2 _ hkn,?_⟩
  intro hg₁ hg₂ t l ht₁ ht₂ hl₀ hl₁ hl₂ P W hP hW
  have hopt : Opt (p.k^2) (R (p.fit T)) r u := by rwa [hk]
  exact Saving.finite_gain_two ht hp hk hopt hg hg₁ hg₂ hr.1 hr.2 (hn.trans hd.1)
    hd.2 hu hv.1 hv.2 ht₁ ht₂ hl₀ hl₁ hl₂ _ P W hP hW hkn

end Wits.Gaussian.V14.Geo.OuterTrial
end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain
open Parameters Local Local.Low TableBound Trace Packet Central Saving
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 5600000
set_option maxRecDepth 24000
set_option Elab.async false
variable {g u x y w t b l V : ℝ} {i : ℕ}

def Extended (q : Quote) : Prop :=
  0 < q.m ∧ 0 < q.w ∧ (q.w:ℤ) = actual68 q.idx ∧
  0 < q.j ∧ q.j ≤ 80 ∧ 0 < q.l ∧ q.l ≤ Saving.Hard.Price.scale ∧ Saving.Hard.Price.scale < 16*q.l ∧
  hiE (137000*q.j)*Saving.Hard.Price.scale < q.l*Acc.Q ∧
  zCount q.tr ≤ q.cut ∧ 2000 ≤ q.m*(q.cut-zCount q.tr) ∧ q.cut ≤ 2000 ∧
  trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q)
instance (q : Quote) : Decidable (Extended q) := by unfold Extended Priced;infer_instance

variable {q : Quote}
theorem allowed80 (h : Extended q) :
    0.025 ≤ (q.j:ℝ)/40 ∧ (q.j:ℝ)/40 ≤ 2 ∧
    1/16 < asDyadic q.l ∧ Real.exp (-2.74*((q.j:ℝ)/40)) < asDyadic q.l ∧
    asDyadic q.l ≤ 1 := by
  obtain ⟨_,_,_,hj,hu,_,hs,hb,he,_⟩ := h
  have h₁ : (1:ℝ) ≤ q.j := by exact_mod_cast hj
  have h₂ : (q.j:ℝ) ≤ 80 := by exact_mod_cast hu
  have h₄ : (Saving.Hard.Price.scale:ℝ) < 16*q.l := by exact_mod_cast hb
  have h₅ : (q.l:ℝ) ≤ Saving.Hard.Price.scale := by exact_mod_cast hs
  have hn : 0 < (Saving.Hard.Price.scale:ℝ) := by norm_num [Saving.Hard.Price.scale]
  rw [read_scale]
  refine ⟨by linarith only [h₁],by linarith only [h₂],
    (lt_div_iff₀ hn).mpr (by linarith only [h₄]),?_,
    (div_le_iff₀ hn).mpr (by linarith only [h₅])⟩
  rw [show -2.74*((q.j:ℝ)/40) = -((137000*q.j:ℕ):ℝ)/2000000 by push_cast;ring]
  refine (exp_bounds _).2.trans_lt ?_
  exact (div_lt_div_iff₀ qpos hn).mpr (by exact_mod_cast he)

theorem paid80 (h : Extended q) (hg : (q.m:ℝ)/10 ≤ g) (hv : V ≤ ((q.k:ℝ)+1)/100) :
    Paid q g V := by
  obtain ⟨hm,hw,he,_,hj,hl,_,_,_,hh,hd,hc,ht,hp⟩ := h
  refine ⟨fun i => readQ (bellNode i),
    fun i => readQ (Acc.rate q.m q.l q.j q.cut (fixed q) i),
    fun i _ _ hz => node_major i hz,?_,mass_pay hp⟩
  intro i hi
  change WCell _ _ _ _ _ (readQ (Acc.rate q.m q.l q.j q.cut (fixed q) i))
  rcases lt_or_ge i q.cut with hs|hs
  · left
    let b := min (ratioHi q.j i) (ratioHi q.j (q.cut-1))
    have h₀ : b*Saving.Hard.Price.scale < q.l*Acc.Q :=
      (Nat.mul_le_mul_right _ (min_le_right _ _)).trans_lt hp.1
    have hb : ratio ((q.j:ℝ)/40) (Saving.node (i+1)) ≤ readQ b := by
      unfold b readQ
      rw [Nat.cast_min,←min_div_div_right qpos.le]
      refine le_min (Acc.ratio_bound80 q.j i hj hi) ?_
      apply le_trans _ (Acc.ratio_bound80 q.j (q.cut-1) hj (by omega))
      apply ratio_mono (by positivity)
      unfold Saving.node
      exact add_le_add_right (div_le_div_of_nonneg_right (by exact_mod_cast
        (show i+1 ≤ q.cut-1+1 by omega)) (by norm_num)) _
    have hq := fee_quad _ _ q.j h₀
    rw [Acc.rate,if_pos hs]
    exact ⟨hb.trans_lt hq.1,(quadratic_mono (Real.exp_pos _) hb hq.1 _).trans hq.2⟩
  have hu : 0 < (q.m:ℝ)/10 := by positivity
  have hq : 0 < (q.w:ℝ)/two68 := by unfold two68;positivity
  have hv' := (hv.trans_lt (seed hw q.tr ht)).trans_le (larger_trace hu hg hq q.tr)
  have hz : zTrial q.tr ≤ Saving.node i := by
    unfold zTrial Saving.node zGrid
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hh.trans hs)) (by norm_num))
  have hx : 1 ≤ (q.m:ℝ)/10 * (Saving.node i-zTrial q.tr) := by
    have hd' := Nat.cast_le (α:=ℝ) |>.mpr (hd.trans (Nat.mul_le_mul_left q.m
      (Nat.sub_le_sub_right hs (zCount q.tr))))
    rw [Nat.cast_ofNat,Nat.cast_mul,Nat.cast_sub (hh.trans hs)] at hd'
    unfold Saving.node zTrial zGrid
    linarith only [hd']
  have he' : weightAt q.idx = (q.w:ℝ)/two68 := by
    rw [weightAt,←he,Int.cast_natCast]
    norm_num [two68]
  right
  refine ⟨q.idx,q.tr,by rw [he'];exact hv',hz,?_⟩
  have hy := (decay hu hg hq.le hx).trans (lift_high _ _ i _ (hh.trans hs))
  have hr := Acc.ratio_bound80 q.j i hj hi
  have hb : 0 < ratioHi q.j i := by
    apply Nat.pos_of_ne_zero
    intro hhbad
    rw [hhbad,readQ,Nat.cast_zero,zero_div] at hr
    exact not_le.mpr (Real.exp_pos _) hr
  rw [he',Acc.rate,if_neg (not_lt.mpr hs)]
  have hg' := hu.trans_le hg
  refine (weaker hu hg (by positivity)).trans ?_
  exact (linear_mono (by positivity) hy (Real.exp_pos _) hr hu (by positivity) _).trans
    (fee_linear _ _ _ _ _ hm hl hb)

theorem extend (h : Good q) : Extended q := by
  obtain ⟨hm,hw,he,hj,hJ,hh⟩ := h
  exact ⟨hm,hw,he,hj,hJ.trans (by decide),hh⟩

end Wits.Gaussian.V14.Geo.OuterTrial.Gain

end
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Wide
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price Calc.Rows60RayCap
open Calc (pt)
open RowsDebit (Policy Facts Region uniform scalar usable slope offset a Q)
open Rows60Rapid (radius width leftRate rightRate rate_left rate_right mean_order price_order)
set_option maxHeartbeats 43000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {b : Policy} {q : Quote} {p : Parameters} {s i j k K r R0 d D u h C E F n m0 : ℕ}


def BillsWide (p : Parameters) (s i j k m0 : ℕ) : Prop :=
  ∀ d n : ℕ, d ≤ i-j → RowsLower.Enough m0 d k n →
    ∃ Y : ℝ, SavingLimitTwo p false (centerLo s+node j) (centerHi s+(node j+0.025))
      (floorD i j) (floorD i j+0.025) ((n:ℝ)/10) (floorV k) (floorV k+0.01) Y

theorem billsWide {T : ℝ → ℝ} {t A x U : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t A)
    (ho : Reach T (R (p.fit T)) A x)
    (hc : Candidate T (R (p.fit T)) A x U)
    (ha : A ∈ Icc (centerLo s) (centerHi s))
    (hh : TieBox i j k x (U-(A+x)) (R (p.fit T) U))
    (hij : j ≤ i) (hg : (m0:ℝ)/10 ≤ U-leftSignal T (A+x)) :
    BillsWide p s i j k m0 := by
  have hr : R (p.fit T) A < ((8800:ℕ):ℝ)/40000 := by
    norm_num
    linarith only [hi.risk]
  have h₀ := Wits.Gaussian.V14.Geo.OuterTrial.RowsLower.price_from_trace ho hc hr hh.vCell.1
  have hu : 0 ≤ A+x-leftSignal T (A+x) := by
    have h := ho.slab x ⟨by linarith only [ho.lower],le_rfl⟩
    simp only [sideValue,if_true] at h
    linarith only [h.2.2.2.1,ho.lower]
  intro d n hd he
  have hd' : (d:ℝ) ≤ (i:ℝ)-j := by
    rw [←Nat.cast_sub hij]
    exact_mod_cast hd
  have hD : (d:ℝ)/40 ≤ U-(A+x) := by
    have h := hh.dCell.1
    unfold floorD node at h
    linarith only [h,hd']
  have hg' : (n:ℝ)/10 ≤ U-leftSignal T (A+x) := by
    rcases he with he|he|he
    · have hx : (n:ℝ) ≤ m0 := by exact_mod_cast he
      linarith only [hg,hx]
    · have hx : 20*(n:ℝ) ≤ 5*d := by exact_mod_cast he
      linarith only [hx,hD,hu]
    by_cases h : 20*n ≤ 5*d
    · have hx : 20*(n:ℝ) ≤ 5*d := by exact_mod_cast h
      linarith only [hx,hD,hu]
    have hn := Nat.cast_le (α:=ℝ) |>.mpr he
    push_cast [Nat.cast_sub (show 5*d ≤ 20*n by omega)] at hn
    have h₂ := pow_le_pow_left₀ (by positivity) hD 2
    by_contra! hx
    have h₃ := pow_le_pow_left₀ hu
      (show A+x-leftSignal T (A+x) ≤ (20*(n:ℝ)-5*d)/200 by linarith only [hD,hx]) 2
    linarith only [h₀,hn,h₂,h₃]
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  exact ⟨_,saving_limitTwo ht hp hk' hc.chosen
    ⟨add_le_add ha.1 hh.qCell.1,add_le_add ha.2 hh.qCell.2.le⟩
    (Ico_subset_Icc_self hh.dCell) (Ico_subset_Icc_self hh.vCell) hg'
    (next:=false) (by simp)⟩


private theorem pt_mono {a b : ℕ} (h : a ≤ b) : pt a ≤ pt b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)


theorem reject (hp : p.σ=5) (hb : Facts b) (hq : Extended q) (h : Region b q K r R0 D)
    (hij : j+2 ≤ i) (hi : i ≤ 416)
    (hr₁ : r ≤ radius s j) (hr₂ : radius s j ≤ R0)
    (hlo : b.L ≤ i-j) (hhi : i-j ≤ D)
    (hk₁ : K ≤ k) (hk : k ≤ q.k) (hpr : k < b.K) :
    ¬BillsWide p s i j k q.m := by
  intro hn
  obtain ⟨hm,hM,hr₀,ht⟩ := h
  have hij' : j ≤ i := by omega
  obtain ⟨Y,hbill⟩ := hn _ _ hlo (Or.inl le_rfl : RowsLower.Enough q.m b.L k q.m)
  have hg' : (q.m:ℝ)/10 ≤ (q.m:ℝ)/10 := le_rfl
  have h₁ : 3.5 ≤ (q.m:ℝ)/10 := by
    have hx : (35:ℝ) ≤ q.m := by exact_mod_cast hm
    linarith only [hx]
  have h₂ : (q.m:ℝ)/10 ≤ 10.4 := by
    have hx : (q.m:ℝ) ≤ 104 := by exact_mod_cast hM
    linarith only [hx]
  have h₃ : floorV k+0.01 ≤ ((q.k:ℝ)+1)/100 := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hk
    unfold floorV
    linarith only [hx]
  have h₅ : false = true → floorV k+0.01 ≤ 0.35 := by simp
  have hd₁ : 0 ≤ floorD i j := by
    unfold floorD node
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij') (by norm_num))
  have hd₂ : floorD i j+0.025 ≤ 32 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    unfold floorD node
    linarith only [hx,Nat.cast_nonneg (α:=ℝ) j]
  have hd : floorD i j = ((i-j:ℕ):ℝ)/40 := by
    unfold floorD node
    rw [Nat.cast_sub hij']
    ring
  have he : ((i-j:ℕ):ℝ)/40 = pt (width i j) := by
    unfold pt width
    push_cast
    ring
  have hf : floorV k+0.01 = ((k:ℝ)+1)/100 := by unfold floorV;ring
  have hr : centerLo s+node j=pt (radius s j) := by
    unfold centerLo node pt radius
    push_cast
    ring
  have hr' : centerHi s+(node j+0.025)=pt (radius s j+275) := by
    unfold centerHi centerLo node pt radius
    push_cast
    ring
  obtain ⟨ht₁,ht₂,hb₁,hb₂,hb₃⟩ := allowed80 hq
  obtain ⟨H,W,hh₁,hh₂,hpay⟩ := paid80 hq hg' h₃
  have hs := hbill hd₁ hd₂ h₅
  rw [hd,hf] at hs
  rw [hf] at hh₂
  have hlim := (hs _ (usable hb hlo hpr _)).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hr,hr'] at hlim
  have hav := uniform hp hb hr₀ hr₁ hlo hpr
  rw [he] at hav hlim
  have hu := mean_order hp (pt_mono (Nat.add_le_add_right hr₂ 275))
  have hs' := sub_le_sub_left (rate_right hp R0) 0
  have hd₃ : pt (width i j) ≤ pt (25*D) := pt_mono (Nat.mul_le_mul_left 25 hhi)
  have hm₁ : pt (width i j)+0.025-(Calc.rate p (pt (radius s j+275))-pt (radius s j+275)) ≤
      pt (25*D)+0.025-(pt (rightRate R0)-pt (R0+275)) := by
    linarith only [hd₃,hu,hs']
  have ho := mul_le_mul_of_nonneg_left hm₁
    (show 0 ≤ 0.08*((q.j:ℝ)/40) by positivity)
  have hv := mul_le_mul_of_nonneg_left
    (show floorV K ≤ floorV k from div_le_div_of_nonneg_right (Nat.cast_le.mpr hk₁) (by norm_num))
    (sub_nonneg.mpr hb₃)
  unfold Calc.rate at ho
  linarith only [hlim,hav,ho,hpay,hv,scalar hb ht]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Wide
end

/- Posts -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Wide
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Rows60Rapid (radius)
open RowsDebit (Policy Valid Facts Region facts)
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
variable {p : Parameters} {s i j k C G d D n J A B r R0 : ℕ}

def Authorize (C G J d k n : ℕ) : Prop :=
  n ≤ G ∨ 20*n ≤ 5*d+4*J ∨ 53*(20*n-5*d)^2+912*C ≤ 912*(400*k+d^2)
instance (C G J d k n : ℕ) : Decidable (Authorize C G J d k n) := by
  unfold Authorize
  infer_instance

structure Conditions (p : Parameters) (s i j k C G : ℕ) : Prop where
  hj : 109 ≤ j
  hJ : j ≤ 181
  hd : 36 ≤ i-j
  hD : i-j ≤ 165
  cap : 400*k+(i-j)*(i-j)<C+(j+1)*(j+1)
  load : 16000 < 100*(i-j+1)+82*(j+1)
  strong : i-j ≤ 60 → 16000 < 100*(i-j+1)+80*(j+1)
  bills : ∀ d J n, d ≤ i-j → J ≤ j → Authorize C G J d k n → BillsWide p s i j k n

theorem distance44 {T : ℝ → ℝ} {x q u : ℝ}
    (hc : Candidate T (R (p.fit T)) x q u) (hd : 4.11 < u-x)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hr : R (p.fit T) u < 0.44)
    (hg : 4.0 < u-x-Saving.Near.rate q*q) :
    0.9 < u-(x+q) := by
  rcases le_total q 3.875 with h|h
  · unfold Saving.Near.rate at hg
    split at hg <;> linarith
  have h₀ : 0 ≤ R (p.fit T) x := integral_nonneg fun _ => sq_nonneg _
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.875) h 2
  by_contra! hu
  have h₂ : 0 ≤ 0.9+(u-(x+q)) := by linarith only [hd,hq.2]
  linarith only [hc.low,h₀,h₁,hr,mul_nonneg (sub_nonneg.mpr hu) h₂]

theorem issue {T : ℝ → ℝ} {t x q U : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t x)
    (ho : Reach T (R (p.fit T)) x q)
    (hc : Candidate T (R (p.fit T)) x q U)
    (ha : x ∈ Icc (centerLo s) (centerHi s))
    (hh : TieBox i j k q (U-(x+q)) (R (p.fit T) U)) (hij : j ≤ i)
    (hj : 109 ≤ j) (hJ : j ≤ 181) (hU : i ≤ j+165)
    (hr : R (p.fit T) x < (C:ℝ)/40000)
    (hD : 0.9 < U-(x+q))
    (hl : 4.0 < U-x-Saving.Near.rate q*q)
    (hg : (G:ℝ)/10 ≤ U-leftSignal T (x+q)) : Conditions p s i j k C G := by
  have hd₀ := hh.dCell
  unfold floorD node at hd₀
  have hq := hh.qCell
  unfold node at hq
  have hd : 36 ≤ i-j := by
    have h : j+35 < i := by
      exact_mod_cast (show (j:ℝ)+35 < i by linarith only [hD,hd₀.2])
    omega
  have hL : 16000 < 100*(i-j+1)+82*(j+1) := by
    have h : 4.0 < U-(x+q)+0.82*q := by
      unfold Saving.Near.rate at hl
      split at hl <;> linarith only [hl,ho.lower]
    have he : (16000:ℝ) < 100*(((i-j:ℕ):ℝ)+1)+82*((j:ℝ)+1) := by
      rw [Nat.cast_sub hij]
      linarith only [h,hd₀.2,hq.2]
    exact_mod_cast he
  have hS (h : i-j ≤ 60) : 16000 < 100*(i-j+1)+80*(j+1) := by
    have h' : ((i-j:ℕ):ℝ) ≤ 60 := by exact_mod_cast h
    rw [Nat.cast_sub hij] at h'
    have he : (16000:ℝ) < 100*(((i-j:ℕ):ℝ)+1)+80*((j:ℝ)+1) := by
      rw [Nat.cast_sub hij]
      unfold Saving.Near.rate at hl
      split at hl
      · rename_i h3
        linarith only [h3,h',hl,hd₀.2]
      linarith only [hl,hd₀.2,hq.2]
    exact_mod_cast he
  have hu : 0.8*q ≤ x+q-leftSignal T (x+q) := by
    have h := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
    simp only [sideValue,if_true] at h
    linarith only [h.2.2.2.1]
  have hD₀ : ((i-j:ℕ):ℝ)/40 ≤ U-(x+q) := by
    rw [Nat.cast_sub hij]
    linarith only [hd₀.1]
  refine ⟨hj,hJ,hd,by omega,?_,hL,hS,?_⟩
  · have hv := hh.vCell.1
    unfold floorV at hv
    have hq' : q^2 ≤ (((j:ℝ)+1)/40)^2 :=
      pow_le_pow_left₀ (by linarith only [ho.lower]) (by linarith only [hq.2]) 2
    have h := pow_le_pow_left₀ (by positivity) hD₀ 2
    have he : 400*(k:ℝ)+((i-j:ℕ):ℝ)*((i-j:ℕ):ℝ) < C+((j:ℝ)+1)*(j+1) := by
      linarith only [hr,hq',h,hv,hc.high]
    exact_mod_cast he
  have h₀ := Wits.Gaussian.V14.Geo.OuterTrial.RowsLower.price_from_trace ho hc hr hh.vCell.1
  intro d J n hdl hJl he
  refine billsWide ht hp hk hi ho hc ha hh hij ?_
  have hD' : (d:ℝ)/40 ≤ U-(x+q) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hdl) (by norm_num)).trans hD₀
  have hU' : 0 ≤ x+q-leftSignal T (x+q) := by linarith only [hu,ho.lower]
  rcases he with he|he|he
  · have hn : (n:ℝ) ≤ G := by exact_mod_cast he
    linarith only [hg,hn]
  · have hn : 20*(n:ℝ) ≤ 5*d+4*J := by exact_mod_cast he
    have hq' : (J:ℝ) ≤ j := by exact_mod_cast hJl
    linarith only [hn,hD',hu,hq',hq.1]
  by_cases h : 20*n ≤ 5*d
  · have hn : 20*(n:ℝ) ≤ 5*d := by exact_mod_cast h
    linarith only [hn,hD',hU']
  have hn := Nat.cast_le (α:=ℝ) |>.mpr he
  push_cast [Nat.cast_sub (show 5*d ≤ 20*n by omega)] at hn
  have h₂ := pow_le_pow_left₀ (by positivity) hD' 2
  by_contra! hx
  have h₃ := pow_le_pow_left₀ hU'
    (show x+q-leftSignal T (x+q) ≤ (20*(n:ℝ)-5*d)/200 by linarith only [hD',hx]) 2
  linarith only [h₀,hn,h₂,h₃]


/-- A price offer used on an interval ending at the supplied upper radius. -/
structure Offer where
  q : Quote
  good : Extended q
  upper : ℕ

def Prices (C G k J D R0 : ℕ) (b : Policy) : ℕ → List Offer → Prop
  | r, [] => R0 < r
  | r, g::gs =>
    g.upper % 25 = 0 ∧ k ≤ g.q.k ∧ Authorize C G J b.L k g.q.m ∧
    Region b g.q k r g.upper D ∧ Prices C G k J D R0 b (g.upper+25) gs

instance (C G k J D R0 : ℕ) (b : Policy) (r : ℕ) (gs : List Offer) :
    Decidable (Prices C G k J D R0 b r gs) := by
  induction gs generalizing r with
  | nil => rw [Prices];infer_instance
  | cons g gs ih =>
    haveI := ih (g.upper+25)
    rw [Prices]
    infer_instance

theorem prices_sound {b : Policy} {gs : List Offer}
    (hp : p.σ=5) (h : Conditions p s i j k C G)
    (hb : Facts b) (hl : b.L ≤ i-j) (hu : i-j ≤ D) (hk : k < b.K) (hj : J ≤ j)
    (hprices : Prices C G k J D R0 b r gs) (hr : r ≤ radius s j)
    (hR : radius s j ≤ R0) : False := by
  induction gs generalizing r with
  | nil =>
    rw [Prices] at hprices
    omega
  | cons g gs ih =>
    rw [Prices] at hprices
    obtain ⟨hm,hk',ha,ht,htail⟩ := hprices
    rcases le_or_gt (radius s j) g.upper with hh|hh
    · have hd := h.hd
      have hu' := h.hD
      have hj' := h.hJ
      exact reject (s:=s) (i:=i) (j:=j) (k:=k) hp hb g.good ht (by omega) (by omega) hr hh hl hu
        le_rfl hk' hk (h.bills b.L J g.q.m hl hj ha)
    apply ih htail
    have hd := Nat.mod_add_div g.upper 25
    unfold radius at hh ⊢
    omega

/-- J is a lower bound on the q-cell throughout the current displacement strip. -/
def FloorOK (C k L D J : ℕ) : Prop :=
  J ≤ 109 ∨ C+J*J ≤ 400*k+L*L ∨ 100*(D+1)+82*J ≤ 16000 ∨
    (D ≤ 60 ∧ 100*(D+1)+80*J ≤ 16000)
instance (C k L D J : ℕ) : Decidable (FloorOK C k L D J) := by
  unfold FloorOK
  infer_instance

theorem correct_floor (h : Conditions p s i j k C G)
    (hl : d ≤ i-j) (hu : i-j ≤ D) (hf : FloorOK C k d D J) : J ≤ j := by
  by_contra! hj
  rcases hf with hf|hf|hf|⟨hf,he⟩
  · exact not_le_of_gt hj (hf.trans h.hj)
  · have hx := h.cap
    have h₁ := Nat.mul_le_mul hl hl
    have h₂ := Nat.mul_le_mul (show j+1 ≤ J by omega) (show j+1 ≤ J by omega)
    omega
  · have hx := h.load
    omega
  have hx := h.strong (hu.trans hf)
  omega

structure Strip where
  b : Policy
  D : ℕ
  J : ℕ
  quotes : List Offer

def Schedule (C G k A B : ℕ) : ℕ → List Strip → Prop
  | d, [] => 165 < d ∨ C+182*182 ≤ 400*k+d*d
  | d, a::xs =>
    a.b.L=d ∧ Valid a.b ∧ k < a.b.K ∧ FloorOK C k d a.D a.J ∧
    Prices C G k a.J a.D (radius B 181) a.b (radius A a.J) a.quotes ∧
    Schedule C G k A B (a.D+1) xs

instance (C G k A B d : ℕ) (xs : List Strip) :
    Decidable (Schedule C G k A B d xs) := by
  induction xs generalizing d with
  | nil => rw [Schedule];infer_instance
  | cons a xs ih =>
    haveI := ih (a.D+1)
    rw [Schedule]
    infer_instance

theorem schedule_sound {xs : List Strip}
    (hp : p.σ=5) (h : Conditions p s i j k C G)
    (hA : A ≤ s) (hB : s ≤ B)
    (hs : Schedule C G k A B d xs) (hl : d ≤ i-j) : False := by
  induction xs generalizing d with
  | nil =>
    rw [Schedule] at hs
    rcases hs with hs|hs
    · exact not_le_of_gt hs (hl.trans h.hD)
    have hp' := h.cap
    have hj := h.hJ
    have h₁ := Nat.mul_le_mul hl hl
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 182 by omega) (show j+1 ≤ 182 by omega)
    omega
  | cons a xs ih =>
    rw [Schedule] at hs
    obtain ⟨he,hb,hk,hf,hp',hs'⟩ := hs
    rcases le_or_gt (i-j) a.D with hx|hx
    · have hj := correct_floor h hl hx hf
      have hJ := h.hJ
      exact prices_sound hp h (facts hb) (he.le.trans hl) hx hk hj hp'
        (by unfold radius;omega) (by unfold radius;omega)
    exact ih hs' hx

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Wide
end

set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsWideOrders.out39_43_52
private theorem trial0 : blockTotal (blockTerm 39 51289015384148770816 740) 148 = 2988418014544819546546474003047 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 39 51289015384148770816 740) (148+x)) 148 = 61881400126617914737472553116598 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 39 51289015384148770816 740) (296+x)) 148 = 742318498083690909786019251609460 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 39 51289015384148770816 740) (444+x)) 148 = 4207710863991362848085539433976998 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 39 51289015384148770816 740) (592+x)) 148 = 3843634912876629841071841670706355 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 39 691752902764108288 52 793 (fun _ => (740,51289015384148770816))) (0+x)) 100 = 10940196595921557804586529777805719822458343940543150548093 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 39 691752902764108288 52 793 (fun _ => (740,51289015384148770816))) (0+x)) (100+x)) 100 = 189532498085792543305446750641382755128760494691099097642891 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 39 691752902764108288 52 793 (fun _ => (740,51289015384148770816))) (0+x)) (200+x)) 100 = 2581556490259330308486184821402436854370144101076379258690200 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 39 691752902764108288 52 793 (fun _ => (740,51289015384148770816))) (0+x)) (300+x)) 100 = 27803464406641487485646641248116833920321226301901609754286621 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 39 691752902764108288 52 793 (fun _ => (740,51289015384148770816))) (0+x)) (400+x)) 100 = 239522228074620547994412590328671564166222017142404007718584464 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 39 691752902764108288 52 793 (fun _ => (740,51289015384148770816))) (500+x)) 100 = 1693177935088508614680796342187117376653313212908073783857346652 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 39 691752902764108288 52 793 (fun _ => (740,51289015384148770816))) (500+x)) (100+x)) 100 = 10510877775522871562691540712032141730558108331392001641955307557 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 39 691752902764108288 52 793 (fun _ => (740,51289015384148770816))) (500+x)) (200+x)) 100 = 75640126465723192789915389682532021584985071888390018595879217743 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 39 691752902764108288 52 793 (fun _ => (740,51289015384148770816))) (500+x)) (300+x)) 100 = 80847624823631143372335101857347921762171024001203611373261746304 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 39 691752902764108288 52 793 (fun _ => (740,51289015384148770816))) (500+x)) (400+x)) 100 = 15381449838357850227751811958339999438875564045395186966766045457 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 39 691752902764108288 52 793 (fun _ => (740,51289015384148770816))) (1000+x)) 100 = 2245225591020073463564136170113192626307407790473748604101153533 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 39 691752902764108288 52 793 (fun _ => (740,51289015384148770816))) (1000+x)) (100+x)) 100 = 259007359587121259749705058775397778975557446878277281527691130 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 39 691752902764108288 52 793 (fun _ => (740,51289015384148770816))) (1000+x)) (200+x)) 100 = 23423829796473394168217050385729121820105429569467542349524758 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 39 691752902764108288 52 793 (fun _ => (740,51289015384148770816))) (1000+x)) (300+x)) 100 = 1656917574234321287304125587605337883839626928388681268548458 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 39 691752902764108288 52 793 (fun _ => (740,51289015384148770816))) (1000+x)) (400+x)) 100 = 91617959318936782610943101650685597172002682981993979450908 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 39 691752902764108288 52 793 (fun _ => (740,51289015384148770816))) (1500+x)) 100 = 3958958489668461772353521043333331316028425305291877804862 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 39 691752902764108288 52 793 (fun _ => (740,51289015384148770816))) (1500+x)) (100+x)) 100 = 133662924840631233433031403233887738280365374246695653360 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 39 691752902764108288 52 793 (fun _ => (740,51289015384148770816))) (1500+x)) (200+x)) 100 = 3525214790850783058775543647098648887784803785770977151 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 39 691752902764108288 52 793 (fun _ => (740,51289015384148770816))) (1500+x)) (300+x)) 100 = 72614473558943287099755267922799470305761067653636885 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 39 691752902764108288 52 793 (fun _ => (740,51289015384148770816))) (1500+x)) (400+x)) 100 = 1168007567220077126807189340257998868135440417011137 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsWideOrders.out39_43_52
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsWideOrders.out39_42_48
private theorem trial0 : blockTotal (blockTerm 39 53918659434933338112 735) 147 = 2920327080407685942984254260993 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 39 53918659434933338112 735) (147+x)) 147 = 59541033401357700334332788803525 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 39 53918659434933338112 735) (294+x)) 147 = 708285772356052671019904363375705 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 39 53918659434933338112 735) (441+x)) 147 = 4030378697794673536541648167033023 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 39 53918659434933338112 735) (588+x)) 147 = 3815186491120855481998255538780187 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 39 807045053224793088 48 787 (fun _ => (735,53918659434933338112))) (0+x)) 100 = 16861384724048746595522325697166788566906906751799038269702 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 39 807045053224793088 48 787 (fun _ => (735,53918659434933338112))) (0+x)) (100+x)) 100 = 278753878544110329090360407213622793147058148468357497187607 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 39 807045053224793088 48 787 (fun _ => (735,53918659434933338112))) (0+x)) (200+x)) 100 = 3628747715348766741913543733613054617287585791041671250029841 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 39 807045053224793088 48 787 (fun _ => (735,53918659434933338112))) (0+x)) (300+x)) 100 = 37441393959094453770410118493021967242029780953578266450923955 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 39 807045053224793088 48 787 (fun _ => (735,53918659434933338112))) (0+x)) (400+x)) 100 = 310189076835023966072212639486390149079244740685864563158323559 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 39 807045053224793088 48 787 (fun _ => (735,53918659434933338112))) (500+x)) 100 = 2122461337914277831455467481014319358064085486832874121950000269 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 39 807045053224793088 48 787 (fun _ => (735,53918659434933338112))) (500+x)) (100+x)) 100 = 12938043763168704696796682113640771877488270001993712754224512126 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 39 807045053224793088 48 787 (fun _ => (735,53918659434933338112))) (500+x)) (200+x)) 100 = 89161696631658348377051780136473202933579294186149869777815608871 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 39 807045053224793088 48 787 (fun _ => (735,53918659434933338112))) (500+x)) (300+x)) 100 = 70510064776172021405070226429934344888191009569238880892224948393 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 39 807045053224793088 48 787 (fun _ => (735,53918659434933338112))) (500+x)) (400+x)) 100 = 13371393020017910256247231160869484742573487834684032254622077110 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 39 807045053224793088 48 787 (fun _ => (735,53918659434933338112))) (1000+x)) 100 = 1953761937601548224347792395970677112159982236600537294988424243 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 39 807045053224793088 48 787 (fun _ => (735,53918659434933338112))) (1000+x)) (100+x)) 100 = 225469128585026026254353833673494243953668466516182459558559134 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 39 807045053224793088 48 787 (fun _ => (735,53918659434933338112))) (1000+x)) (200+x)) 100 = 20392126887460804225605059530310813165533720020653909179480218 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 39 807045053224793088 48 787 (fun _ => (735,53918659434933338112))) (1000+x)) (300+x)) 100 = 1442481102149452841737355543678978715182970483442054246995359 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 39 807045053224793088 48 787 (fun _ => (735,53918659434933338112))) (1000+x)) (400+x)) 100 = 79760987450859978832639579070179830516655880949790831319961 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 39 807045053224793088 48 787 (fun _ => (735,53918659434933338112))) (1500+x)) 100 = 3446600562012327031460929397991029038378648889920442994861 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 39 807045053224793088 48 787 (fun _ => (735,53918659434933338112))) (1500+x)) (100+x)) 100 = 116364626745052597508997434756775447341372108555496004329 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 39 807045053224793088 48 787 (fun _ => (735,53918659434933338112))) (1500+x)) (200+x)) 100 = 3068990939378061113113239404901920969571739866653941621 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 39 807045053224793088 48 787 (fun _ => (735,53918659434933338112))) (1500+x)) (300+x)) 100 = 63216903023842327526879926523758821751148632599533782 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 39 807045053224793088 48 787 (fun _ => (735,53918659434933338112))) (1500+x)) (400+x)) 100 = 1016847158650410381435372569577377900843428119767740 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsWideOrders.out39_42_48
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsWidePack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries_Posts {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def out39_43_52 : Quote := ⟨39,43,52,691752902764108288,430905274667870787,793,330,88,51289015384148770816⟩
theorem out39_43_52_ok : Extended out39_43_52 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Posts (q:=out39_43_52) (h:=740) (by decide +kernel) Acc.RowsWideOrders.out39_43_52.trialOK_here Acc.RowsWideOrders.out39_43_52.pricing⟩

def out39_42_48 : Quote := ⟨39,42,48,807045053224793088,439629176648129056,787,332,87,53918659434933338112⟩
theorem out39_42_48_ok : Extended out39_42_48 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Posts (q:=out39_42_48) (h:=735) (by decide +kernel) Acc.RowsWideOrders.out39_42_48.trialOK_here Acc.RowsWideOrders.out39_42_48.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsWidePack

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Wide
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Rows60Rapid Rows60Pack Rows40Pack Rows34Pack RowsWidePack
set_option maxHeartbeats 130000000
set_option maxRecDepth 65000
set_option Elab.async false
set_option autoImplicit false


private def run42x0 : List Strip :=
   [⟨⟨36,43,4000,1,4000,10,0,6643715,1289⟩, 42, 146,
      [⟨out39_43_52, out39_43_52_ok, 15525⟩]⟩,
    ⟨⟨43,43,4400,193,3637,2123,193,6262695,1313⟩, 46, 141,
      [⟨out39_43_52, out39_43_52_ok, 15525⟩]⟩,
    ⟨⟨47,43,4400,193,3637,2123,193,5727021,1255⟩, 50, 136,
      [⟨out39_43_52, out39_43_52_ok, 14700⟩,
      ⟨out39_43_52, out39_43_52_ok, 15525⟩]⟩,
    ⟨⟨51,43,4800,193,3334,2316,386,5803964,1320⟩, 55, 130,
      [⟨out39_43_52, out39_43_52_ok, 14150⟩,
      ⟨out39_43_52, out39_43_52_ok, 15525⟩]⟩,
    ⟨⟨56,43,5200,175,3077,2275,525,5759840,1369⟩, 60, 123,
      [⟨out39_43_52, out39_43_52_ok, 13375⟩,
      ⟨out39_43_52, out39_43_52_ok, 14050⟩,
      ⟨out39_43_52, out39_43_52_ok, 15425⟩,
      ⟨out39_43_52, out39_43_52_ok, 15525⟩]⟩,
    ⟨⟨61,43,6000,130,2667,1950,650,6286094,1536⟩, 63, 118,
      [⟨out39_43_52, out39_43_52_ok, 13300⟩,
      ⟨out39_43_52, out39_43_52_ok, 14050⟩,
      ⟨out39_43_52, out39_43_52_ok, 15525⟩]⟩,
    ⟨⟨64,43,6000,145,2667,2175,725,5920240,1490⟩, 66, 120,
      [⟨out39_43_52, out39_43_52_ok, 13050⟩,
      ⟨out39_43_52, out39_43_52_ok, 13175⟩,
      ⟨out39_43_52, out39_43_52_ok, 13425⟩,
      ⟨out39_43_52, out39_43_52_ok, 13875⟩,
      ⟨out39_43_52, out39_43_52_ok, 14725⟩,
      ⟨out39_43_52, out39_43_52_ok, 15525⟩]⟩,
    ⟨⟨67,43,6400,133,2500,2128,798,6118743,1565⟩, 68, 122,
      [⟨out39_43_52, out39_43_52_ok, 13075⟩,
      ⟨out39_43_52, out39_43_52_ok, 13150⟩,
      ⟨out39_43_52, out39_43_52_ok, 13275⟩,
      ⟨out39_43_52, out39_43_52_ok, 13525⟩,
      ⟨out39_43_52, out39_43_52_ok, 13975⟩,
      ⟨out39_43_52, out39_43_52_ok, 14775⟩,
      ⟨out39_43_52, out39_43_52_ok, 15525⟩]⟩,
    ⟨⟨69,43,6400,141,2500,2256,846,5886826,1535⟩, 69, 123,
      [⟨out39_43_52, out39_43_52_ok, 13150⟩,
      ⟨out39_43_52, out39_43_52_ok, 13325⟩,
      ⟨out39_43_52, out39_43_52_ok, 13625⟩,
      ⟨out39_43_52, out39_43_52_ok, 14175⟩,
      ⟨out39_43_52, out39_43_52_ok, 15150⟩,
      ⟨out39_43_52, out39_43_52_ok, 15525⟩]⟩,
    ⟨⟨70,43,6800,125,2353,2125,875,6317891,1639⟩, 74, 123,
      [⟨brief43_47_40, Gain.extend brief43_47_40_ok, 13725⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 15375⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 15525⟩]⟩,
    ⟨⟨75,43,7200,125,2223,2250,1000,6280053,1681⟩, 88, 126,
      [⟨lower45_44, Gain.extend lower45_44_ok, 13900⟩,
      ⟨lower45_44, Gain.extend lower45_44_ok, 15525⟩]⟩,
    ⟨⟨89,43,8000,135,2000,2700,1350,5808665,1705⟩, 106, 135,
      [⟨high983, Gain.extend high983_ok, 15525⟩]⟩,
    ⟨⟨107,43,8800,150,1819,3300,1800,5118997,1678⟩, 128, 147,
      [⟨high548, Gain.extend high548_ok, 15525⟩]⟩,
    ⟨⟨129,43,10400,146,1539,3796,2336,5064714,1815⟩, 150, 164,
      [⟨high640, Gain.extend high640_ok, 15525⟩]⟩]

private theorem run42x0_ok : Schedule 6400 40 42 0 4 36 run42x0 := by decide +kernel

theorem closed42x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 42 6400 40)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run42x0_ok h.hd


private def run42x5 : List Strip :=
   [⟨⟨36,43,4000,1,4000,10,0,6643715,1289⟩, 45, 142,
      [⟨out39_43_52, out39_43_52_ok, 17350⟩,
      ⟨out39_43_52, out39_43_52_ok, 22775⟩]⟩,
    ⟨⟨46,43,4800,137,3334,1644,274,6473447,1394⟩, 46, 141,
      [⟨out39_43_52, out39_43_52_ok, 20800⟩,
      ⟨out39_42_48, out39_42_48_ok, 22775⟩]⟩,
    ⟨⟨47,43,4400,193,3637,2123,193,5727021,1255⟩, 55, 130,
      [⟨out39_43_52, out39_43_52_ok, 15400⟩,
      ⟨out39_43_52, out39_43_52_ok, 17475⟩,
      ⟨out39_42_48, out39_42_48_ok, 22775⟩]⟩,
    ⟨⟨56,43,5200,175,3077,2275,525,5759840,1369⟩, 63, 117,
      [⟨out39_43_52, out39_43_52_ok, 14550⟩,
      ⟨out39_43_52, out39_43_52_ok, 15325⟩,
      ⟨out39_42_48, out39_42_48_ok, 16900⟩,
      ⟨out39_42_48, out39_42_48_ok, 20475⟩,
      ⟨out39_42_48, out39_42_48_ok, 22775⟩]⟩,
    ⟨⟨64,43,6000,145,2667,2175,725,5920240,1490⟩, 68, 110,
      [⟨out39_43_52, out39_43_52_ok, 14225⟩,
      ⟨out39_42_48, out39_42_48_ok, 14675⟩,
      ⟨out39_42_48, out39_42_48_ok, 15550⟩,
      ⟨out39_42_48, out39_42_48_ok, 17300⟩,
      ⟨out39_42_48, out39_42_48_ok, 21000⟩,
      ⟨out39_42_48, out39_42_48_ok, 22775⟩]⟩,
    ⟨⟨69,43,6400,141,2500,2256,846,5886826,1535⟩, 71, 112,
      [⟨out39_42_48, out39_42_48_ok, 14225⟩,
      ⟨out39_42_48, out39_42_48_ok, 14600⟩,
      ⟨out39_42_48, out39_42_48_ok, 15300⟩,
      ⟨out39_42_48, out39_42_48_ok, 16650⟩,
      ⟨out39_42_48, out39_42_48_ok, 19250⟩,
      ⟨out39_42_48, out39_42_48_ok, 22775⟩]⟩,
    ⟨⟨72,43,6800,132,2353,2244,924,6083040,1608⟩, 73, 114,
      [⟨out39_42_48, out39_42_48_ok, 14225⟩,
      ⟨out39_42_48, out39_42_48_ok, 14475⟩,
      ⟨out39_42_48, out39_42_48_ok, 14925⟩,
      ⟨out39_42_48, out39_42_48_ok, 15725⟩,
      ⟨out39_42_48, out39_42_48_ok, 17200⟩,
      ⟨out39_42_48, out39_42_48_ok, 19950⟩,
      ⟨out39_42_48, out39_42_48_ok, 22775⟩]⟩,
    ⟨⟨74,43,6800,139,2353,2363,973,5859708,1579⟩, 74, 116,
      [⟨out39_42_48, out39_42_48_ok, 14325⟩,
      ⟨out39_42_48, out39_42_48_ok, 14675⟩,
      ⟨out39_42_48, out39_42_48_ok, 15300⟩,
      ⟨out39_42_48, out39_42_48_ok, 16425⟩,
      ⟨out39_42_48, out39_42_48_ok, 18450⟩,
      ⟨out39_42_48, out39_42_48_ok, 22225⟩,
      ⟨out39_42_48, out39_42_48_ok, 22775⟩]⟩,
    ⟨⟨75,43,6800,142,2353,2414,994,5752182,1564⟩, 75, 116,
      [⟨out39_42_48, out39_42_48_ok, 14150⟩,
      ⟨out39_42_48, out39_42_48_ok, 14175⟩,
      ⟨out39_42_48, out39_42_48_ok, 14225⟩,
      ⟨out39_42_48, out39_42_48_ok, 14300⟩,
      ⟨out39_42_48, out39_42_48_ok, 14450⟩,
      ⟨out39_42_48, out39_42_48_ok, 14700⟩,
      ⟨out39_42_48, out39_42_48_ok, 15125⟩,
      ⟨out39_42_48, out39_42_48_ok, 15875⟩,
      ⟨out39_42_48, out39_42_48_ok, 17175⟩,
      ⟨out39_42_48, out39_42_48_ok, 19500⟩,
      ⟨out39_42_48, out39_42_48_ok, 22775⟩]⟩,
    ⟨⟨76,43,6800,146,2353,2482,1022,5647321,1550⟩, 81, 117,
      [⟨brief43_47_40, Gain.extend brief43_47_40_ok, 15175⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 17550⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 22775⟩]⟩,
    ⟨⟨82,43,7200,146,2223,2628,1168,5533546,1578⟩, 95, 121,
      [⟨lower45_44, Gain.extend lower45_44_ok, 15425⟩,
      ⟨lower45_44, Gain.extend lower45_44_ok, 18000⟩,
      ⟨lower45_44, Gain.extend lower45_44_ok, 22775⟩]⟩,
    ⟨⟨96,43,8400,138,1905,2898,1518,5614263,1717⟩, 117, 131,
      [⟨high994, Gain.extend high994_ok, 19450⟩,
      ⟨high994, Gain.extend high994_ok, 22775⟩]⟩,
    ⟨⟨118,43,9600,148,1667,3552,2072,5084125,1747⟩, 136, 148,
      [⟨lower60_44, Gain.extend lower60_44_ok, 22775⟩]⟩,
    ⟨⟨137,43,10800,150,1482,4050,2550,4900103,1819⟩, 158, 163,
      [⟨high640, Gain.extend high640_ok, 22775⟩]⟩]

private theorem run42x5_ok : Schedule 8800 40 42 5 33 36 run42x5 := by decide +kernel

theorem closed42x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 42 8800 40)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run42x5_ok h.hd


private def run43x0 : List Strip :=
   [⟨⟨36,44,4000,1,4000,10,0,8172494,1430⟩, 41, 147,
      [⟨out39_43_52, out39_43_52_ok, 15525⟩]⟩,
    ⟨⟨42,44,4400,175,3637,1925,175,7930287,1477⟩, 45, 142,
      [⟨out39_43_52, out39_43_52_ok, 15525⟩]⟩,
    ⟨⟨46,44,4800,137,3334,1644,274,7990427,1549⟩, 46, 141,
      [⟨out39_43_52, out39_43_52_ok, 15525⟩]⟩,
    ⟨⟨47,44,4000,1,4000,10,0,6506015,1276⟩, 48, 138,
      [⟨out39_43_52, out39_43_52_ok, 14175⟩,
      ⟨out39_43_52, out39_43_52_ok, 15525⟩]⟩,
    ⟨⟨49,44,4400,151,3637,1661,151,6877699,1376⟩, 52, 133,
      [⟨out39_43_52, out39_43_52_ok, 13725⟩,
      ⟨out39_43_52, out39_43_52_ok, 14725⟩,
      ⟨out39_43_52, out39_43_52_ok, 15525⟩]⟩,
    ⟨⟨53,44,4800,175,3334,2100,350,6950983,1444⟩, 56, 128,
      [⟨out39_43_52, out39_43_52_ok, 13675⟩,
      ⟨out39_43_52, out39_43_52_ok, 14775⟩,
      ⟨out39_43_52, out39_43_52_ok, 15525⟩]⟩,
    ⟨⟨57,44,5200,183,3077,2379,549,7022892,1511⟩, 60, 123,
      [⟨out39_43_52, out39_43_52_ok, 13475⟩,
      ⟨out39_43_52, out39_43_52_ok, 14350⟩,
      ⟨out39_43_52, out39_43_52_ok, 15525⟩]⟩,
    ⟨⟨61,44,5600,162,2858,2268,648,7096184,1576⟩, 63, 120,
      [⟨out39_43_52, out39_43_52_ok, 13275⟩,
      ⟨out39_43_52, out39_43_52_ok, 13875⟩,
      ⟨out39_43_52, out39_43_52_ok, 15075⟩,
      ⟨out39_43_52, out39_43_52_ok, 15525⟩]⟩,
    ⟨⟨64,44,6000,145,2667,2175,725,7302492,1655⟩, 65, 122,
      [⟨out39_43_52, out39_43_52_ok, 13400⟩,
      ⟨out39_43_52, out39_43_52_ok, 14125⟩,
      ⟨out39_43_52, out39_43_52_ok, 15525⟩]⟩,
    ⟨⟨66,44,6400,129,2500,2064,774,7647730,1750⟩, 67, 123,
      [⟨out39_43_52, out39_43_52_ok, 13200⟩,
      ⟨out39_43_52, out39_43_52_ok, 13475⟩,
      ⟨out39_43_52, out39_43_52_ok, 13975⟩,
      ⟨out39_43_52, out39_43_52_ok, 14925⟩,
      ⟨out39_43_52, out39_43_52_ok, 15525⟩]⟩,
    ⟨⟨68,44,6400,137,2500,2192,822,7375810,1718⟩, 68, 124,
      [⟨out39_43_52, out39_43_52_ok, 13300⟩,
      ⟨out39_43_52, out39_43_52_ok, 13725⟩,
      ⟨out39_43_52, out39_43_52_ok, 14500⟩,
      ⟨out39_43_52, out39_43_52_ok, 15525⟩]⟩,
    ⟨⟨69,44,6400,141,2500,2256,846,7244540,1703⟩, 72, 124,
      [⟨brief43_47_40, Gain.extend brief43_47_40_ok, 14075⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 15525⟩]⟩,
    ⟨⟨73,44,6800,135,2353,2295,945,7319771,1764⟩, 84, 127,
      [⟨brief44_43_40, Gain.extend brief44_43_40_ok, 14025⟩,
      ⟨brief44_43_40, Gain.extend brief44_43_40_ok, 15525⟩]⟩,
    ⟨⟨85,44,7600,138,2106,2622,1242,6992905,1823⟩, 105, 134,
      [⟨lower48_44, Gain.extend lower48_44_ok, 14100⟩,
      ⟨lower48_44, Gain.extend lower48_44_ok, 15525⟩]⟩,
    ⟨⟨106,44,8800,147,1819,3234,1764,6328056,1866⟩, 127, 148,
      [⟨high548, Gain.extend high548_ok, 15525⟩]⟩,
    ⟨⟨128,44,10000,155,1600,3875,2325,5777054,1901⟩, 149, 164,
      [⟨high640, Gain.extend high640_ok, 15525⟩]⟩]

private theorem run43x0_ok : Schedule 6400 40 43 0 4 36 run43x0 := by decide +kernel

theorem closed43x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 43 6400 40)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run43x0_ok h.hd


private def run43x5 : List Strip :=
   [⟨⟨36,44,4000,1,4000,10,0,8172494,1430⟩, 45, 142,
      [⟨out39_43_52, out39_43_52_ok, 17075⟩,
      ⟨out39_43_52, out39_43_52_ok, 22775⟩]⟩,
    ⟨⟨46,44,4800,137,3334,1644,274,7990427,1549⟩, 46, 141,
      [⟨out39_43_52, out39_43_52_ok, 20525⟩,
      ⟨out39_43_52, out39_43_52_ok, 22775⟩]⟩,
    ⟨⟨47,44,4000,1,4000,10,0,6506015,1276⟩, 52, 133,
      [⟨out39_43_52, out39_43_52_ok, 15400⟩,
      ⟨out39_43_52, out39_43_52_ok, 17425⟩,
      ⟨out39_43_52, out39_43_52_ok, 22775⟩]⟩,
    ⟨⟨53,44,4800,175,3334,2100,350,6950983,1444⟩, 57, 127,
      [⟨out39_43_52, out39_43_52_ok, 16000⟩,
      ⟨out39_43_52, out39_43_52_ok, 19775⟩,
      ⟨out39_43_52, out39_43_52_ok, 22775⟩]⟩,
    ⟨⟨58,44,5200,191,3077,2483,573,6890212,1497⟩, 63, 117,
      [⟨out39_43_52, out39_43_52_ok, 14850⟩,
      ⟨out39_43_52, out39_43_52_ok, 16225⟩,
      ⟨out39_43_52, out39_43_52_ok, 19150⟩,
      ⟨out39_43_52, out39_43_52_ok, 22775⟩]⟩,
    ⟨⟨64,44,6000,145,2667,2175,725,7302492,1655⟩, 68, 111,
      [⟨out39_43_52, out39_43_52_ok, 14225⟩,
      ⟨out39_43_52, out39_43_52_ok, 14625⟩,
      ⟨out39_43_52, out39_43_52_ok, 15350⟩,
      ⟨out39_43_52, out39_43_52_ok, 16725⟩,
      ⟨out39_43_52, out39_43_52_ok, 19300⟩,
      ⟨out39_43_52, out39_43_52_ok, 22775⟩]⟩,
    ⟨⟨69,44,6400,141,2500,2256,846,7244540,1703⟩, 71, 114,
      [⟨out39_43_52, out39_43_52_ok, 14275⟩,
      ⟨out39_43_52, out39_43_52_ok, 14625⟩,
      ⟨out39_43_52, out39_43_52_ok, 15225⟩,
      ⟨out39_43_52, out39_43_52_ok, 16275⟩,
      ⟨out39_43_52, out39_43_52_ok, 18150⟩,
      ⟨out39_43_52, out39_43_52_ok, 21575⟩,
      ⟨out39_43_52, out39_43_52_ok, 22775⟩]⟩,
    ⟨⟨72,44,6800,132,2353,2244,924,7449423,1780⟩, 73, 116,
      [⟨out39_43_52, out39_43_52_ok, 14225⟩,
      ⟨out39_43_52, out39_43_52_ok, 14375⟩,
      ⟨out39_43_52, out39_43_52_ok, 14625⟩,
      ⟨out39_43_52, out39_43_52_ok, 15050⟩,
      ⟨out39_43_52, out39_43_52_ok, 15750⟩,
      ⟨out39_43_52, out39_43_52_ok, 16925⟩,
      ⟨out39_43_52, out39_43_52_ok, 18950⟩,
      ⟨out39_43_52, out39_43_52_ok, 22425⟩,
      ⟨out39_43_52, out39_43_52_ok, 22775⟩]⟩,
    ⟨⟨74,44,6800,139,2353,2363,973,7193076,1749⟩, 74, 117,
      [⟨out39_43_52, out39_43_52_ok, 14250⟩,
      ⟨out39_43_52, out39_43_52_ok, 14450⟩,
      ⟨out39_43_52, out39_43_52_ok, 14750⟩,
      ⟨out39_43_52, out39_43_52_ok, 15250⟩,
      ⟨out39_43_52, out39_43_52_ok, 16075⟩,
      ⟨out39_43_52, out39_43_52_ok, 17425⟩,
      ⟨out39_43_52, out39_43_52_ok, 19700⟩,
      ⟨out39_43_52, out39_43_52_ok, 22775⟩]⟩,
    ⟨⟨75,44,6800,142,2353,2414,994,7069270,1734⟩, 77, 118,
      [⟨brief43_47_40, Gain.extend brief43_47_40_ok, 16525⟩,
      ⟨brief43_47_40, Gain.extend brief43_47_40_ok, 22775⟩]⟩,
    ⟨⟨78,44,7200,134,2223,2412,1072,7270458,1809⟩, 87, 120,
      [⟨brief44_43_40, Gain.extend brief44_43_40_ok, 16775⟩,
      ⟨brief44_43_40, Gain.extend brief44_43_40_ok, 22775⟩]⟩,
    ⟨⟨88,44,7600,147,2106,2793,1323,6660300,1779⟩, 102, 127,
      [⟨lower48_44, Gain.extend lower48_44_ok, 18575⟩,
      ⟨lower48_44, Gain.extend lower48_44_ok, 22775⟩]⟩,
    ⟨⟨103,44,8400,154,1905,3234,1694,6145714,1797⟩, 116, 137,
      [⟨high548, Gain.extend high548_ok, 22775⟩]⟩,
    ⟨⟨117,44,9600,146,1667,3504,2044,6243854,1936⟩, 135, 148,
      [⟨lower60_44, Gain.extend lower60_44_ok, 22775⟩]⟩,
    ⟨⟨136,44,10400,157,1539,4082,2512,5584018,1905⟩, 157, 164,
      [⟨high640, Gain.extend high640_ok, 22775⟩]⟩]

private theorem run43x5_ok : Schedule 8800 40 43 5 33 36 run43x5 := by decide +kernel

theorem closed43x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 43 8800 40)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run43x5_ok h.hd

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Wide
end

