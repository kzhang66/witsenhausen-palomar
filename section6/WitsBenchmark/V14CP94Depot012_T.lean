/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP94Depot011
public import WitsBenchmark.V14CP94Depot010
public import WitsBenchmark.BP_V14CP94Depot007_M

@[expose] public section

/- V14NewAtlasCredit27 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Parameters Local Local.Low TableBound Trace Packet Central Saving
open Saving.Hard.Price.Acc
set_option maxHeartbeats 12000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {d x V : ℝ} {i j : ℕ}


def receipt27 (j : ℕ) := ((Quarter.saved j:ℝ)-1)/10^9

theorem obtain_credit (hj : 194 ≤ j) (hu : j < 800) :
    ∃ t > 0, receipt27 j ≤ ((step j)^2*shortSum (step (j+1)) t-0.27)/t := by
  rcases (Quarter.payments _ hj hu).1 with h|⟨w,e,h,n,g,ht,he⟩
  · refine ⟨10^9,by norm_num,?_⟩
    rw [receipt27,h,Nat.cast_zero]
    have hh := (short_lower (show (0:ℝ)<10^9 by norm_num) (step (j+1))).1
    apply div_le_div_of_nonneg_right _ (by norm_num)
    norm_num at hh ⊢
    linarith only [mul_nonneg (sq_nonneg (step j)) hh]
  obtain ⟨hw,hs⟩ := short_price ht
  have hh : (270000000*(10:ℝ)^18+(Quarter.saved j:ℝ)*w)*2500000*(Saving.Hard.Price.Acc.Q:ℝ) ≤
      10^9*10^18*(j:ℝ)*j*h*g := by
    unfold Quarter.funds at he
    exact_mod_cast he
  refine ⟨payment w,hw,?_⟩
  rw [le_div_iff₀ hw,le_sub_iff_add_le]
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  have hw' := mul_nonneg (Nat.cast_nonneg (α:=ℝ) w) (Nat.cast_nonneg (α:=ℝ) Saving.Hard.Price.Acc.Q)
  unfold receipt27 step readQ payment
  have hq := qpos
  field_simp
  norm_num
  linarith only [hh,hw']

def cell (d : ℝ) (j : ℕ) :=
  price d (step j) + if j < 194 then -0.00384*(d+0.025)^2 else receipt27 j - 0.27

def ledger (d : ℝ) (j : ℕ) : ℤ := ⌊cell d j*10^9⌋

theorem ready (hv : V ≤ 0.27) (d : ℝ) :
    ∀ j < 800, ∃ t > 0, (ledger d j : ℝ)/10^9 ≤ entryFloor true V d (d+0.025) t j := by
  intro j hu
  have hb : (ledger d j : ℝ)/10^9 ≤ cell d j :=
    (div_le_iff₀ (by norm_num : (0:ℝ)<10^9)).mpr (Int.floor_le _)
  by_cases h : j < 194
  · refine ⟨1,one_pos,hb.trans ?_⟩
    rw [entryFloor,if_pos rfl]
    apply le_max_of_le_right
    rw [better,if_pos h,cell,if_pos h,Saving.second,price]
    have he := mul_le_mul_of_nonneg_left (Real.cos_le_one (freq*angle (d+0.025) (step j)))
      (show 0 ≤ 0.35-V+0.00384*(d+0.025)^2 by linarith only [hv,sq_nonneg (d+0.025)])
    linarith only [he]
  obtain ⟨t,ht,he⟩ := obtain_credit (Nat.le_of_not_lt h) hu
  refine ⟨t,ht,hb.trans ?_⟩
  rw [entryFloor,if_pos rfl,savedLower]
  apply le_max_of_le_left
  apply le_max_of_le_left
  have hh := div_le_div_of_nonneg_right
    (sub_le_sub_left hv ((step j)^2*shortSum (step (j+1)) t)) ht.le
  rw [cell,if_neg h,price,harmonicCell]
  linarith only [hh,hv,he]

theorem credit_bound (hj : 194 ≤ j) (hu : j < 800) :
    (0.04*step j+0.0004-0.0056*1.9)^2 ≤
      0.0456*(0.04*step j^2 + receipt27 j - 0.27 + 0.0056*1.9^2 - 0.0008*1.9 - 0.00000001) := by
  have h := (Quarter.payments _ hj hu).2
  unfold Quarter.Margin at h
  have hh := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at hh
  unfold step receipt27
  linarith only [hh]

def quadratic (d x : ℝ) := 0.0056*x^2 + 0.04*rightPiece d x

theorem score_le (hd : 1.9 ≤ d) (hx : d ≤ Saving.knot i) (hu : j < 800) :
    (Saving.score (ledger d) i j : ℝ)/10^9 ≤ quadratic d (Saving.knot i) := by
  have he : step (j+1) = step j + 0.01 := by unfold step;push_cast;ring
  have hr : cell d j - 0.00000001 ≤ (ledger d j:ℝ)/10^9 := by
    unfold ledger
    have q := Int.lt_floor_add_one (cell d j*10^9)
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 10^9)]
    rw [sub_mul]
    exact (sub_le_sub_left (by norm_num : (1:ℝ) ≤ 0.00000001*10^9) _).trans (sub_lt_iff_lt_add.mpr q).le
  rw [scale_score,he,quadratic,rightPiece,max_eq_left (sub_nonneg.mpr hx)]
  generalize Saving.knot i = s at *
  unfold cell price at hr
  by_cases hj : j < 194
  · rw [if_pos hj] at hr
    linarith only [hr,sq_nonneg (s-d-step j),sq_nonneg (d-1.9),sq_nonneg (s-d),
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hd),hd,hx]
  rw [if_neg hj] at hr
  have hc := credit_bound (Nat.le_of_not_lt hj) hu
  have hs := sq_nonneg (0.0456*(s-d)-(0.04*step j+0.0004-0.0056*1.9))
  linarith only [hr,hc,hs,sq_nonneg (d-1.9),
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hd),hd]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end
end

/- V14NewAtlasChord27 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 12000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {d x y V a b u v : ℝ} {i : ℕ}

theorem far_le (hd : 1.9 ≤ d) (hv : V ≤ 0.27) (hx : d ≤ x) :
    Saving.far V d x ≤ quadratic d x := by
  rw [Saving.far,quadratic,rightPiece,max_eq_left (sub_nonneg.mpr hx)]
  rcases le_total x 7.2 with hl|hl
  · have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show 2.7 ≤ max (d+8-x) 0 from le_max_of_le_left (by linarith only [hd,hl])) 2
    linarith only [hh,hv,sq_nonneg x]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7.2) hl 2
  linarith only [hh,hv,sq_nonneg (max (d+8-x) 0)]

theorem saved (hd : 1.9 ≤ d) (hv : V ≤ 0.27) (hi : i ≤ 320) :
    savedCeil true V d (ledger d) i ≤ quadratic d (Saving.knot i) := by
  rcases le_total (Saving.knot i) d with hx|hx
  · apply (short_upper (ledger d) V hx).trans
    unfold quadratic rightPiece
    linarith only [sq_nonneg (Saving.knot i),sq_nonneg (max (Saving.knot i-d) 0)]
  have hh : (winningScore (ledger d) i:ℝ)/10^9 ≤ quadratic d (Saving.knot i) := by
    rw [winningScore,Int.cast_max,Int.cast_zero,←max_div_div_right (by positivity),zero_div]
    exact max_le (by unfold quadratic rightPiece; positivity)
      (score_le hd hx (Nat.lt_succ_of_le (exact_integer (ledger d) hi).1.2.1))
  have he := max_le hh (far_le hd hv hx)
  unfold savedCeil
  dsimp only
  split
  · exact (min_le_left _ _).trans he
  exact he

def envelope (d x : ℝ) :=
   0.0056*rightPiece 0 x + 0.04*rightPiece d x + 0.000114 + 0.2*rightPiece 8 x

theorem hinge (d x y : ℝ) :
    rightPiece d y ≤ rightPiece d x + 2*max (x-d) 0*(y-x) + (y-x)^2 := by
  unfold rightPiece
  rcases le_total d x with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    rcases le_total d y with h'|h'
    · rw [max_eq_left (sub_nonneg.mpr h')];exact le_of_eq (by ring)
    rw [max_eq_right (sub_nonpos.mpr h')]
    linarith only [sq_nonneg (y-d)]
  rw [max_eq_right (sub_nonpos.mpr h)]
  rcases le_total d y with h'|h'
  · rw [max_eq_left (sub_nonneg.mpr h')]
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h') (sub_le_sub_left h y) 2]
  rw [max_eq_right (sub_nonpos.mpr h')]
  linarith only [sq_nonneg (y-x)]

def tangent (d x : ℝ) := 0.0112*x + 0.08*max (x-d) 0

theorem at_edge (hx : 0 ≤ x) (hy : |y-x| ≤ 0.05) :
    quadratic d y ≤ envelope d x + tangent d x*(y-x) := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hs
  rw [quadratic,envelope,tangent,show rightPiece 0 x=x^2 by simp [rightPiece,max_eq_left hx]]
  have hr : 0 ≤ rightPiece 8 x := sq_nonneg _
  linarith only [hs,hr,hinge d x y]

theorem interpolate (ha : 0 ≤ a) (hab : a < b) (hs : b ≤ a+0.05)
    (hl : a ≤ x) (hr : x ≤ b) (hu : u ≤ quadratic d a) (hv : v ≤ quadratic d b) :
    Saving.chord a b u v x ≤ envelope d x := by
  have ht := sub_pos.mpr hab
  have h₀ := ha.trans hl
  have hl' := hu.trans (at_edge h₀ (abs_le.mpr ⟨by linarith only [hs,hr],by linarith only [hl]⟩))
  have hr' := hv.trans (at_edge h₀ (abs_le.mpr ⟨by linarith only [hr],by linarith only [hs,hl]⟩))
  unfold Saving.chord
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left hl' (div_nonneg (sub_nonneg.mpr hr) ht.le))
    (mul_le_mul_of_nonneg_left hr' (div_nonneg (sub_nonneg.mpr hl) ht.le))) ?_
  apply le_of_eq
  field_simp
  ring

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end
end

/- V14NewAtlasIntegral27 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 12000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {d x V r : ℝ} {i : ℕ}

theorem integrable (p : Parameters) (r d : ℝ) :
    Integrable (fun x => envelope d (x-r)) p.source :=
  ((((right_integrable p r 0).const_mul _).add
    ((right_integrable p r d).const_mul _)).add (integrable_const _)).add
      ((right_integrable p r 8).const_mul _)

theorem hats_le (hp : p.σ=5) (hd : 1.9 ≤ d) (hv : V ≤ 0.27) (r : ℝ) (hi : i ≤ 320) :
    Saving.hats p r (savedCeil true V d (ledger d)) i +
      (∫ x in Ioi (r+Saving.knot i), envelope d (x-r) ∂p.source) ≤
        ∫ x in Ioi r, envelope d (x-r) ∂p.source := by
  induction i with
  | zero => simp [Saving.hats,Saving.knot]
  | succ i ih =>
    have hh := integrable p r d
    have hl := rise i
    have ht := ih (by omega)
    obtain ⟨hc,he⟩ := Saving.hat_integral hp r
      (savedCeil true V d (ledger d) i)
      (savedCeil true V d (ledger d) (i+1)) hl.le
    rw [Saving.split_tail hh (show r+Saving.knot i ≤ r+Saving.knot (i+1) by linarith only [hl])] at ht
    rw [Saving.hats,Finset.sum_range_succ,add_assoc,←he]
    refine le_trans (add_le_add le_rfl (add_le_add ?_ le_rfl)) ht
    apply setIntegral_mono_on hc.integrableOn hh.integrableOn measurableSet_Ioc
    intro x hx
    exact interpolate (by unfold Saving.knot; positivity) hl (span i)
      (by linarith only [hx.1]) (by linarith only [hx.2]) (saved hd hv (by omega)) (saved hd hv hi)

theorem tail_le (hv : V ≤ 0.27) (hx : 16 ≤ x) :
    V+0.04*x^2 ≤ envelope d x := by
  have hh := pow_le_pow_left₀ (show 0 ≤ x/2 by linarith only [hx])
    (show x/2 ≤ max (x-8) 0 from le_max_of_le_left (by linarith only [hx])) 2
  have hp := pow_le_pow_left₀ (by norm_num) hx 2
  unfold envelope rightPiece
  linarith only [hv,hh,hp,sq_nonneg (max (x-0) 0),sq_nonneg (max (x-d) 0)]

theorem effort (hp : p.σ=5) (r : ℝ) (hd : 0 ≤ d) :
    (∫ x in Ioi r, rightPiece d (x-r) ∂p.source)/tail p r = rightEffort p r d := by
  have h := trial_right hp r hd
  rw [conditional_formula] at h
  exact h

theorem mean (hp : p.σ=5) (hd : 1.9 ≤ d) (r : ℝ) :
    (∫ x in Ioi r, envelope d (x-r) ∂p.source)/tail p r =
      0.0056*rightEffort p r 0 + 0.04*rightEffort p r d + 0.000114 + 0.2*rightEffort p r 8 := by
  have h := (right_integrable p r 0).const_mul (0.0056:ℝ)
  have g := (right_integrable p r d).const_mul (0.04:ℝ)
  have l := (right_integrable p r 8).const_mul (0.2:ℝ)
  have t : Integrable (fun _ : ℝ => (0.000114:ℝ)) p.source := integrable_const _
  have hg : Integrable (fun x => 0.0056*rightPiece 0 (x-r) + 0.04*rightPiece d (x-r)) p.source := h.add g
  have hgt : Integrable (fun x => 0.0056*rightPiece 0 (x-r) + 0.04*rightPiece d (x-r) + 0.000114) p.source := hg.add t
  unfold envelope
  rw [integral_add hgt.integrableOn l.integrableOn,
    integral_add hg.integrableOn t.integrableOn,integral_add h.integrableOn g.integrableOn,
    integral_const_mul,integral_const_mul,integral_const_mul,setIntegral_const,smul_eq_mul,
    add_div,add_div,add_div,mul_div_assoc (0.0056:ℝ),mul_div_assoc (0.04:ℝ),mul_div_assoc (0.2:ℝ),
    effort hp r le_rfl,effort hp r (by linarith only [hd] : 0 ≤ d),effort hp r (by norm_num : (0:ℝ) ≤ 8)]
  change _ + tail p r * 0.000114 / tail p r + _ = _
  rw [mul_div_cancel_left₀ _ (tpos p r).ne']

theorem average (hp : p.σ=5) (hd : 1.9 ≤ d) (hv : V ≤ 0.27) (r : ℝ) :
    Saving.Aupper p r V (savedCeil true V d (ledger d)) ≤
      0.0056*rightEffort p r 0 + 0.04*rightEffort p r d + 0.000114 + 0.2*rightEffort p r 8 := by
  have hh := hats_le hp hd hv r (le_refl 320)
  rw [show Saving.knot 320 = 16 by norm_num [Saving.knot]] at hh
  obtain ⟨hi,he⟩ := after_integral hp r V
  have hz : after p r V ≤ ∫ x in Ioi (r+16), envelope d (x-r) ∂p.source := by
    rw [←he]
    apply setIntegral_mono_on hi.integrableOn (integrable p r d).integrableOn measurableSet_Ioi
    intro x hx
    exact tail_le hv (by linarith only [mem_Ioi.mp hx])
  exact (div_le_div_of_nonneg_right ((add_le_add le_rfl hz).trans hh) (tpos p r).le).trans_eq (mean hp hd r)

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end
end

/- V14NewAtlasExclude27 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
open Rapid (radius width rightRate rightCost tail_price rate_right)
open Calc.RayCap (thousand round_up)
set_option maxHeartbeats 15000000
set_option maxRecDepth 26000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k r d a b u h C E : ℕ} {next : Bool}



def charge (r t : ℕ) := thousand (Calc.charge r (r+t))+1

def Strict (q : Quote) (k r d h E C F : ℕ) : Prop :=
  1000000*k*q.l + 100000000*q.p +
    Saving.Hard.Price.scale*(200*q.j*(d+r+300)+2500*q.j^2+560*E+4000*C+11400+20000*F) <
  1000000*k*Saving.Hard.Price.scale + Saving.Hard.Price.scale*(200*q.j*h)

def Hit (q : Quote) (next : Bool) (s i j k : ℕ) : Prop :=
  let r := radius s j
  let d := width i j
  35 ≤ q.m ∧ 20*q.m ≤ FineGate.Force.spanGap i j ∧ j ≤ i ∧ i ≤ 416 ∧
  k ≤ q.k ∧ next = true ∧ k ≤ 26 ∧ 1900 ≤ d ∧
  Strict q k r d (rightRate r) (charge r 0) (charge r d) (charge r 8000)

instance (q : Quote) (next : Bool) (s i j k : ℕ) : Decidable (Hit q next s i j k) := by
  unfold Hit Strict
  infer_instance

theorem scalar {F : ℕ} (hm : Strict q k r d h E C F) :
    0 < (1-asDyadic q.l)*floorV k-asDyadic q.p-
      0.08*((q.j:ℝ)/40)*(pt d+0.025-(pt h-pt (r+275)))-
      0.04*((q.j:ℝ)/40)^2-(0.0056*pt E+0.04*pt C+0.000114+0.2*pt F) := by
  have hn := Nat.cast_lt (α:=ℝ) |>.mpr hm
  unfold asDyadic floorV pt
  norm_num [Saving.Hard.Price.scale] at hn
  push_cast
  linarith only [hn]

theorem charge_le (hp : p.σ=5) (hr : 0 < r) (d : ℕ) :
    rightEffort p (pt r) (pt d) ≤ pt (charge r d) :=
  (Calc.charge_upper hp hr (Nat.le_add_right r d)
    (by unfold pt;push_cast;ring : pt r+pt d=pt (r+d))).trans (round_up _).le

theorem average_bound {V : ℝ} (hp : p.σ=5) (hr : 0 < r) (hd : 1.9 ≤ pt d) (hv : V ≤ 0.27) :
    Saving.Aupper p (pt r) V (savedCeil true V (pt d) (ledger (pt d))) ≤
      0.0056*pt (charge r 0)+0.04*pt (charge r d)+0.000114+0.2*pt (charge r 8000) := by
  have g := charge_le hp hr 0
  have l := charge_le hp hr 8000
  rw [show pt 0 = 0 by norm_num [pt]] at g
  rw [show pt 8000 = 8 by norm_num [pt]] at l
  exact (average hp hd hv (pt r)).trans (by linarith only [g,charge_le hp hr d,l])

variable {m L β ξ c y w : ℝ}

theorem reject (hp : p.σ=5) (hq : Good q) (hh : Hit q next s i j k) :
    ¬Necessary p next s i j k m L β ξ c y w := by
  intro hn
  obtain ⟨hm,hg,hij,hi,hk,rfl,hk',hl,hfi⟩ := hh
  obtain ⟨_,hi',_,_,hj',hk₀⟩ := hn.indices
  have hg' : (q.m:ℝ)/10 ≤ gapFloor i j := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hg
    push_cast at hx
    apply le_trans _ (FineGate.Force.span_lower hi' hj')
    linarith only [hx]
  have h₁ : 3.5 ≤ gapFloor i j := by
    have hx : (35:ℝ) ≤ q.m := by exact_mod_cast hm
    linarith only [hx,hg']
  have h₂ : gapFloor i j ≤ 10.4 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    have hy : 0 ≤ slopeEdge j := by unfold slopeEdge Saving.Near.rate;split <;> norm_num
    have hz := mul_nonneg hy (show 0 ≤ node j+0.025 by unfold node;positivity)
    unfold gapFloor
    have hi'' : node i ≤ 10.4 := by unfold node;linarith only [hx]
    linarith only [hz,hi'']
  have h₃ : floorV k+0.01 ≤ ((q.k:ℝ)+1)/100 := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hk
    unfold floorV
    linarith only [hx]
  have h₄ : floorV k+0.01 ≤ 0.27 := by
    have hx : (k:ℝ) ≤ 26 := by exact_mod_cast hk'
    unfold floorV
    linarith only [hx]
  have h₅ : true = true → floorV k+0.01 ≤ 0.35 :=
    fun _ => h₄.trans (by norm_num)
  have hd₁ : 0 ≤ floorD i j := by
    unfold floorD node
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by norm_num))
  have hd₂ : floorD i j+0.025 ≤ 32 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    unfold floorD node
    linarith only [hx,Nat.cast_nonneg (α:=ℝ) j]
  have hd : floorD i j = pt (width i j) := by
    unfold floorD node pt width
    rw [Nat.cast_mul,Nat.cast_sub hij]
    push_cast
    ring
  have hr : centerLo s+node j=pt (radius s j) := by
    unfold centerLo node pt radius
    push_cast
    ring
  have hr' : centerHi s+(node j+0.025)=pt (radius s j+275) := by
    unfold centerHi centerLo node pt radius
    push_cast
    ring
  obtain ⟨ht₁,ht₂,hb₁,hb₂,hb₃⟩ := allowed hq
  obtain ⟨H,W,hh₁,hh₂,hpay⟩ := paid hq hg' h₃
  have hlim := (hn.saving hd₁ hd₂ h₅ _ (ready h₄ _)).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hd,hr,hr'] at hlim
  have hdc : 1.9 ≤ pt (width i j) := by
    have he : (1900:ℝ) ≤ width i j := by exact_mod_cast hl
    unfold pt
    linarith only [he]
  have hav := average_bound (p:=p) (r:=radius s j) hp
    (by unfold radius;omega) hdc h₄
  have hh := mul_le_mul_of_nonneg_left (rate_right hp (radius s j))
    (show 0 ≤ 0.08*((q.j:ℝ)/40) by positivity)
  unfold Calc.rate at hh
  linarith only [hlim,hav,hh,hpay,scalar hfi]


theorem exclude (hp : p.σ=5) (hq : Good q) (hh : Hit q next s i j k) :
    ¬FineGate.Settle.Checks p next s i j k m L β ξ c := by
  intro hh'
  obtain ⟨y,w,h⟩ := FineGate.Settle.iff_checks.mpr hh'
  exact reject hp hq hh h

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end
end

/- V14NewAtlasRegions27 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
open Rapid (radius width rightRate rightCost tail_price rate_right)
open Calc.RayCap (thousand round_up)
set_option maxHeartbeats 15000000
set_option maxRecDepth 26000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k r d a b u h C E : ℕ} {next : Bool}




open Rapid (mean_order price_order)
variable {K R D : ℕ} {m L β ξ c y w : ℝ}
private theorem p94_120_pt_le {a b : ℕ} (h : a ≤ b) : pt a ≤ pt b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)


def Region (q : Quote) (K r R d D : ℕ) : Prop :=
  35 ≤ q.m ∧ 0 < r ∧ 1900 ≤ d ∧
  Strict q K R D (rightRate R) (charge r 0) (charge r d) (charge r 8000)

instance (q : Quote) (K r R d D : ℕ) : Decidable (Region q K r R d D) := by
  unfold Region Strict
  infer_instance

theorem regional_mean (hp : p.σ=5) (h : Region q K r R d D) {ρ δ : ℕ}
    (hr : r ≤ ρ) (hd : d ≤ δ) {V : ℝ} (hv : V ≤ 0.27) :
    Saving.Aupper p (pt ρ) V (savedCeil true V (pt δ) (ledger (pt δ))) ≤
      0.0056*pt (charge r 0)+0.04*pt (charge r d)+0.000114+0.2*pt (charge r 8000) := by
  have h₀ : 1.9 ≤ pt δ := by
    have he : (1900:ℝ) ≤ δ := by exact_mod_cast h.2.2.1.trans hd
    unfold pt
    linarith only [he]
  have hr' := h.2.1
  have g := (price_order hp (p94_120_pt_le hr) (show 0 ≤ pt 0 by unfold pt; positivity) le_rfl).trans
    (charge_le hp hr' 0)
  have l := (price_order hp (p94_120_pt_le hr) (show 0 ≤ pt 8000 by unfold pt; positivity) le_rfl).trans
    (charge_le hp hr' 8000)
  have e := (price_order hp (p94_120_pt_le hr) (show 0 ≤ pt d by unfold pt; positivity) (p94_120_pt_le hd)).trans
    (charge_le hp hr' d)
  rw [show pt 0 = 0 by norm_num [pt]] at g
  rw [show pt 8000 = 8 by norm_num [pt]] at l
  exact (average hp h₀ hv (pt ρ)).trans (by linarith only [g,e,l])

theorem reject_region (hp : p.σ=5) (hq : Good q) (h : Region q K r R d D)
    (hg : 20*q.m ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hi : i ≤ 416)
    (hr₁ : r ≤ radius s j) (hr₂ : radius s j ≤ R)
    (hlo : d ≤ width i j) (hhi : width i j ≤ D)
    (hk₁ : K ≤ k) (hk : k ≤ q.k) (hk' : k ≤ 26) :
    ¬Necessary p true s i j k m L β ξ c y w := by
  intro hn
  have hm := h.1
  obtain ⟨_,hi',_,_,hj',hk₀⟩ := hn.indices
  have hg' : (q.m:ℝ)/10 ≤ gapFloor i j := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hg
    push_cast at hx
    apply le_trans _ (FineGate.Force.span_lower hi' hj')
    linarith only [hx]
  have h₁ : 3.5 ≤ gapFloor i j := by
    have hx : (35:ℝ) ≤ q.m := by exact_mod_cast hm
    linarith only [hx,hg']
  have h₂ : gapFloor i j ≤ 10.4 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    have hy : 0 ≤ slopeEdge j := by unfold slopeEdge Saving.Near.rate;split <;> norm_num
    have hz := mul_nonneg hy (show 0 ≤ node j+0.025 by unfold node;positivity)
    unfold gapFloor
    have hi'' : node i ≤ 10.4 := by unfold node;linarith only [hx]
    linarith only [hz,hi'']
  have h₃ : floorV k+0.01 ≤ ((q.k:ℝ)+1)/100 := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hk
    unfold floorV
    linarith only [hx]
  have h₄ : floorV k+0.01 ≤ 0.27 := by
    have hx : (k:ℝ) ≤ 26 := by exact_mod_cast hk'
    unfold floorV
    linarith only [hx]
  have h₅ : true = true → floorV k+0.01 ≤ 0.35 :=
    fun _ => h₄.trans (by norm_num)
  have hd₁ : 0 ≤ floorD i j := by
    unfold floorD node
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by norm_num))
  have hd₂ : floorD i j+0.025 ≤ 32 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    unfold floorD node
    linarith only [hx,Nat.cast_nonneg (α:=ℝ) j]
  have hd : floorD i j = pt (width i j) := by
    unfold floorD node pt width
    rw [Nat.cast_mul,Nat.cast_sub hij]
    push_cast
    ring
  have hr : centerLo s+node j=pt (radius s j) := by
    unfold centerLo node pt radius
    push_cast
    ring
  have hr' : centerHi s+(node j+0.025)=pt (radius s j+275) := by
    unfold centerHi centerLo node pt radius
    push_cast
    ring
  obtain ⟨ht₁,ht₂,hb₁,hb₂,hb₃⟩ := allowed hq
  obtain ⟨H,W,hh₁,hh₂,hpay⟩ := paid hq hg' h₃
  have hlim := (hn.saving hd₁ hd₂ h₅ _ (ready h₄ _)).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hd,hr,hr'] at hlim
  have hav := regional_mean hp h hr₁ hlo h₄
  have hu := mean_order hp (p94_120_pt_le (Nat.add_le_add_right hr₂ 275))
  have hs := (sub_le_sub_left (rate_right hp R) 0)
  have hd₃ := p94_120_pt_le hhi
  have hm₁ : pt (width i j)+0.025-(Calc.rate p (pt (radius s j+275))-pt (radius s j+275)) ≤
      pt D+0.025-(pt (rightRate R)-pt (R+275)) := by
    linarith only [hd₃,hu,hs]
  have ho := mul_le_mul_of_nonneg_left hm₁
    (show 0 ≤ 0.08*((q.j:ℝ)/40) by positivity)
  have hv := mul_le_mul_of_nonneg_left
    (show floorV K ≤ floorV k from div_le_div_of_nonneg_right (Nat.cast_le.mpr hk₁) (by norm_num))
    (sub_nonneg.mpr hb₃)
  unfold Calc.rate at ho
  linarith only [hlim,hav,ho,hpay,hv,scalar h.2.2.2]


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end
end

/- V14NewAtlasSlice -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
open Rapid (radius width rightRate rightCost tail_price rate_right)
open Calc.RayCap (thousand round_up)
set_option maxHeartbeats 15000000
set_option maxRecDepth 26000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k r d a b u h C E : ℕ} {next : Bool}




open Rapid (mean_order price_order)
variable {K R D : ℕ} {m L β ξ c y w : ℝ}
theorem reject_slice (hp : p.σ=5) (hq : Good q) (h : Region q K r R d D)
    (hg : 20*q.m ≤ FineGate.Force.spanGap i j) (hij : j ≤ i) (hi : i < j+225)
    (hr₁ : r ≤ Rapid.radius s j) (hr₂ : Rapid.radius s j ≤ R)
    (hlo : d ≤ width i j) (hhi : width i j ≤ D)
    (hk₁ : K ≤ k) (hk : k ≤ q.k) (hk' : k ≤ 26) :
    ¬Necessary p true s i j k m L β ξ c y w := by
  intro hn
  have hm := h.1
  obtain ⟨_,hi',_,_,hj',hk₀⟩ := hn.indices
  have hg' : (q.m:ℝ)/10 ≤ gapFloor i j := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hg
    push_cast at hx
    apply le_trans _ (FineGate.Force.span_lower hi' hj')
    linarith only [hx]
  have h₁ : 3.5 ≤ gapFloor i j := by
    have hx : (35:ℝ) ≤ q.m := by exact_mod_cast hm
    linarith only [hx,hg']
  have h₂ : gapFloor i j ≤ 10.4 := by
    have hx : (i:ℝ) ≤ j+224 := by exact_mod_cast (show i ≤ j+224 by omega)
    have hy : (j:ℝ) ≤ 229 := by exact_mod_cast hj'
    unfold gapFloor slopeEdge Saving.Near.rate node
    split <;> linarith only [hx,hy,Nat.cast_nonneg (α:=ℝ) j]
  have h₃ : floorV k+0.01 ≤ ((q.k:ℝ)+1)/100 := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hk
    unfold floorV
    linarith only [hx]
  have h₄ : floorV k+0.01 ≤ 0.27 := by
    have hx : (k:ℝ) ≤ 26 := by exact_mod_cast hk'
    unfold floorV
    linarith only [hx]
  have h₅ : true = true → floorV k+0.01 ≤ 0.35 :=
    fun _ => h₄.trans (by norm_num)
  have hd₁ : 0 ≤ floorD i j := by
    unfold floorD node
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by norm_num))
  have hd₂ : floorD i j+0.025 ≤ 32 := by
    have hx : (i:ℝ) ≤ j+224 := by exact_mod_cast (show i ≤ j+224 by omega)
    unfold floorD node
    linarith only [hx,Nat.cast_nonneg (α:=ℝ) j]
  have hd : floorD i j = pt (width i j) := by
    unfold floorD node pt width
    rw [Nat.cast_mul,Nat.cast_sub hij]
    push_cast
    ring
  have hr : centerLo s+node j=pt (Rapid.radius s j) := by
    unfold centerLo node pt radius
    push_cast
    ring
  have hr' : centerHi s+(node j+0.025)=pt (Rapid.radius s j+275) := by
    unfold centerHi centerLo node pt radius
    push_cast
    ring
  obtain ⟨ht₁,ht₂,hb₁,hb₂,hb₃⟩ := allowed hq
  obtain ⟨H,W,hh₁,hh₂,hpay⟩ := paid hq hg' h₃
  have hlim := (hn.saving hd₁ hd₂ h₅ _ (ready h₄ _)).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hd,hr,hr'] at hlim
  have hav := regional_mean hp h hr₁ hlo h₄
  have hh : pt (Rapid.radius s j+275) ≤ pt (R+275) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_right hr₂ 275)) (by norm_num)
  have hu := mean_order hp hh
  have hs := (sub_le_sub_left (rate_right hp R) 0)
  have hd₃ : pt (width i j) ≤ pt D := div_le_div_of_nonneg_right (Nat.cast_le.mpr hhi) (by norm_num)
  have hm₁ : pt (width i j)+0.025-(Calc.rate p (pt (Rapid.radius s j+275))-pt (Rapid.radius s j+275)) ≤
      pt D+0.025-(pt (rightRate R)-pt (R+275)) := by
    linarith only [hd₃,hu,hs]
  have ho := mul_le_mul_of_nonneg_left hm₁
    (show 0 ≤ 0.08*((q.j:ℝ)/40) by positivity)
  have hv := mul_le_mul_of_nonneg_left
    (show floorV K ≤ floorV k from div_le_div_of_nonneg_right (Nat.cast_le.mpr hk₁) (by norm_num))
    (sub_nonneg.mpr hb₃)
  unfold Calc.rate at ho
  linarith only [hlim,hav,ho,hpay,hv,scalar h.2.2.2]



open FineGate.Force (spanGap)

theorem offset_le (hh : priceGate i j k) (hj : j ≤ i) (hk : 22 ≤ k) : i ≤ 2*j := by
  have h : 400*(k:ℤ)+(if 0 ≤ (i:ℤ)-j then ((i:ℤ)-j)^2 else ((i:ℤ)-j+1)^2) <
      8800+((j:ℤ)+1)^2 := hh.2.1
  rw [if_pos (by omega : 0 ≤ (i:ℤ)-j)] at h
  by_contra! he
  have hx := pow_le_pow_left₀ (show (0:ℤ) ≤ j+1 by omega) (show (j:ℤ)+1 ≤ (i:ℤ)-j by omega) 2
  omega

def Clear (r R d D f F M : ℕ) : Prop :=
  ∀ {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ},
  p.σ=5 → j ≤ i → i < j+225 → 22 ≤ k → k ≤ 26 →
  M ≤ spanGap i j → r ≤ Rapid.radius s j → Rapid.radius s j ≤ R →
  d ≤ i-j → i-j ≤ D → f ≤ k → k ≤ F → ¬Necessary p true s i j k m L β ξ c y w

variable {f F M t : ℕ}
theorem cover (hq : Good q) (hl : Region q f r R (25*d) (25*D))
    (hg : 20*q.m ≤ max M (9*d-1)) (hk : F ≤ q.k) : Clear r R d D f F M := by
  intro p s i j k m L β ξ c y w hp hj hi hv hu hm ha hb hd he hf hF hn
  have hl' := offset_le hn.gate hj hv
  have hz : 20*q.m ≤ spanGap i j := by unfold spanGap at *;omega
  exact reject_slice hp hq hl hz hj hi ha hb (by unfold width;omega)
    (by unfold width;omega) hf (hF.trans hk) hu hn

theorem radius_split (t : ℕ) (ha : Clear r t d D f F M)
    (hb : Clear t R d D f F M) : Clear r R d D f F M := by
  intro p s i j k m L β ξ c y w hp hj hi hv hu hm hr hR hd hD hf hF hn
  rcases le_total (Rapid.radius s j) t with h|h
  · exact ha hp hj hi hv hu hm hr h hd hD hf hF hn
  exact hb hp hj hi hv hu hm h hR hd hD hf hF hn

theorem offset_split (t : ℕ) (ha : Clear r R d t f F M)
    (hb : Clear r R (t+1) D f F M) : Clear r R d D f F M := by
  intro p s i j k m L β ξ c y w hp hj hi hv hu hm hr hR hd hD hf hF hn
  by_cases h : i-j ≤ t
  · exact ha hp hj hi hv hu hm hr hR hd h hf hF hn
  exact hb hp hj hi hv hu hm hr hR (by omega) hD hf hF hn

theorem risk_split (t : ℕ) (ha : Clear r R d D f t M)
    (hb : Clear r R d D (t+1) F M) : Clear r R d D f F M := by
  intro p s i j k m L β ξ c y w hp hj hi hv hu hm hr hR hd hD hf hF hn
  by_cases h : k ≤ t
  · exact ha hp hj hi hv hu hm hr hR hd hD hf h hn
  exact hb hp hj hi hv hu hm hr hR hd hD (by omega) hF hn

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Second.Risk27
end
end

/- V14NewAtlasPosition20 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 28000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k : ℕ}
variable {r a q u m L β ξ c y v : ℝ}


theorem outer_position {next : Bool} (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hj : 66 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) :
    j+79 ≤ i ∧ i < j+225 ∧ 93 ≤ j ∧ 920 ≤ spanGap i j ∧
    22325 ≤ Gain.Rapid.radius s j ∧ Gain.Rapid.radius s j ≤ 46500 := by
  have hb : Broad s m := Or.inl (by omega)
  have h₁ := wide_over_230 hp hr (broad_wide hb) hj hn
  have h₂ := positioned hp hr hb hj hk hn
  have hd : 79 ≤ stride s := by unfold stride;split_ifs <;> omega
  have hg : 920 ≤ separation s := by unfold separation;split_ifs <;> omega
  have hL := Calc.Ray.length_limit hp hr hn
  have hu : lengthMilli s i ≤ 6100 := by unfold lengthMilli;split_ifs <;> decide
  obtain ⟨ht,_,_,_,hj',_⟩ := hn.indices
  unfold Position at h₂
  unfold spanGap Gain.Rapid.radius
  omega

theorem medium_position (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hs : 40 ≤ s) (hs' : s < 60) (hj : 66 ≤ j) (hk : k < 27) (hv : 22 ≤ k)
    (hn : Necessary p true s i j k m L β ξ c y v) :
    j+79 ≤ i ∧ i < j+225 ∧ i-j ≤ 217 ∧ 920 ≤ spanGap i j ∧
    22325 ≤ Gain.Rapid.radius s j ∧ Gain.Rapid.radius s j ≤ 30500 ∧
    (192 ≤ i-j → 24750 ≤ Gain.Rapid.radius s j) ∧
    (209 ≤ i-j → 28000 ≤ Gain.Rapid.radius s j) := by
  obtain ⟨hl,hu,_,hg,ha,_⟩ := outer_position hp hr hs hj hk hn
  have he := Gain.Second.Risk27.offset_le hn.gate (by omega) hv
  have hq : j ≤ 217 := by
    have he := hn.early hs'
    unfold node at he
    have hx : (j:ℝ) < 218 := by linarith only [he]
    have hy : j < 218 := by exact_mod_cast hx
    omega
  have hm := Calc.Ray.length_limit hp hr hn
  refine ⟨hl,hu,by omega,hg,ha,?_,?_,?_⟩
  · unfold Gain.Rapid.radius; omega
  · unfold Gain.Rapid.radius; omega
  · intro hd
    have hL : 960 < 10*s+i := by
      unfold lengthMilli at hm
      split_ifs at hm <;> omega
    unfold Gain.Rapid.radius
    omega

theorem outer_data (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i j k q (u-(a+q)) (R (p.fit T) u))
    (hj : 93 ≤ j) (hg₀ : 920 ≤ spanGap i j) (hl : j+79 ≤ i) (hl' : i < j+225)
    (hv : R (p.fit T) u < 0.27) :
    SecondData T (R (p.fit T)) (a+q) u := by
  have h₀ : 2.30 < q := by
    have hx : (93:ℝ) ≤ j := by exact_mod_cast hj
    have hy := hh.qCell.1
    unfold node at hy
    linarith only [hx,hy]
  have hg : 4.2 < u-leftSignal T (a+q) := by
    have he := (gap_valid hh hq (show u-a=u-(a+q)+q by ring) hc.gap).1
    have ha' := (span_lower hh.signal.1 hh.offset.2).trans he
    have hu' : (855:ℝ) ≤ spanGap i j := by
      exact_mod_cast (show 855 ≤ spanGap i j by omega)
    linarith only [ha',hu']
  have hd : u-(a+q) ∈ Ico (1.9:ℝ) 5.85 := by
    have he : (j:ℝ)+79 ≤ i := by exact_mod_cast hl
    have hy : (i:ℝ) < j+225 := by exact_mod_cast hl'
    have hx := hh.dCell
    unfold floorD node at hx
    exact ⟨by linarith only [he,hx.1],by linarith only [hy,hx.2]⟩
  have hu := (Saving.trace_after_pass ht hk hc.chosen hd.1 hv).1
  have he : a+q ∈ Icc (12.4:ℝ) 46.75 :=
    ⟨by linarith only [hi.first,h₀],by linarith only [ha,ho.upper]⟩
  have hh' := Incoming.continuation_row3 ht hp hk (r:=a+q)
    ⟨he.1,by linarith only [he.2]⟩
    (by rw [hu]; exact ⟨hd.1,by linarith only [hd.2]⟩)
    (by rw [hu];exact hv.le) (by rw [hu];exact hg.le)
  have hT := (Remote.canonical_policy ht).opt
  rw [hk] at hT
  obtain ⟨b,hb,hb',h₁,hs,_,_,hm⟩ := Saving.after_join (actual ht) hT hh' hu
    (by linarith only [hd.1]) hd.2
  exact ⟨hu,hv,hd,he,fun x hz => hs x ⟨hz.1,by linarith only [hb',hz.2]⟩,hm,b,hb,hb',h₁⟩


theorem actual_outer (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u) (hz : 20 ≤ a)
    (hv : R (p.fit T) u < 0.27) :
    ∃ s i j k : ℕ, 40 ≤ s ∧ k < 27 ∧ 93 ≤ j ∧
      TieBox i j k q (u-(a+q)) (R (p.fit T) u) ∧
      ∃ m L β ξ c y v : ℝ, RowCode s m L β ξ c ∧ Necessary p true s i j k m L β ξ c y v := by
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [hz] : 10 ≤ a) ha
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have hr := row_code hb h₄ h₆
  have hn := necessary ht hp hk hi ho hs he hb h₆ ((Wits.Gaussian.V14.E5.located ht hk hp).1.vertex a hi.center)
    hq hu hc hh (next:=false) (by simp)
  have hj := first_possible (active_cell ht hi.risk hq hc hh hn)
  have hj' := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans hj
  have hk' : k < 27 := by
    have hx := hh.vCell.1
    unfold floorV at hx
    exact_mod_cast (show (k:ℝ) < 27 by linarith only [hx,hv])
  have hs' : 40 ≤ s := le_of_not_gt (fun h => not_lt.mpr hz (h₄.mp h))
  obtain ⟨hl,hl',hj₁,hg₀,_⟩ := outer_position hp hr hs' hj' hk' hn
  have hk₂ : p.k^2=0.04 := by rw [hk];norm_num
  have hp' := outer_data ht hp hk₂ hi ha ho hq hc hh hj₁ hg₀ hl hl' hv
  exact ⟨s,i,j,k,hs',hk',hj₁,hh,_,_,_,_,_,_,_,hr,upgrade ht hp hk₂ he hq hc hh hp' hn⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end
end

/- V14NewAtlasZonedCell -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 28000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {s i j k : ℕ}
variable {r a q u m L β ξ c y v : ℝ}


theorem zone_broad (hz : Zone r a) (he : a ≤ centerHi s)
    (hb : Bands a (a-r) (centerHi s) m L β ξ c) : Broad s m := by
  unfold centerHi centerLo at he
  by_cases h₁ : 19.25 < a
  · left
    by_contra! h'
    have h₂ : (s:ℝ) ≤ 36 := by exact_mod_cast (show s ≤ 36 by omega)
    linarith only [he,h₁,h₂]
  have h₂ := hb.range.2
  have h₃ : 19 ≤ s := by
    by_contra! h'
    have h₄ : (s:ℝ) ≤ 18 := by exact_mod_cast (show s ≤ 18 by omega)
    rcases hz with h|h|h
    · exact h₁ h
    · linarith only [h.1,he,h₄]
    · linarith only [h.1,he,h₄]
  rcases hb.code with ⟨_,hM,_⟩|⟨hm,hM,_⟩|⟨h₅,_⟩
  · rcases hz with h|h|h
    · exact (h₁ h).elim
    · linarith only [h.2,h₂,hM]
    · linarith only [h.2,h₂,hM]
  · right;left
    refine ⟨?_,hm.ge⟩
    by_contra! h'
    have h₄ : (s:ℝ) ≤ 27 := by exact_mod_cast (show s ≤ 27 by omega)
    rcases hz with h|h|h
    · exact h₁ h
    · linarith only [h.1,he,h₄]
    · linarith only [h.2,h₂,hM]
  rcases h₅ with ⟨hm,_⟩|⟨_,ha⟩
  · exact Or.inr (Or.inr ⟨h₃,hm.ge⟩)
  linarith only [ha,h₁]

theorem zoned_position {next : Bool} (hp : p.σ=5) (hr : RowCode s m L β ξ c)
    (hs : Broad s m) (hj : 66 ≤ j) (hk : k < 27)
    (hn : Necessary p next s i j k m L β ξ c y v) :
    j+76 ≤ i ∧ i < j+225 ∧ 93 ≤ j ∧ 900 ≤ spanGap i j ∧
    12325 ≤ Gain.Rapid.radius s j ∧ Gain.Rapid.radius s j ≤ 46500 := by
  have h₁ := wide_over_230 hp hr (broad_wide hs) hj hn
  have h₂ := positioned hp hr hs hj hk hn
  have hd : 76 ≤ stride s := by unfold stride;split_ifs <;> omega
  have hg : 900 ≤ separation s := by unfold separation;split_ifs <;> omega
  have hL := Calc.Ray.length_limit hp hr hn
  have hu : lengthMilli s i ≤ 6100 := by unfold lengthMilli;split_ifs <;> decide
  obtain ⟨ht,_,_,_,hj',_⟩ := hn.indices
  unfold Position at h₂
  unfold spanGap Gain.Rapid.radius
  omega

theorem zoned_data (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hc : Candidate T (R (p.fit T)) a q u)
    (hh : TieBox i j k q (u-(a+q)) (R (p.fit T) u))
    (hj : 93 ≤ j) (hg₀ : 900 ≤ spanGap i j) (hl : j+76 ≤ i) (hl' : i < j+225)
    (hv : R (p.fit T) u < 0.27) :
    SecondData T (R (p.fit T)) (a+q) u := by
  have h₀ : 2.30 < q := by
    have hx : (93:ℝ) ≤ j := by exact_mod_cast hj
    have hy := hh.qCell.1
    unfold node at hy
    linarith only [hx,hy]
  have hg : 4.2 < u-leftSignal T (a+q) := by
    have he := (gap_valid hh hq (show u-a=u-(a+q)+q by ring) hc.gap).1
    have ha' := (span_lower hh.signal.1 hh.offset.2).trans he
    have hu' : (855:ℝ) ≤ spanGap i j := by
      exact_mod_cast (show 855 ≤ spanGap i j by omega)
    linarith only [ha',hu']
  have hd : u-(a+q) ∈ Ico (1.9:ℝ) 5.85 := by
    have he : (j:ℝ)+76 ≤ i := by exact_mod_cast hl
    have hy : (i:ℝ) < j+225 := by exact_mod_cast hl'
    have hx := hh.dCell
    unfold floorD node at hx
    exact ⟨by linarith only [he,hx.1],by linarith only [hy,hx.2]⟩
  have hu := (Saving.trace_after_pass ht hk hc.chosen hd.1 hv).1
  have he : a+q ∈ Icc (12.4:ℝ) 46.75 :=
    ⟨by linarith only [hi.first,h₀],by linarith only [ha,ho.upper]⟩
  have hh' := Incoming.continuation_row3 ht hp hk (r:=a+q)
    ⟨he.1,by linarith only [he.2]⟩
    (by rw [hu]; exact ⟨hd.1,by linarith only [hd.2]⟩)
    (by rw [hu];exact hv.le) (by rw [hu];exact hg.le)
  have hT := (Remote.canonical_policy ht).opt
  rw [hk] at hT
  obtain ⟨b,hb,hb',h₁,hs,_,_,hm⟩ := Saving.after_join (actual ht) hT hh' hu
    (by linarith only [hd.1]) hd.2
  exact ⟨hu,hv,hd,he,fun x hz => hs x ⟨hz.1,by linarith only [hb',hz.2]⟩,hm,b,hb,hb',h₁⟩


theorem zoned_cell (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hc : Candidate T (R (p.fit T)) a q u) (hz : Zone r a)
    (hv : R (p.fit T) u < 0.27) :

    ∃ s i j k : ℕ, k < 27 ∧ 93 ≤ j ∧ j+76 ≤ i ∧
      TieBox i j k q (u-(a+q)) (R (p.fit T) u) ∧
      ∃ m L β ξ c y v : ℝ, Broad s m ∧ RowCode s m L β ξ c ∧
        Necessary p true s i j k m L β ξ c y v := by
  have ha' : 10 ≤ a := by
    rcases hz with h|h|h
    · linarith only [h]
    · linarith only [h.1]
    · linarith only [h.1]
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands ha' ha
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hu
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have hr := row_code hb h₄ h₆
  have hn := necessary ht hp hk hi ho hs he hb h₆ ((Wits.Gaussian.V14.E5.located ht hk hp).1.vertex a hi.center)
    hq hu hc hh (next:=false) (by simp)
  have hj := first_possible (active_cell ht hi.risk hq hc hh hn)
  have hj' := (show 66 ≤ firstJ s by unfold firstJ;split_ifs <;> decide).trans hj
  have hk' : k < 27 := by
    have hx := hh.vCell.1
    unfold floorV at hx
    exact_mod_cast (show (k:ℝ) < 27 by linarith only [hx,hv])
  have hs' := zone_broad hz he.2 hb
  obtain ⟨hl,hl',hj₁,hg₀,_⟩ := zoned_position hp hr hs' hj' hk' hn
  have hk₂ : p.k^2=0.04 := by rw [hk];norm_num
  have hp' := zoned_data ht hp hk₂ hi ha ho hq hc hh hj₁ hg₀ hl hl' hv
  exact ⟨s,i,j,k,hk',hj₁,hl,hh,_,_,_,_,_,_,_,hs',hr,upgrade ht hp hk₂ he hq hc hh hp' hn⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight.Short
end
end

/- V14NewAtlasMint5423Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5423
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_129_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv

end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5423
end

/- V14NewAtlasMint7823Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint7823
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_135_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv

end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint7823
end

/- V14NewAtlasMint8026Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint8026
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_141_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv

end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint8026
end

