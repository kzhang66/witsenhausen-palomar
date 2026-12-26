/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GateSum
public import WitsBenchmark.V14GeoLogRatio
public import WitsBenchmark.V14SavingTrialLower
public import WitsBenchmark.V14PacketHazard

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
open Saving.Hard.Price.Acc (barLo readQ qpos barrier_eval)
set_option maxHeartbeats 24000000
set_option maxRecDepth 50000
set_option Elab.async false
variable {p : Parameters} {s i j k z l t r : ℕ} {m L β ξ c : ℝ}

namespace Sharp
def trialM (z : ℕ) : ℝ := 1.105^z-1

theorem trialM_pos (hz : 0 < z) : 0 < trialM z :=
  sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hz))

def tilt (l t : ℕ) := (5*(l+12)*(5*(l+12)-4*t)+3)/4
def odds (z l t : ℕ) := (1105^z-1000^z)*ar (tilt l t)/1000^z
def share (z l t : ℕ) := odds z l t * unit / (unit+odds z l t)

theorem tilt_bound :
    val (ar (tilt l t)) ≤
      Real.exp (-(((l:ℝ)+12)/40)*(-((t:ℝ)/100)+(((l:ℝ)+12)/40)/2)) := by
  apply (ar_bound _).trans
  apply Real.exp_le_exp.mpr
  have h : 5*(l+12)*(5*(l+12)-4*t) ≤ 4 * tilt l t := by unfold tilt; omega
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  have hu : 5*((l:ℝ)+12)-4*t ≤ ((5*(l+12)-4*t:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show 5*(l+12) ≤ (5*(l+12)-4*t)+4*t by omega)
  linarith only [h',mul_le_mul_of_nonneg_left hu
    (show 0 ≤ 5*((l:ℝ)+12) by positivity)]

theorem share_lower {P : ℝ} (h : val (odds z i t) ≤ P) :
    val (share z i t) ≤ P/(1+P) := by
  have hz := val_nonneg (odds z i t)
  have hp := hz.trans h
  refine le_trans ?_ (show val (odds z i t) / (1+val (odds z i t)) ≤ P/(1+P) from ?_)
  · have hm := lower_div (odds z i t*unit) (unit+odds z i t)
    rw [Nat.cast_add,Nat.cast_mul] at hm
    have hu := unit_pos
    unfold val share
    rw [show (1:ℝ)+odds z i t/(unit:ℝ) = (unit+odds z i t)/(unit:ℝ) by
      rw [add_div,div_self hu.ne'],div_div_div_cancel_right₀ hu.ne',
      div_le_div_iff₀ hu (by positivity)]
    exact hm
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]
end Sharp
namespace Profile
variable {a b : ℝ}
theorem tail_factor (hp : p.σ=5) (ha : 0 < a) (hc : 0 ≤ c)
    (h : c*(a^2+25) ≤ a*b) :
    c * Real.exp ((b^2-a^2)/50) ≤ tail p a / tail p b := by
  have hl (r : ℝ) : r < 25*hazard p r := by
    rw [hazard,←mul_div_assoc,lt_div_iff₀ (tpos p _)]
    exact strict_revenue hp r
  have h₀ := hazard_ceiling hp a
  rw [(hazard_diff hp a).deriv] at h₀
  have h₁ : a*(25*hazard p a) ≤ a^2+25 := by
    linarith only [h₀,sq_nonneg (25*hazard p a-a)]
  have h₂ : c*hazard p a ≤ hazard p b := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [h,mul_le_mul_of_nonneg_left h₁ hc,mul_lt_mul_of_pos_left (hl b) ha]
  rw [hazard,hazard,←mul_div_assoc,div_le_div_iff₀ (tpos p a) (tpos p b)] at h₂
  have hd : dens p a = dens p b * Real.exp ((b^2-a^2)/50) := by
    rw [dens_exp hp,dens_exp hp,mul_assoc,←Real.exp_add]
    congr 2
    ring
  have hdb : 0 < dens p b := gaussianPDFReal_pos _ _ _ p.Vpos
  rw [hd] at h₂
  rw [le_div_iff₀ (tpos p _)]
  apply le_of_mul_le_mul_left _ hdb
  linarith only [h₂]

end Profile
namespace Lift
variable {w A B q n : ℕ}
/-- Retain the fractional part in the exponent before paying for the
integer correction to the Mills ratio. -/
def Valid (A B q n : ℕ) : Prop :=
  A^2+8000*q ≤ B^2 ∧
  1105^n*(A^2+40000)*80000 ≤ 1000^n*A*B*(80000+(B^2-(A^2+8000*q)))
instance (A B q n : ℕ) : Decidable (Valid A B q n) := by
  unfold Valid
  infer_instance

def factor (A B : ℕ) : ℝ := (A:ℝ)*B/((A:ℝ)^2+40000)
def volume (A B : ℕ) : ℝ := (((B:ℝ)/40)^2-((A:ℝ)/40)^2)/50

theorem lift (h : Valid A B q n) :
    (1.105:ℝ)^n ≤ factor A B * (1+(volume A B-(q:ℝ)*0.1)) := by
  have hx := Nat.cast_le (α:=ℝ) |>.mpr h.2
  push_cast at hx
  rw [Nat.cast_sub h.1] at hx
  push_cast at hx
  rw [show (1.105:ℝ)=1105/1000 by norm_num,div_pow,factor,div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  unfold volume
  linarith only [hx]

theorem volume_bound (h : Valid A B q n) :
    (1.105:ℝ)^(q+n) ≤ factor A B * exp (volume A B) := by
  have he : (1.105:ℝ) ≤ Real.exp 0.1 := by
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (Real.exp_pos 0.1).le
    rw [← Real.exp_nat_mul,show (10:ℕ)*(0.1:ℝ) = 1 by norm_num]
    exact (by norm_num : (1.105:ℝ)^10 ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
  have hv : (1.105:ℝ)^n ≤ factor A B * exp (volume A B-(q:ℝ)*0.1) := by
    apply (lift h).trans
    apply mul_le_mul_of_nonneg_left _ (by unfold factor;positivity)
    rw [add_comm]
    exact Real.add_one_le_exp _
  rw [pow_add,mul_comm]
  refine (mul_le_mul hv (pow_le_pow_left₀ (by norm_num) he q)
    (by positivity) (by unfold factor;positivity)).trans ?_
  rw [←Real.exp_nat_mul,mul_assoc,←Real.exp_add,sub_add_cancel]

theorem mass (hp : p.σ=5) (hw : w < origin s) (hm : (w:ℝ)/40 ≤ m)
    (hh : Valid (origin s-w) (origin s+j) q n) :
    Sharp.trialM (q+n) ≤ floorProb p s j m := by
  let A := origin s-w
  let B := origin s+j
  have hA : 0 < A := by unfold A;omega
  have H : factor A B * exp (volume A B) ≤ tail p ((A:ℝ)/40) / tail p ((B:ℝ)/40) := by
    apply Profile.tail_factor hp (by positivity) (by unfold factor;positivity)
    unfold factor
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact le_of_eq (by ring)
  have h₁ : (A:ℝ)/40 = centerLo s - (w:ℝ)/40 := by
    unfold A centerLo
    rw [Nat.cast_sub hw.le,origin]
    push_cast
    ring
  have h₂ : (B:ℝ)/40 = centerLo s + node j := by
    unfold B centerLo node origin
    push_cast
    ring
  rw [h₁,h₂] at H
  unfold Sharp.trialM floorProb
  exact sub_le_sub ((volume_bound hh).trans (H.trans (div_le_div_of_nonneg_right
    (tail_antitone p (sub_le_sub_left hm _)) (tpos p _).le))) le_rfl

end Lift
/-- Integer lower bound for the full normalized barrier on a pressure cell.
The height need not lie on the linear branch. -/
def inside (x h : ℕ) := x*h*Saving.Hard.Price.Acc.Q/(40*unit)
def adjusted (x h t : ℕ) :=
  40*unit*barLo (inside x h) (2*t)/(x*Saving.Hard.Price.Acc.Q)

private theorem inside_le (x h : ℕ) :
    readQ (inside x h) ≤ ((x:ℝ)/40)*val h := by
  have hx := lower_div (x*h*Saving.Hard.Price.Acc.Q) (40*unit)
  push_cast at hx
  unfold readQ inside val
  rw [div_mul_div_comm,div_le_div_iff₀ qpos (mul_pos (by norm_num) unit_pos)]
  exact hx

private theorem adjusted_le {x : ℕ} (hx : 0 < x) (h t : ℕ) :
    val (adjusted x h t) ≤ readQ (barLo (inside x h) (2*t)) / ((x:ℝ)/40) := by
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  have he := lower_div (40*unit*barLo (inside x h) (2*t)) (x*Saving.Hard.Price.Acc.Q)
  push_cast at he
  unfold val adjusted readQ
  rw [div_div_eq_mul_div,div_mul_eq_mul_div,div_div,div_le_div_iff₀ unit_pos (mul_pos qpos hx')]
  linarith only [he]

theorem relative {x h : ℕ} {G y : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hg : (x:ℝ)/40 ≤ G) (hy : val h ≤ y) :
    val (adjusted x h t) ≤ barrier (G*y) (-edge t)/G := by
  have hx' : 0 < (x:ℝ)/40 := by positivity
  have ht' : 0 < -edge t := by unfold edge;rw [neg_neg];positivity
  have he := barrier_eval (inside x h) (2*t) (by omega)
  rw [show ((2*t:ℕ):ℝ)/200 = -edge t by unfold edge;push_cast;ring] at he
  have hh := he.trans (barrier_mono ht'
    ((inside_le x h).trans (mul_le_mul_of_nonneg_left hy hx'.le)))
  exact (adjusted_le hx h t).trans ((div_le_div_of_nonneg_right hh hx'.le).trans
    (relative_barrier hx' hg ((val_nonneg _).trans hy) ht'))

section
variable {a : ℕ}
theorem north (hp : p.σ=5) (hs : a ≤ s) (hj : l ≤ j) (hm : 0 < m) :
    floorProb p a l m ≤ floorProb p s j m := by
  have ha : centerLo a ≤ centerLo s := by
    have he := Nat.cast_le (α:=ℝ) |>.mpr hs
    unfold centerLo
    linarith only [he]
  have hb : node l ≤ node j :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (by norm_num)
  have hd : 0 < m+node l := by unfold node;positivity
  have hx := (PacketEstimate.tail_ratio hp hd).antitone
    (sub_le_sub_right ha m)
  rw [show centerLo s-m+(m+node l)=centerLo s+node l by ring,
      show centerLo a-m+(m+node l)=centerLo a+node l by ring] at hx
  rw [div_le_div_iff₀ (tpos p _) (tpos p _)] at hx
  unfold floorProb
  apply sub_le_sub _ le_rfl
  rw [div_le_div_iff₀ (tpos p _) (tpos p _)]
  have hv := tail_antitone p (add_le_add_right hb (centerLo s))
  linarith only [hx,mul_le_mul_of_nonneg_left hv (tpos p (centerLo a-m)).le]

end
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 400000000
set_option maxRecDepth 50000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u a h b t K w q n : ℕ} {m L β ξ c y v : ℝ} {next : Bool}

theorem row_credit (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (hs : a ≤ s) (ha : 40 ≤ a) (hw : w=76 ∨ (60 ≤ a ∧ w=100))
    (hj : b ≤ j) (ht : Lift.Valid (origin a-w) (origin a+b) q n) :
    β ≤ 0.20 ∧ Sharp.trialM (q+n) ≤ floorProb p s j m := by
  have hm : β ≤ 0.20 ∧ (w:ℝ)/40 ≤ m ∧ 0 < m := by
    rcases hw with rfl|⟨_,rfl⟩ <;> cases hc <;> first | omega | norm_num
  have hwo : w < origin a := by unfold origin;omega
  exact ⟨hm.1,(Lift.mass hp hwo hm.2.1 ht).trans (north hp hs hj hm.2.2)⟩

structure Pressure (p : Parameters) (s i j k : ℕ) (m β : ℝ) : Prop where
  gate : priceGate i j k
  start : 101 ≤ i
  stop : j ≤ 229
  bound : ∀ M : ℝ, ∀ n : ℕ, M ≤ floorProb p s j m → 0 < M →
    1.275-baseP i β ≤ edge (80+n) →
    gapFloor i j^2*debitRows M β i n < floorV k+0.01

theorem fromCell (hn : Necessary p next s i j k m L β ξ c y v) :
    Pressure p s i j k m β :=
  ⟨hn.gate,hn.indices.2.1,hn.indices.2.2.2.2.1,
   fun M n he hm hz => (hn.pressure M 1 n he hm hz (by norm_num)).1⟩

namespace LocalWeight
def count (l : ℕ) := min 520 ((5*l-415)/2)

theorem usable (hi : 101 ≤ i) (hw : β=(b:ℝ)/40) :
    1.275 - baseP i β ≤ edge (80+count (i+b)) := by
  have h : 2*(80+count (i+b))+255 ≤ 5*(i+b) := by unfold count;omega
  have hx := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at hx
  unfold edge baseP node
  push_cast
  linarith only [hw,hx]

theorem matched (hi : 101 ≤ i) (hw : β=(b:ℝ)/40) (hz : 0 < z) :
    val (Sharp.odds z (i+b-10) t) ≤ baseOdds (Sharp.trialM z) (baseP i β+0.05) (edge t) := by
  have he : baseP i β+0.05 = (((i+b-10:ℕ):ℝ)+12)/40 := by
    rw [Nat.cast_sub (by omega)]
    unfold baseP node
    push_cast
    linarith only [hw]
  rw [baseOdds,edge,he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Sharp.tilt_bound (l:=i+b-10) (t:=t)) (Sharp.trialM_pos hz).le)
  have hx := lower_div ((1105^z-1000^z)*ar (Sharp.tilt (i+b-10) t)) (1000^z)
  rw [Nat.cast_mul,Nat.cast_sub (Nat.pow_le_pow_left (by decide : 1000 ≤ 1105) z)] at hx
  push_cast at hx
  have hz' : Sharp.trialM z = ((1105:ℝ)^z-1000^z)/1000^z := by
    unfold Sharp.trialM
    rw [sub_div,div_self (by positivity),← div_pow]
    norm_num
  rw [hz',val,val,← mul_div_assoc,div_le_div_iff_of_pos_right unit_pos,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  exact hx

end LocalWeight

def ratio (z l u t : ℕ) := adjusted (l-57) (Sharp.share z (u-10) t) t
def piece (z l u t : ℕ) :=
  let r := ratio z l u t
  3989*ar ((t+1)^2)*r*r/(1000000*unit^2)
def score (z l u : ℕ) := block (fun v => piece z l u (80+v)) (LocalWeight.count l)
def budget (z l u b h : ℕ) := (spanGap l h)^2*score z (l+b) (u+b)/(400*unit)

private theorem transfer (hm : 0 < Sharp.trialM z) (hi : i ≤ u)
    (ht : 1.275-baseP i β ≤ edge t) :
    baseOdds (Sharp.trialM z) (baseP u β+0.05) (edge t) ≤
      baseOdds (Sharp.trialM z) (baseP i β+0.05) (edge t) := by
  have hd : baseP i β+0.05 ≤ baseP u β+0.05 := by
    have hv : (i:ℝ) ≤ u := by exact_mod_cast hi
    unfold baseP node
    linarith only [hv]
  have he : 0 ≤ edge t + (baseP i β+0.05) := by linarith only [ht]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hm.le
  linarith only [mul_nonneg (sub_nonneg.mpr hd) he,
    sq_nonneg ((baseP u β+0.05)-(baseP i β+0.05))]

theorem start_point (hl : 101 ≤ l) (hi : l ≤ i) (hw : β=(b:ℝ)/40) :
    1.275-baseP i β ≤ edge (80+LocalWeight.count (l+b)) := by
  apply le_trans _ (LocalWeight.usable hl hw)
  have hv : (l:ℝ) ≤ i := by exact_mod_cast hi
  unfold baseP node
  linarith only [hv]

theorem single (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hw : β=(b:ℝ)/40) (hz : 0 < z) (ht : 0 < t)
    (he : 1.275-baseP i β ≤ edge t) :
    val (piece z (l+b) (u+b) t) ≤
      rateRect (Sharp.trialM z) (baseP i β+0.05) (pressGap i β) t / 100 := by
  have hg : ((l+b-57:ℕ):ℝ)/40 ≤ pressGap i β := by
    rw [Nat.cast_sub (by omega)]
    unfold pressGap baseP node
    push_cast
    have h₀ : (l:ℝ) ≤ i := by exact_mod_cast hi
    linarith only [hw,h₀]
  have hs := Sharp.share_lower ((LocalWeight.matched (t:=t) (show 101 ≤ u by omega) hw hz).trans
    (transfer (Sharp.trialM_pos hz) hu he))
  have h := relative (by omega : 0 < l+b-57) ht hg hs
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 100)]
  have he := lower_div (3989 * ar ((t+1)^2) * ratio z (l+b) (u+b) t * ratio z (l+b) (u+b) t) (1000000*unit^2)
  push_cast at he
  apply le_trans (scalar_bound unit_pos he)
  have hy : |-edge (t+1)| ≤ tick (t+1) := by
    rw [edge,neg_neg,abs_of_nonneg (by positivity)]
    exact le_rfl
  exact mul_le_mul (bell_floor hy) (pow_le_pow_left₀ (val_nonneg _) h 2)
    (sq_nonneg _) (gaussianPDFReal_nonneg ..)

private theorem sum_le (n : ℕ) (f : ℕ → ℕ) (g : ℕ → ℝ)
    (h : ∀ u < n, val (f u) ≤ g u) :
    val (block f n) ≤ ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp [block,val]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine le_trans ?_ (add_le_add (ih (fun u hu => h u (by omega))) (h n (Nat.lt_succ_self _)))
    change val (block f n + f n) ≤ _
    rw [val,val,val,Nat.cast_add,add_div]


theorem price (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hw : β=(b:ℝ)/40) (hz : 0 < z) :
    val (score z (l+b) (u+b)) ≤ debitRows (Sharp.trialM z) β i (LocalWeight.count (l+b)) := by
  apply sum_le (LocalWeight.count (l+b)) (fun v => piece z (l+b) (u+b) (80+v))
    (fun t => rateRect (Sharp.trialM z) (baseP i β+0.05) (pressGap i β) (80+t)/100)
  intro t ht
  exact single hl hi hu hw hz (by omega) ((start_point hl hi hw).trans (edge_order _ _ (by omega)))

theorem budget_le (hl : l ≤ i) (hj : j ≤ h) (hi : 101 ≤ i) (hr : j ≤ 229) :
    floorV (budget z l u b h) ≤ (gapFloor i j)^2 * val (score z (l+b) (u+b)) := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr
    (Nat.div_mul_le_self ((spanGap l h)^2 * score z (l+b) (u+b)) (400*unit))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] at hh
  have h₀ : (spanGap l h:ℝ)/200 ≤ (spanGap i j:ℝ)/200 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (by unfold spanGap;omega)) (by norm_num)
  have hn := pow_le_pow_left₀ (by positivity) (h₀.trans (span_lower hi hr)) 2
  unfold floorV budget val
  rw [←mul_div_assoc,le_div_iff₀ unit_pos]
  linarith only [hh,mul_le_mul_of_nonneg_right hn
    (Nat.cast_nonneg (α:=ℝ) (score z (l+b) (u+b)))]

theorem discard (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u)
    (hw : β=(b:ℝ)/40) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hj : j ≤ h) (he : K ≤ budget z l u b h) (hk : k < K)
    (hn : Pressure p s i j k m β) : False := by
  have hg := (budget_le (z:=z) (b:=b) (u:=u) hi hj hn.start hn.stop).trans
    (mul_le_mul_of_nonneg_left (price hl hi hu hw hz) (sq_nonneg _))
  have hx := hn.bound _ _ hm (Sharp.trialM_pos hz) (start_point hl hi hw)
  have hs : (k:ℝ)+1 ≤ budget z l u b h := by exact_mod_cast (show k+1 ≤ budget z l u b h by omega)
  unfold floorV at hg hx
  linarith only [hg,hx,hs]

theorem cap_end {a : ℕ} (hi : a ≤ i) (hj : j ≤ h)
    (he : 8800+(h+1)^2 ≤ (a-h)^2)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have hr := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₀ := risk_max s j
  have h₁ := Nat.pow_le_pow_left (show a-h ≤ base i j by unfold base;omega) 2
  have h₂ := Nat.pow_le_pow_left (Nat.add_le_add_right hj 1) 2
  simp only [pow_two] at h₁ h₂ he
  omega

theorem smallCap (hw : β=(8:ℝ)/40)
    (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : 8800+(h+1)*(h+1) ≤ 400*K+(l-h)*(l-h))
    (hr : K ≤ budget z l u 8 h)
    (hn : Necessary p next s i j k m L β ξ c y v) : False := by
  have he := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₁ : l-h ≤ base i j := by unfold base; omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have h₅ := risk_max s j
  have hk : k < K := by omega
  exact discard hl hi hu hw hm hz hj hr hk (fromCell hn)



end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Rows60Fine
