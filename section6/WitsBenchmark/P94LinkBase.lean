/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterFineSum
public import WitsBenchmark.CP95AtlasCore
public import WitsBenchmark.V14GeoSourceBox
public import WitsBenchmark.V14SavingFrontObservations
public import WitsBenchmark.V14SavingOuterBell_M
public import WitsBenchmark.V14SavingOuterFine
public import WitsBenchmark.WarmReplayGeoSeed
public import WitsBenchmark.P94Fast
public import WitsBenchmark.V14GeoConvex_M
public import WitsBenchmark.V14SavingOuterPrice
public import WitsBenchmark.V14SavingOuterCut
public import WitsBenchmark.V14SavingOuterGuarded

@[expose] public section

-- V14FirstObsCode 59f4e7c6eee7fe25ffa88f53fed8b8243feeb14955562adc0f64b1f29e1776ae
section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs
open OuterTrial.Calc

/-- The coarse tail array is indexed in fortieths. The ratio numerators are
rounded upwards on a millionth grid, including the factor 1.0001 in R. -/
def rawR (i j : ℕ) := qUpper40 (a40 i) * 1000100 / qLower40 (r40 (i+40) j) + 1
def rawS (i j : ℕ) := qUpper40 (a40 (i+40)) * 1000000 / qLower40 (r40 (i+40) j) + 1
def rCode (i j : ℕ) := rawR i j - rawS i j
def sCode (i j : ℕ) := rawS i j - 1000000
def dCode (j : ℕ) := (42*(j+1)+39)/40
def vCode (i j : ℕ) := 6740 + 9*(j+1-120) + 5*(i+1)/2

def capCost (x : ℕ) := (g 5 + frac 1000 x)*OuterTrial.Calc.density x
def debitCost (x : ℕ) := OuterTrial.Calc.density x *
  (frac 3600000 x + frac 240000000 (x*x) + frac 8000000000 (x*x*x))
def endsCost (r s a b : ℕ) :=
  g (b+177)*g (b+177)*(capCost (b-3500) + frac r 1000000*capCost 4700 +
    frac s 1000000*capCost (4700-a)) + debitCost (b-1500) + debitCost (14000-(b+1))
def totalCost (r s a b : ℕ) := midCost r s a b + endsCost r s a b
def costCode (i j : ℕ) := totalCost (rCode i j) (sCode i j) (dCode j) (vCode i j)

end Wits.Gaussian.V14.Geo.Opening.FrontObs

end

-- V14FirstObsScales 5b2af15ae0768c874bb46133af678585b8919283d496874e592bb597e203a5a7
section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

variable {p : Parameters} {i j m n : ℕ}

/-- Reconstituting both masses from nonnegative differences preserves their order. -/
def scaleS (i j : ℕ) : ℝ := 1 + (sCode i j:ℝ)/1000000
def scaleR (i j : ℕ) : ℝ := scaleS i j + (rCode i j:ℝ)/1000000

theorem scale_bounds (i j : ℕ) :
    scaleS i j ≤ scaleR i j ∧ 1 ≤ scaleS i j ∧
    scaleR i j - scaleS i j ≤ (rCode i j:ℝ)/1000000 ∧
    scaleS i j - 1 ≤ (sCode i j:ℝ)/1000000 := by
  unfold scaleR scaleS
  refine ⟨le_add_of_nonneg_right (by positivity),le_add_of_nonneg_right (by positivity),?_,?_⟩
  · rw [add_sub_cancel_left]
  rw [add_sub_cancel_left]

theorem raw_bounds (i j : ℕ) :
    (rawR i j:ℝ)/1000000 ≤ scaleR i j ∧ (rawS i j:ℝ)/1000000 ≤ scaleS i j := by
  have h₁ : (rawR i j:ℝ) ≤ 1000000 + (sCode i j:ℝ) + (rCode i j:ℝ) := by
    exact_mod_cast (show rawR i j ≤ 1000000 + sCode i j + rCode i j by unfold rCode sCode;omega)
  have h₂ : (rawS i j:ℝ) ≤ 1000000 + (sCode i j:ℝ) := by
    exact_mod_cast (show rawS i j ≤ 1000000 + sCode i j by unfold sCode;omega)
  unfold scaleR scaleS
  constructor <;> linarith only [h₁,h₂]

theorem rounded_ratio (hp : p.σ=5) (hm : m ≤ 624) (hn : n ≤ 624) (u : ℕ) :
    ((u:ℝ)/1000000)*tail p ((m:ℝ)/40)/tail p ((n:ℝ)/40) ≤
      ((qUpper40 m*u/qLower40 n + 1:ℕ):ℝ)/1000000 := by
  have hd := (tail_bitmap tails_verified hn).1
  have hx := (source_box hp tails_verified hm).2
  have hy := (source_box hp tails_verified hn).1
  have ht : (qUpper40 m:ℝ)*(u:ℝ) ≤
      (qLower40 n:ℝ)*((qUpper40 m*u/qLower40 n + 1:ℕ):ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ (qUpper40 m*u) hd).le
  rw [div_le_div_iff₀ (tpos p _) (by norm_num)]
  apply le_of_mul_le_mul_left _ precision_pos
  calc
    _ = (prec:ℝ)*tail p ((m:ℝ)/40) * u := by ring
    _ ≤ (qUpper40 m:ℝ)*u := mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _)
    _ ≤ _ := ht
    _ ≤ (prec:ℝ)*tail p ((n:ℝ)/40)*((qUpper40 m*u/qLower40 n+1:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg _)
    _ = _ := by ring

theorem ratio_bounds (hp : p.σ=5) (hi : i ≤ 73) (hu : j ≤ 166) :
    1.0001*tail p ((((i:ℝ)+40+1)/10)-4)/tail p (((i:ℝ)+40+1)/10+((j:ℝ)+1)/40) ≤ scaleR i j ∧
    tail p (((i:ℝ)+40+1)/10)/tail p (((i:ℝ)+40+1)/10+((j:ℝ)+1)/40) ≤ scaleS i j := by
  have hn := cap40 (show i+40 ≤ 113 by omega) (show j ≤ 167 by omega)
  have hr := rounded_ratio hp (show a40 i ≤ 624 by unfold a40; omega) hn 1000100
  have hs := rounded_ratio hp (show a40 (i+40) ≤ 624 by unfold a40; omega) hn 1000000
  rw [a40_eq,r40_eq,Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat,
    show ((i:ℝ)+1)/10 = ((i:ℝ)+40+1)/10-4 by ring,
    show (1000100:ℝ)/1000000 = 1.0001 by norm_num] at hr
  rw [a40_eq,r40_eq,Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat,
    show (1000000:ℝ)/1000000 = 1 by norm_num, one_mul] at hs
  exact ⟨hr.trans (raw_bounds i j).1,hs.trans (raw_bounds i j).2⟩

theorem d_bounds (hu : j ≤ 166) :
    0.042*(((j:ℝ)+1)/40) ≤ pt (dCode j) ∧ pt (dCode j) ≤ 1 := by
  have hl : 42*((j:ℝ)+1) ≤ 40*(dCode j:ℝ) := by
    exact_mod_cast (show 42*(j+1) ≤ 40*dCode j by unfold dCode; omega)
  have hh : (dCode j:ℝ) ≤ 176 := by
    exact_mod_cast (show dCode j ≤ 176 by unfold dCode; omega)
  unfold pt
  constructor <;> linarith only [hl,hh]

theorem signal_bounds (hi : i ≤ 73) (hj : 162 ≤ j) (hu : j ≤ 166) :
    7000 ≤ vCode i j ∧ vCode i j ≤ 8000 ∧
    pt (vCode i j) ≤ sendTo ((i:ℝ)+40) j ∧
    sendTo ((i:ℝ)+40) j + 0.176 ≤ pt (vCode i j + 177) := by
  have hl : 2*(vCode i j:ℝ)+2160 ≤ 13480 + 18*((j:ℝ)+1) + 5*((i:ℝ)+1) := by
    exact_mod_cast (show 2*vCode i j+2160 ≤ 13480 + 18*(j+1) + 5*(i+1) by unfold vCode;omega)
  have hh : 13480 + 18*((j:ℝ)+1) + 5*((i:ℝ)+1) ≤ 2*(vCode i j:ℝ)+2162 := by
    exact_mod_cast (show 13480 + 18*(j+1) + 5*(i+1) ≤ 2*vCode i j+2162 by unfold vCode;omega)
  refine ⟨by unfold vCode;omega, by unfold vCode;omega, ?_⟩
  simp only [pt,sendTo,offset,Nat.cast_add,Nat.cast_ofNat]
  constructor <;> linarith only [hl,hh]

end Wits.Gaussian.V14.Geo.Opening.FrontObs

end
end

-- V14SavingFrontMiddleUpper 4859197d9411952aa1429c6eed282b23f1bb82a73990ce3c3b779f56c1df0ba7
section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs
open Parameters Local Local.Low TableBound Real Trace Packet Central
open OuterTrial.Calc Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

variable {R S d v : ℝ} {r s a b : ℕ}

theorem mid_tick (i : ℕ) : pt (midTick i) = obs (400+i) := by
  simp only [pt,midTick,obs,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem mid_nonneg (hRS : S ≤ R) (hS : 1 ≤ S) (d y : ℝ) :
    0 ≤ U R S d y :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hRS) (OuterTrial.positive_bell _).le)
    (mul_nonneg (sub_nonneg.mpr hS) (OuterTrial.positive_bell _).le)

/-- Both masses use ceilings on the millionth grid. The shift of the second
    component may be rounded upward because the observation is to its right. -/
theorem mid_mix (hr : R-S ≤ (r:ℝ)/1000000) (hs : S-1 ≤ (s:ℝ)/1000000)
    (hd : d ≤ pt a) (ha : pt a ≤ 1) (i : ℕ) :
    U R S d (obs (400+i)) ≤ readD (midP r s a (midTick i)) := by
  have hy : pt a ≤ pt (midTick i) := by
    rw [mid_tick]
    linarith only [ha,obs_lo (400+i)]
  have h : a ≤ midTick i := by
    rw [pt,pt,div_le_div_iff_of_pos_right (by norm_num)] at hy
    exact_mod_cast hy
  simp only [U,midP,read_sum,read_db,←mid_tick]
  apply add_le_add
  · exact mul_le_mul hr (bell_val _) (OuterTrial.positive_bell _).le (by positivity)
  have hm : bell (pt (midTick i)-d) ≤ bell (pt (midTick i-a)) := by
    rw [delta_val h]
    exact bell_order (sub_nonneg.mpr hy) (sub_le_sub_left hd _)
  exact mul_le_mul hs (hm.trans (bell_val _)) (OuterTrial.positive_bell _).le (by positivity)

/-- Truncated subtraction gives a valid lower bound on the separation
    even if the observation interval and the location happen to overlap. -/
theorem mid_B (hb : pt b ≤ v) (i : ℕ) :
    B v (obs (400+i)) ≤ readD (midB b (midTick i)) := by
  rw [midB,read_db,Nat.cast_ofNat,div_self (by norm_num : (1000000:ℝ) ≠ 0),one_mul]
  apply le_trans _ (bell_val _)
  apply bell_order (by unfold pt; positivity)
  rcases le_total (midTick i+5) b with h | h
  · rw [delta_val h,sum_val,mid_tick,show pt 5=0.005 by norm_num [pt]]
    exact le_max_of_le_right (le_max_of_le_right (sub_le_sub_right hb _))
  rw [Nat.sub_eq_zero_of_le h,show pt 0=0 by norm_num [pt]]
  exact le_max_left _ _

theorem mid_price {P Z : ℕ} {p z w : ℝ}
    (hp : 0 ≤ p) (hz : 0 < z) (hr : p ≤ readD P) (hs : z ≤ readD Z)
    (hw : 0 ≤ w) (hv : w ≤ pt (b+177)) :
    0.005 * (w^2 * harm p z) ≤ (midPrice b P Z:ℝ)/(200000000*(denom:ℝ)) := by
  have hd := dpos
  have hu := Charge.harmonic_mono hp hz.le hr hs
  have hh : w^2 * harm p z ≤ (pt (b+177))^2 * harm (readD P) (readD Z) := by
    exact mul_le_mul (pow_le_pow_left₀ hw hv 2) hu
      (by unfold harm; positivity) (sq_nonneg _)
  have hz' : 0 < (Z:ℝ) := by
    have h := hz.trans_le hs
    rw [readD,lt_div_iff₀ hd,zero_mul] at h
    exact h
  have ht : 0 < P+Z := Nat.add_pos_right P (by exact_mod_cast hz')
  have hn : ((b:ℝ)+177)*(b+177)*P*Z ≤ ((P:ℝ)+Z)*(midPrice b P Z:ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ ((b+177)*(b+177)*P*Z) ht).le
  apply le_trans (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 0.005))
  rw [harm,readD,readD,←add_div]
  have he : (P:ℝ)/denom * ((Z:ℝ)/denom) / (((P:ℝ)+Z)/denom) =
      (P:ℝ)*Z/((P:ℝ)+Z)/denom := by
    field_simp [hd.ne']
  rw [he,←mul_div_assoc,←mul_div_assoc,←div_div,div_le_div_iff_of_pos_right hd]
  rw [pt,Nat.cast_add,Nat.cast_ofNat,div_pow,div_mul_div_comm,←mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hn]

/-- One real charge is bounded by the exact integer term, including both
    evaluations of the density and the upward rounding of the harmonic cost. -/
theorem mid_term_upper (hRS : S ≤ R) (hS : 1 ≤ S)
    (hr : R-S ≤ (r:ℝ)/1000000) (hs : S-1 ≤ (s:ℝ)/1000000)
    (hd : d ≤ pt a) (ha : pt a ≤ 1)
    (hb : pt b ≤ v) (hv : v + 0.176 ≤ pt (b+177)) (i : ℕ) :
    0.005 * charge R S d v (obs (400+i)) ≤
      (midTerm r s a b i:ℝ)/(200000000*(denom:ℝ)) := by
  have h₀ : 0 ≤ v := (show 0 ≤ pt b by unfold pt; positivity).trans hb
  exact mid_price (mid_nonneg hRS hS _ _) (OuterTrial.positive_bell _)
    (mid_mix hr hs hd ha i) (mid_B hb i) (by positivity) hv

/-- The central window consists of exactly 240 bins of width 0.005. -/
theorem middle_upper (hRS : S ≤ R) (hS : 1 ≤ S)
    (hr : R-S ≤ (r:ℝ)/1000000) (hs : S-1 ≤ (s:ℝ)/1000000)
    (hd : d ≤ pt a) (ha : pt a ≤ 1)
    (hb : pt b ≤ v) (hv : v + 0.176 ≤ pt (b+177)) :
    (∑ i ∈ Finset.range 240, 0.005 * charge R S d v (obs (400+i))) ≤
      (midCost r s a b).val := by
  have he : 0 < denom := by exact_mod_cast dpos
  rw [midCost,val_frac _ (Nat.mul_pos (by decide) he),Nat.cast_mul,Nat.cast_ofNat,
    midSum,sumN_eq,Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => mid_term_upper hRS hS hr hs hd ha hb hv i

end Wits.Gaussian.V14.Geo.Opening.FrontObs

end
end

-- V14SavingFrontTelescope 9c533b9910b851b88613e5207912241cb55e027b7166c6f756b723d8bfc0e8d9
section
/- Adapted from V14SavingOuterTelescoping for the front observation mesh.
   The original width is 0.01. Opening.obs has width 0.005. -/
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontTail
open Parameters Local Local.Low TableBound Real Trace Packet Central
set_option maxHeartbeats 2400000
variable {c d x v : ℝ} {i j n m : ℕ}

def cap (c : ℝ) := (0.005+1/c)*bell c

theorem positive_bell (x : ℝ) : 0 < bell x := phi_pos 0 x

theorem telescope (hc : 1 ≤ c) (hx : c ≤ x) :
    0.005*bell x ≤ (0.005+1/c)*(bell x-bell (x+0.005)) := by
  have hp : 0 < c := by linarith
  have hh := bell_tangent (x:=x+0.005) (by linarith) (hc.trans hx)
  rw [(bell_diff _).deriv] at hh
  have ht := mul_le_mul_of_nonneg_right (show c ≤ x+0.005 by linarith) (positive_bell (x+0.005)).le
  apply le_of_mul_le_mul_left _ hp
  rw [←mul_assoc c (0.005+1/c), mul_add, mul_one_div_cancel hp.ne']
  linarith only [hh,ht]

theorem obs_mono : Monotone obs := by
  intro i j hij
  unfold obs
  gcongr

def early (v : ℝ) (m i : ℕ) := if i<m then bell (v-obs (i+1)) else 0
def late (d : ℝ) (m i : ℕ) := if i<m then 0 else bell (obs i-d)

theorem early_sum (hm : m ≤ n) (hv : 1 ≤ v-obs m) :
    ∑ i ∈ Finset.range n, 0.005*early v m i ≤ cap (v-obs m) := by
  let w := 0.005+1/(v-obs m)
  have hw : 0 < w := by
    have hp : 0 < v-obs m := by linarith
    unfold w; positivity
  let F (i : ℕ) := w*bell (v-obs (min i m))
  have he : ∑ i ∈ Finset.range n, 0.005*early v m i ≤ F n - F 0 := by
    rw [←Finset.sum_range_sub F n]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold early F
    split
    next hi =>
      rw [min_eq_left hi,min_eq_left hi.le,←mul_sub]
      have ht := telescope hv (sub_le_sub_left (obs_mono hi) v)
      rw [next_obs,show v-(obs i+0.005)+0.005=v-obs i by ring] at ht
      rwa [next_obs]
    next hi =>
      rw [min_eq_right (show m ≤ i+1 by omega),min_eq_right (not_lt.mp hi)]
      simp
  refine he.trans ((sub_le_self _ (mul_nonneg hw.le (positive_bell _).le)).trans ?_)
  unfold F
  rw [min_eq_right hm]
  exact le_rfl

theorem late_sum (hd : 1 ≤ obs m-d) (n : ℕ) :
    ∑ i ∈ Finset.range n, 0.005*late d m i ≤ cap (obs m-d) := by
  let w := 0.005+1/(obs m-d)
  have hw : 0 < w := by
    have hp : 0 < obs m-d := by linarith
    unfold w; positivity
  let F (i : ℕ) := -(w*bell (obs (max i m)-d))
  have he : ∑ i ∈ Finset.range n, 0.005*late d m i ≤ F n - F 0 := by
    rw [←Finset.sum_range_sub F n]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold late F
    split
    next hi =>
      rw [max_eq_right hi,max_eq_right hi.le]
      simp
    next hi =>
      rw [max_eq_left (show m ≤ i+1 by omega),max_eq_left (not_lt.mp hi),neg_sub_neg,←mul_sub]
      have ht := telescope hd (sub_le_sub_right (obs_mono (not_lt.mp hi)) d)
      rwa [next_obs,show obs i+0.005-d=obs i-d+0.005 by ring]
  refine he.trans ?_
  unfold F
  rw [max_eq_right (Nat.zero_le m),neg_sub_neg]
  exact sub_le_self _ (mul_nonneg hw.le (positive_bell _).le)


end Wits.Gaussian.V14.Geo.Opening.FrontTail

end
end

-- V14SavingFrontEndsBound f65bd2f05dff1a7dbc9547f6ec50d3806f1bb59e83ed96a4970e171037e6091a
section

noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc FrontTail
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {i : ℕ} {x y : ℝ}

theorem bell_down (hx : 0 ≤ x) (hy : x ≤ y) : bell y ≤ bell x := by
  simp only [bell,normalize,W,zero_sub,neg_sq]
  apply mul_le_mul_of_nonneg_left _ (by unfold unitFactor; positivity)
  exact Real.exp_le_exp.mpr (by linarith only [pow_le_pow_left₀ hx hy 2])

theorem cap_down (hx : 0 < x) (hy : x ≤ y) : FrontTail.cap y ≤ FrontTail.cap x := by
  unfold FrontTail.cap
  exact mul_le_mul (add_le_add le_rfl (one_div_le_one_div_of_le hx hy))
    (bell_down hx.le hy) (positive_bell _).le (by positivity)

theorem debit_down (hx : 0 < x) (hy : x ≤ y) : debit y ≤ debit x := by
  have hp := hx.trans_le hy
  unfold debit
  apply mul_le_mul (bell_down hx.le hy) _ (by positivity) (positive_bell _).le
  gcongr

-- Adapted from V14SavingOuterBell.tail_price and side_price, with front coefficients.
theorem capCost_at (hi : 0 < i) : FrontTail.cap (pt i) ≤ (capCost i).val := by
  rw [capCost,val_times,val_plus,val_g,val_frac _ hi,FrontTail.cap]
  have he : 0.005+1/pt i = ((5:ℕ):ℝ)/1000+((1000:ℕ):ℝ)/i := by
    unfold pt
    norm_num
  rw [he]
  exact mul_le_mul_of_nonneg_left (bell_val i) (by positivity)

theorem debitCost_at (hi : 0 < i) : debit (pt i) ≤ (debitCost i).val := by
  rw [debitCost,val_times,val_plus,val_plus,
    val_frac _ hi,val_frac _ (Nat.mul_pos hi hi),val_frac _ (Nat.mul_pos (Nat.mul_pos hi hi) hi),
    debit]
  apply mul_le_mul (bell_val i) _ _ (OuterTrial.Calc.nonneg _)
  · apply le_of_eq
    simp only [pt,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  unfold pt
  positivity

theorem capCost_val (hi : 0 < i) (hy : pt i ≤ y) : FrontTail.cap y ≤ (capCost i).val :=
  (cap_down (by unfold pt; positivity) hy).trans (capCost_at hi)

theorem debitCost_val (hi : 0 < i) (hy : pt i ≤ y) : debit y ≤ (debitCost i).val :=
  (debit_down (by unfold pt; positivity) hy).trans (debitCost_at hi)

end Wits.Gaussian.V14.Geo.Opening.FrontObs

end
end

-- V14SavingFrontObsClip 4d2bb17dd4376694e0b0aa8ecc220b6ee16fef19297ef049bc99c0150fabaaca
section

noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontTail
open Parameters Local Local.Low TableBound Real Trace Packet Central FrontObs
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
variable {R S d v : ℝ} {m n i : ℕ}

/-- The case R = S = 1 is included. -/
theorem charge_bounds (hr : S ≤ R) (hs : 1 ≤ S) (d v y : ℝ) :
    charge R S d v y ≤ (v+0.176)^2 * B v y ∧
    charge R S d v y ≤ (v+0.176)^2 * U R S d y := by
  have hu : 0 ≤ U R S d y := add_nonneg
    (mul_nonneg (sub_nonneg.mpr hr) (positive_bell _).le)
    (mul_nonneg (sub_nonneg.mpr hs) (positive_bell _).le)
  have hb : 0 < B v y := positive_bell _
  constructor
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold harm
    apply (div_le_iff₀ (add_pos_of_nonneg_of_pos hu hb)).mpr
    linarith only [sq_nonneg (B v y)]
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hh := (sum_harm hb hu).2
    rwa [show harm (B v y) (U R S d y) = harm (U R S d y) (B v y) by unfold harm; ring] at hh

theorem early_exact (hi : i < m) (hv : 1 ≤ v-obs m) :
    early v m i = B v (obs i) := by
  have hh := obs_mono (show i+1 ≤ m from hi)
  rw [next_obs] at hh
  rw [early,if_pos hi,next_obs,FrontObs.B,max_eq_right (show obs i-v ≤ v-(obs i+0.005) by
      linarith only [hh,hv]),max_eq_right (by linarith only [hh,hv])]

-- The finite window identity is adapted from V14SavingOuterConeGate.
private theorem gate_window_sum (f : ℕ → ℝ) {m n N : ℕ} (hm : m ≤ n) (hn : n ≤ N) :
    (∑ i ∈ Finset.range N, if m ≤ i ∧ i < n then f i else 0) =
      ∑ i ∈ Finset.range (n-m), f (m+i) := by
  let g (i : ℕ) := if m ≤ i ∧ i < n then f i else 0
  have a : ∑ i ∈ Finset.range m, g i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact if_neg (fun h => not_le.mpr (Finset.mem_range.mp hi) h.1)
  have b : ∑ i ∈ Finset.range (N-n), g (n+i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun h => not_lt.mpr (Nat.le_add_right n i) h.2)
  have c : ∑ i ∈ Finset.range (n-m), g (m+i) = ∑ i ∈ Finset.range (n-m), f (m+i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact if_pos (by omega)
  change ∑ i ∈ Finset.range N, g i = _
  have d := Finset.sum_range_add g n (N-n)
  have e := Finset.sum_range_add g m (n-m)
  rw [Nat.add_sub_of_le hn,b,add_zero] at d
  rw [Nat.add_sub_of_le hm,a,zero_add,c] at e
  exact d.trans e

/-- Retain exactly the indices m ≤ i < n. The late side uses two masses. -/
theorem window (hr : S ≤ R) (hs : 1 ≤ S) (hm : m ≤ n) (hn : n ≤ 2500)
    (hv : 1 ≤ v-obs m) (hd : 1 ≤ obs n-d) :
    table R S d v ≤
      (∑ i ∈ Finset.range (n-m), 0.005*charge R S d v (obs (m+i))) +
      (v+0.176)^2*(cap (v-obs m) + (R-S)*cap (obs n) + (S-1)*cap (obs n-d)) +
      debit (v-1.5) + debit (14-v) := by
  let f (i : ℕ) := 0.005*charge R S d v (obs i)
  have h₀ := late_sum (show 1 ≤ obs n-0 by linarith only [obs_lo n]) 2500
  rw [sub_zero] at h₀
  have hsum := add_le_add (add_le_add (early_sum (hm.trans hn) hv)
    (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hr)))
    (mul_le_mul_of_nonneg_left (late_sum hd 2500) (sub_nonneg.mpr hs))
  unfold FrontObs.table
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  apply le_trans _ (add_le_add (gate_window_sum f hm hn).le
    (mul_le_mul_of_nonneg_left hsum (sq_nonneg (v+0.176))))
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := charge_bounds hr hs d v (obs i)
  by_cases ha : i < m
  · have ha' := ha.trans_le hm
    simp only [if_neg (show ¬(m ≤ i ∧ i < n) by omega),late,if_pos ha',early_exact ha hv,
      mul_zero,add_zero,zero_add]
    rw [mul_left_comm ((v+0.176)^2)]
    exact mul_le_mul_of_nonneg_left h.1 (by norm_num)
  by_cases hu : i < n
  · simp only [if_pos (show m ≤ i ∧ i < n by omega),f,late,if_pos hu,early,if_neg ha,
      mul_zero,add_zero,le_refl]
  apply (mul_le_mul_of_nonneg_left h.2 (by norm_num : (0:ℝ) ≤ 0.005)).trans
  simp only [if_neg (show ¬(m ≤ i ∧ i < n) by omega),late,if_neg hu,early,if_neg ha,sub_zero,FrontObs.U]
  exact le_of_eq (by ring)

def clipped (R S d v : ℝ) :=
  (∑ i ∈ Finset.range 240, 0.005*charge R S d v (obs (400+i))) +
    (v+0.176)^2*(cap (v-3.5) + (R-S)*cap 4.7 + (S-1)*cap (4.7-d)) +
    debit (v-1.5) + debit (14-v)

theorem clip_obs (hr : S ≤ R) (hs : 1 ≤ S) (hd : d ≤ 1) (hv : 4.5 ≤ v) :
    table R S d v ≤ clipped R S d v := by
  have hl : obs 400 = 3.5 := by norm_num [obs]
  have hu : obs 640 = 4.7 := by norm_num [obs]
  have he := window hr hs (show 400 ≤ 640 by decide) (by decide)
    (show 1 ≤ v-obs 400 by linarith only [hl,hv])
    (show 1 ≤ obs 640-d by linarith only [hu,hd])
  rw [hl,hu] at he
  exact he

end Wits.Gaussian.V14.Geo.Opening.FrontTail

end
end

-- V14SavingFrontEndsCost 656499d188ed4ca8d68ac3b2d04bb1a55a8f4814f4940bb287fbf1dee651403b
section

noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc FrontTail
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

/-- Cap the two tails and both omitted observation intervals at outward-rounded
    grid points, including the entire width of the v cell in the upper debit. -/
theorem endsCost_val {R S d v : ℝ} {r s a b : ℕ}
    (hRS : S ≤ R) (hS : 1 ≤ S)
    (hr : R-S ≤ (r:ℝ)/1000000) (hs : S-1 ≤ (s:ℝ)/1000000)
    (hd : d ≤ pt a) (ha : pt a ≤ 1) (hb : pt b ≤ v)
    (hv : v + 0.176 ≤ pt (b+177)) (h7 : 7000 ≤ b) (h8 : b ≤ 8000) :
    (v+0.176)^2*(FrontTail.cap (v-3.5) + (R-S)*FrontTail.cap 4.7 + (S-1)*FrontTail.cap (4.7-d)) +
      debit (v-1.5) + debit (14-v) ≤ (endsCost r s a b).val := by
  have ha' : a ≤ 1000 := by
    have h : (a:ℝ) ≤ 1000 := by unfold pt at ha; linarith only [ha]
    exact_mod_cast h
  have hv' : 7 ≤ v := by
    have h : (7000:ℝ) ≤ b := by exact_mod_cast h7
    unfold pt at hb
    linarith only [h,hb]
  have hm : pt (b+177) = pt (b+1)+0.176 := by
    simp only [pt,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring
  have p1 : 3500 < b := lt_of_lt_of_le (by decide) h7
  have p2 : a < 4700 := lt_of_le_of_lt ha' (by decide)
  have p3 : 1500 < b := lt_of_lt_of_le (by decide) h7
  have p4 : (b+1) < 14000 := lt_of_le_of_lt (Nat.add_le_add_right h8 1) (by decide)
  have hc₀ := capCost_val (Nat.sub_pos_of_lt p1)
    (show pt (b-3500) ≤ v-3.5 by
      rw [delta_val p1.le, show pt 3500=3.5 by norm_num [pt]]
      exact sub_le_sub_right hb _)
  have hc₁ := capCost_val (show 0 < (4700:ℕ) by decide)
    (show pt 4700 ≤ 4.7 by norm_num [pt])
  have hc₂ := capCost_val (Nat.sub_pos_of_lt p2)
    (show pt (4700-a) ≤ 4.7-d by
      rw [delta_val p2.le,show pt 4700=4.7 by norm_num [pt]]
      exact sub_le_sub_left hd _)
  have hd₀ := debitCost_val (Nat.sub_pos_of_lt p3)
    (show pt (b-1500) ≤ v-1.5 by
      rw [delta_val p3.le,show pt 1500=1.5 by norm_num [pt]]
      exact sub_le_sub_right hb _)
  have hd₁ := debitCost_val (Nat.sub_pos_of_lt p4)
    (show pt (14000-(b+1)) ≤ 14-v by
      rw [delta_val p4.le,show pt 14000=14 by norm_num [pt]]
      linarith only [hm,hv])
  have cp (x : ℝ) (hx : 0 < x) : 0 ≤ FrontTail.cap x := by
    unfold FrontTail.cap
    exact mul_nonneg (by positivity) (positive_bell _).le
  have hp₀ := cp (v-3.5) (by linarith only [hv'])
  have hp₁ := cp 4.7 (by norm_num)
  have hp₂ := cp (4.7-d) (by linarith only [hd,ha])
  have hS₀ := add_le_add (add_le_add hc₀ (mul_le_mul hr hc₁ hp₁ (div_nonneg (Nat.cast_nonneg _) (by norm_num))))
    (mul_le_mul hs hc₂ hp₂ (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
  have hS₁ := add_nonneg (add_nonneg hp₀ (mul_nonneg (sub_nonneg.mpr hRS) hp₁))
    (mul_nonneg (sub_nonneg.mpr hS) hp₂)
  have hS₂ := pow_le_pow_left₀ (by linarith only [hv']) hv 2
  have hS₃ := mul_le_mul hS₂ hS₀ hS₁ (sq_nonneg _)
  have hval (x : ℕ) : (frac x 1000000).val = (x:ℝ)/1000000 := by
    rw [val_frac x (by decide),Nat.cast_ofNat]
  simp only [endsCost,val_plus,val_times,hval,
    show (g (b+177)).val = pt (b+177) from val_g _,←sq]
  exact add_le_add (add_le_add hS₃ hd₀) hd₁

end Wits.Gaussian.V14.Geo.Opening.FrontObs

end
end

-- V14FirstObsUnits 4e1aac163b6689c34e9109ee9de30126c2df06a65c7ec3e62086911a1b68df61
section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem combined_upper {R S d v : ℝ} {r s a b : ℕ}
    (hRS : S ≤ R) (hS : 1 ≤ S)
    (hr : R-S ≤ (r:ℝ)/1000000) (hs : S-1 ≤ (s:ℝ)/1000000)
    (hd : d ≤ pt a) (ha : pt a ≤ 1)
    (hb : pt b ≤ v) (hv : v + 0.176 ≤ pt (b+177))
    (h7 : 7000 ≤ b) (h8 : b ≤ 8000) :
    FrontObs.table R S d v ≤ (totalCost r s a b).val := by
  have hv₀ : 4.5 ≤ v := by
    have h : (7000:ℝ) ≤ b := by exact_mod_cast h7
    unfold pt at hb
    linarith only [h,hb]
  refine (FrontTail.clip_obs hRS hS (hd.trans ha) hv₀).trans ?_
  have hm := middle_upper hRS hS hr hs hd ha hb hv
  have he := endsCost_val hRS hS hr hs hd ha hb hv h7 h8
  rw [totalCost,val_plus]
  exact le_trans (le_of_eq (by simp only [FrontTail.clipped,add_assoc]))
    (add_le_add hm he)

/-- The observation component at all 74 by 5 positions. Both exterior pieces,
the central sum and the two debits are included in the same rational price. -/
theorem costCode_upper {p : Parameters} {i j : ℕ}
    (hp : p.σ=5) (hi : i ≤ 73) (hj : 162 ≤ j) (hu : j ≤ 166) :
    Opening.obsTable p (((i:ℝ)+40+1)/10) (((j:ℝ)+1)/40) (sendTo ((i:ℝ)+40) j) ≤
      (costCode i j).val := by
  obtain ⟨hRS,hS,hr,hs⟩ := scale_bounds i j
  obtain ⟨hd,ha⟩ := d_bounds hu
  obtain ⟨h7,h8,hb,hv⟩ := signal_bounds hi hj hu
  obtain ⟨hR₀,hS₀⟩ := ratio_bounds hp hi hu
  have hA : ((i:ℝ)+40+1)/10 ∈ Icc (4:ℝ) 11.4 := by
    have h : (i:ℝ) ≤ 73 := by exact_mod_cast hi
    constructor <;> linarith only [h,Nat.cast_nonneg (α:=ℝ) i]
  have hQ : ((j:ℝ)+1)/40 ∈ Icc (0:ℝ) 4.2 := by
    have h : (j:ℝ) ≤ 166 := by exact_mod_cast hu
    constructor <;> linarith only [h,Nat.cast_nonneg (α:=ℝ) j]
  have hv₀ : 0 ≤ sendTo ((i:ℝ)+40) j :=
    (show 0 ≤ pt (vCode i j) by unfold pt; positivity).trans hb
  exact (FrontObs.table_upper hp hA hQ hv₀ hR₀ hS₀ hd ha).trans
    (combined_upper hRS hS hr hs le_rfl ha hb hv h7 h8)

end Wits.Gaussian.V14.Geo.Opening.FrontObs

end
end


-- V14SavingFrontMiddleSwift 442c6bd24bb4ffe34c452815186e887725769dfdd4ca4a04b3b173118e504a42
section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs
open OuterTrial.Calc
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option Elab.async false

/-- The 2,300 density values packed into one 116-bit-stride word. -/
def wordDb : Nat := 0x814322c5744c2ffee41682155000081defaf8c08e80a9f0aad7a150000827b86839da2ac750a8046d3000008318c629a7aea318a27b38ddd000083b6baaf431cc0a87b5ed2caf0000845564d99d598c1c97b45d338000084f4c56ead921879259c9d5e800008594dd353573090e4f5e3dfcd00008635acf4c1e839491e2d73266000086d73575abdd088ee3679129100008779778118fd4a9ce3512ff080000881c73e0fc76dce6434ea9e56000088c02b6017bbe16a848d3afc5000089649ec9fb459f7f1b26aa0a200008a09ceeb07580b06f8f224d4b00008aafbc906cc5f2932a72cd2dd00008b5668882db5d4e7eba741c3700008bfdd3a11e675e61e1e5238c500008ca5feaae5f98eb76f6836c6800008d4eea75ff3187925cce1470200008df897d3b942047e5c5d81f9c00008ea3079638937ca932b33e68c00008f4e3a90778ceef1983d6d85700008ffa3196475d58c22ed29f8f3000090a6ed7c50c5d8362ea9c3d90000091546f1814e47a05b604f9e9600009202b73fedffb3b7ef0235324000092b1c6cb10528a998739d6aca000093619e918ad967f63d1cc09c7000094123f6c481f9b148f60ded8a000094c3aa350f0d8972e33c9437900009575dfc683b78dc5beb6ea41900009628e0fc282d8636fceba7dc5000096dcaeb25d4b12662acf882310000979149c6638881aa83c1947d300009846b3165bcc72174e0b16516000098fceb81483e20c3a05795788000099b3f3e70d186bd6e229d760700009a6bcd28717d86dba261b7c6f00009b247827204b61daa808f4c3e00009bddf5c5a8f0c3c06ad28522d00009c9846e78043188f6a00b989500009d536c710154f3e221c23208e00009e0f67476e4d483fa88475f9300009ecc3850f13f53c6473cb81aa00009f89e0749d0342afa93be17b70000a048609a6e0f883289ca57ff80000a107b9ab4b52ee460f81ffd180000a1c7ec91070f5ccb4f29994480000a288fa365fb558a1b9b3cbab10000a34ae38700c03b2b82f5c5be70000a40da96f839322c758ad55dc80000a4d14cdd70569cc50b849462d0000a595cebf3ed7095b15e9a76660000a65b30045763ba2336cba8ede0000a721719d13aecba4a09a3e8290000a7e8947abfadba728743e1bd10000a8b0998f9a7ab466225f2268b0000a97981ced736a67b832d2f02b0000aa434e2c9dec07d8e8b79d5230000ab0dff9e0c72628886f0ad8ed0000abd9971937529a6d0073f82600000aca615952aabf2f91d4d903350000ad737c09eb19d43394070c7c40000ae41cb70769a4f9005247b09b0000af1104c2c57565269436fc6aa0000afe128fbcb2509d3d4b774e730000b0b23917773deecb0bf966f4a0000b1843612b6590b2514b47aa660000b25720eb72fde7f67be2683220000b32afaa0968daf77b9fec88a80000b3ffc4320a2effcab716aa1d80000b4d57ea0b7ba81e91386918b40000b5ac2aee8aa84546fac6acc5a0000b683ca1e70fde0b691365ee570000b75c5d345c3d59185979ce0470000b835e5354254ce6539ada89210000b91063271e8eef9f1476d7d930000b9ebd810f284363535c52b30b0000bac844fac70ce96a1f011aa0d0000bba5aaedad33ea488a4d7688f0000bc840af3bf2a48b5c8861ab070000bd636618213ba22fe9b465ebf0000be43bd6702c34ac66bd13bc080000bf2511ed9f2240dc77da8e7700000c00764ba3eb5ec44017fc842e0000c0eab6dc37cfa94169f4c32d10000c1cf0963efad200792d644e960000c2b45d62db71693c9a74fce1f0000c39ab3eb811f0017c754c497b0000c4820e11789282a9753531d100000c56a6ce96c7e40de228e5647f0000c653d1891b669ace0a10ae7600000c73e3d07589f2eeb0069a8ac00000c829b07c0d48d89e9b4eb58930000c9162d0039507feaf39f65f990000ca03b3adf46ebaa0a14b958150000caf245a06f283fbcdc94e40c90000cbe1e3f3f3cf2d82fd3abe3d00000ccd28fc5e78522e4dd25ba53a0000cdc44a34cb3e2ccdf13a0e18e0000ceb714603cc487e538193a9a40000cfaaef68f7bd375a6bc897d250000d09fdc70d6ad7153306d15d600000d195dc9ad400e18d4794316e10000d28cf10b0b10c2cb1cd6a0c990000d3851ae6b92bcfa04e0283a060000d47e5b543e9f0b341e68cc6aa0000d578b37b1fbf62901264022030000d674248405f427113db54a06f0000d770af98c0c262931ce7be6990000d86e55e446d905eb1f894c0990000d96d1892b71df24c56b3939890000da6cf8d159bbde2b09166b4220000db6df7cea13116383b788b1c10000dc7016ba2b5f1b0d8a7179f950000dd7356c4c29b1c21fff9e9d7f0000de77b9205ebf50a0dd55298020000df7d3f00263d2ebb9fc71053c0000e083e9986f308210d485ab49d0000e18bba1ec07361c19e5cd5caf0000e294b1c9d2b306d01d8badfa10000e39ed1d19185836138805b0540000e4aa1b6f1c805b7c923dbd5cf0000e5b68fdcc84fffe5c96843b090000e6c430561fd02baa69331846a0000e7d2fe17e525250043ad10a450000e8e2fa6012d5e2103b3d100000000e9f4266ddce71249cf77d10f30000eb068381b1f70cdc0fdd136df0000ec1a12dd3c5aa4f0e577ee7d40000ed2ed5c3633ae447f2d54fd5b0000ee44cd784bb3acce98445f9660000ef5bfb4159f341d2f8de7ac1e0000f0746065325ab9702b678ba7d0000f18dfe2bba9f56d210b39fc180000f2a8d5de1aeccdef97e38673c0000f3c4e8c6bf08715a8777ed5ea0000f4e2383157754ac430f09ffc40000f600c56ada991ed6c36c391e60000f72091c185e25d034083797690000f8419e84deeefbe4656a89e2f0000f963ed05b4b442d729397a39a0000fa877e9620a78169c01c30b7f0000fbac548987e7b54262109b3580000fcd270349c681f1f62c81513a0000fdf9d2ed5e1bc792773686d6b0000ff227e0b1c21f419545691cfc0001004c72e675f38d3621ae0823a00010177b2d95c91762a8928d2e9c000102a43f3f13b3d6f87cf21632a000103d2197432fa594c1b0bbe0c50001050142d6a71d58f265837508600010631bcc5b3200880d5493b1ed0001076388a1f1838ad21cd735dd300010896a7cd557b01fcbf0bc5a48000109cb1bab2c2094686dce3ceed00010b00e5a01dab68a77353a4de800010c3807122ea698b9b81b9e27b00010d708168c1291d5f4705745c400010eaa560c960eb220802acd5c100010fe58667ce31b2b27a7fc0b510001112213e5eba5f25e638f7d6010001125ffff3d2f48e12fc08c13df0001139f4bffcc58b9c79f2e24ad9000114dff97984fd89d892a368d280001162209d2103cb904ab7a78b85000117657e7be8de6bb4a4d0641bc000118aa58eaf259f134d3bc2f33c000119f09a947a17838a33c6b314700011b3844ef38b3068c169bc661d00011c815973533fc6ec11216061900011dcbd99a5c8d39d60fa12a86700011f17c6df566cbdd2ca33d51750001206522beb2f85d97222360676000121b3eeb655da956b40822ba1c000123042c4595971bd49dbfdaeed00012455dced3cd4ae2e6992d943e000125a9022f8ba7e1dc1a1d32454000126fd9d9038defac238c59190900012853b094734ec7b1d2d1337b4000129ab3cc2e320857343614fe2300012b0443a3ab20c91d5c0ddad1800012c5ec6c06a0f726640f02c71500012dbac7a43bf0a69b9c8a0fc9600012f1847dbbb5ed4f01f90b2a360001307748f502ddc4cc903ec77e8000131d7cc7fae2eaed2fc6daec8300013339d40cdba56142f152827730001349d612f2d7e706deb593634300013602757acb3673eb80357b91d00013769128562e2513d14de83661000138d139e62a88949140c7f24a200013a3aed35e17bd8574f471e6f700013ba62e0ed1b63c539fafe7c7600013d12fe0cd135ece5f44fdb66e00013e815ecd435abb331008c3a3d00013ff151ef1a44c6e351e50d66600014162d912d8343a284d9850bbe000142d5f5da90ea18bbaf74aebd00001444aa9e9eb0a228a09f25a48e000145c0f6e6217dcabc7a79587e600014738de7604d843d462ae20bb0000148b26241fcbba18cc3101153b00014a2d83f4093f1135134474d8000014baa4537c4562939c3f1ef0c900014d28a7ba6339508ee5965a11c00014ea8ad2ab7cf3eb1bf4436f3f0001502a5739321794f66fb4a93de000151ada797e19691d7029746e09000153329ffa76c1def9b381aef9b000154b94216446e7aa4675599871000156418fa2413fbd53b464c0c1b000157cb8a5709177c2c2106659a40001595733eede8748fc8fba16ecc00015ae48e25ac42d0891f569564200015c739ab9069357d61521f7cc300015e045b682ccc592ab6096a26300015f96d1f40ac141844382be3770001612b001f3a3c4f319ff0642fb000162c0e7ae047692506da90635e000164588a6663910fe4cb06b31bd000165f1ea10040f08451d1e145160001678d087446516193a9f460a3400016929e75e40133700123a5dbbf00016ac8889abde78d8b09bb9fac000016c68edf844b82f06fcd3130ea00016e0b19471345ac10a05085d2f00016faf0c5923a885bab84e21a1b00017154c9022cd37fa8b18061f09000172fc5117a4171b53f78ed2493000174a5a670bea63d3841ff8a9ed00017650cae6731bfca36032c5182000177fdc0537b029ee55bd6c6107000179ac8894545bbe9e181e77c0400017b5d258743299fe5e2de47f5700017d0f990c52f9b20ebb82e0dae00017ec3e50558703fbc629bf14370001807a0b55f2d54e1193723c9e1000182320de38da2abb117d3525ec000183ebee9562133051b4e662649000185a7af5478b32da43e7c7030800018765520baaf2124b6ce2688a500018924d8a7a4b53fa55fc51fc3b00018ae64516e5ec13270735c8e0900018ca99949c4252409fa50c161900018e6ed7326c24b60d9170718be0001903600c4e37c620c68322b990000191ff17f70a23f527b9e344afa000193ca1ec09c13874a5930bc73b00019597171b32dec9c5522b92b9500019766030247518ec893df096d700019936e473330d8a7a4cd46006100019b09bd6d32294e6ff3f0c5c9800019cde8ff164d0804c451e2392e00019eb55e02d0e54c45c725aa4900001a08e29a663a31459be0b937000001a268f4e2f3425cefbb15f36dd0001a445c1c1409df7b24974a83090001a624924bf8d96d61843e0989e0001a805688fb708a764b022dc6530001a9e8469b05d8d9e040dbd8e130001abcd2e7e613aaf15ffe3a09270001adb4224c380db4d55791080fd0001af9d2418edcd0cc21316dc3240001b18835fadc3d6038314f89d3a0001b3755a0a551c1893b58c08dcc0001b5649261a3cfdca3aedde79f70001b755e11d0f1a540ffb84013ff0001b949485adacb31799b401b6f50001bb3eca3b4974841db0690faf00001bd3668e09e2051c39c89011d10001bf30266f1e0779bef2413d29f0001c12c050d1249e1ce43056ce180001c32a06e2c9a7eda01c05835b10001c52a2e1a9a3d41c7d251020890001c72c7ce0e33cd2ec0ade929cd0001c930f5640eae41f937b03fa810001cb3799d4932c86228fc68e9580001cd406c64f5a5e57c53fb1a3d30001cf4b6f49cb1d3cfa7f2dcd5a00001d158a4b9ba6c989f4c6e3cab80001d3680eed7e091ca549f4989c10001d579b01fe5c84070fbd30459e0001d78d8a8dd8a65c165d48808e80001d9a3a076568e893edb89cddc20001dbbbf41a7a23d83cb0aa64fc10001ddd687bd7a8bda18d10fa3ad10001dff35da4ad3a8068e9824ae120001e212781787bf53bb3786245f70001e433d95fa1940166511ccc9000001e65783c8b5ec418b3c7ef940d0001e87d79a0a587161883a6d180a0001eaa5bd377881639d3abdc87920001ecd050df6029e4bb3ba0a4a4d0001eefd36ecb8d6790823b4a66c80001f12c71b60bbad02cec38d062a0001f35e039410c072144015ee4c60001f591eee1b06024f7fceec379b0001f7c835fc057cb21e97d78da4c0001fa00db425f3f0a1968a8795df0001fc3be11642f3c95529516db2f0001fe7949db6dea1dce40ee8210a000200b917f7d7540ebabc9b22833000202fb4dd3b22826fc2226268a00002053fedd96f04832b92d29416500020786fa75be134412fe3f35d03000209d0761790f066666f623a67200020c1c63301c910090c73d877b500020e6ac432db2be767828be88a2000210bb9b958e23ba99712690d590002130eebd03ff259ac8f452bfbd00021564b75d4615c25f7a00b0477000217bd00b942fe594341aa0730500021a17ca6327fe9d62a59110b2000021c7516dc373c47cc0dc64f59300021ed4e8a805a2d7d3e0314a25b00022137424c7cd78ce517072ca380002239c2651dd2eceb6474006b90000226039742bfa304b98e1d0aa4a0002286d97ac17ccdd9e2526e2e7b00022ada2a1d35dd07baa440821bc00022d495127c8975b37418036eb500022fbb0f5fdf4f76cfa676260190002322f675bebe6d0043a5c2b7de000234a65bb4c4cc3793085f4f0f90002371fef05a6fcd310b0c610e1d0002399c23ec38068c7a1b2897e6500023c1afd08880bf897e73fe0d8000023e9c7cfd13c9b50ce0ff27bd800024120a66ec69d3ee903b69acdf000243a77c04fc8d429adee7996df0002463100698453661976390e17f000248bd3648a1678e20fc9d7f09800024b4c20510e0c9f5d113bf36af00024dddc133fd5ebc5b6b0866f14000250721ba51d630122262ff919800025309325a9918bd452c8fedf1a000255a3080d1a8c2d56785cab2fa0002583f9f77cceab48d35e6cb49900025adefb585e9897800f0fd0e3a00025d811e6f034838cf307da8a11000260260b7e7612d89addf3a85f3000262cdc54bfb92d7a3b068c85da000265784e9f63ff7ef1dd7d14de100026825aa430d4a4ce12cd37bcf300026ad5db03e53dc86f8490cebfd00026d88e3b16b9ddbac3ad4bd1430002703ec71db449b6269e6d5adf1000272f7881d695f383a6d492b9af000275b32987cd5fe81933463d8c900027871ae36bd57716fcfee6404900027b331906b303b087a578a637600027df76cd6c6fe49c337063de2c000280beac88b2e7ce563f85a1fb100028388db00d3946f198defc671c00028655fb262b3a3e5b36b29c9ba000289260fe263a1018bed0f9716b00028bf91c21d05393aa99fd3530900028ecf22d370d2d94f88b703b31000291a826e8f2ca4738c397beb22000294842b56b445fc397e1cf842c000297633313c5ea6f6eab0a83b6800029a454119ed2db39b1f8d8993b00029d2a5865a692508de5fb3b0bf0002a0127bf627e3b375a455484a30002a2fdaecd627437043c1e20e8b0002a5ebf3f0055cc4460a3852e570002a8dd4e657fbe0d106e8ea8b5a0002abd1c138030360eb8415aadc10002aec94f7485271d5b325a74e810002b1c3fc2ac2f8ba6c024619fe30002b4c1ca6d426474685fffb4cff0002b7c2bd5154bc939b33e9661e80002bac6d7ef19045304fc9587b960002bdce1d617e3c66e8d340ed0f50002c0d890c645b1241703dcc14140002c3e6353e054a48db20fe1b4760002c6f70dec29dc6873bb225a7e10002ca0b1df6f97bf9fa219d699660002cd22688795d20ba0d239c7f3c0002d03cf0c9fe729b2f7b11563350002d35ab9ed133494a3b070f3a890002d67bc722968b77ddb6afad2130002d9a01b9f2fe2a640fdc4275b60002dcc7ba9a6dfa59302a0fb98290002dff2a74ec946424cc34df598c0002e320e4f9a64dd662dfd8bec580002e65276db580e43e95f7c3868b0002e9876037225e15ff85ea557c50002ecbfa4533c5284d1017b57d870002effb4678d2a67449a74ea95230002f33a49f40a2322026a0dd739f0002f67cb214020a83514c89acc450002f9c2822ad68354664d271c37c0002fd0bbd8da306d95f82966cafd00030058679484d0523edd9aa1f84000303a8839a9d4e22ac3eb8e49b4000306fc14fe1494ae6ec97f72c6500030a531f201bd2eb8899b0f440300030dada564efc8aae03903842e20003110bab33db3e98636e4a099c90003146d33f7397ff38f38ca18ce0000317d2431c78d6014904304247200031b3adc141d0537f55b07efd7400031ea70251c1cc26b896d26b97100032216b94c1d6418ce45d1f43980003258a047d030375e4375976c7c00032900e7616561e06657ef4645a00032c7b6579593e12a8bed0860b900032ff9824817e57bdd866396a610003337b415401bd9dc440e945eec00033700a626a0cf2c01123e61d0300033a89b44cab52ee09aec133ef600033e166f5606406496b66ff40ad000341a6dad5c7de33881a1602b790003453afa623a54512b6edd510e0000348d2d194de3ffbd34ad7569bd00034c6e640a6d4976aefb0cfb9030003500db562dcbb8ed2195e726f7000353b0c941601ce95bbdf2c9d5900035757a34c6bcb1bad3d2a91c0b00035b02472db7978ea097f8df9b400035eb0b89241662daef931e3c6100036262fb2a4fcde2f7cec5b40af0003661912a974bae1194200806b0000369d302c69012bbcb05c6b257600036d90cf3bd25a502ca55b093eb000371527bc6bf5d7db8b18e3e83e000375180c2830d8b0ce5d42a6333000378e1842459243fc34cf2381e500037caee782c5e19b6f8f6200440000380803a0e62aa5425e7e2bca0b000384557f957bc0f40ac46afc3eb0003882ebbe9c0c3afbc6b7af6aef00038c0bf2e04760ee3f1f152889f00038fed28518e0da920232810e58000393d260197ebda5c2c68cd092a000397bb9e17719d88cabe3b733a200039ba8e62e2fcec4975287e7edf00039f9a3c43f62563c30e21b3f050003a38fa44277e7b09bce2bc980b0003a7892216e18fba87421134ed40003ab86b9b1db8eba4818be169320003af886f078d125618479a2f48b0003b38e460f9ecbc68d060ab16150003b79842c53db8dd39465ba0b350003bba669271deeee03a2bd5e00e0003bfb8bd377d679c24e2809b94b0003c3cf42fc26cf8bc468e9706a80003c7e9fe7e7456f9280bd123f170003cc08f3cb5284366cfcdd25c0d0003d02c26f3430810bf9c50084aa0003d4539c0a5f941e083866c8dab0003d87f57285cb2f402e7d0cb0f70003dcaf5c688ca249b8d91b32d5e0003e0e3afe9e22f04519be04f9d40003e51c55cef39330331331194120003e959523dfd55e766eb00e72280003ed9aa960e52d263c945a11eb30003f1e05f653ce18f1ef5cca8df30003f62a787c45341e9526de5a43b0003fa78f8daf0c5d065b643a54e50003fecbe4b9e70136d42355fcae3000403234055870604f05b9026e310004077f0fedea968cf034d98100800040bdf57c6e907338b051145ad7000410441c281a2fd94f9e9c4248a000414ad615cd95f3aed20b0e67050004191b2bb44850496730bef42a600041d8d7f8152217b2e5898c798900042204611aae4e17156af3c1a970004267fd4dae3a97a1cf56b5f1f600042affdf204b5c590dec6e796fa00042f84844d13e3fedce25fa0fd20004340dc8c7441388cf3fb7ee33d0004389bb0f8be17215c1626af55500043d2e414f42793ac24c7764c5b000441c57e3c7329ca4e047a30e4c000446616c35d68785473f40adf0c00044b020fb4da6b2083e6b99505500044fa76d36d734939786104935c00045451893d12da609b1c31b168300045900684cc3fae18795756560a00045db40eef14ef9c1d9aa8861090004626c81b126e29d5584963271c00046729c52414e5dd5263a7f264100046bebdddcf70cacd32b5623bc7000470b2d074e5872d1d30dcfaea40004757ea188fbbfd35b4c058a73100047a4f55ba5b7af86d07cafda6f00047f24f1ae2ff876216f3a4aa7e000483ff7a0db11752d9211d9ddfa000488def386267b7c8b72d4209b400048dc362c8eab5942a882206033000492accc8b6e6cca6262cb7e7f60004979b35873b8aceaf096ed165a00049c8ea279f869d1c6014dee4db0004a18718256b049c4f728dc91c60004a6849b4f7c28baeb69e143a140004ab8730c23aaac07fc59dd2a760004b08edd4bde9c9fcb76d8e4c480004b59ba5becc861d3bd965e0c0b0004baad8ef1989f5a00ff5cd86db0004bfc49dbf0a0d795de639468480004c4e0d7061e216131a49ddd2900004ca023faa0b9896b6b85e11da90004cf28dc9245e03875b49728bbf0004d454b2aa805a1668a76092d8f0004d985c6e2b1a3e94ca5ede95660004debc1e2f16e0aa1f04e345f280004e3f7bd8837040ac3d916904160004e938a9eae62010d373052392e0004ee7ee85848b4d38c9ce4643d30004f3ca7dd5d7025de97864f7eb80004f91b6f6d605cb5d4ee02d3a930004fe71c22d0e82097eb40fb5247000503cd7b2768f303cc07895eadd0005092e9f73584d48e344408685300050e95342c29a81bd09cd85f39a000514013e7191f32e4245b8618ba00051972c367b1579b5a782a1606500051ee9c837169b0e95c48a76f9e00052466520cc28517c43bb1a8b23000529e8661a2b46ad14087ba2ca500052f7009953fe3dc2c22b08528a000534fd41b86b9fab55d46b1e05e00053a9013c2996a2bb3da8728a9d0005402884f73750bd85f7966db5f000545c69a9e39f08777df5bb982300054b6a5a041feb21fa6ed3f999800055113c879f55d77a632684d25c000556c2eb555758dba648fed27bc00055c77c7f0775e572abf43025b20005623263aa1edc2ee18aa8efde3000567f2c3e5b2ada175576038b0000056db8ee0b369ce01167a35991200057384e78750e741e9cd8de0e4c00057956b5cb4dc3b3c752e71fa3b00057f2e5e4d22eb64966c16ec6650005850be6877324aff89cc64e13c00058aef53f991d047d7bd7dde59b000590d8ac2786789dfa99e6e7762000596c7f49a10638e9a672a20b4400059cbd32deaa264cf8993ee89f40005a2b86c878d3b92f4a4d771ca60005a8b9a72bb59c14a141f0f67cc0005aec0e866e55938d8c8ea2688e0005b4ce35d9a83a17d0495d16e120005bae19529575ac0a8fed4776a20005c0fb0c001ccdc6ffcbcd2dbc10005c71aa00cf740197a674d1d38c0005cd405703bd9f2251ecad569580005d36c369d22c132da80088c98f0005d99e4496b9103b07bc0e00f220005dfd686b2f636cded9fc48b0c20005e61502b936cf743db41058e060005ec59be75c2164dc02190103980005f2a4bfb9cd9d02c86fa26b3180005f8f60c5b810106a5a51bcc4b30005ff4daa35f9a42c0d8262f9df1000605ab9f294e678c828b54b439900060c0ff11a9368c3b4956e930b10006127aa5f3ddc17fdb8c59fe291000618ebc3a44749680c1bff9961300061f63501ff25a5985ebd18a042000625e151600d96fcfb12f70b0f200062c65cd62d7b3b4d068753cd63000632f0ca2ba341e5564d5773f7a000639824dc2da7d97f98933ed8610006401a5e36031d7a6bcb3829e4b000646b90197c2253ac35b29b820f00064d5e3dffdfba41917e7c5a2460006540a198b4afacaef0dc490e2600065abc9a5c1dd75f7eae653bf3900066175c699a0eeae641b5f7794900066835a4704f6bc92fdea4b309500066efc3a11dae6c2bed2338b056000675c98db52f47b20cb59fabde800067c9da59676ac19f9196b55ca80006837887f71d4eb6fdd5cd754e000068a5a3b1dd571b3d636210e28600069142c5569b4b4615f54962fd7000698322cf2b8f4b3af19d13877400069f287848ca5bc265b2723e2a20006a625adb4c136923065037744b0006ad29d397e8f9e384b289d892a0006b434f058ead1ca8dc34ca5acb0006bb470a63d19cd04c7d5ed23d60006c260282a0de9829f9707311940006c980502279f6743244d1fcfb20006d0a788c95db4ad5010deabe460006d7d5d8a072cc8e9c562c6d03c0006df0b462ee8a526abc73d9afcd0006e647d801686dfb7e5366377550006ed8b94aa192b48d7a97a955b40006f4d682c0a3c4b474815921cea0006fc28a8e23716791abff41cb9b000703820db18c050982730d7bfbf00070ae2b7d6e9932c158ac78a14a0007124aae0028fa90841f7f7b2fc000719b9f6e0b9c6e02afa1ba1182000721309931a5f34a49fc0c70348000728ae9bb1960a8d07eab5aaa2f000730340524d5497c4107cb102e2000737c0dc5555c4071dc5616e9b500073f552812b48cbd6ec908fa062000746f0ef323dded5cb55386656400074e94388ef14ab56f139fec1c20007563f0b0985e4fad41da86758800075df16d886e780c06026beb1bd000765ab66f7ddb829aa6ada2a85600076d6cfe49ca7a07bbdd7b39ae9000775363a75f3ebecf3035de239000077d072279e5d159daaf336a237000784dfbd58fcc1388ac668adfd400078cc0121c6a6696060a33299c1000794a827d339c3e6369c07697ef00079c9805925378d384f5c4bf67e0007a48fb274820a9b04ea0f652940007ac8f359a762ef6341cd5d26c40007b496962acb1993453ed7565240007bca5db520acc1cf331306ad8d0007c4bd0c42b268d2d70f7412c540007ccdc30353687b33bf7b049da10007d5034e68078e376b3fe5875370007dd326e1f9609a36b9ff5ed7130007e56996a6570bea2daddf59bd80007eda8cf4cc88b271fe033959500007f5f01f6975c3ae242032af3ea0007fe3f8e58fb9cb2e0c9ac80dc700080697237e0d0f8866cadef069a00080ef6e64177917a2669e5e99ae0008175ede1227803f2c07ffdaf7b00081fcf12652c91089e0ce4f30db000828478ab5be422c74f5b7ebda5000830c84e85404f6d6653ac29d4300083951655b4728e0fb565dcbcec000841e2d6c59c6c74cb4d044f36800084a7caa58436213d2581f06d870008531ee7ad7d7a6cdc52fb36a9300085bc99665ced05afbc97d8e6ec0008647cbe2802acf1049aeb5822300086d3866a1300e2901b60a60987000875fc9784be30389d25d0c7e7800087ec9588c69198b717006dbcdd0008879eb1784629643b10ac4e81c0008907caa0ec8a925e0a5a6d3888000899634a1cc66045482639dc4d50008a25299757c2ae4ef490526a990008ab4a9ff292931b3d01c9793430008b44b6574226ce481c5f799ef00008bd54f1e0b974c19c0c14aa0ac0008c6674d255ef104363e47f1bf80008cf827f359855c9931bf031a760008d8a6900b6deba4dd48e915c4a0008e1d387a76f78f9ee8b33d0bc20008eb096e10b8ee0982f8ff8c1490008f4484b54f713afcc1996966230008fd9027886c3cd657bb7b72ce4000906e10ac5f4fa9a3e010470fe80009103afd2f0cd32789e304af1800009199e06ebd2fb4acf268dade610009230a302b0f12b9e07f8c46cba00092c7f812235e3149855f647216000935fe020d6e219ea65e6a85f0c00093f85bb2f9533b353f18b5201d00094916b4d243f5f430c6f9fcd4d000952b0f745d386339971b15d1ad00095c548ae162101c08b38bc6493000966017802d79c952475068226500096fb7c70eeae3e776e4d0aa31b00097977807126229fc3f864ae01100098340ac9bebf132eb3bd2402a100098d1354087c1e634592f91ee82000996ef7f36f88c686e41c399b210009a0d536ae6a10da6643712d5680009aac482fcc5576100aab5628550009b4bd6cb6efc728867554b338c0009bebffc78c46b1c7fedffe28310009c8cc3ae518dce99166754eed40009d2e230a5c232c758c266ab4110009dd01e66b99f00b38f9478d3bc0009e72b64ee82f8850061fdcb3e20009f15eb4ed6e86a656476ef19970009fb9bdf2e612475dbf015a7429000a05e2ec7e77a74eeced25dfb9e000a1033e5b1ec2e6eea2f4eaa37e000a1a8ed3a41b2450fb07db910f8000a24f3bf378842d92ee4d533db2000a2f62b155e39a4fea3dc864f97000a39dbb2f00e9b2e88cd0bf62ef000a445eccfe2122be1ed6b6d6ac2000a4eec087f6e8a8942e2f9943d5000a59836e7a8abaa1c8f5370361a000a642507fd4f3ebb57ec0727792000a6ed0de1ce05e1bc15844c4557000a7986f9f5b2366203ba609f5b5000a844764ab8dd924deb574b9ad0000a8f122769966c69e066f515668000a99e74b624e4df5d2b0622bf0f000aa4c6d9cf9c39776ede0a87a8f000aafb0dbf2d0718d3db2b43672d000abaa55b14a9eba7897bf376904000ac5a460855b7ec7476e014ed4f000ad0adf59c91151add2012228b9000adbc223b974e079a69b790e33f000ae6e0f442b491bf21085049af6000af20a70a68693069d99e845ec0000afd3ea25aaf44c85ff3e61a5b8000b087d92dc863dd90ad6bd6a0d7000b13c74bb0fb8e4c3d771186763000b1f1bd6649d053b4377849bb07000b2a7b3c8b9b7970b90f916dfcd000b35e587c1d014fa047c3bfa477000b415ac1aac1a39f8568ae7c01a000b4cdaf3f1a9e4445a8d3a43166000b586628497add2e9d52adbbdda000b63fc686ce43338f2d68268792000b6f9dbe1e5883ee513a0da2a40000b7b4a332812c290d7b39d1de5f000b8701d15c1b980c97643bb182d000b92c4a2944ec5d72a7fc32d8dd000b9e92b0b2608bbcf6dedc55cc1000baa6c059fe3109cf89b9dc920b000bb650ab4e4bce13f0e19d0d7d5000bc240abb6f8ff17d4a1796c3e0000bce3c10db371184565e2e24cb1000bda42e4c4461a9965cfd0079c6000be65531835f4e6c7f9bc127cd0000bf2730131ba7a4da6e5db43766000bfe9c5df0938220e2009630892000c0ad151e92fe0ad1303c24b0af000c1711e74ce42ae104920eef28b000c235e285519960f829541c41fe000c2fb61f435381235637bc5f6c7000c3c19d6613500cbfbdfb1dde3a000c48895800866ea3e96d3cd410a000c5504ae7b3afb513a785ebbf19000c618be4337643a197c6d41d727000c6e1f039391e8a22eab936be86000c7abe170e232ab48c7abf51b34000c8769291e0087a131b4cf275e6000c94204446475ba8b002b1045c8000ca0e373126185942592af797d1000cadb2c0160b0dc5e7daf0eff29000cba8e35ed57d04b2f3a7737107000cc775df3cb929ef94649a440cb000cd469c6b103a8532ff510e93af000ce169f6ff74bd042bfbb4a351e000cee767ae5b8739c96bf49e2a15000cfb8f5d29ef2ae54565b3b6021000d08b4a89ab350fe949e17d9929000d15e6680f1f228fd4d69623a03000d2324a666d26cfe2ef35382788000d306f6e89f853abcde7b480690000d3dc6cb694d184018fcbce39cd000d4b2ac7fe23e5f9c9f8a0d6a57000d589b6f4a6ca00ba9c3a7620a9000d6618cc58b9b304bd8d8d323c0000d73a2ea3c45e944addca10935e000d8139d410fa427d3054d81cd54000d8edd94fb73ce413c691754481000d9c8e38290989a2d28be6370ff000daa4bc8cfd23fe01cd6b0af390000db816522eaa6e20af7fa4e5719000dc5eddf8d3a2a43aed619baf43000dd3d27c3bfb0cbf9fdc401a74f000de1c433943e1d94a7f2acd1b0a000defc310f831c451ff670939342000dfdcf1fd2e7bb2f5a12edeb86c000e0be86b985b053b0892938ec4d000e1a0effc575e79d93f4a180ded000e2842e7e017e5f3951cf07104a000e36842f771bc1be886b96dc732000e44d2e2225d7ced5d900662564000e532f0b82c05f7d82c5623eae7000e6198b7423500352a0988455fc000e700ff113bf5077863385cfbb9000e7e94c4b37cab33bd206074d5a000e8d273de6a9e6ef4b7e3684683000e9bc7687ba96aec960dc44dd47000eaa75504a09476e638150add52000eb9310132895118f96de46c640000ec7fa871f213f7196107bff844000ed6d1ee0306ce7cfff499a3aa8000ee5b741dab3e37de3d43db033a000ef4aa8eabecb4d3b852d3ff177000f03abe085c5f4fade7d167243a000f12bb4380ab00aeb53f3d74b62000f21d8c3be64102e55491711b36000f31046d6a1c6ba4aa1cc3417a2000f403e4cb868a2b49c48dfa2bd7000f4f866de74cc72a0011dd5aa22000f5edcdd3e42aacffb101096d80000f6e41a70e40206d9288c17d5eb000f7db4d7b1bd3fe91388219261d000f8d367b8cbaad930500860896e000f9cc69f0cc7e4995370a676b6a000fac654ea90984a364cedf47b0e000fbc1296e23fa297c2b297590f2000fcbce8442cc1c8c07eee7d788f000fdb99235eb8f0dfbe0a83ee944000feb7280d3be9882d6389a8fc10000ffb5aa9494a646868ad06d343600100b51a97084de26645b9a89bd300101b578e04582bc2d866a1de6c300102b6c63c97676af7fb3edb3dc400103b90378e6055f43651bc0e1bd00104bc3162b6b3b88ff85b9b15d700105c050c82c7e4e04290157390500106c56278088cea1e35b33f450b00107cb6741aa8ab97db7e00ca90800108d25ff5110deccf723201c98100109da4d62d9ff8de5892605067e0010ae3305c43038806443be6c8950010bed09b329e0e37b68c182a8000010cf7da3a0cea346c31b4405d3d0010e03a2c40b663d0bda9b8ff6a50010f106424e5f8c326a5934cae39001101e1f30ff0b991736fe6e8f71001112cd4bd5b37da2e13891358b2001123c859fa1af5a94ff3c9f9beb001134d32ae1ca64ab7ee717f56cb001145edcbfb9bd0e3d2b5fd6cc5f001157184ac0a6a469644f3368abd00116852b4b446511334d551593440011799d176420f7961e05e68318200118af780682e11de15bca16766f00119c61fd62bd20a35a4984fea110011addc9c007c5c3c1c695b88ac30011bf6769f87f68ab3ac6922b7cf0011d102750c460ceca1fe6f008330011e2adcb07c2ed7fe33b23d4f710011f46979c1624a3192869a23e74001206358f1a10bf23fd0bf7ff0810012181218fd420917c68ec91a3ed001229ff2560f7ccf4fc6e6a4651300123bfcc245c862952b9acfc0bb200124e0afdb6e5a2cf05ecff24f6000126029e5ca23b8c422619be071200127259889ffff67162beb02023400128499f463a7ac8288376ba2def001296eb374aff05697fa8e5029aa0012a94d5f96a7e3b9ed12004195f0012bbc07b9208c3c97cee76038c50012ce44999353a0958121913fe330012e0d9c7fb8cdbee5e2094b3f360012f38015369229e94c0ed54f11a001306378fbb217f98ee7e729307b00131900460ae0050d448830cf3ab00132bda46b2610a9b71eb5287b7100133ec5a0492d016de0e365ad772001351c26171c8775d3b5dcdcc06b001364d098d9bb1612b9336572a41001377f0553996a5744003de269cc00138b21a554fe115ad0488e8393b00139e6497faac7293ba2b212a8b30013b1b93c047c1b2d13a214223420013c51fa0576da60de8492ea61ef0013d897d3e3af09da9a5f027b9a40013ec21e5a4a2af25eb4235151870013ffbde4a0e689ef20b9ab6c5640014136bdfea5b366dbb41c8f35840014272be69e2b192b3086bd9afd400143afe07e4d1826b1c20601d6e600144ee252f221d4e2578f47cc2e1001462d8d7054eafbd6964c37fe3e001476e1a368f11bf6ba67e94593e00148afcc7730fbcfcfe714b66b9f00149f2a52852604aa3d9ce2cc9970014b36a540c2b6a8be95673deed80014c7bcdb809aa67c67a819409f80014dc21f86678ee8e7e14b6877d50014f099ba4d5d384b0428dba74bb0015052430d0777d4144cc179f506001519c16b969802ea743add6941600152e717a5236a5e09f6df09a6dd001543346cc17a2869788fcef002c0015580a52ae3f845562fab88baf500156cf33bee2140332012d14841b001581ef38627ec7d87d2759b84ce001596fe57f883c840615c2d64bba0015ac20aaa92f8ebe99718d2bfec0015c15640795c6b89be13bf8fee60015d69f2979c7179b902e3cb457e0015ebfb75c7161de8258ef02e02b0016016b3589e147ec3ef596eaecc001616ee78f6b90d931f7962d5a0700162c85504e2e08743bfbd7bd0460016422fcbdcd86a69182b44ef393001657edfbfb5f777ba561542b84700166dbff10e81032d7672e08a4ca001683a5bb8718f1181a4da61466f0016999f6be228b8e6ee065c648ee0016afad12a8deedaab5be733d1a90016c5cec0709ec8874a8beedbee30016dc0485db07b6bbaa4fca6f90f0016f24e7395fceb04b527d0c58b8001708ac9a5bacf25ae2e8058406100171f1f0af2994c0b39c58364d6b001735a5d62d9e052bce191d5e97a00174c410cebf9576c11db18d76a1001762f0c019534b413932fd4c49d001779b500adc55d6ef82eb9af5300017908ddfade227ecdc6b40892920017a77b6e2abd0e28842e390bfea0017be7dbd41f1eca4f3247c29e190017d594de1daccbf743abc8d16b50017ecc0e1f4b19720f23f69198a100180401da0a63d547ff4f6ac94c800181b57d7aece66cd22788fb6ed8001832c2ec3eab45c048c0355c81c00184a4329236b49b396232622fc1001861d89fd33deeed217091af2540018798361d11920f7a0134b60d380018914380acc108923612e69b45a0018a9190e02cfdcff9d3c56be8e90018c1041b7cbdb8b4d5065c6e71b0018d904bad0e871678b69423a99c0018f11afdc29b737c6d83376da3800190946f62217a0d58d82f81b1a700192188b5cc9b330109f164f0a8a001939e04eac69a0c8211033344dd0019524dd2b8d3871ed99ff5366ab00196ad153f63e957468fa64ba0ce0019836ae4762d7d647d0712def1900199c1a965747e5c98f286b66f8b0019b4e07bc562613063d5532caec0019cdbca6f98667acd92892c13160019e6af2a39fa54102542b5db7a20019ffb817da496480a3ed0dfa122001a18d7823b4bbe73517d19cf52e001a320d7bcb2e76070f86b325f0f001a4b5a17057b98c1ce79116dbc1001a64bd6673223bafb5cee766115001a7e377caa7e8ce46304a5f30ba001a97c86c4f61e85e56113c73b6e001ab17048131af04ca0a5876bad3001acb2f22b47da8b6ebfd0072f98001ae5050effeb9687e78f2d97655001afef21fcf5be1fa3174c22537b001b18f6680a637c67c7d55e9e501001b3311faa63d497c113360f528c001b4d44eaa5d24bc887ea4064cdf001b678f4b19c1d4bc13b180f1c23001b81f12f2069b7fd1a726136708001b9c6aa9e5ee8226503901147a7001bb6fbcea443b2e64c82e0b31bc001bd1a4b0a333fa81e9a43c51591001bec656338697ab97173f261cef001c073df9c7760b1098e24d9816e001c222e87c1db80794a923b853c7001c3d3720a713f8613efe299511c001c5857d8049a27225f21f52cab4001c7390c175f1a9d5ed120fccaae001c8ee1f0a4af5b8a6c552cf63c3001caa4b794881addc4241849770d001cc5cd6f273904f10508e9825a5001ce167e614d016d56e87a756e68001cfd1af1f3744e3de6514de0772001d18e6a6b38e30a994dc40a9d67001d34cb1853c9c7e7f0110ffbeeb001d50c85ae11f0f00afe54c1a6d5001d6cde8276da627e180aabdfc3e001d890da33ea4f419821b045957e001da555d1708d41ca1207af37afe001dc1b721530f90357cef994eb00001dde31a73b1e6882c8da4884160001dfac5778c2b198eea2fb8ea435001e1772a6b82e3c83221cfae50dc001e3439493fb03cccff6bff9e712001e511973b1d1e377e1a9fd43247001e6e133aac54e5e7dccb4904b74001e8b26b2dba477f5d9cd713bf62001ea853f0fadde16ccf28c5c1d23001ec59b09d3d916e7ea31573a7fb001ee2fc123f31561180d4c720935001f00771f244dc542a16e0968aa5001f1e0c45796a168314b2752423a001f3bbb9a439f2de9a404331f1b6001f59853296ebcb5c74bd3fa4bf4001f776923963d37b1474bcee3548001f9567827377f52d673cf162b14001fb380646f8073651794d73522e001fd1b3deda43c67a45150480ba5001ff0020712c061ba4650304de6000200e6af2870ed59a6fa95eb083800202ceeb6b46a91133f9810ff49400204b8d69273aa659e5c621657f800206a471f7b1a92f7e5d50a43f070020891bef5ae30b4094cff51d1b50020a80bee80b2c9242e85f7beb580020c71732b5f75e603e3c6091af40020e63dd1d3760a0d145bdc073a10021057fe1c154918800ec9488e18002124dd7877221cba08e533bd75600214456abfbe015baca7edeedef7002163eb92660b0bcf42ece8726020021839c41dba399c42601fcdfa340021a368d092374fa376760bd31a50021c35154cee99fc50ba811400e80021e355e4e67ccf39afdd34a061900220376973d5ae99080236f06b8d002223b382479eb7f635210f4b9b70022440cbc891cbbadfa3c041e5e1002264825c956c2be376a3ce2211d00228514790feff6d5a9e760293f20022a5c328abdfc65a3bdd0091c700022c68e822c5107b8ddbd7472b3b0022e7769c643ff6de586d5b3c8a60023087b8e3698ace6e207a7537d60023299d6e964031ff52d28d9356900234adc54861d929ccfdd1a3e24700236c38571922f80a7f96d531a7200238db18d7256c44cdac480fd81c0023af480ec4dcb15a2a45083f6510023d0fbf253fef3a7c0281a15d9d0023f2cd4f7337600b78a4c93c915002414bc3d863894f10d89b90ba26002436c8d400f726e2c4c9ffce427002458f32a67b2d06500d1e65a30b00247b3b584effa5243755111ad5c00249da1755bcf4874d14c668f4120024c02599437a272474dd323053c0024e2c7dbcbc8b49c37e490730a60025058854cafcab5337e220d2fa9002528671c27da509111fb4d2720d00254b6449d9b1bb7fb3cd299fe6800256e7ff5e8681f8bfbbe065b8eb002591ba386c811a149d79422bfc10025b513298f280366bd37c599f250025d88ae18a394307b26dc51c70c0025fc2178a84ba74b606b0184a1a00261fd70744b9c036916db57677b002643aba5cbab3dacbe99b61fc1c0026679f6cba1e50e8ad3503e46ef00268bb2749df1113f47791d174720026afe4d615eae42c1534d8c9e750026d436a9d1c5e8a6b66561eff330026f8a808923865c0bfd61b33ddd00271d390b28fe3c8b57bec1a84ee002741e9ca78e25d43ee3d0fa51a7002766ba5f75c83fc76b6b69500f100278baae324b55f4b2ab8c14d6ba0027b0bb6e9bdab95b1906e584c280027d5ec1b029e501c48f3c18cee80027fb3d0191a4afd34e8fdde35ee002820ae3b92da77adb1a07844e450028463fe2617de5cdc36602106a300286bf20f6a28669822b89d43ee4002891c4dc2ad827423723571e9080028b7b86232f9aba0e97c60806bd0028ddccbb23716736de4c5f73d520029040200aea5598174292ab065900292a584c9886ad83c5f8cf1117a002950cfb8b69b5c8eeee0a7a8868002977685ef007d446cb71931a1b100299e22593d989fe2716debe5e870029c4fdc1a9cc14a7954fdd24a1d0029ebfab250dc01a0127ef992180002a13194560c76288c8ea9f791ad002a3a5995195c15f90083b0df245002a61bbbbcc4096c180d37bf5eb4002a893fd3dcfdb88288af5c25582002ab0e5f7c1086777cfc89fb892c002ad8ae41ffcb6b79b9969922ff2002b0098cd32b12e32ded574b7301002b28a5b4052d8489108f7459f53002b50d51134c77b38f55f91f74e6002b7926ff912326a35f543f1b42f002ba19b99fc0b75cb768f03d47b7002bca32fb697c0884d27220c45a3002bf2ed3edfab08d098e00fbf5dc002c1bca7f77130768b8c1cb77d76002c44cad85a7cdb7852b8292b3be002c6dee64c7098580608a46f91be002c9735400c3c1567a98f1e48e90002cc09f858c0393b50ffaab39dcd002cea2d50bac4edf3409fd06008f002d13debd1f64e63ccc5f28db763002d3db3e6535205efb0205a00c02002d67ace8028e93874dd7291de14002d91c9ddebba8b9bd6b7a14c49c002dbc0ae3e01d9d06245cf081b13002de67015c3b12826fc4552118a3002e10f98f8d2a4150b6a25f69102002e3ba76d4603b6523f1875d3268002e6679cb0a88172263a1896ebd0002e9170c509dbc1aa635fb9fe6b8002ebc8c778606f0aeacc24dcc109002ee7ccfed3ffcdd4b7f4594e242002f1332775bb486c4e81f4f830c2002f3ebcfd981565675b9cfee4bf4002f6a6cae171eeb3a90c4195340f002f9641a579e3efc2c28852473c7002fc23c007497c210ddb35de45b9002fee5bdbce984d5fed06ad02e6600301aa154627840c7d81ea5f2f500030470c871e093a044e774f66bd20030739d910265f34eb577ea957e90030a0548f23fc7449edeed32888f0030cd319eaa9845fec2e926c5ace0030fa34dcd16ca9e7d1523304cb00031275e66e71ed40bb54577337da003154ae5a4dd02824477b276a79300318224d47b2879d1b2b2901ad950031afc1f2f8604fd826777c3c3e90031dd85d3624b2a66ea17d4ae1c300320b70936961cc679015150cc560032398250d1cc87d407d1e92ec0f003267bb29736d8d1248af4ea39e90032961b3b39eb3d544f3deede4cb0032c4a2a424ba7ffb229811216440032f3518247291afb95667ecb0ea00332227f3c8680e43737f012ebb20033512616e395f21dca75bdc86730033804c09e7c95894f8e3a4312a30033af99eb381b31d12d8b60d5d870033df0fd94bb13371fcebd8093ee00340eadf2adc842e1b1330e92d8000343e7455fdbee2a0f5e697620fd00346e6321ef1fa2897df7218283d00349e7a7549ab9306405395e38180034ceba6ee964bb3fe46d59e60a90034ff232dbe98923bf57ac212d9400352fb4d0cdea7aed709e87b75980035606f77305e43353f732c9a37800359153401362a5d12dcfa16cdd90035c2604ab8dbcf37e6ef3e2ae0b0035f396b6772de560837a27442e1003624f6a2b94792742f3c9738d94003656802efeac92686aab3254495003688337adb80438069a0896d6930036ba10a5f89039b40e0c4122c160036ec17d0135ed4fafa96f4e548e00371e4918fe2dda7a3686e077b4d003750a4a0a0091092d9789f4b15d0037832a86f4d0ddd032c4e7753110037b5daec0d44eab3ddb00def4020037e8b5f00f0ec65e30c25b718f800381bbbb334cc8e1173e8c4ac6bc00384eec55ce1b978e463c75ef86100388247f83fa31e47998cd194c540038b5cebb031ef36ca70301d713f0038e980bea76a30c73d70124291a00391d5e23d089ee6cc70eaaad7cd003951670b37b7fb4061b7fdd35fc0039859b95ab6d984461c04857a180039b9fbe40f6e36b994e25a39a970039ee88175cd2390a97d314d1896003a234050a211b6818e458a51c73003a5824b1030f41c68a5681bc865003a8d3559b922b224ed828b4d383003ac2726c1323ef960a748dbb912003af7dc097575c18f4c23c490d1c003b2d72535a10a09223df8b3a215003b63356b508d8a7bfd0d07b73be003b992572fe30d994727ed2e408f003bcf428c1df51e57fe711b988bf003c058cd88095fbfd5b55755b37c003c3c047a0c9b07b3c8b88b545f1003c72a992be62aa9864a94cc78fb003ca97c44a82d0660c724d9c2e59003ce07cb1f226dcb90a247d203d8003d17aafcda74795366035c9a07e003d4f0747b53c9ea7870838c5569003d8691b4ecb3755fbdf49d75e6d003dbe4a6701257e722a8e3f97f33003df63180890287e3fc28f82707d003e2e472430e8a434e147d4c8d14003e668b74bbaf2470bc7a15f8943003e9efe95027194e5b1a5a8d7c44003ed7a0a7f49abc7c9bfbb7d515e003f1071d097ef9eb1f9dd51bd193003f497232089a802d58fde29ab97003f82a1ef7935edf54a174d66932003fbc012c32d7c73de087e111630003ff5900b951c49cfbf35274f21b00402f4eb116312105b10fa7e20230040693d4042e0775ec893304f2530040a35bdcbe9c0aa2fe9cfe2585f0040ddaaaa4388429845ed51a08f400411829cca2874a4605a46fb42c2004152d967c3442bc4ea03f5ccc7300418db99fa43dee98f7b4970ee590041c8ca985ad2b893cac5eaec3f20042040c76134af13ce791dfd7a5800423f7f5d10e467be009faafe31600427b2371addd7b511192af93f770042b6f8d85b80462e2c20d5bbde10042f2ffb5a22dcaf6d0f922c0ebb00432f382e2169249cab6f1a80b5400436ba2668fe2b8c183a984f4a200043a83e83bb836c8e37fba3058850043e50caa8977dbfe8af6aba61210044220cfff63b939f90a695ee48000445f3fa915a44cbe8250bef6bc300449ca4cb12ed2c05bcece2e71a40044da3c8b30c20285ab712860251004518070ec94a91275ae8a494aa6004556047b4e35ce867328c55571e00459434f648c52f304bd5757dc3d0045d298a559d7f045d23d97efe690046112fae39f6647df1719e1304900464ffa36b95d43862acc88f017100468ef864c008fbbf09fc900f65b0046ce2a5e4dc106521c6bf7740c400470d90497a233d9f10bc4f0776000474d2a4c74af35fd9fd669cd44300478cf88d84d198d1dddfd2d185c0047ccfb3309ef81f08e33615595a00480d32637b71df511245cdc8f5100484d9e4568d0d30a8828ce0293f00488e3eff799f1799aa2749792a20048cf14b86d95666cfdbba64e61e0049101f971c9de0b4dce606684dc0049515fc276df7a74e1ab88fdbf0004992d56184c967d438494966fa90049d4809b671e8caa5965e02dcdb004a1661975700ee45aa4a9fc6cad004a58787ca5fd27697deaa37c921004a9ac572be15de80ee390d86e01004add48a121cf3e040209816a858004b20022f6c3a6f0c906e0237abf004b62f245510116184f3be17920c004ba6190a9c70d1f577165c41bc4004be976a73386bcd76410e03a554004c2d0b4313faef9096acbb73340004c70d706544c06ef75a62f963f2004cb4da1923caab3b2db3846f283004cf914a3caa519ce0905c732de5004d3d86cea9f2b0ca95066400e0f004d8230c23bbf7ce8e976b6675bc004dc712a71317c95960bf0cc69fc004e0c2ca5dc13b1ba0de169eca58004e517ee75be2b61c392990ab704004e97099470d75117295797305e1004edcccd612728fe57ba4640c06a004f22c8d5516fac8a49a00dc7615004f68fdbb57cfa9fb5889203c092004faf6bb168e4f24d8a594936e06004ff612e0e15ef6e0c55fe0e726d00503cf3733755d28883dd2ada3480050840d91fa55edae39aa0a680ee0050cb6166d36ba46aba8f3a2ae2c005112ef1b852eee93c884e1ff55400515ab6d9ebcf09baeda7aad23100051a2b8cbfd1e251ac2432bca39f0051eaf51bc89d0f6fbbe2c1d52fb0052336bf37786e6b99ee991fd58600527c1d7d4cdcc9e2a8c0a0d43390052c509e3a5718c4985368e6333300530e3150f7f56b2b1e37a72b34c00535793efd501c4e9518e98716830053a131eae724d22b94e6312d2330053eb0b6cf2ed60d68ccb32058d800543520a0d6f690d797f246b945100547f71b18bf392c14c89daaf2450054c9feca24bb6835e1e1921793c005514c815ce54a61c7d31c9a39e300555fcdbfd001389e54cc992f9fa0055ab0ff38b4a28e8997f7290b480055f68edc7c0b64b0126895c39770056424aa6387f877353fe37c4fc300568e437c714ba578777e6230e650056da798af18b18833476401f02f005726ecfd9edb4e403a85c16ab5b0057739e0079679862a5f9395f5140057c08cbf9bf4fe706645e182eb900580db9673bee113a69e7f5acfd000585b2423a96ebffd5f917491db50058a8cd214f502f27d9077045e3f0058f6b48cb33490c2987945bb2e2005944da927592fe77cd8909c067f0059933f5f51c3553603a6fe61de60059e1e3201e0a126b7fcaf5956bd005a30c601cba432d6c7fe26a8bf0005a7fe83166d312e90b8e2bdf901005acf49dc16e850b71f269dded49005b1eeb2f1e51af75bc7213d662a005b6ecc57daa4fc7db14532a9873005bbeed83c4abf5d4a6b6eb88e5c005c0f4ee07070323724e814652a7005c5ff09b8d470aa0749a23437a6005cb0d2e2e5dd854cfc1109ab8bb005d01f5e460444233b116f8136f3005d5359cdfdfb68f33652333d060005da4fecddbfe982f36751fd7a06005df6e51232d0d65a8c273c59444005e490cc9568883eac1daeed1761005e9b7621b6db4ef17117d562536005eee2149df2a28180513ad13ae4005f410e70768d38fa60c4e4b86f2005f943dc43fdfdbdce4e991ac1db005fe7af7419cc94ba4ecbbb2d63e00603b63aefed90ba5e4d8d00d94800608f5aa40572087e626d9a4ef990060e394825ff76fee108226173fd00613811795cc841b47529d61506900618cd1b8664e98360023481993a0061e1d56f030ba94e16f9ba3fa780062371cccd5a3c85fdf7e547c32e00628ca8019cea69a223a314fef360062e2773d33ee26a2a603204b3120063388aaf9204c3fd3aa4e1894b000638ee288cad73842f3c1bd3f3000063e57ef90e6db40dae9d197304c00643c6030a93bab3c48b12b498d30064938660042bdf53c1b35486c350064eaf1b7a4ac6b018b2be406a82006542a2682cbacebb4295c4664d400659a98a25aeffe780f320cbdaff0065f2d4970a8c707fd8f18190da600664b567733842d4c8a0ae122cb30066a41e73ea8ae07989085729a950066fd2cbe611feabd9548a9b444a0067568187e59a74eb2c219ceb6e20067b01d01e33583f39900ae74a81006809ff5de21c0de8cf15a4a672f00686428cd87750ffa273f82aeee10068be9982956fa5681920425d26b00691951aeeb4f1f6b02663fa0e19006974518485771e090b838a2d1fb0069cf99357d77a9d73533582be3c006a2b28f40a194ea196549ac44c7006a8700f27f6936f6cdc63b8d197006ae321634ec54892a815d218308006b3f8a7906e841a3f4f4abbb593006b9c3c6653f5d6e98488ced7d72006bf9375dff86d2a240d037550a2006c567b92f0b5344c536be50a45e006cb409382c28512f444677a4811006d11e080d420f5acf9a6ff75ae3006d7001a0288587557e5c60c091e006dce6cc986ee27b96ec828cb3ea006e2d22306ab0d7f6e9a9027e482006e8c22086ced9cfcdd9d14efcc7006eeb6c85449aa480886b822420a006f4b01dac6906aa0f939f8dcc28006faae23ce595e03462e7dacd88f00700b0ddfb26c91bb07dbda40e0a00706b84f75bdccef384a328738620070cc47b82ec1d30c3ad259ff4df00712d56569615ed6d99a809ef32700718eb1071afeab18fdffffc847e0071f057fe64d90097df333267c820072524b7139457476fa8d7248dfa0072b48b947c344a492b0cd3014a6007317189d2ff1ae2d972916e312b007379f2c07531e0d4da6a6a04d660073dd1a338b1d6400cc9ea4ed8d20074408f2bcf5d277a84831c1110d0074a451debe26b67a2fbeb1a14c40075086281f248657c560c745328b00756cc14b25358080197a90ff18a0075d16e702f1279aa01a3bfe52820076366a2706c11846dbcaa23be9c00769bb4a5c1eca82a35bebb02c7e0077014e2295162963f571d038ffe00776736d3d3a080488b2291175570077cd6eefefdca5c737fe5c223dc007833f6ad7b15d809df17ee59be300789ace43259dcb59d28ba4e6279007901f5e7bed8db450aa3cde18200079696dd2354a3bff30c84cb46f40079d1363996a02bf9e3fc947c231007a394f550fc025af98a5b078fd4007aa1b95becd3119c7147c13370c007b0a74859951786069defe48cb4007b738109a00fb5062b6bf236a00007bdcdf1fab4a2769d93d4888c6a007c468eff84b166bb257329057b2007cb090e115767415f628bd670a0007d1ae4fc6656ed2ce0a02467bbe007d858b899fa93f00bbbbbdee1ac007df084c10968d8a086fd6a9304d007e5bd0db0b425decdf310e1a849007ec770102c9fda5a35d36260d32007f33629914b4f3acfc30f0442aa007f9fa8ae8a8b1caaef22d7cefba00800c4289750dc7bcac37f1f6b0b0080793062db16997ab500c6391cb0080e67273e3799b21011bcee93b700815408f5d5116ce43b8599a659c0081c1f42216cb7823c39577f5cbe00823034322fb4217385f3afdb9cc00829ec95fc702fa78bdb96f5343a00830db3e4a426f394a9cd313f63200837cf3faaed28d583e6fc88f8ad0083ec89dbef0809bbd6cee89018000845c75c28d259d15e651c14fba80084ccb7e8d1f19ecba533267037c00853d508926a6b9b6afdab741fcf0085ae3fde15001c3a8c43a26f52e00861f86224745a805049be767a27008691239088582174422265f35100087031863c3bd5e9d8f24a28798000877564d705ac75efa2d6e5e116d0087e809257b19ec6b559a49d134e00885b058a71c3e36d981c5dc7adc0088ce5a41583e46058393553b4c40089420785bdfef5d155302a6c6280089b60d935369f75d22b5cad80ee008a2a6ca5e9dd9dfe11f941da662008a9f24f973beb724d8e2eb40caf008b1436ca0484b522475c04aea14008b89a253d0c5d95898667b8bc0e008bff67d32e435dd4436e9789d52008c75878493f59e4702b72179a3f008cec01a49a18405fbf90e4f7fac008d62d66ffa365b7a10ddeb4e358008dda06238f369f9ff42f908793c008e5190fc55677bd8659c9b17474008ec977376a8b43bd7639cc4fe3a008f41b9120de454547cebf6422b2008fba56c9a0413822f9168438290009033509ba408ca7aba748fd0b1e0090aca6c5bd4659f7dd3517a5e5f0091265985b1b5ca2b253cb7432470091a0691968cfb46b3f385cf7a1400921ad5beebd587c769f4ea9e73d0092959fb465dda816063774c5112009310c73823df8c198718f18da3c00938c4c8894bfdab638aea03eef60094082fe4495c87334e8e45923d90094847189f498ec81a782897569c00950111b86b69e782af885314cd500957e10aea4e1f049c4f1f194fa10095fb6eabba3d3252815034e55590096792beee6eda3a6428454832550096f748b788a71aeb4c1fa3e0bd9009775c5451f6b6457d4f79f6b2bb0097f4a1d74d9655835095d3e47f7009873deadd7e9e0103feb85f628c0098f37c08a59a2328d070d39009f0099737a27c0597bc88c964de00410099f3d94b546493cd5c2ec3775cb009a7499b3b08e6fca0f3520a1ea9009af5bba1464c7b94a90ff212a6e009b773f54a9c2958a9e3135ebe58009bf9250e91cf188531adc2e6d48009c7b6d0fd816e4781c23a706bab009cfe1799791165b4a10278f81bc009d8124ec94149acb3303b30c286009e04954a6b611905c45bced412e009e8868f4642e0f74dae6fecb40e009f0ca02c06b548897c4e1268483009f913b32fe3f2a3601d94a7a58700a0163a4b192eb48fdf5faa0079200a09b9db6490d7eec6479a4e897e00a12165b6a297b3727ad5f46c79b00a1a7928e5dc8091b6046d25398a00a22e247fd5e3bc1c56d4eb5a12000a2b51bcd898684b340dbff91da000a33c78ba1aae8c501aeb67f749b00a3c43b884ec8611540da94d615500a44c647b0ebae7a8673713344bb00a4d4f3d566f34b4e2de6c281b0500a55de9da8770ec4a2c8da1780b300a5e746cdc3d14c7d54fafba981700a6710af2935bfa3c8395caf0e0c00a6fb368c910e79591173d30740700a785c9df7ba82a55377a5c3be4f00a810c52f35b62fbe0d9a7ee9dc700a89c28bfc59f51a4ecedae0f33600a927f4d555afdf31f7299eaf92a00a9b429b434258e498194cda87a400aa40c7a0d33b593e1d56c0b026a00aacdcedfc9355a88f2b0b39cd5000ab5b3fb5d06ca682205cb32b88200abe91a67c75b2312cc02348ebae00ac775f3ab0a75d5a8c600776a9c00ad060e73b3305d41d17c1156ac700ad9528581a1976f2ead996c159e00ae24ad2d54d61a334766f52a30000aeb49d38f7359f968683968d7fa00af44f8c0b96f1384ed2e9bcb28a00afd5c00a782cff0ece1e3c4b5f800b066f35c34992e866f2f2c2f61900b0f892fc146875d9f24a803fac300b18a9f3061e672a6c38f8269ba200b21d183f8c014c000a3dbd5549a00b2affe7026556fe1958a33d2eae00b3435208e9394e48ba394413ab400b3d71350b1c911ec91852126b0400b46b428e81f2568f0587199d34700b4ffe009807fdce0130812e0ca100b594ec08f9253beca44ab82f59400b62a66d45c8a9012640fdcd819600b6c050b340582771e3c37da0d0e00b756a9ed5f422bd86b6ea7c559b00b7ed72ca99144a1ac5b8572c9cc00b884ab92f2bd56da55ed1bd41e900b91c548e965af0adc1b30a7df3600b9b46e05d3451fa673bd28f813d00ba4cf8411e19f22c387f2d5682e00bae5f38910c9172831900bc955a00bb7f60266a9f7578581772d042900bc193e621052c0a4c24ffc1407400bcb38e850c0d0acfdbd58393f8000bd4e50d88d7853dabc24c9ca49b00bde985a5e9ca15b6c25f426cae000be852d369bcecddd9913bb1ab0600bf2147d443f583e8c07a5e40d1c00bfbdd5c8a85b4d41b94081412fb00c05ad75db4d6cde3e5aeac3a41100c0f84cdd7b03b62932a1602319800c1963692324e3d9a957b5004b6d00c23494c637fe9abd67e60e8adf400c2d367c40f4477d6a5e49c8c6ff00c372afd66142649d0e69d240b5000c4126d47fd1944d322534e3002100c4b2a063d7f3bbc1f9586d4305600c55349750d11948de02bd14fb8800c5f468c6ddd3275daebd29c97be00c695fea4b1c4bb4dc1384f9038200c7380b5a16a9e5277a0e53dc77100c7da8f32c088e2d62f04e5bd55600c87d8a7a89b5f3925ef86c3116b00c920fd7d72deacbc09ad6758f1e00c9c4e887a3154b5cfebe1c4dc1000ca694be567dc024bf4623f8325900cb0e27e3353044e9327f441558300cbb37ccda5960e6d9a212dae56600cc594af17a2325c4cd2d419270700ccff929b9a8a5deb35d1bca9f2900cda654191526d2c8a8e7cac87fa00ce4d8fb71f0722805a2f61d2dde00cef545c313f8a32ed4ff5c7b14300cf9d768a7692950ea7b73ef21d400d046225af04150fc6bf376ec60300d0ef498251517352d138aa848d500d198ec4e90fb03174b7ec9b52d700d2430b0dcd6c957002b917260b300d2eda60e4bd66d5b9c2d41bfaee00d398bd9e787597a37220f3b36b500d444520ce69f0300ca1af04bda000d4f063a850ca946d95aafac140a00d59cf2bf989e37994562505a28a00d649ffa1c6f8eb7a315d8234bd000d6f78a9e0bfdcaf41677f21586b00d7a59403bf1f118c22f9246be5400d8541c225f291c230944834819a00d9032349924d65ad8acd153297500d9b2a9c9262d7fe3e948129c51e00da62aff10fe607e0a7d32fe1ac100db1336116c1996a7017de3982bd00dbc43c7a7efbad89765febf649100dc75c37cb45b9e68cc22dda269200dd27cb689faf6fc3daa09cf700400ddda548efc1ebc9078f54be04f600de8d5f40ac8d8fd5db2074c916a00df40ebcebba73c00ac0f11a5f6700dff4fa8a5be92de92ba6800176d00e0a98bc4e7adbb8394278308d6800e15e9fcfe136ee33060025ee84e00e21436fcf2b948b734e3a6a5c3700e2ca519dee6688ad0cc08de7cd400e380f004ce78639a80eec0cbd3100e4381283b53b3f7db3b1ace6acf00e4efb96ced18e6d79fedb51529700e5a7e512e8a3382a6ab3bdb39ce00e66095c8429ed0e37e0a26432b800e719cbdfbe0db3a98a1fa7582cc00e7d387ac4639ea0685da71457c300e88dc980eec02165c37c8d617ba00e94891b0f39a435e29ddec142b400ea03e08fb92a09409e84b837de700eabfb670cc438ae2a8ad7fcee4c00eb7c13a7e237c89d511e85cde2500ec38f888d8df30783e6c23db50d00ecf66567b6a41e79091f88855db00edb45a98aa8d580ebefd59c2d2500ee72d8700c4882918876d7b148700ef31df425c3494ce5f1e0b9fe7d00eff16f64436c4396bfc45eb58c800f0b1892a93d0694c3ebaa5155f100f1722cea4812685fe07a4177dec00f2335af883be88bd14d084f5e6c00f2f513aa934650182e77da6cb6a00f3b75755ec0ad5182cdda7a89b900f47a26502c670d53a9a81b9645400f53d80ef1bba1618b764635aef100f6016788aa7177f77a9bfb929e700f6c5da72f213650742670a55ae800f78ada043548f1dde169e54722500f8506692dfe849310405200a00e00f916807586feda193c59be5db0000f9dd2802e8db80ee789e6d04bea00faa45d91ed18aab5941ef8cae7700fb6c2179a4a67316af1c9ec5b0500fc34741149d4bcd3f5a4478ab5c00fcfd55b0405d44b8794f4be5d2100fdc6c6ae156daef6bdc407dc16000fe90c7627fb18eee93ad43d6b7c00ff5b58255f5c6951d9c25ef3ab4010026794ebe33b09fb75e2c0e5190100f22b36cf98bbede007a065da00101be6e35f092b7f76b35ca3756301028b42a4a7d89268c7800a81a3a010358a8dba5dadf604c5442da925010426a133c4cdb91ae936921964f0104f52c0608b299c46d795bff4400105c449ab9f622f62df48b459c31010693fa7de09629d454d1e0bb5e80107643ed64df302d6be3e803747e010835170e9311c0110b2b09fb4e601090683808589af151231bd8fd5f0109d8848624fa1b519d15d55e5ee010aab1a799b13fdebf80ed1515d8010b7e45b53ba3a7785ea9075765d010c520693849a63889ca755be3f4010d265d6f1e1816083549db31e11010dfb4aa2da74d25d5f56fd16974010ed0ce89b64a6c46203eca754fe010fa6e97ed87e0268ccacf33842701107d9bdd9249828f30db1c79ab2011154e6015f4527839ef456a78e601122cc845e570f0871ddae4b9d160113054306f53e1257eea360232150113de56a0899861bf9b1b970b4600114b8036ec7efb79fbbb84d3f44301159249ce00414e749f4b4f9938801166d2a1aad211944faeb1100e83011748a4b173c313f5c47e5305b1a011824b9ef24048cf956692e0d30f0119016a30b8756850f6e529a21fe0119deb5d356615bd7d99c00305c8011abc9d344dd924ceae2c25f2a84011b9b20b119bbb69eca4f3c937f1011c7a40a75fbf62cbfa6d47a5617011d59fd74f07afa0bff7bbd1d597011e3a5777c76ee67abd1d740ed99011f1b4f0e0b0e3ee2170ffe93638011ffce4960cc7d30c790c2dae8410120df186e490f3119005a5aaf9a10121c1eaf56765a3c83a779cb7aa30122a55c8a3a6329b868474e332460123896d8bbfbf6588316c38f2c6201246e1e59205a86d6af866bb62ec0125536f51b0462c17b536250eb6101263960d4eece3d3330e96935a7301271ff3428681bee687a0c6577e101280726fa4d3b9edec00080ace9a0128eefc5c442b7882522de11aaa10129d773c897de52616d24b1b2ec0012ac08d9fa04754437e5f16feb2d012baa4a41e0c875c8c4d9ef17190012c94aa10083b2596b4b1b40d3a7012d7fad6af0f8e905ecc79185bb4012e6b54b3a0e3f4487c13f197319012f57a04b496fbaff30833e7cecf013044909347a97934a572f96012a01313225ed2440b4b4c42095fc1ea01322060ba938fb6b76498cafcac101330f415d75a3fdd4b9f53b63deb0133fec837d646a83a30f789c04770134eef5abed04d61664540e4b1ae0135dfca1c1d380432c64390e6e270136d145eaf60e5eb19b3a932ac630137c3697b32930be6ddede8fabac0138b6352fb9b66f42a1179b59ac50139a9a96b9e5664437fbc5d0165d013a9dc6921f467167a9013697f6b013b928d06a757f31310f284e4c4f013c87fd2ccd623e614bf0f202514013d7e1768544abbd996cebef5d71013e74dc1d2b0cf9fb89ff8133a01013f6c4baf6cc2b79af2966b2b428014064668360abe601482b53db7f901415d2cfd7a36a2cb331cfb74ad10142569f825907297893078612609014350be76c8ffbca571a8d56711001444b8a3fc24886e24ad152b1dc70145470342695773220e66df592f601464329e40ef7fcb43de907ebf6201473ffe8a3052f6c183513eedc0101483d819a76f64b411b97d699a0001493bb37ab8dcb15d6b96ae8a7fe014a3a9490f8755b3e127517e3d81014b3a254364ab9b2dc93d53ffd0d014c3a65f858ee80125bb34ac9bb7014d3b57165d38692d02fdaa96dee014e3cf90426169119672e977c5fe014f3f4c2894b09001893767b1fa501504250eab6cfd4fcd353a9731d501514607b1c6e716908a7ad8eff9101524a70e52c19ba47d7edc62ac7d01534f8cec7a4333599e7cb7069aa0154555c2f71fe58524badd5414f101555bdf1600acafb7d17876853070156631608407db39df1d94a2760201576b016e78760c210215787821f015873a1b11c76c0bd481746b838b01597cf738cd44607910e5e4d1a17015a87026e588e20d79bd3aac6b51015b91c3bab8f4f38af29a3f73282015c9d3b87161292dac33aeca5ad8015da96a3cc48084b64d1ac9d0b39015eb6504545df14676f766a86307015fc3ee0a48dc42dce3ef64b5c980160d243f5a93aad81ac9f502a0a90161e152716fd86b97b9c7d9148980162f119e7d2b5e20bc7e62699ba70164019ac334fc8db873a13045063016512d56e2705c40e7dbeae1ed6d016624ca5366616a1836011ad908901673779dddddca1ce008aca2873501684ae478a5886db1e61e63054bd01695f0a8f02c04aa81c54222f87d016a73ec8c6830c0026f9d290d5ee016b898adc75dde5b475b2cbd7280016c9fe5eaf929e0a66bd7540d5fd016db6fe23ecdb551ca118058c98d016eced3f37923cf29498d693663c016fe767c5f3a6211e9466f43bac5017100ba07df7cb7f6db621aa6e8601721acb25ed3fe5a8bf22baeb4060173359b8cfb0c215d00bb9b1753d0174512baa14883d7be5916ae299a01756d7bea72eb9387efa16c4d17a01768a8cbb7d0425bbb1168b000180177a85e8ac73cb6607efc4d2ec8f0178c6f1c613a2d4d3c3c6ab818fd0179e646db51ece030af5084aa29b017b065e389f7fff93fee010d5698017c27384c47760fef94b17554790017d48d584c2a38763937b65af6db017e6b3650b79d4e12af58a11339a017f8e5b1efabe8c67627b15c0a9f0180b2445e8e2e6ebfb10a8c01a750181d6f27ea1e5de752490f354d430182fc65ee93b53036a459cb1d7c30184229f1def49c7a9cd30a860a4c0185499e7c6e33b04967f4901d08d0186716479f7eb2b769b82c5bdbf9018799f186a1d633b2738bcb3d4940188c34612af4df4f552f8a8ed11a0189ed628e91a43a19e59d29afde8018b18476ae828cf51220d91f6602018c43f518802ed994e98b782f827018d706c085512230ed11dd0bfffb018e9dacab903c5c689c0bfa418c0018fcbb773892a52fbed1aa4dedd70190fa8cd1c5711bd6b113d56094e01922a2d37f8c33389c2510619cb501935a991804f592b7422f898dafd01948bd0e3fa04b756228bd89d9ef0195bdd50e1619a2a056986486ae90196f0a608c58ecba11f9fe0271d20198244446a2f50658e781c02c958019958b03a77185f6c17f9f3277e7019a8dea573904ec525b0a8d42610019bc3f3100e0b8ffbae275bd0787019cfacad849c6b3e0af100f3e450019e3272236e1ef5738695ea6efc6019f6ae9652b4fc7e6d2ddb17bdf701a0a431115fec0a3ff005eb57d1401a1de499c18e291a9fb747653c3701a31933799182a7feeb6cf32855b01a454ef1e33807e7c11f3a93a61b01a5917cfe96f994975f66459cecd01a6cedd8f827912eab69d391190601a80d1145eafc1a2aa1d584491bc01a94c1896f3f6061db513792ebf701aa8bf3f7ef54a489e82360553d201abcca3de5d84600d2fd50f0856001ad0e28bfed745ed69b8b514a8d701ae5083127c9a953539b79f728c201af93b34c16f7cbf2035ded7d3b901b0d7b9e2f71b9a6a0c437ec880801b21c974d8628545e32f6901278601b3624c025bd6eb6d896b5f9850201b4a8d8783e7ac42fac7da45611a01b5f03d2623057ee43e3be60027f01b7387a832d0ab3acb47c63a6d8e01b8819106aec3a245aad9536529901b9cb81282912d534e4d4464523401bb164b5f4b87b8612a86650aa8301bc61f023f462230927ed1118ad001bdae6fee3095d50e74903c8932f01befbcb363bcde789e6f18a1508b01c04a02748070309e54e8fcf66e901c199162197a09a7edfcdb6c957b01c2e906b649446d9de906f9f47e001c439d4ab8c058df9c96366a4b8401c58b807a8555ab7c635a333d5eb01c6de0a9c89716562a623fb9e33d01c831738b1b6360a11566b12544401c985bbbfed07513a67023c2d64d01cadae3b4df0cf67d4661835ccdb01cc30ebe400fb0a1e4a8dd1b00be01cd87d4c7913222232a20fe2f79c01cedf9ed9fcef859436154bfe8ed01d0384a95e04ff3e92258bb4b80901d191d87606525f2620f477f975301d2ec48f568da989e52883dfb69f01d4479c8f30b3f0508cccf1a5a6901d5a3d3beb593c6d375c95010de901d700eeff7e1c11c5f05f8568d0301d85eeecd3fddd2b8d4daa8fe32001d9bdd3a3df5b8086ee279d9a14001db1d9dff700b6310326da432fb401dc7e4e5c3459e14d2bc81423bae01dddfe5369dabc1af83f42ac9e8301df42630b4c605cc4a3dbc14ae7001e0a5c8570fd3c20f55fff69c51301e20a1596e660cf0d58e58229fcd01e36f4b47fd63385dccc774e547a01e4d569e7b13984fd65fcafa96ab01e63c71f38d46fb8d4ba84af60bf01e7a463e94bf58199887d997deca01e90d4046d6b76cd3f1955949ef201ea77078a46094638658b1298e0f01ebe1ba31e1737f0f44579495da001ed4d58bc1f8c17c2fe9ffadcf4001eeb9e3a7a5f8387d9977aff6c9a01f0275b73496dbb8301df7cd226e01f195c09e0db4a93d099be83bf0d01f30513a725a8a5ede551f7c9d5601f475550df33a50fe0232d1fa98f01f5e68552077095da07dcd3e7bcc01f758a4f32269ee55d97b681aeed01f8cbb471335d968967965467ca301fa3fb44c589cb21c226d4e5f49401fbb4a504df9362f3db2d75842b101fd2a871b44c9d13be0c3dc32c9b01fea15b1033e524b9238a9097ff5020019216487a86f60298ca2884aa020191da9949f589219ba175e132402030b872fb3cddce232284fd1b1102048627a92d532692c6ba7c490ac020601bc874dc8225d4ebcac4fc1002077e464bdb912cdb814f4a932c60208fbc578cc34d44be9b97d5addb020a7a3a90445c5aba260b68da2b2020bf9a61497d4290f105a06c5279020d7a0888498c32fd8fa19498ed9020efb626e0b984bc0cc0b359729602107db448bf306ba08106f468af7021200fe9b74b0e6302664d71a9ec02138541e96b9a913da8563b1ec0402150a7eb61292dc64650432846b2021690b5850763d9392530242b531021817e6da16fc3403c42182a00e60219a013393d6f1cfb39f60d0de41021b293b26a5f421f8ba41bf9b790021cb35f26aae6f89697c861074e7021e3e7fbdd5c738af9cfc7ed332c021fca9d70df38073387d6ac282ed022157b8c4aeffb1455683fe3ce930222e5d23e5c073798115c0fd2ab8022474ea632c59c9febd8550b2c8502260501b89524332422aa1267f6102279618c43ab4345f0d21a50e722022928300bf077d197b4f6f279558022abb4815b8fc8d32f1415f6b818022c4f6167c5ee93f7de5556a5b23022de47c887817d8e49c67c47a65f022f7a99fe5f5f20e6cb5af7caf73023111ba503ac6fe6c678bdb38e170232a9de04f86cbcc1aa9c4b4885d02344305a3b5873b30926278992a70235dd31b3be65b7d6af55cc943a702377862bc8e6e8a25db07af64e980239149945d01dcd047671dc137a8023ab1d5d75d03f881cf24a7a396b023c5018f93dc46b1349a5c66d31c023def6333aa13e24eee9bb401f5c023f8fb50f08b6e317f7b2f2193a50241310f13ef801131f880deaae600242d371cb234e762f3f03ecdd7be024476ddbd980bb7af06c29c2201e02461b537470aa3ce018f1a12584b0247c0d378ff23433c7376597b9ff0249675e54c474e272900cd973a78024b0ef491709fff70e450afc3190024cb796b8e2a62e8832e4e0f2577024e61455528878499457aa11f27202500c00f07f405742a6fefa0e0150251b7ca1552c6ec02f4c5da039c5025364a14e3e0916445d1d01d392c02551287260ae9c445e14af253c5d0256c17c27b23e7ad6f09d574af4802587180de5bccbfd9f1cf8459c1c025a2295d55e4773824fbc6b982f8025bd4bb983f4c18429e000a1132e025d87f2b2b360095f69e2a0301b1025f3c3bb09deda01b4ba430004b30260f1971e11414770cc00ad1516d0262a805874e867e4eb18d0e6bfde02645f8778c5c4c84b495b0dec3570266181d7f15dc8cc33e24d7a32240267d1c8270c83e458911b40d572f02698c87fda64354c6475058bff34026b485d900e727afd5e9d46cb84d026d05496b9f34a37f9ccd7845aaa026ec34c1de17550eccbca1ec29cb02708266348ce4b0b6f577f46844a027242983d87f3fdf231f628d8d5e027403e2c6e7d1d2349af0448e26d0275c6465ef066647af6bdbd88496027789c394144fb606ae18eb7ae7c02794e5af4f4ddad299f4c077c4de027b140d10620e1df461cdefd90a8027cdada755a88c0bb8d698872f7d027ea2c3b30b9b16689831c72a30602806bc958d1343a8adeb1ce9cd7f028235ebf635e0a31d69fbec34b3d0284012c1af2c5cdf60773e5678e10285cd8a56ef9ddbd24670bf6267802879b073a42b318f6f018186da71028969a35530db73568e2147630ae028b395f382d73de339580c7d57fd028d0a3b73da5ba332ca55054a819028edc389907efa0d272cc615d9b20290af5738b505763aef215c1926402928397e40ee69c5d4d35176b080029458fb2c714b6c546ec20ab48dc02962f81a3665612fd5998a623b9d0298072bdaa68d71bb49d5e327f660299dffa6418d7ec5c1e8853fc733029bb9edd1d2762411b9c33450395029d9506b616fd9f74edb04c9497b029f7145a358535f8690c92cc4ef702a14eab2c36a661a353fe5ea6c2a02a32d37e3806a0e5ef637b6d650302a50cec5c3250953b7143e393e8102a6edc92977453530bcfec4668a402a8cfcedea86671f9c62dfa7d3d802aab2fe0f4d00361b375183606bd02ac97574f1a85e198b26b123a83202ae7cdb31f48c454d1b8a43e467102b0638a4becc38ada94bdbb2357f02b24b653142f10926cce1b14759e02b4346c7664e9055843a397ca1ab02b61ea0afee88604925f80dc50ab02b80a0272a9ae3064672cac47fc402b9f692538e3547e1bbb20ad73ff02bbe450e7c1eda7551bb3ddd2cf502bdd33ec49895dc8674953754b8b02bfc35c7f93d44d86316dc451d3a02c1b4aaae63306ff343b25f9aff802c3a729e6e40bec67564786d328f02c59adabf219badfdd65726aee6e02c78fbdcd54e0ddea7e64d7ec2f102c985d3a7e4a1cb141144097db8202cb7d1ce56562bda7f3c2ba7c51a02cd759a1c995eb69b551153a013102cf6f4be470801b0e972ce86179802d16a32d408594b87a9d4af825e502d3664f82ac1d26f80bdddda118d02d563a287d4977983280a3ec0f0302d7622c7b282556f9c3ddf95678e02d961edf47aad60ff384fd27d98202db62e78bcd97f8cd2d951b8ea8e02dd6519d94fc75c8a94b7294f59002df6885755d8fb02a9b13d88eda502e16d2af880aef1c85565370a65a02e3730afb7044d973e16dee159a202e57a261710caa465bef08aa0d2402e7827ce4740acb8d222737db10002e98c0ffcd918a56e0387fad559602eb96dff9ac47f343b23efa2a47a02eda2ed748724595cb06ce0c0e2802efb039073068c2a4a1e2fa3e89602f1bec34b9bf6af5117c94695eee02f3ce8cdbeacd6ea60554744f7b902f5df96526b0143c6ab727a9508b02f7f1e04997b27587cb1c70addc502fa056b5c19044937efcb4455bd402fc1a3824c413e852a56317262c502fe30473e9aef31136ec65906f790300479944cc8b71dd54262e336300302602ed2b4bc0f6be21156bd4e603047a0883dc2915c27435a77450803069526f3f845b3cea8c2349d97c0308b18abeeb46a1b2db5999ce74a030acf3480c41871ad888c536c751030cee24d5be55cb927ce2e99ac8a030f0e5c5a423d92cab496bda3a4103112fdbaae4a8f6cfd336a5f440f031352a36467016e181c9a2d7ecec031576b423b7369b67dab3457674203179c0e85efb41d7d1e0287d1df20319c2b3285757490ac8add184df6031beaa2a86164ccf7d67c00cb4eb031e13dda3ad7e40d7d64309fb38903203e64b807979d918ba75fda56203226a388367eca028b264df4080403249759a3f2f6169fdeba0c940a30326c5c8b7f95f16e778f6803475c0328f5865df7fa1fced49ce0edded032b26933497b623ec65ffc4d3bca032d58efdaad937e721bbf4517fe2032f8c9cef3a98d1e2e413045f93e0331c19b116bc7d09e6859dc5f68c0333f7eae09a11ef380bfd62f73a703362f8cfc4a4d008e3e53fc2c03f03386882042d27bb9731d0410e6dc033aa2ca981f1e2ad80d782768f61033cde6758286e057bb0518ea9c5b033f1b58e47d0af1fe212ca79587e0341599fdd7c92b261c7f7197a97a0343993ce3b24139e3908cd48d11d0345da3097d4e4ac2319cd315cea203481c7b9ac6d145b4169454a2d68034a601e8d95d52e0e0919d07bedc034ca51a117b2c32cf841e2c3eb78034eeb6ec7db736c4a20415de46730351331d52469ccb4c56d4573472303537c265277e2901e767798f27790355c68a6a55baaaa7e8e04ae2f440358124a3bf1ca03b2042ca40da0f035a5f666988d7af3da5477ec34c2035caddf9582c007e0d3f9cb254ce035efdb6627267b321b46f34b202803614eeb7315ae8ec40d21bf406420363a17f6a556286feab56614bd870365f572eb4532558df392b7f9cce03684ac69923a02998eeb9e0598d9036aa17b1759f4385e27cc4c70d46036cf991097c2f369db19c15304d5036f53091348fcbab5af24d7d753a0371ade3d8a9a58766bc9ba10ad1e03740a21fdb201bf359ab8c55ce21037667c426a06b005f8132d1a147c0378c6caf7ddae695680def88fd86037b273715fcfe85bb6170924ba3b037d890925bbe523ca6a5e68bfc32037fec41cc023512308a09acc8e0a038250e1ade1fbc63e51df8f28bb40384b6e9709772ea6e41d39898d2f03871e59b988f1d533e13e015eb3f038987332e46dee80926de75be69d038bf176748ba0d6afb580ecfa2d6038e5d24323b8fd69b76877f6524d0390ca3d0d64e6b67c1f6980cc52b039338c1ac3fb3dddb330d924d7d60395a8b2b52dca34c413c1e4eda8303981a10cebab1f36bbe7b8814d91039a8cdc9f9b9959cdcbf35fc7a1b039d0116ceaf454f34582d4138ed5039f76c002fe01e9a074f3bc546dd03a1edd8e3b992dd08cfd94968d6d03a46662183d23d264385dee3bc6e03a6e05c480d38a675b6eef8d0ac803a95bc81ad79d904fe9952b1e22203abd8a63873572f855f4ca503bde03ae56f748e09281fbaf31042742003b0d6bbf44894c1570cdf9715aa103b357f4e2fdab27f41fb12533f9103b5daa2bd7b1a9d65e6b4b2ced6703b85ec62c650f4a6d77a4d300df003bae45fd8888c14616b698b4750903bd6b706adb59fffacf19898773a03bff3f88c7bf77b7d74d677fa9fc03c27df8e6b18790318451960922203c5097222ebc0fb242f3f6c8436a03c79664eac2dd2d25728379f555203ca24d1e7f78731f8d16713d7f2903ccb4b9c472ca7eaefcc1767ece103cf461d2a4601a71e5c921a2039c03d1d8fcc3aac4fa707731e2f1a7d03d46d593b02d906ba35eba75477d03d703333ad81d03950b80d4c3e8403d99a8b6ddc7923af05dbb55a50103dc33627ee9cccd47d8f5ff4dfe703decdb91901dcb990f5c7f08d8f203e1698fe74e40fae6c4ea458b1e403e406e7952052e9d92173de232fe03e6a5c0cdf11af8f93582e13719503e9461c3d613e6f62ded0a9dc05003ebe7fa8f38ed09f7c6a7c2b789803ee8b5c6f67ce83425d93b0132fd03f130428a04f001f6f02b4a1d75403f3d6ad8b4eb16e090f67f18561e03f67e9e1faab2ac4b8c15fbcc90403f92814f3a5c0c0914a0d552611c03fbd312b3f3c2d645350c861bafe03fe7f980d6fa72f6fa6440e4df1604012da5ad1b4ffa1f8edc5e0ddea0403dd3c401f800c2dc105a90e0c204068e5c73cbc78550b66e578d43e04094106f596705777385303de804040bf53c731c6ab56052b9baa99cb040eaafd9a2139676701d19f496fe0411624b188ede06780de025e714f04141b259c75c51d288f9dccea6270416d58dd40cb22ee39c65a1ad775041991846db0aba5259f24eb8d457041c4f0a17e4e6a2bbe88b1714993041f0e1f8152b2bcff06956b8a52d0421cec558c9659afe79363a2d8b4042490fc4d3e467a945f84125c78e042754c50dcc799b57be931b3bd7f042a1a2049b4eb8f6408d904ada4c042ce10eb05e3c71ec92c310ef39a042fa990f154ab0392a6f5887bd1b043273a7bc49ffac74f2847d3a71e04353f53c1157763ef07571af67eb04380c95afb3ae7dffb8d0e400c5a043adb6e38468b5e4d1ccf24028c2043dabde0b152910bd01049ad1db904407de5d88bc1c798aac1e7d86fb04435186513b993f32bd46969bec2044626c025dae7070628ccd8896250448fd940744c0b0450aa0f98fd3e044bd602a67903e1ce6cbd76956f4044eb00cb49c405181d99550b113204518bb2e2f7a1a2e7beefc880ea4045468f5e2f8d92b25a0fb1c2d8a6045747d66632079a35250732e098f045a28551e59a6895501ad53cf493045d0a72bd4a71eeaae8871fab33d045fee2ff50351760d83fd036d76f0462d38d77a741beedaa23452fe3e0465ba8bf77d3d7f55ec14a1334b50468a32c26f0268bf7afba3069eff046b8d6eb88eaec53d087a04f2a48046e79545f0b40e95689d88defb41047166ddcd3be94b3c55b46d18af50474560bb61a3e6e99ae68f752cec047746deccc349889a5bd12085101047a3957c4776ee59138db13be310047d2d77509a56336f461c358b6330480233e24b2d2b102a49dc9152d204831aacf46acb41f4e2ebeb10d99048613c4738f2267800d4b11d18d104890e85560f9e1dd1f8dbc19bafa048c0af04ffecf9e154860a9b35b8048f09061591fb0517b050eb52cce049208c75b20fede8506dee19872404950a34d5263b94aeb3a362673ce04980d4f383e7ac4d719ae1deeab6049b12173928d677f89dd57ee5119049e188d8cc6a03ffff2433a3811704a120b2e81b48397157669bc675704a42a88004c43f17089aa906897604a7360d8aa0f530231a8b75c4f9e04aa43443c8290a764faefd7ed81304ad522ccb7c0485c703f77d2593e04b062c7ed39deedcf52cd732e2e704b37516578a345173536c40a423b04b68918c05c85b1c35daee9fad0004b99ecfddc1a6c2bfcf7e260f0f904bcb63c65eba3f34f9666ebb2a0804bfcf5f0f2da85950226e718e1ef04c2ea388ffbe381b6c387cdbeb9104c606c99eeb6f24bb7aa89c4217c04c92512f2b234be054f1c74045bc04cc45154226d308d040627bba57e04cf66d14440836004f49523173aa04d28a47b016ff023a4b19e3c8ae404d5af793ce2643999031df9671b404d8d666a1fb1b6799ad3539991ed04dbff1096d9bbf49527499f6628f04df2977d316f1231fe9ecb779ffd04e2559d0e6b5ec7287607e844f6804e5838100af85e0d139dd91bb75704e8b32461dba91afe4c4b365264504ebe487ea07b12d8f65444af243104ef17ac516b11233e828def4221704f24c92505caa831bafddac18e6d04f5833a9f52b15d9e71a06c47fac04f8bba5f6e2903d4559db358dab504fbf5d50fc0cbfabc56ccb56d13304ff31c8a2c0e77482533581261f405026f8168d5472a06c874f21fe880505af001b0f14ba37eaf9d1ffa9a0508f045729e22457a21e0945d65a050c335228d0cdb30182fca8b7ed2050f7826f713e3d98614f77eec86f0512bec496f2838b4ba1a62c20cef0516072bc216008575eb3636b8f640519515d3245c642a21f5aeea7c5d051c9d59a1673ab0be6c36dd0b430051feb21c97da0ca18a358439c6ca05233ab664a9fb119cdfc45ae8ac405268c182d2aedf23d2cbafe6dd360529df47dd5ca2017b3393c083dab052d34462fb8a6250cffd5f63f15f05308b13ded5d19b95f1772e11b270533e3b1a56825e86cfdfeb3ac6b505373e203e40b0a2696a29414b17b053a9a60644d6d25af2e8dcaf3105053df872d29926287442b36c00ec405415858444b5732b81300eb5e4000544ba1174a80df8e66ef007a052905481d9f1f0fcb995f45f9cac2dce054b8301feff65bcdc92c585e7100054eea3ad00fe799afdd41c90ef910552534a4df672d9d0c575b1dc23e0555be3134842063b61209477f1f405592af03fa5e105f2c6bd49d2aad055c99882b645e0590d04dde9e67e056009f9b3e3d98f22dc87e2bfec805637c4595640f0a86feae55f22ec0566f06c8c40135153c9ac5fa6c54056a666f54ee34c7e992f8ca43db1056dde4eabffdb59219a8188a1ce40571580b4e21685494dd70e82ea860574d3a5f81a162f7463227916ba10578511f66cbd827ecdd2b7595294057bd078573339cb0f7cf18a78ad3057f51b186673e5d39eaeb55430580582d4cbb1994024f7554fb86c3ab058659c79614cf985495ac4c778e00589e0a5f13f926ca17697b4fccfe058d696780992288992c7a7bb92a20590f40d01baecd8ec1e38496e8d7059480973258100725245be4e716405980f06d03d3b12e46f4a4c1bd66059b9f5c99508bcd6a4eec82502f6059f31994b916d376c2034501dc9e05a2c5bda51875c12daede2ff231205a65bca6417456cd963d9fa83fbf05a9f3c046d863d311a2d49b41bb105ad8da00bbf1e09b5c37724c274b05b1296a7147646cd51d1308c423905b4c7203605a849caa59ffe4547505b866c218a6b96c7baf2642ae6c105bc0850d7efa38eb458ef60c45cd05bfabcd32bd8ba99c54208118e1405c35137e8058d293ea5b37bc810605c6f891b6d497021f1a1f725ef6d05caa1db5e4f48a8d82966a29a54e05ce4d159db1ceebbc14ad6715b7705d1fa41344fc0ae7410f5f9c3c3d05d5a95ee193fb87985d1d84e09de05d95a6f650080403c2bc161bf87505dd0d737e2e4f35685447110684b05e0c26beccd449b7fc8de7d4f5c705e4795970a3f4a388d9fc7769d8205e8323cc98f8782565a7b122fe4005ebed16b78395598bc24692ad99c05efa9e7fa8a02027778400fd2b3f05f368b152c2d8babe76ca9a8b3e105f72973806427b2d4894cdb844f505faec2f43b9db7e3c6bcf7e7ef4505feb0e55d259a658b20c88368f88060277968d1e9f9a29dc14a2ef798060640439431964bd1ed1a5e54bdc060a0aed3300749fbe1d16105ca78060dd7942a4256898d019b66908d10611a6393ac35885cfce6f0e37280061576dd25647236413cfb1687a2806194980ab1b50dfa02ac99115cbd061d1e248cf231c9299ba3518db850620f4c98c07bc7dadd72c55bfb930624cd70698edcee3c651c56010010628a819e6ce9d7662b6804325902062c84c6c52200c1f955c90a0c73606306377c5f7db947b82ccd3fda170634442daad2ae71e52b4a26104d8063826e935487f29133befb794c37063c0bab2702b23fa251689716af2063ff27441bde43f47dc723e107530643db454749c2e4a1d79183cd7ed0647c61ef988e62f793893f74be56064bb3021a70a9547353ad050fdef064fa1ef6c0903902e71a96fd3adf065392e7b06c60dbc5e668089dd08065785eba9c77a82ba00843b03651065b7afc1a592f9a3836e5ec03723065f7219c4725d59c004ba53d32b106636b456a75b75520f032e3ee39a0667667fced79f97ce4449f1946d3066b63c9b41dfea18511b8c044e74066f6323dce01b4441173fa6851ca0673648f0bc672637d3d5f5ffb6690677680c038a8e94bc5daa3152e7c067b6d9b86f6dfa15719e44b141a2067f753e58e691e98b9344d74f8bb06837ef53c4565a8cbde4c512163006878ac0f40f861b481bd12b5e4d3068b98a243516084b12c19639b240068fa899ed277b1830fd1666c30620693baa8b4be4bc1958120a30ee7f0697cecf5d520ecfab67e146d8487069be50eaa2e9d7fc5bf72faeb020069ffd675eaf446a6fb025dffc00706a417da3e3e99d14591bfb83404606a834680c5653cdf2a586ed9890106ac53118c7f1e6250cce612e3d8206b073d782507169a7a0fd8c4f98806b496bab170666b085c0a3f4800d06b8bbbbdd938e4cc41222791045a06bce2dbca7cc6e8f9c36dab6737306c10c1b3bfd108339dea829487b006c5377af5f3631f3cd779b33153b06c964fbbc4c83b8aa80e45ff1a2506cd949e5302d95befe8d94321b0406d1c6637e1e4220217ed11ae47ea06d5fa4c01b3e801e75c2149bc1bc06da3058a1e6159f7191a86cda3f606de688a22e40ad5726b59f988b9d06e2a2e148e9d13d1ca72572f000e06e6df5ed840108b23a9b3fa997cd
def look (n : Nat) := Nat.mod (Nat.shiftRight wordDb (Nat.mul 116 (Nat.sub n 2400))) 83076749736557242056487941267521536
def swiftTerm (r s a b i : Nat) :=
  let y := Nat.add 3500 (Nat.mul 5 i)
  let p := Nat.add (Nat.mul r (look y)) (Nat.mul s (look (Nat.sub y a)))
  let z := Nat.mul 1000000 (look (Nat.sub b (Nat.add y 5)))
  let w := Nat.add b 177
  Nat.add (Nat.div (Nat.mul (Nat.mul (Nat.mul w w) p) z) (Nat.add p z)) 1
def packedCost (r s a b : Nat) : F :=
  frac (total240 (swiftTerm r s a b)) (200000000*denom)

def swiftMidCost (r s a b : Nat) : F :=
  if a ≤ 1100 ∧ 7100 ≤ b ∧ b ≤ 8204 then packedCost r s a b else fastMidCost r s a b

private def matchLookup (i : Nat) := decide (look (2400+i) = ordinate i)

private theorem extend {m : Nat}
    (h : ∀ i, i < m → matchLookup i = true)
    (p : Saving.Hard.inspectAll (fun i => matchLookup (m+i)) 100 = true) :
    ∀ i, i < m+100 → matchLookup i = true := by
  intro i hi
  by_cases hm : i < m
  · exact h i hm
  have hh := Saving.Hard.inspect_spec _ p (show i-m < 100 by omega)
  simpa only [Nat.add_sub_of_le (Nat.le_of_not_lt hm)] using hh

private theorem start0 : ∀ i, i < 0 → matchLookup i = true := by omega
private theorem start1 : ∀ i, i < 100 → matchLookup i = true := extend (m:=0) start0 (by decide +kernel)
private theorem start2 : ∀ i, i < 200 → matchLookup i = true := extend (m:=100) start1 (by decide +kernel)
private theorem start3 : ∀ i, i < 300 → matchLookup i = true := extend (m:=200) start2 (by decide +kernel)
private theorem start4 : ∀ i, i < 400 → matchLookup i = true := extend (m:=300) start3 (by decide +kernel)
private theorem start5 : ∀ i, i < 500 → matchLookup i = true := extend (m:=400) start4 (by decide +kernel)
private theorem start6 : ∀ i, i < 600 → matchLookup i = true := extend (m:=500) start5 (by decide +kernel)
private theorem start7 : ∀ i, i < 700 → matchLookup i = true := extend (m:=600) start6 (by decide +kernel)
private theorem start8 : ∀ i, i < 800 → matchLookup i = true := extend (m:=700) start7 (by decide +kernel)
private theorem start9 : ∀ i, i < 900 → matchLookup i = true := extend (m:=800) start8 (by decide +kernel)
private theorem start10 : ∀ i, i < 1000 → matchLookup i = true := extend (m:=900) start9 (by decide +kernel)
private theorem start11 : ∀ i, i < 1100 → matchLookup i = true := extend (m:=1000) start10 (by decide +kernel)
private theorem start12 : ∀ i, i < 1200 → matchLookup i = true := extend (m:=1100) start11 (by decide +kernel)
private theorem start13 : ∀ i, i < 1300 → matchLookup i = true := extend (m:=1200) start12 (by decide +kernel)
private theorem start14 : ∀ i, i < 1400 → matchLookup i = true := extend (m:=1300) start13 (by decide +kernel)
private theorem start15 : ∀ i, i < 1500 → matchLookup i = true := extend (m:=1400) start14 (by decide +kernel)
private theorem start16 : ∀ i, i < 1600 → matchLookup i = true := extend (m:=1500) start15 (by decide +kernel)
private theorem start17 : ∀ i, i < 1700 → matchLookup i = true := extend (m:=1600) start16 (by decide +kernel)
private theorem start18 : ∀ i, i < 1800 → matchLookup i = true := extend (m:=1700) start17 (by decide +kernel)
private theorem start19 : ∀ i, i < 1900 → matchLookup i = true := extend (m:=1800) start18 (by decide +kernel)
private theorem start20 : ∀ i, i < 2000 → matchLookup i = true := extend (m:=1900) start19 (by decide +kernel)
private theorem start21 : ∀ i, i < 2100 → matchLookup i = true := extend (m:=2000) start20 (by decide +kernel)
private theorem start22 : ∀ i, i < 2200 → matchLookup i = true := extend (m:=2100) start21 (by decide +kernel)
private theorem start23 : ∀ i, i < 2300 → matchLookup i = true := extend (m:=2200) start22 (by decide +kernel)

theorem look_eq (i : Nat) (hl : 2400 ≤ i) (hu : i < 4700) : look i = db i := by
  have h := of_decide_eq_true (start23 (i-2400) (by omega))
  rw [Nat.add_sub_of_le hl] at h
  have he := fastDb_eq i
  rw [fastDb,if_neg (Nat.not_lt_of_ge hl),if_pos hu] at he
  exact h.trans he

theorem swiftTerm_eq (r s a b : Nat) (h : a ≤ 1100 ∧ 7100 ≤ b ∧ b ≤ 8204)
    (i : Nat) (hi : i < 240) : swiftTerm r s a b i = midTerm r s a b i := by
  have hy : 3500 ≤ midTick i ∧ midTick i ≤ 4695 := by unfold midTick; omega
  change midPrice b (r*look (midTick i)+s*look (midTick i-a))
    (1000000*look (b-(midTick i+5))) = _
  rw [look_eq (midTick i) (by omega) (by omega),look_eq (midTick i-a) (by omega) (by omega),
    look_eq (b-(midTick i+5)) (by omega) (by omega)]
  rfl

private theorem sum_same (f g : Nat → Nat) (m : Nat)
    (h : ∀ i, i < m → f i = g i) : sumN f m = sumN g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sumN,sumN,ih (fun i hi => h i (by omega)),h m (by omega)]

/-- Unconditional identity including the fallback outside the fast range. -/
theorem swiftMidCost_eq (r s a b : Nat) : swiftMidCost r s a b = midCost r s a b := by
  unfold swiftMidCost
  split
  next h =>
    unfold packedCost midCost midSum
    rw [total240_eq,sum_same _ _ 240 (swiftTerm_eq r s a b h)]
  exact fastMidCost_eq r s a b
end Wits.Gaussian.V14.Geo.Opening.FrontObs

end

-- V14NextUpper 3291fdb51155d71a598189adc9377cdf1a2b034b9d33e7d80f85e307c4991cc9
section

namespace Wits.Gaussian.V14.Geo.Opening.FrontObs
open OuterTrial.Calc
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

def shortFull (r s a b : ℕ) := swiftMidCost r s a b + endsCost r s a b

def settled (i j r s a b u : ℕ) : Prop :=
  (stagePrice (i+40) j * (shortFull r s a b).bot + tableBase * (shortFull r s a b).top) *
    1000000 ≤ u * tableBase * (shortFull r s a b).bot

instance (i j r s a b u : ℕ) : Decidable (settled i j r s a b u) := by
  unfold settled
  infer_instance

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
open Parameters Local Local.Low TableBound Real Trace Packet Central

theorem shortFull_eq (r s a b : ℕ) : shortFull r s a b = totalCost r s a b := by
  rw [shortFull,swiftMidCost_eq,totalCost]

theorem signal_bounds_next {i j : ℕ} (hi : i ≤ 73) (hj : 149 ≤ j) (hu : j ≤ 166) :
    7000 ≤ vCode i j ∧ vCode i j ≤ 8000 ∧
    pt (vCode i j) ≤ sendTo ((i:ℝ)+40) j ∧
    sendTo ((i:ℝ)+40) j + 0.176 ≤ pt (vCode i j + 177) := by
  have hl : 2*(vCode i j:ℝ)+2160 ≤ 13480 + 18*((j:ℝ)+1) + 5*((i:ℝ)+1) := by
    exact_mod_cast (show 2*vCode i j+2160 ≤ 13480 + 18*(j+1) + 5*(i+1) by unfold vCode;omega)
  have hh : 13480 + 18*((j:ℝ)+1) + 5*((i:ℝ)+1) ≤ 2*(vCode i j:ℝ)+2162 := by
    exact_mod_cast (show 13480 + 18*(j+1) + 5*(i+1) ≤ 2*vCode i j+2162 by unfold vCode;omega)
  refine ⟨by unfold vCode;omega, by unfold vCode;omega, ?_⟩
  simp only [pt,sendTo,offset,Nat.cast_add,Nat.cast_ofNat]
  constructor <;> linarith only [hl,hh]

theorem costCode_upper_next {p : Parameters} {i j : ℕ}
    (hp : p.σ=5) (hi : i ≤ 73) (hj : 149 ≤ j) (hu : j ≤ 166) :
    Opening.obsTable p (((i:ℝ)+40+1)/10) (((j:ℝ)+1)/40) (sendTo ((i:ℝ)+40) j) ≤
      (costCode i j).val := by
  obtain ⟨hRS,hS,hr,hs⟩ := scale_bounds i j
  obtain ⟨hd,ha⟩ := d_bounds hu
  obtain ⟨h7,h8,hb,hv⟩ := signal_bounds_next hi hj hu
  obtain ⟨hR₀,hS₀⟩ := ratio_bounds hp hi hu
  have hA : ((i:ℝ)+40+1)/10 ∈ Icc (4:ℝ) 11.4 := by
    have h : (i:ℝ) ≤ 73 := by exact_mod_cast hi
    constructor <;> linarith only [h,Nat.cast_nonneg (α:=ℝ) i]
  have hQ : ((j:ℝ)+1)/40 ∈ Icc (0:ℝ) 4.2 := by
    have h : (j:ℝ) ≤ 166 := by exact_mod_cast hu
    constructor <;> linarith only [h,Nat.cast_nonneg (α:=ℝ) j]
  have hv₀ : 0 ≤ sendTo ((i:ℝ)+40) j :=
    (show 0 ≤ pt (vCode i j) by unfold pt; positivity).trans hb
  exact (FrontObs.table_upper hp hA hQ hv₀ hR₀ hS₀ hd ha).trans
    (combined_upper hRS hS hr hs le_rfl ha hb hv h7 h8)

theorem settled_real {i j r s a b u : ℕ} (hx : settled i j r s a b u) :
    (stagePrice (i+40) j:ℝ)/tableBase + (shortFull r s a b).val ≤ (u:ℝ)/1000000 := by
  have hm : ((stagePrice (i+40) j:ℝ)*(shortFull r s a b).bot +
      (tableBase:ℝ)*(shortFull r s a b).top)*1000000 ≤
      (u:ℝ)*tableBase*(shortFull r s a b).bot := by
    unfold settled at hx
    exact_mod_cast hx
  rw [F.val,div_add_div _ _ tableBase_pos.ne' (bottom_pos _).ne',
    div_le_div_iff₀ (mul_pos tableBase_pos (bottom_pos _)) (by norm_num)]
  linarith only [hm]

/-- One integer comparison controls the full motion and observation debit. -/
theorem upper_debit {p : Parameters} {i j : ℕ}
    (hp : p.σ=5) (hi : i ≤ 73) (hj : 149 ≤ j) (hu : j ≤ 166)
    (r s a b u : ℕ)
    (hr : rCode i j = r) (hs : sCode i j = s) (ha : dCode j = a) (hb : vCode i j = b)
    (hx : settled i j r s a b u) :
    testDebit p ((i:ℝ)+40) j ≤ (u:ℝ)/1000000 := by
  have hm := effort_fast (i:=i+40) (j:=j) hp tails_verified (by omega) (by omega)
  rw [Nat.cast_add,Nat.cast_ofNat] at hm
  have ho := costCode_upper_next hp hi hj hu
  rw [costCode,hr,hs,ha,hb,← shortFull_eq] at ho
  rw [testDebit]
  refine le_trans (add_le_add ?_ ho) (settled_real hx)
  rw [le_div_iff₀ tableBase_pos,mul_comm]
  exact hm

end
end Wits.Gaussian.V14.Geo.Opening.FrontObs

end

-- V14SixTest fcb1f924a2c958758cba83a2c2bbaab72d66a205fde23a18d1f80b1a7c807664
section

namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.Six

/-- The second group uses the right tail at A+2, i.e. 20 extra tenths.
The common denominator is the right tail at A+Q. -/
def rawT (i j : ℕ) := qUpper40 (a40 (i+60)) * 1000000 / qLower40 (r40 (i+40) j) + 1

/-- Round the midpoint of the two upper ratios upwards to the millionth grid. -/
def mixed (i j : ℕ) := (rawS i j + rawT i j + 1) / 2
def first (i j : ℕ) := rawR i j - mixed i j
def second (i j : ℕ) := mixed i j - 1000000

/-- Motion and observation for column 161, in millionths. -/
def isSettled (i u : ℕ) : Prop :=
  settled i 161 (first i 161) (second i 161) (dCode 161) (vCode i 161) u

instance (i u : ℕ) : Decidable (isSettled i u) := by
  unfold isSettled
  infer_instance

end Wits.Gaussian.V14.Geo.Opening.FrontObs.Six

end

-- V14SixScales 66ce8a2092b860946e7b4265f4589cb5a0cefe47a868eab5c89ca701eb585870
section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.Six
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

variable {p : Parameters} {i j : ℕ}

/-- Natural subtraction in the two codes implements a nonnegative majorant,
so no ordering check on pre-rounded ratios is needed. -/
def splitS (i j : ℕ) : ℝ := 1 + (second i j:ℝ)/1000000
def splitR (i j : ℕ) : ℝ := splitS i j + (first i j:ℝ)/1000000

theorem split_bounds (i j : ℕ) :
    splitS i j ≤ splitR i j ∧ 1 ≤ splitS i j ∧
    splitR i j - splitS i j ≤ (first i j:ℝ)/1000000 ∧
    splitS i j - 1 ≤ (second i j:ℝ)/1000000 := by
  unfold splitR splitS
  refine ⟨le_add_of_nonneg_right (by positivity),le_add_of_nonneg_right (by positivity),?_,?_⟩
  · rw [add_sub_cancel_left]
  rw [add_sub_cancel_left]

theorem half_grid (i j : ℕ) :
    (rawR i j:ℝ)/1000000 ≤ splitR i j ∧
    ((rawS i j:ℝ)/1000000 + (rawT i j:ℝ)/1000000)/2 ≤ splitS i j := by
  have h₁ : (rawR i j:ℝ) ≤ 1000000 + (second i j:ℝ) + (first i j:ℝ) := by
    exact_mod_cast (show rawR i j ≤ 1000000 + second i j + first i j by unfold first second;omega)
  have h₂ : (rawS i j:ℝ) + (rawT i j:ℝ) ≤ 2*(1000000 + (second i j:ℝ)) := by
    exact_mod_cast (show rawS i j + rawT i j ≤ 2*(1000000 + second i j) by
      unfold second mixed
      omega)
  unfold splitR splitS
  constructor <;> linarith only [h₁,h₂]

/-- Both groups are divided by the same lower tail bound.
Only the first ratio carries the extra factor 1.0001. -/
theorem split_ratios (hp : p.σ=5) (hi : i ≤ 73) (hu : j ≤ 166) :
    1.0001*tail p ((((i:ℝ)+40+1)/10)-4)/tail p (((i:ℝ)+40+1)/10+((j:ℝ)+1)/40) ≤ splitR i j ∧
    (tail p (((i:ℝ)+40+1)/10)/tail p (((i:ℝ)+40+1)/10+((j:ℝ)+1)/40) +
      tail p (((i:ℝ)+40+1)/10+2)/tail p (((i:ℝ)+40+1)/10+((j:ℝ)+1)/40))/2 ≤ splitS i j := by
  have hn := cap40 (show i+40 ≤ 113 by omega) (show j ≤ 167 by omega)
  have hr := rounded_ratio hp (show a40 i ≤ 624 by unfold a40; omega) hn 1000100
  have hs := rounded_ratio hp (show a40 (i+40) ≤ 624 by unfold a40; omega) hn 1000000
  have ht := rounded_ratio hp (show a40 (i+60) ≤ 624 by unfold a40; omega) hn 1000000
  rw [a40_eq,r40_eq,Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat,
    show ((i:ℝ)+1)/10 = ((i:ℝ)+40+1)/10-4 by ring,
    show (1000100:ℝ)/1000000 = 1.0001 by norm_num] at hr
  rw [a40_eq,r40_eq,Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat,
    show (1000000:ℝ)/1000000 = 1 by norm_num, one_mul] at hs
  rw [a40_eq,r40_eq,Nat.cast_add,Nat.cast_ofNat,Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat,
    show ((i:ℝ)+60+1)/10 = ((i:ℝ)+40+1)/10+2 by ring,
    show (1000000:ℝ)/1000000 = 1 by norm_num, one_mul] at ht
  exact ⟨hr.trans (half_grid i j).1,
    (div_le_div_of_nonneg_right (add_le_add hs ht) (by norm_num : (0:ℝ) ≤ 2)).trans
      (half_grid i j).2⟩

theorem split_d (hu : j ≤ 166) : pt (dCode j) ≤ 0.5 := by
  have hh : (dCode j:ℝ) ≤ 176 := by
    exact_mod_cast (show dCode j ≤ 176 by unfold dCode; omega)
  unfold pt
  linarith only [hh]

end Wits.Gaussian.V14.Geo.Opening.FrontObs.Six

end
end

-- V14SixPrefix 30ae757c8a28baabe5a23427004ee60d9b7586d3f319ac3f573f46d66d013411
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real Trace Packet Central
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

namespace FrontObs
open OuterTrial (tail_antitone positive_bell)
variable {p : Parameters} {A Q y d v R S : ℝ}

/-- On this part of the observation range the midpoint is in the convex tail. -/
theorem half_shift {x : ℝ} (hy : 1.5 ≤ y) (_hd : 0 ≤ d) (hu : d ≤ 0.5)
    (hx : x ≤ d/2) :
    bell (y-x) ≤ (bell y + bell (y-d))/2 := by
  have hm : 1 ≤ y-d/2 := by linarith
  have h₁ := bell_tangent hm (show 1 ≤ y by linarith)
  have h₂ := bell_tangent hm (show 1 ≤ y-d by linarith)
  have h₃ := bell_order (show 0 ≤ y-d/2 by linarith) (show y-d/2 ≤ y-x by linarith)
  linarith only [h₁,h₂,h₃]

/-- Sum consecutive displacement slabs under a common bell bound. -/
theorem slab_block (p : Parameters) (A : ℝ) (hq : Q ∈ Icc (0:ℝ) 4.2)
    (m n : ℕ) (b : ℝ)
    (hb : ∀ i ∈ Finset.range n, bell (y-0.042*knot Q (m+i+1)) ≤ b) :
    (∑ i ∈ Finset.range n, (tail p (A+knot Q (m+i))-tail p (A+knot Q (m+i+1)))*
      bell (y-0.042*knot Q (m+i+1))) ≤
      (tail p (A+knot Q m)-tail p (A+knot Q (m+n)))*b := by
  have h := Finset.sum_range_sub' (fun i => tail p (A+knot Q (m+i))) n
  simp only [Nat.add_zero,← Nat.add_assoc] at h
  rw [←h, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hb i hi) ?_
  exact sub_nonneg.mpr (tail_antitone p (add_le_add le_rfl (knot_le hq _).2))

/-- All slabs through m/10 use the midpoint bound. The remaining slabs use
the full shift, so the effective second mass is the average of two tails. -/
theorem slab_price_split (p : Parameters) (A : ℝ) (hq : Q ∈ Icc (0:ℝ) 4.2)
    (hy : 1.5 ≤ y) (hd : 0.042*Q ≤ d) (hu : d ≤ 0.5)
    {m : ℕ} (hm : m ≤ 42) (hQ : (m:ℝ)/10 ≤ Q/2) :
    (∑ i ∈ Finset.range 42, (tail p (A+knot Q i)-tail p (A+knot Q (i+1)))*
      bell (y-0.042*knot Q (i+1))) ≤
      (tail p A-tail p (A+(m:ℝ)/10))*((bell y + bell (y-d))/2) +
      (tail p (A+(m:ℝ)/10)-tail p (A+Q))*bell (y-d) := by
  have h0 : knot Q 0 = 0 := by simp [knot,hq.1]
  have h42 : knot Q 42 = Q := by unfold knot; exact min_eq_right (by norm_num; linarith [hq.2])
  have hmid : knot Q m = (m:ℝ)/10 := min_eq_left (by linarith only [hq.1,hQ])
  have hpre := slab_block (y := y) p A hq 0 m ((bell y + bell (y-d))/2) (by
    intro i hi
    apply half_shift hy (by linarith only [hq.1,hd]) hu
    have hlo : (↑(0+i+1 : ℕ) : ℝ) ≤ m := by
      exact_mod_cast (show 0+i+1 ≤ m by simpa using Finset.mem_range.mp hi)
    have hk : knot Q (0+i+1) ≤ (↑(0+i+1 : ℕ) : ℝ)/10 := min_le_left ..
    linarith only [hk,hlo,hQ,hd])
  have hpost := slab_block (y := y) p A hq m (42-m) (bell (y-d)) (by
    intro i _
    exact bell_order (by linarith) (by linarith only [hd,(knot_le hq (m+i+1)).1.2]))
  simp only [Nat.zero_add,h0,add_zero,hmid] at hpre
  rw [Nat.add_sub_of_le hm,h42,hmid] at hpost
  rw [← Nat.add_sub_of_le hm,Finset.sum_range_add]
  exact add_le_add hpre hpost

end FrontObs
end Wits.Gaussian.V14.Geo.Opening

end
end

-- V14SixBill c6f6d4df654d13f4c08dfc39b4ad1e99916b29a861d366b3de8bcaca7b4e010e
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real Trace Packet Central
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

namespace FrontObs
open OuterTrial (tail_antitone positive_bell)
variable {p : Parameters} {A Q y d v R S : ℝ}

/-- Monotonicity in the two cumulative masses uses the sign of the bell difference.
In particular the same upper S can safely occur in both coefficients. -/
theorem envelope_upper_cut (hp : p.σ=5) (ha : A ≤ 11.4)
    (hq : Q ∈ Icc (0:ℝ) 4.2) (hy : 1.5 ≤ y)
    (hR : 1.0001*tail p (A-4)/tail p (A+Q) ≤ R)
    {m : ℕ} (hm : m ≤ 42) (hQ : (m:ℝ)/10 ≤ Q/2)
    (hS : (tail p A/tail p (A+Q) + tail p (A+(m:ℝ)/10)/tail p (A+Q))/2 ≤ S)
    (hd : 0.042*Q ≤ d) (hu : d ≤ 0.5) :
    envelope p A Q y ≤ U R S d y := by
  have hT := tpos p (A+Q)
  have hbell : 0 ≤ bell (y-d)-bell y :=
    sub_nonneg.mpr (bell_order (by linarith) (by linarith only [hd,hq.1]))
  have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hT).mp hR) (positive_bell y).le
  rw [←add_div, div_right_comm] at hS
  have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hT).mp hS) hbell
  rw [envelope,div_le_iff₀ hT,U]
  linarith only [remote_price hp ha hy, slab_price_split p A hq hy hd hu hm hQ,h1,h2]

theorem charge_upper_cut (hp : p.σ=5) (ha : A ≤ 11.4)
    (hq : Q ∈ Icc (0:ℝ) 4.2) (hv : 0 ≤ v) (hy : 1.5 ≤ y)
    (hR : 1.0001*tail p (A-4)/tail p (A+Q) ≤ R)
    {m : ℕ} (hm : m ≤ 42) (hQ : (m:ℝ)/10 ≤ Q/2)
    (hS : (tail p A/tail p (A+Q) + tail p (A+(m:ℝ)/10)/tail p (A+Q))/2 ≤ S)
    (hd : 0.042*Q ≤ d) (hu : d ≤ 0.5) :
    obsCap p A Q v y ≤ charge R S d v y := by
  have hp' := envelope_pos p A y hq
  have hb : 0 < B v y := positive_bell _
  have he := envelope_upper_cut hp ha hq hy hR hm hQ hS hd hu
  have hh := lower_harm hp' hb.le he
  unfold charge obsCap
  dsimp only
  split
  · exact mul_le_mul (pow_le_pow_left₀ hv (by linarith) 2) hh
      (sum_harm hp' hb.le).1 (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem table_upper_cut (hp : p.σ=5) (ha : A ∈ Icc (4:ℝ) 11.4)
    (hq : Q ∈ Icc (0:ℝ) 4.2) (hv : 0 ≤ v)
    (hR : 1.0001*tail p (A-4)/tail p (A+Q) ≤ R)
    {m : ℕ} (hm : m ≤ 42) (hQ : (m:ℝ)/10 ≤ Q/2)
    (hS : (tail p A/tail p (A+Q) + tail p (A+(m:ℝ)/10)/tail p (A+Q))/2 ≤ S)
    (hd : 0.042*Q ≤ d) (hu : d ≤ 0.5) :
    obsTable p A Q v ≤ table R S d v := by
  unfold obsTable table
  refine add_le_add (add_le_add (Finset.sum_le_sum fun i _ => ?_) le_rfl) le_rfl
  exact mul_le_mul_of_nonneg_left (charge_upper_cut hp ha.2 hq hv (obs_lo i) hR hm hQ hS hd hu)
    (by norm_num)

/-- With Q at least four, the first twenty displacement slabs contribute at most
the average of the two extreme bells. Neither tail debit changes. -/
theorem table_upper_split (hp : p.σ=5) (ha : A ∈ Icc (4:ℝ) 11.4)
    (hq : Q ∈ Icc (4:ℝ) 4.2) (hv : 0 ≤ v)
    (hR : 1.0001*tail p (A-4)/tail p (A+Q) ≤ R)
    (hS : (tail p A/tail p (A+Q) + tail p (A+2)/tail p (A+Q))/2 ≤ S)
    (hd : 0.042*Q ≤ d) (hu : d ≤ 0.5) :
    obsTable p A Q v ≤ table R S d v := by
  have hq' : Q ∈ Icc (0:ℝ) 4.2 := ⟨by linarith only [hq.1],hq.2⟩
  apply table_upper_cut hp ha hq' hv hR (m:=20) (by decide) _ _ hd hu
  · norm_num
    linarith only [hq.1]
  · norm_num
    exact hS

end FrontObs
end Wits.Gaussian.V14.Geo.Opening

end
end

-- V14SixUpper 9954c913e9895e82ffa9232be957640d2d4932bd79ee72faf5b6071a5e4eb453
section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.Six
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

variable {p : Parameters} {i j u : ℕ}

theorem observation_upper (hp : p.σ=5) (hi : i ≤ 73) (hj : 159 ≤ j) (hu : j ≤ 166) :
    Opening.obsTable p (((i:ℝ)+40+1)/10) (((j:ℝ)+1)/40) (sendTo ((i:ℝ)+40) j) ≤
      (shortFull (first i j) (second i j) (dCode j) (vCode i j)).val := by
  rw [shortFull_eq]
  obtain ⟨hRS,hS,hr,hs⟩ := split_bounds i j
  obtain ⟨hd,ha⟩ := d_bounds hu
  obtain ⟨h7,h8,hb,hv⟩ := signal_bounds_next hi (show 149 ≤ j by omega) hu
  obtain ⟨hR₀,hS₀⟩ := split_ratios hp hi hu
  have hA : ((i:ℝ)+40+1)/10 ∈ Icc (4:ℝ) 11.4 := by
    have h : (i:ℝ) ≤ 73 := by exact_mod_cast hi
    constructor <;> linarith only [h,Nat.cast_nonneg (α:=ℝ) i]
  have hQ : ((j:ℝ)+1)/40 ∈ Icc (4:ℝ) 4.2 := by
    have h : (j:ℝ) ≤ 166 := by exact_mod_cast hu
    have h' : (159:ℝ) ≤ j := by exact_mod_cast hj
    constructor <;> linarith only [h,h']
  have hv₀ : 0 ≤ sendTo ((i:ℝ)+40) j :=
    (show 0 ≤ pt (vCode i j) by unfold pt; positivity).trans hb
  exact (table_upper_split hp hA hQ hv₀ hR₀ hS₀ hd (split_d hu)).trans
    (combined_upper hRS hS hr hs le_rfl ha hb hv h7 h8)

theorem upper_debit_range (hp : p.σ=5) (hi : i ≤ 73) (hj : 159 ≤ j) (hu : j ≤ 166)
    (hx : settled i j (first i j) (second i j) (dCode j) (vCode i j) u) :
    testDebit p ((i:ℝ)+40) j ≤ (u:ℝ)/1000000 := by
  have hm := effort_fast (i:=i+40) (j:=j) hp tails_verified (by omega) (by omega)
  rw [Nat.cast_add,Nat.cast_ofNat] at hm
  rw [testDebit]
  refine le_trans (add_le_add ?_ (observation_upper hp hi hj hu)) (settled_real hx)
  rw [le_div_iff₀ tableBase_pos,mul_comm]
  exact hm

/-- Complete motion and observation debit in column 161. -/
theorem upper_debit (hp : p.σ=5) (hi : i ≤ 73) (hx : isSettled i u) :
    testDebit p ((i:ℝ)+40) 161 ≤ (u:ℝ)/1000000 :=
  upper_debit_range hp hi (by decide : 159 ≤ 161) (by decide) hx

end Wits.Gaussian.V14.Geo.Opening.FrontObs.Six

end
end

-- V14EightEnds 6b85957f71d9ac5ed57fd88bc26f86b09106fab3c04e87fd004d6fc6e1ddfab5
section

noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc FrontTail
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- Cap the two tails and both omitted observation intervals at outward-rounded
    grid points, including the entire width of the v cell in the upper debit. -/
theorem endsCost_all {R S d v : ℝ} {r s a b : ℕ}
    (hRS : S ≤ R) (hS : 1 ≤ S)
    (hr : R-S ≤ (r:ℝ)/1000000) (hs : S-1 ≤ (s:ℝ)/1000000)
    (hd : d ≤ pt a) (ha : pt a ≤ 1) (hb : pt b ≤ v)
    (hv : v + 0.176 ≤ pt (b+177)) (h7 : 5000 ≤ b) (h8 : b ≤ 8000) :
    (v+0.176)^2*(FrontTail.cap (v-3.5) + (R-S)*FrontTail.cap 4.7 + (S-1)*FrontTail.cap (4.7-d)) +
      debit (v-1.5) + debit (14-v) ≤ (endsCost r s a b).val := by
  have ha' : a ≤ 1000 := by
    have h : (a:ℝ) ≤ 1000 := by unfold pt at ha; linarith only [ha]
    exact_mod_cast h
  have hv' : 5 ≤ v := by
    have h : (5000:ℝ) ≤ b := by exact_mod_cast h7
    unfold pt at hb
    linarith only [h,hb]
  have hm : pt (b+177) = pt (b+1)+0.176 := by
    simp only [pt,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring
  have p1 : 3500 < b := lt_of_lt_of_le (by decide) h7
  have p2 : a < 4700 := lt_of_le_of_lt ha' (by decide)
  have p3 : 1500 < b := lt_of_lt_of_le (by decide) h7
  have p4 : (b+1) < 14000 := lt_of_le_of_lt (Nat.add_le_add_right h8 1) (by decide)
  have hc₀ := capCost_val (Nat.sub_pos_of_lt p1)
    (show pt (b-3500) ≤ v-3.5 by
      rw [delta_val p1.le, show pt 3500=3.5 by norm_num [pt]]
      exact sub_le_sub_right hb _)
  have hc₁ := capCost_val (show 0 < (4700:ℕ) by decide)
    (show pt 4700 ≤ 4.7 by norm_num [pt])
  have hc₂ := capCost_val (Nat.sub_pos_of_lt p2)
    (show pt (4700-a) ≤ 4.7-d by
      rw [delta_val p2.le,show pt 4700=4.7 by norm_num [pt]]
      exact sub_le_sub_left hd _)
  have hd₀ := debitCost_val (Nat.sub_pos_of_lt p3)
    (show pt (b-1500) ≤ v-1.5 by
      rw [delta_val p3.le,show pt 1500=1.5 by norm_num [pt]]
      exact sub_le_sub_right hb _)
  have hd₁ := debitCost_val (Nat.sub_pos_of_lt p4)
    (show pt (14000-(b+1)) ≤ 14-v by
      rw [delta_val p4.le,show pt 14000=14 by norm_num [pt]]
      linarith only [hm,hv])
  have cp (x : ℝ) (hx : 0 < x) : 0 ≤ FrontTail.cap x := by
    unfold FrontTail.cap
    exact mul_nonneg (by positivity) (positive_bell _).le
  have hp₀ := cp (v-3.5) (by linarith only [hv'])
  have hp₁ := cp 4.7 (by norm_num)
  have hp₂ := cp (4.7-d) (by linarith only [hd,ha])
  have hS₀ := add_le_add (add_le_add hc₀ (mul_le_mul hr hc₁ hp₁ (div_nonneg (Nat.cast_nonneg _) (by norm_num))))
    (mul_le_mul hs hc₂ hp₂ (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
  have hS₁ := add_nonneg (add_nonneg hp₀ (mul_nonneg (sub_nonneg.mpr hRS) hp₁))
    (mul_nonneg (sub_nonneg.mpr hS) hp₂)
  have hS₂ := pow_le_pow_left₀ (by linarith only [hv']) hv 2
  have hS₃ := mul_le_mul hS₂ hS₀ hS₁ (sq_nonneg _)
  have hval (x : ℕ) : (frac x 1000000).val = (x:ℝ)/1000000 := by
    rw [val_frac x (by decide),Nat.cast_ofNat]
  simp only [endsCost,val_plus,val_times,hval,
    show (g (b+177)).val = pt (b+177) from val_g _,←sq]
  exact add_le_add (add_le_add hS₃ hd₀) hd₁

theorem combined_all {R S d v : ℝ} {r s a b : ℕ}
    (hRS : S ≤ R) (hS : 1 ≤ S)
    (hr : R-S ≤ (r:ℝ)/1000000) (hs : S-1 ≤ (s:ℝ)/1000000)
    (hd : d ≤ pt a) (ha : pt a ≤ 1)
    (hb : pt b ≤ v) (hv : v + 0.176 ≤ pt (b+177))
    (h7 : 5000 ≤ b) (h8 : b ≤ 8000) :
    FrontObs.table R S d v ≤ (totalCost r s a b).val := by
  have hv₀ : 4.5 ≤ v := by
    have h : (5000:ℝ) ≤ b := by exact_mod_cast h7
    unfold pt at hb
    linarith only [h,hb]
  refine (FrontTail.clip_obs hRS hS (hd.trans ha) hv₀).trans ?_
  have hm := middle_upper hRS hS hr hs hd ha hb hv
  have he := endsCost_all hRS hS hr hs hd ha hb hv h7 h8
  rw [totalCost,val_plus]
  exact le_trans (le_of_eq (by simp only [FrontTail.clipped,add_assoc]))
    (add_le_add hm he)

end Wits.Gaussian.V14.Geo.Opening.FrontObs

end
end

-- V14EightRange 184c45d4374b74b4b8871375db7f25308e2b1567651f0b2428003d5069ada30c
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.RangePrice
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc
set_option maxHeartbeats 8000000
set_option maxRecDepth 23000
variable {p : Parameters} {i j u : ℕ}

def cut (j : ℕ) := (j+1)/8
def mark (i j : ℕ) := 5660 + 9*(j+1) + 5*(i+1)/2
def rawT (i j : ℕ) := qUpper40 (a40 (i+40+cut j)) * 1000000 / qLower40 (r40 (i+40) j) + 1
def mixed (i j : ℕ) := (rawS i j + rawT i j + 1) / 2
def first (i j : ℕ) := rawR i j - mixed i j
def second (i j : ℕ) := mixed i j - 1000000

def splitS (i j : ℕ) : ℝ := 1 + (second i j:ℝ)/1000000
def splitR (i j : ℕ) : ℝ := splitS i j + (first i j:ℝ)/1000000

theorem split_bounds (i j : ℕ) :
    splitS i j ≤ splitR i j ∧ 1 ≤ splitS i j ∧
    splitR i j - splitS i j ≤ (first i j:ℝ)/1000000 ∧
    splitS i j - 1 ≤ (second i j:ℝ)/1000000 := by
  unfold splitR splitS
  refine ⟨le_add_of_nonneg_right (by positivity),le_add_of_nonneg_right (by positivity),?_,?_⟩
  · rw [add_sub_cancel_left]
  rw [add_sub_cancel_left]

theorem half_grid (i j : ℕ) :
    (rawR i j:ℝ)/1000000 ≤ splitR i j ∧
    ((rawS i j:ℝ)/1000000 + (rawT i j:ℝ)/1000000)/2 ≤ splitS i j := by
  have h₁ : (rawR i j:ℝ) ≤ 1000000 + (second i j:ℝ) + (first i j:ℝ) := by
    exact_mod_cast (show rawR i j ≤ 1000000 + second i j + first i j by unfold first second;omega)
  have h₂ : (rawS i j:ℝ) + (rawT i j:ℝ) ≤ 2*(1000000 + (second i j:ℝ)) := by
    exact_mod_cast (show rawS i j + rawT i j ≤ 2*(1000000 + second i j) by
      unfold second mixed
      omega)
  unfold splitR splitS
  constructor <;> linarith only [h₁,h₂]

/-- Both groups are divided by the same lower tail bound.
Only the first ratio carries the extra factor 1.0001. -/
theorem split_ratios (hp : p.σ=5) (hi : i ≤ 73) (hu : j ≤ 166) :
    1.0001*tail p ((((i:ℝ)+40+1)/10)-4)/tail p (((i:ℝ)+40+1)/10+((j:ℝ)+1)/40) ≤ splitR i j ∧
    (tail p (((i:ℝ)+40+1)/10)/tail p (((i:ℝ)+40+1)/10+((j:ℝ)+1)/40) +
      tail p (((i:ℝ)+40+1)/10+(cut j:ℝ)/10)/tail p (((i:ℝ)+40+1)/10+((j:ℝ)+1)/40))/2 ≤ splitS i j := by
  have hn := cap40 (show i+40 ≤ 113 by omega) (show j ≤ 167 by omega)
  have hr := rounded_ratio hp (show a40 i ≤ 624 by unfold a40; omega) hn 1000100
  have hs := rounded_ratio hp (show a40 (i+40) ≤ 624 by unfold a40; omega) hn 1000000
  have ht := rounded_ratio hp (show a40 (i+40+cut j) ≤ 624 by unfold a40 cut; omega) hn 1000000
  rw [a40_eq,r40_eq,Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat,
    show ((i:ℝ)+1)/10 = ((i:ℝ)+40+1)/10-4 by ring,
    show (1000100:ℝ)/1000000 = 1.0001 by norm_num] at hr
  rw [a40_eq,r40_eq,Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat,
    show (1000000:ℝ)/1000000 = 1 by norm_num, one_mul] at hs
  rw [a40_eq,r40_eq,Nat.cast_add,Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat,
    show ((i:ℝ)+40+(cut j:ℝ)+1)/10 = ((i:ℝ)+40+1)/10+(cut j:ℝ)/10 by ring,
    show (1000000:ℝ)/1000000 = 1 by norm_num, one_mul] at ht
  exact ⟨hr.trans (half_grid i j).1,
    (div_le_div_of_nonneg_right (add_le_add hs ht) (by norm_num : (0:ℝ) ≤ 2)).trans
      (half_grid i j).2⟩

theorem mark_bounds {i j : ℕ} (hi : i ≤ 73) (hu : j ≤ 166) :
    5000 ≤ mark i j ∧ mark i j ≤ 8000 ∧
    pt (mark i j) ≤ sendTo ((i:ℝ)+40) j ∧
    sendTo ((i:ℝ)+40) j + 0.176 ≤ pt (mark i j + 177) := by
  have hl : 2*(mark i j:ℝ)+2160 ≤ 13480 + 18*((j:ℝ)+1) + 5*((i:ℝ)+1) := by
    exact_mod_cast (show 2*mark i j+2160 ≤ 13480 + 18*(j+1) + 5*(i+1) by unfold mark;omega)
  have hh : 13480 + 18*((j:ℝ)+1) + 5*((i:ℝ)+1) ≤ 2*(mark i j:ℝ)+2162 := by
    exact_mod_cast (show 13480 + 18*(j+1) + 5*(i+1) ≤ 2*mark i j+2162 by unfold mark;omega)
  refine ⟨by unfold mark;omega, by unfold mark;omega, ?_⟩
  simp only [pt,sendTo,offset,Nat.cast_add,Nat.cast_ofNat]
  constructor <;> linarith only [hl,hh]

theorem observation_upper (hp : p.σ=5) (hi : i ≤ 73) (hu : j ≤ 166) :
    Opening.obsTable p (((i:ℝ)+40+1)/10) (((j:ℝ)+1)/40) (sendTo ((i:ℝ)+40) j) ≤
      (shortFull (first i j) (second i j) (dCode j) (mark i j)).val := by
  rw [shortFull_eq]
  obtain ⟨hRS,hS,hr,hs⟩ := split_bounds i j
  obtain ⟨hd,ha⟩ := d_bounds hu
  obtain ⟨h7,h8,hb,hv⟩ := mark_bounds hi hu
  obtain ⟨hR₀,hS₀⟩ := split_ratios hp hi hu
  have hA : ((i:ℝ)+40+1)/10 ∈ Icc (4:ℝ) 11.4 := by
    have h : (i:ℝ) ≤ 73 := by exact_mod_cast hi
    constructor <;> linarith only [h,Nat.cast_nonneg (α:=ℝ) i]
  have hQ : ((j:ℝ)+1)/40 ∈ Icc (0:ℝ) 4.2 := by
    have h : (j:ℝ) ≤ 166 := by exact_mod_cast hu
    have h' := Nat.cast_nonneg (α:=ℝ) j
    constructor <;> linarith only [h,h']
  have hv₀ : 0 ≤ sendTo ((i:ℝ)+40) j :=
    (show 0 ≤ pt (mark i j) by unfold pt; positivity).trans hb
  have hcut : (cut j:ℝ)/10 ≤ (((j:ℝ)+1)/40)/2 := by
    have hv : 8*(cut j:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast (show 8*cut j ≤ j+1 by unfold cut;omega)
    linarith only [hv]
  exact (table_upper_cut hp hA hQ hv₀ hR₀ (show cut j ≤ 42 by unfold cut;omega)
    hcut hS₀ hd (Six.split_d hu)).trans
    (combined_all hRS hS hr hs le_rfl ha hb hv h7 h8)

theorem upper_debit_range (hp : p.σ=5) (hi : i ≤ 73) (hu : j ≤ 166)
    (hx : settled i j (first i j) (second i j) (dCode j) (mark i j) u) :
    testDebit p ((i:ℝ)+40) j ≤ (u:ℝ)/1000000 := by
  have hm := effort_fast (i:=i+40) (j:=j) hp tails_verified (by omega) (by omega)
  rw [Nat.cast_add,Nat.cast_ofNat] at hm
  rw [testDebit]
  refine le_trans (add_le_add ?_ (observation_upper hp hi hu)) (settled_real hx)
  rw [le_div_iff₀ tableBase_pos,mul_comm]
  exact hm

end Wits.Gaussian.V14.Geo.Opening.FrontObs.RangePrice

end
end

-- V14DropCharge 619562b10224b9a94598127ce643296503ef64b4b8fdc4e957fa692adf5b8af8
section

/-! A safe reduction for the central 240 observation cells.
    A failed test in obsCap puts a useful upper bound on the
    harmonic term. No lower enclosure for the rounded B is needed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.Drop
open Parameters Local Local.Low TableBound Real Trace Packet Central
open OuterTrial.Calc Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {A Q y R S d v u z M N : ℝ} {P Z r s a b : ℕ}

theorem ordinary (hq : Q ∈ Icc (0:ℝ) 4.2) (hv : 0 ≤ v)
    (he : envelope p A Q y ≤ U R S d y) :
    obsCap p A Q v y ≤ charge R S d v y := by
  have hp' := envelope_pos p A y hq
  have hb : 0 < B v y := OuterTrial.positive_bell _
  have hh := lower_harm hp' hb.le he
  unfold charge obsCap
  dsimp only
  split
  · exact mul_le_mul (pow_le_pow_left₀ hv (by linarith) 2) hh
      (sum_harm hp' hb.le).1 (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

/-- With the failed obsCap test, the harmonic term is at most 4u/(7v).
    The comparison uses an upper bound N for z, never a lower bound. -/
theorem failed (hu : 0 ≤ u) (hz : 0 < z) (hu' : u ≤ M) (hz' : z ≤ N)
    (hv : 5 ≤ v) (hy : 3.5 ≤ y) (h : v*z/(u+z) < max (2/y) 0.5)
    (hc : 0.7*(M+N) ≤ v*N) :
    (v+0.176)^2 * harm u z ≤ v^2 * harm M N := by
  have hv0 : 0 < v := by linarith only [hv]
  have hm := hu.trans hu'
  have hn := hz.trans_le hz'
  have hsum := add_pos_of_nonneg_of_pos hm hn
  have hsmall : v*z/(u+z) ≤ 4/7 := by
    apply h.le.trans
    refine max_le ((div_le_iff₀ (by linarith only [hy] : 0 < y)).mpr ?_) (by norm_num)
    linarith only [hy]
  have hleft : v*harm u z ≤ (4/7)*u := by
    rw [show v*harm u z = v*z/(u+z)*u by unfold harm; ring]
    exact mul_le_mul_of_nonneg_right hsmall hu
  have hright : 0.7*u ≤ v*harm M N := by
    refine (mul_le_mul_of_nonneg_left hu' (by norm_num : (0:ℝ) ≤ 0.7)).trans ?_
    rw [harm,←mul_div_assoc,le_div_iff₀ hsum]
    linarith only [mul_le_mul_of_nonneg_right hc hm]
  have hcoef : (v+0.176)^2*(4/7) ≤ v^2*0.7 := by
    nlinarith only [hv,sq_nonneg (v-5)]
  apply le_of_mul_le_mul_left _ hv0
  linarith only [mul_le_mul_of_nonneg_left hleft (sq_nonneg (v+0.176)),
    mul_le_mul_of_nonneg_right hcoef hu,mul_le_mul_of_nonneg_left hright (sq_nonneg v)]

theorem reduced (hq : Q ∈ Icc (0:ℝ) 4.2)
    (he : envelope p A Q y ≤ M) (hz : B v y ≤ N)
    (hv : 5 ≤ v) (hy : 3.5 ≤ y) (hc : 0.7*(M+N) ≤ v*N) :
    obsCap p A Q v y ≤ v^2 * harm M N := by
  have hu := envelope_pos p A y hq
  have hB : 0 < B v y := OuterTrial.positive_bell _
  change (if max (2/y) 0.5 ≤ v*B v y/(envelope p A Q y+B v y) then
    v^2*harm (envelope p A Q y) (B v y)
    else (v+0.176)^2*harm (envelope p A Q y) (B v y)) ≤ _
  split
  · exact mul_le_mul_of_nonneg_left (Charge.harmonic_mono hu.le hB.le he hz) (sq_nonneg _)
  next hh => exact failed hu.le hB he hz hv hy (lt_of_not_ge hh) hc

theorem threshold (hb : pt b ≤ v) (hk : 700*(P+Z) ≤ b*Z) :
    0.7*(readD P + readD Z) ≤ v*readD Z := by
  have hd := dpos
  have hu : (700:ℝ)*(P+Z:ℝ) ≤ (b:ℝ)*Z := by exact_mod_cast hk
  have ht := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) Z)
  simp only [readD,←add_div,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hd.le
  unfold pt at ht
  linarith only [ht,hu]

def price (b P Z : Nat) : Nat :=
  let w := if 700*(P+Z) ≤ b*Z then b+1 else b+177
  w*w*P*Z/(P+Z)+1

theorem price_upper (hq : Q ∈ Icc (0:ℝ) 4.2) (hy : 3.5 ≤ y)
    (he : envelope p A Q y ≤ readD P) (hz : B v y ≤ readD Z)
    (hb : pt b ≤ v) (hv : v + 0.176 ≤ pt (b+177)) (h7 : 5000 ≤ b) :
    0.005 * obsCap p A Q v y ≤ (price b P Z:ℝ)/(200000000*(denom:ℝ)) := by
  have hv₀ : 5 ≤ v := by
    have h : (5000:ℝ) ≤ b := by exact_mod_cast h7
    unfold pt at hb
    linarith only [h,hb]
  have hu := envelope_pos p A y hq
  have hB : 0 < B v y := OuterTrial.positive_bell _
  by_cases hk : 700*(P+Z) ≤ b*Z
  · have hw : v ≤ pt ((b-176)+177) := by
      rw [show b-176+177 = b+1 by omega]
      simp only [pt,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at hv ⊢
      linarith only [hv]
    have hp : price b P Z = midPrice (b-176) P Z := by
      simp only [price,if_pos hk,midPrice,show b-176+177=b+1 by omega]
    rw [hp]
    exact (mul_le_mul_of_nonneg_left (reduced hq he hz hv₀ hy (threshold hb hk))
      (by norm_num : (0:ℝ) ≤ 0.005)).trans
      (mid_price (hu.le.trans he) (hB.trans_le hz) le_rfl le_rfl (by linarith only [hv₀]) hw)
  have hp : price b P Z = midPrice b P Z := by simp only [price,if_neg hk,midPrice]
  rw [hp]
  have ht : obsCap p A Q v y ≤ (v+0.176)^2*harm (envelope p A Q y) (B v y) := by
    unfold obsCap
    dsimp only
    split
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [hv₀])
        (by linarith : v ≤ v+0.176) 2) (sum_harm hu hB.le).1
    exact le_rfl
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 0.005)).trans
    (mid_price hu.le hB he hz (by linarith only [hv₀]) hv)

end Wits.Gaussian.V14.Geo.Opening.FrontObs.Drop

end
end

-- V14DropWideCharge 02a6044ce04bfdc12f95a6798ac3a32be92e8cc3b79024a85adcb369a59307ec
section

/-! A safe reduction for the central 460 observation cells.
    A failed test in obsCap puts a useful upper bound on the
    harmonic term. No lower enclosure for the rounded B is needed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.Wide
open Parameters Local Local.Low TableBound Real Trace Packet Central
open OuterTrial.Calc Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {A Q y R S d v u z M N : ℝ} {P Z k t b : ℕ}

/-- Integer cutoff in thousandths for a cell of the observation grid. -/
def cutN (k : ℕ) := if 4000 ≤ k then 530 else if 3500 ≤ k then 605 else 685

theorem factor_bound (hk : 3100 ≤ k) (hv : 6.5 ≤ v) :
    (v+0.176)^2 * max (2/pt k) 0.5 ≤ v^2*((cutN k:ℝ)/1000) := by
  unfold cutN
  split
  next h =>
    have hx : (4000:ℝ) ≤ k := by exact_mod_cast h
    have hy : 4 ≤ pt k := by unfold pt; linarith only [hx]
    have ht : max (2/pt k) 0.5 ≤ 1/2 := by
      refine max_le ((div_le_iff₀ (by linarith only [hy] : 0 < pt k)).mpr ?_) (by norm_num)
      linarith only [hy]
    apply (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans
    rw [Nat.cast_ofNat]
    nlinarith only [hv,sq_nonneg (v-6.5)]
  next _ =>
    split
    next h =>
      have hx : (3500:ℝ) ≤ k := by exact_mod_cast h
      have hy : 3.5 ≤ pt k := by unfold pt; linarith only [hx]
      have ht : max (2/pt k) 0.5 ≤ 4/7 := by
        refine max_le ((div_le_iff₀ (by linarith only [hy] : 0 < pt k)).mpr ?_) (by norm_num)
        linarith only [hy]
      apply (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans
      rw [Nat.cast_ofNat]
      nlinarith only [hv,sq_nonneg (v-6.5)]
    next _ =>
      have hx : (3100:ℝ) ≤ k := by exact_mod_cast hk
      have hy : 3.1 ≤ pt k := by unfold pt; linarith only [hx]
      have ht : max (2/pt k) 0.5 ≤ 20/31 := by
        refine max_le ((div_le_iff₀ (by linarith only [hy] : 0 < pt k)).mpr ?_) (by norm_num)
        linarith only [hy]
      apply (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans
      rw [Nat.cast_ofNat]
      nlinarith only [hv,sq_nonneg (v-6.5)]

theorem failed (hu : 0 ≤ u) (hz : 0 < z) (hu' : u ≤ M) (hz' : z ≤ N)
    (hv : 6.5 ≤ v) (h : v*z/(u+z) < max (2/y) 0.5)
    (hc : ((t:ℝ)/1000)*(M+N) ≤ v*N)
    (hcoef : (v+0.176)^2 * max (2/y) 0.5 ≤ v^2*((t:ℝ)/1000)) :
    (v+0.176)^2 * harm u z ≤ v^2 * harm M N := by
  have hv0 : 0 < v := by linarith only [hv]
  have hm := hu.trans hu'
  have hn := hz.trans_le hz'
  have hsum := add_pos_of_nonneg_of_pos hm hn
  have hleft : v*harm u z ≤ max (2/y) 0.5*u := by
    rw [show v*harm u z = v*z/(u+z)*u by unfold harm; ring]
    exact mul_le_mul_of_nonneg_right h.le hu
  have hright : ((t:ℝ)/1000)*u ≤ v*harm M N := by
    refine (mul_le_mul_of_nonneg_left hu' (by positivity : (0:ℝ) ≤ (t:ℝ)/1000)).trans ?_
    rw [harm,←mul_div_assoc,le_div_iff₀ hsum]
    linarith only [mul_le_mul_of_nonneg_right hc hm]
  apply le_of_mul_le_mul_left _ hv0
  linarith only [mul_le_mul_of_nonneg_left hleft (sq_nonneg (v+0.176)),
    mul_le_mul_of_nonneg_right hcoef hu,mul_le_mul_of_nonneg_left hright (sq_nonneg v)]

theorem reduced (hq : Q ∈ Icc (0:ℝ) 4.2)
    (he : envelope p A Q y ≤ M) (hz : B v y ≤ N)
    (hv : 6.5 ≤ v) (hc : ((t:ℝ)/1000)*(M+N) ≤ v*N)
    (hcoef : (v+0.176)^2 * max (2/y) 0.5 ≤ v^2*((t:ℝ)/1000)) :
    obsCap p A Q v y ≤ v^2 * harm M N := by
  have hu := envelope_pos p A y hq
  have hB : 0 < B v y := OuterTrial.positive_bell _
  change (if max (2/y) 0.5 ≤ v*B v y/(envelope p A Q y+B v y) then
    v^2*harm (envelope p A Q y) (B v y)
    else (v+0.176)^2*harm (envelope p A Q y) (B v y)) ≤ _
  split
  · exact mul_le_mul_of_nonneg_left (Charge.harmonic_mono hu.le hB.le he hz) (sq_nonneg _)
  next hh => exact failed hu.le hB he hz hv (lt_of_not_ge hh) hc hcoef

theorem threshold (hb : pt b ≤ v) (hk : t*(P+Z) ≤ b*Z) :
    ((t:ℝ)/1000)*(readD P + readD Z) ≤ v*readD Z := by
  have hd := dpos
  have hu : (t:ℝ)*(P+Z:ℝ) ≤ (b:ℝ)*Z := by exact_mod_cast hk
  have ht := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) Z)
  simp only [readD,←add_div,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hd.le
  unfold pt at ht
  linarith only [ht,hu]

def price (k b P Z : Nat) : Nat :=
  let w := if cutN k*(P+Z) ≤ b*Z then b+1 else b+177
  w*w*P*Z/(P+Z)+1

theorem price_upper (hq : Q ∈ Icc (0:ℝ) 4.2) (hy : y = pt k) (hk₀ : 3100 ≤ k)
    (he : envelope p A Q y ≤ readD P) (hz : B v y ≤ readD Z)
    (hb : pt b ≤ v) (hv : v + 0.176 ≤ pt (b+177)) (h7 : 6500 ≤ b) :
    0.005 * obsCap p A Q v y ≤ (price k b P Z:ℝ)/(200000000*(denom:ℝ)) := by
  have hv₀ : 6.5 ≤ v := by
    have h : (6500:ℝ) ≤ b := by exact_mod_cast h7
    unfold pt at hb
    linarith only [h,hb]
  have hu := envelope_pos p A y hq
  have hB : 0 < B v y := OuterTrial.positive_bell _
  by_cases hk : cutN k*(P+Z) ≤ b*Z
  · have hw : v ≤ pt ((b-176)+177) := by
      rw [show b-176+177 = b+1 by omega]
      simp only [pt,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at hv ⊢
      linarith only [hv]
    have hp : price k b P Z = midPrice (b-176) P Z := by
      simp only [price,if_pos hk,midPrice,show b-176+177=b+1 by omega]
    rw [hp]
    exact (mul_le_mul_of_nonneg_left (reduced hq he hz hv₀ (threshold hb hk)
      (by rw [hy]; exact factor_bound hk₀ hv₀))
      (by norm_num : (0:ℝ) ≤ 0.005)).trans
      (mid_price (hu.le.trans he) (hB.trans_le hz) le_rfl le_rfl (by linarith only [hv₀]) hw)
  have hp : price k b P Z = midPrice b P Z := by simp only [price,if_neg hk,midPrice]
  rw [hp]
  have ht : obsCap p A Q v y ≤ (v+0.176)^2*harm (envelope p A Q y) (B v y) := by
    unfold obsCap
    dsimp only
    split
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [hv₀])
        (by linarith : v ≤ v+0.176) 2) (sum_harm hu hB.le).1
    exact le_rfl
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 0.005)).trans
    (mid_price hu.le hB he hz (by linarith only [hv₀]) hv)

end Wits.Gaussian.V14.Geo.Opening.FrontObs.Wide

end
end

-- V14DropWideEnds 137dd3a376ce1588cf0c4a85f0c719872ace9297b521102b2dcbc60fc1abc104
section

noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.Wide
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc FrontTail
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option Elab.async false

def endsCost (r s a b : ℕ) :=
  g (b+177)*g (b+177)*(capCost (b-3100) + frac r 1000000*capCost 5400 +
    frac s 1000000*capCost (5400-a)) + debitCost (b-1500) + debitCost (14000-(b+1))

/-- Cap the two tails and both omitted observation intervals at outward-rounded
    grid points, including the entire width of the v cell in the upper debit. -/
theorem endsCost_all {R S d v : ℝ} {r s a b : ℕ}
    (hRS : S ≤ R) (hS : 1 ≤ S)
    (hr : R-S ≤ (r:ℝ)/1000000) (hs : S-1 ≤ (s:ℝ)/1000000)
    (hd : d ≤ pt a) (ha : pt a ≤ 1) (hb : pt b ≤ v)
    (hv : v + 0.176 ≤ pt (b+177)) (h7 : 5000 ≤ b) (h8 : b ≤ 8000) :
    (v+0.176)^2*(FrontTail.cap (v-3.1) + (R-S)*FrontTail.cap 5.4 + (S-1)*FrontTail.cap (5.4-d)) +
      debit (v-1.5) + debit (14-v) ≤ (endsCost r s a b).val := by
  have ha' : a ≤ 1000 := by
    have h : (a:ℝ) ≤ 1000 := by unfold pt at ha; linarith only [ha]
    exact_mod_cast h
  have hv' : 5 ≤ v := by
    have h : (5000:ℝ) ≤ b := by exact_mod_cast h7
    unfold pt at hb
    linarith only [h,hb]
  have hm : pt (b+177) = pt (b+1)+0.176 := by
    simp only [pt,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring
  have p1 : 3100 < b := lt_of_lt_of_le (by decide) h7
  have p2 : a < 5400 := lt_of_le_of_lt ha' (by decide)
  have p3 : 1500 < b := lt_of_lt_of_le (by decide) h7
  have p4 : (b+1) < 14000 := lt_of_le_of_lt (Nat.add_le_add_right h8 1) (by decide)
  have hc₀ := capCost_val (Nat.sub_pos_of_lt p1)
    (show pt (b-3100) ≤ v-3.1 by
      rw [delta_val p1.le, show pt 3100=3.1 by norm_num [pt]]
      exact sub_le_sub_right hb _)
  have hc₁ := capCost_val (show 0 < (5400:ℕ) by decide)
    (show pt 5400 ≤ 5.4 by norm_num [pt])
  have hc₂ := capCost_val (Nat.sub_pos_of_lt p2)
    (show pt (5400-a) ≤ 5.4-d by
      rw [delta_val p2.le,show pt 5400=5.4 by norm_num [pt]]
      exact sub_le_sub_left hd _)
  have hd₀ := debitCost_val (Nat.sub_pos_of_lt p3)
    (show pt (b-1500) ≤ v-1.5 by
      rw [delta_val p3.le,show pt 1500=1.5 by norm_num [pt]]
      exact sub_le_sub_right hb _)
  have hd₁ := debitCost_val (Nat.sub_pos_of_lt p4)
    (show pt (14000-(b+1)) ≤ 14-v by
      rw [delta_val p4.le,show pt 14000=14 by norm_num [pt]]
      linarith only [hm,hv])
  have cp (x : ℝ) (hx : 0 < x) : 0 ≤ FrontTail.cap x := by
    unfold FrontTail.cap
    exact mul_nonneg (by positivity) (positive_bell _).le
  have hp₀ := cp (v-3.1) (by linarith only [hv'])
  have hp₁ := cp 5.4 (by norm_num)
  have hp₂ := cp (5.4-d) (by linarith only [hd,ha])
  have hS₀ := add_le_add (add_le_add hc₀ (mul_le_mul hr hc₁ hp₁ (div_nonneg (Nat.cast_nonneg _) (by norm_num))))
    (mul_le_mul hs hc₂ hp₂ (div_nonneg (Nat.cast_nonneg _) (by norm_num)))
  have hS₁ := add_nonneg (add_nonneg hp₀ (mul_nonneg (sub_nonneg.mpr hRS) hp₁))
    (mul_nonneg (sub_nonneg.mpr hS) hp₂)
  have hS₂ := pow_le_pow_left₀ (by linarith only [hv']) hv 2
  have hS₃ := mul_le_mul hS₂ hS₀ hS₁ (sq_nonneg _)
  have hval (x : ℕ) : (frac x 1000000).val = (x:ℝ)/1000000 := by
    rw [val_frac x (by decide),Nat.cast_ofNat]
  simp only [endsCost,val_plus,val_times,hval,
    show (g (b+177)).val = pt (b+177) from val_g _,←sq]
  exact add_le_add (add_le_add hS₃ hd₀) hd₁

variable {R S d v : ℝ}

def clipped (R S d v : ℝ) :=
  (∑ i ∈ Finset.range 460, 0.005*charge R S d v (obs (320+i))) +
    (v+0.176)^2*(FrontTail.cap (v-3.1) + (R-S)*FrontTail.cap 5.4 + (S-1)*FrontTail.cap (5.4-d)) +
    debit (v-1.5) + debit (14-v)

theorem clip_obs (hr : S ≤ R) (hs : 1 ≤ S) (hd : d ≤ 1) (hv : 4.5 ≤ v) :
    table R S d v ≤ clipped R S d v := by
  have hl : obs 320 = 3.1 := by norm_num [obs]
  have hu : obs 780 = 5.4 := by norm_num [obs]
  have he := FrontTail.window hr hs (show 320 ≤ 780 by decide) (by decide)
    (show 1 ≤ v-obs 320 by linarith only [hl,hv])
    (show 1 ≤ obs 780-d by linarith only [hu,hd])
  rw [hl,hu] at he
  exact he

end Wits.Gaussian.V14.Geo.Opening.FrontObs.Wide

end
end

-- V14SharpWeighted 8f0ecf68b55e0ea3706cc2bdf0afbe4eaeb6038ab628b2eab265e7abcee0ba8b
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.Weighted
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc
set_option maxHeartbeats 8000000
set_option maxRecDepth 22000
set_option Elab.async false

def span (j n : ℕ) := q40 j (n+1)-q40 j n
def weightSum (i j : ℕ) :=
  serial (fun n => span j n * qUpper40 (s40 (i+40) j n)) 42
def mixed (i j : ℕ) :=
  weightSum i j * 1000000 / (qLower40 (r40 (i+40) j)*(j+1)) + 1
def first (i j : ℕ) := rawR i j - mixed i j
def second (i j : ℕ) := mixed i j - 1000000
def splitS (i j : ℕ) : ℝ := 1 + (second i j:ℝ)/1000000
def splitR (i j : ℕ) : ℝ := splitS i j + (first i j:ℝ)/1000000

theorem split_bounds (i j : ℕ) :
    splitS i j ≤ splitR i j ∧ 1 ≤ splitS i j ∧
    splitR i j - splitS i j ≤ (first i j:ℝ)/1000000 ∧
    splitS i j - 1 ≤ (second i j:ℝ)/1000000 := by
  unfold splitR splitS
  refine ⟨le_add_of_nonneg_right (by positivity),le_add_of_nonneg_right (by positivity),?_,?_⟩
  · rw [add_sub_cancel_left]
  rw [add_sub_cancel_left]

end Wits.Gaussian.V14.Geo.Opening.FrontObs.Weighted

end
end

-- V14DropWideDigits 9490b9bc23bae37ef90c439f048dca9cf55387e49e298dbe6fb13dfb72c46254
section

namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.Wide
open OuterTrial.Calc
set_option maxHeartbeats 7000000
set_option maxRecDepth 65000
set_option Elab.async false

/-- 4,300 density values for integer locations 1100 through 5399.
    V14DropWideCache checks the full word against the exact db function. -/
def packed : Nat := 0x3c59271ff57b9150a7090cc8000003cacc7d632a456e27c260c29000003d00d87028fb26d1ce53c4ac000003d55597dd1e07a2c7b020d82000003daa4b8fd7fe9529bbbd970c000003dffaf37981916a28cdfacf4000003e55850721dd6c841ac17595000003eabcd9138b42e2725d07ed2000003f02896954935d78297dbb21000003f59b923a2d18fdcee4f41bd000003fb15d5506f9ffc50c611ae400000400976931ba187d3c15a59850000040620574333c88925b4a44d80000040bb0a8f58f5b99b5905c992000004114867c5185e72f4078776800000416e79d39c0c9d250bee295c0000041c8e52e72e9c028f0a3cf8c000004223c926cc98163d22eefda600000427f26575c88bf711f0564a90000042dafd5b93ff9fc4e0dfd9c30000043374ecfa2f0bb2e59e000760000043941b5078de84b857c540be0000043f1637bc5b921b2f61d49c800000444f27effabea1ee99b6bd0c0000044ad694c4b5c2dfb5cb22e1100000450c2830ae102c67b99ed90200000456b653ddd4d5efa2c9dcd540000045cb2115585ef8e26ad03d6500000462b5c59644daedfba5cc44400000468c17ad0cc5c25ae01bfaf40000046ed53b424fe0873037f823b00000474f1113489fedfdd587cccb0000047b1506fdcb0797c349d3d3f0000048141270107a4c0574e0d3e800000487757bade78a22c63087c5c0000048db20f80d4355e2071b089400000493f6ed0307be25b1c6127b20000049a441eca9bb6afe24a31ccd000004a099af7a981c660ee4f5fd8000004a6f7a9c30258e5d576d38d5000004ad5e1860ec536460a48234e000004b3cd061e8392844e48dae90000004ba447dd3206eaedae28ad91000004c0c48a635555010ba79cb7f000004c74d36c0fe1adda04a7842e000004cdde8deb4f6234a4e9f324d000004d4789aeee60e918c205e3c6000004db1b68e5d6cb00c8ac3524f000004e1c702f7bda0ddedc0398b0000004e87b7459cd9f9b6ca85fc6d000004ef38c84ee09595161d041f3000004f5ff0a2786d9fe95567f9d9000004fcce45421727ff2ab855e5700000503a6850abe8b0bfbbcf14210000050a87d4fb905c925da93a1ac0000051172409c965303907a4ea140000051865d383e0a2536f774ab580000051f629955962dfbacd56328200000526689dc404cc953dedb4d170000052d77ec8fb19d19ada1fdd4a00000534909187696dde1ab81b9760000053bb29888513559b82ba689a00000542de0d7df69cc9b5b95282b0000054a12fc62609cc48738f9e670000055151713e202bce91b95954e0000055899782860ff0255bb9ce980000055feb1d46fa5cde3e64f066d00000567466cce80024a4e0160a7c0000056eab73025319e7f0c57a72a000005761a3c34b345be4f5b4f68d0000057d92d4c6cfbb558b73da18400000585154928d87253614f33c7e0000058ca1a5da0f65abb9f4b256e0000059437f768d9e777caa7dc2dd0000059bd84a72d207866f0835a70000005a382aba4d80cb87c384531a000005ab3727bb24013bdc63d04fe000005b2f5cb815751b853064e6da000005babea3d28e7f80db68e928e000005c291bd9972e5dca3f31a3e3000005ca6f25d04c927aba1a2542e000005d256e9811431238bfa49cdc000005da4915c5850abb75f0a7f7b000005e245b7c72f17a9a3e675b0a000005ea4cdcbf8925b69f655293d000005f25e91f8031175f501531ef000005fa7ae4ca18134e6d27bef8100000602a1e29f61203465f18de640000060ad398f1a75e29ed36694340000061310154af6ac984bc86ba8a0000061b576545b04096c47a0bfda00000623a9968c9d55325b569a29f0000062c06b6db01efca8b4a80ddf000006346ed3fcafb896e25b1f8c40000063ce1fbce18e7698e7e9604600000645603c3c6344c2f72246ef90000064de9a3457b3f4a917b32a91000006567e3ef82715c12fd5a67760000065f1e1d741a15811e421159900000667c94cea07eda0713336fcf000006707fdb9bb816c9fce66c96a0000067941d7dc194fe17ec11dc52000006820f500f552f87942f8aa530000068ae852aae3ca922cff91c0300000693ccee359f6f8e39af6b6dd0000069cbd3147d8775f68b38a9ee000006a5b92a8b692b12d85070f71000006aec0e8bbc9bef9b54d20904000006b7d47aa6246320d179120dd000006c0f3ef2969693a4fc529818000006ca1f553663800e968220cf2000006d356bbcfcc0489cb384b004000006dc9a320a5f687b2e7c74416000006e5e9c70cf1af1bc1240701f000006ef458a1082ff71af4787522000006f8ad8a60544ca6109df0a0c0000070221d759fc1462a0e5992600000070ba2806d7b334d2647f0837000007152f951d51cfb64eecd15fc0000071ec924fe945a91e24830504000007286f3fb900a6ce3611bfa750000073221f507131720ea49b117d0000073be154b61be25f03301ce4300000745ad6ea6546e768ba5c57020000074f8652caf4c21ffe0d0277a000007596c112a490d5dc5708dca7000007635eb9ddc748e03c73d53d70000076d5e5d1224ec64a35d49994000007776b0b076cbc259a67012f80000078184d41114ad73c16ce192b0000078babc89613e28d320978b2300000795dff910f8bdca9d3bb71d5000007a021760fff0c38e9c7ea235000007aa7050352647b644adab588000007b4cc983647f0a9a943047ec000007bf365edd2dff6bfacacb630000007c9adb507a96d79ddb143457000007d432aba7a8d68592fe65e79000007dec553c34f31802d00e2bab000007e965be750aa1b188b7e9075000007f413fcebab5ff68c14450f2000007fed0206a7abc3d3dcb3247e000008099a3a4952375660269eb4200000814725bf4b2b5344cff6fff20000081f5896eddbc7aee5debcc400000082a4cfccae311e48022da6da000008354f9f36cbc44fc9f4b241b00000840608ff19e31aab9d8f89960000084b7fe0d07f7cb6afb7c187600000856ada3bdc95f0203537a9de00000861e9eab92208c351569fb730000086d34c7d79419e2ed5d92e70000008788e4d43a6b44af4afdf84000000883f68d3d75a79692b9eab050000088f6d9a1ac9b6391dc5aadd90000089af3864730f435c7ee7fde8000008a6886444173f80b5d9ba8b1000008b22c46a8ded222625acb760000008bddf4022f8ee364bd784281000008c9a16375fea3ddfdfe4cb51000008d572c37bc9b141a02dc314b000008e15373248d7cb746cae3893000008ed438576f0292a5bb0ac55f000008f9430d9023c4dc87e230efa00000905521ea3ff92999eb6474dd0000091170cbfd196d7820d2740150000091d9f28fcdf474003797af8c00000929dd491bb0c1917ef10bb49000009362b3fe8f8e1e5bd11705a10000094289210b47e0835771f511b0000094ef700406d1280ab14fa3ac0000095b74f15d90eeee1df7578d30000096803084f4f2f428977e071e00000974a15919d10b24132d95c0a000009814ff7d8e78fa7d4754e8470000098e0ef8c0261222c7c2840a00000099ade701afcbea6899266ce3000009a7be724cd3424491c489a72000009b4af13d1239132a1114b992000009c1b0693b94c8eb355bb9a0f000009cec28738162e64eeb2fea4f000009dbe5828afa487be5fe98a15000009e91970111216a80d88897f0000009f65e64bfc8641bcae18fab500000a03b475a53d376610f5369f600000a111bb7e8615eb3588e3e5f100000a1e9440c91218c8ed078511300000a2c1e25a034dad61a724747300000a39b97bdfd33336e2184526700000a4766591336c943f1ef22d9900000a5524d2df057a4bb35241f3300000a62f4ff015d93d05d295cce300000a70d6f351f22b270d84696e600000a7ecac5c227929406a8b4fcf00000a8cd08c5d2fec00438fe072600000a9ae85d4827d964afef5b9ea00000aa9124ec2334b0768064770e00000ab74e77249a6ba77ca84fd0400000ac59cece2e6aab3d04613d5000000ad3fdc68affe4a9ba0f289fd00000ae2711ac549a9b834b6ad5ba00000af0f70054c0a2c476e1ccaca00000aff8f8e171814ecebd778b4e00000b0e3adb04d783a79baa2aba500000b1cf8fe317871992ac7863b900000b2bca0ecb844041b19e7780d00000b3aae241cb22e9cc5e2c757e00000b49a5558a0576d227dd3285300000b58afba93eb8b149f30e3e7800000b67cd6ad65a71ccab8ac7a6200000b76fe7e08ef412cc6cc9032300000b86430bff0cba4d0f747f33c00000b959b2ca7fa03ec4b442075700000ba506f80f0184f44b7b2464b00000bb486865b8fdedfd5607c39d00000bc419efd15308204b4ac830900000bd3c14cd05986a16be214fbe00000be37cb5d531ca8996efe655300000bf34c437909a95520bf9a5f700000c03300e71cdf96b56d060d2b00000c13282f924a4e4bf26b572d900000c2334bfca48d573cf93ddc0000000c3355d826b25417d8bdf7f6200000c438b91d1ae45d531be861e900000c53d60612c31c75c6837202a00000c64354e4ef6a0e87c4e7df1300000c74a98408ee758c5e6c610e300000c8532c0e110b9ee39b33405900000c95d11e95a4d0183476f98ef00000ca684b702f443930b19514f900000cb74da4236bd238b3e21ba8b00000cc82c000fbc96f8476a229cc00000cd91fe4fefd56ab258eac79700000cea296d46cbef1b69a55451d00000cfb48b35b6ee85bdb7a9370f00000d0c7dd1cff72891a58b2a6e700000d1dc8e35661ca5033e10a82000000d2f2a02bfba15a7ba07902ba00000d40a14afc3b9c06f9a8da91400000d522ed71b747710fe96cfbdc00000d63d2c24c67aa87a045fadc800000d758d27ddafa96bb416f442f00000d875e233da0fe73f7346734b00000d9945cffa6d17fbd248289f400000dab4449c245378b34d924c5000000dbd59ac637d8518e1c645df400000dcf8613ccb04628a207dc04d00000de1c99c0ce138e6eea98c12900000df4246153a11363beca66d8800000e06967ff131270e425f8b00e00000e19201456a728936e77a98bc00000e2bc13b16111c415bd2edec300000e3e7a10e299671194cb3b82700000e514ab290ab047c8bc4681a800000e64333d1615e1388fab2797200000e7733cd8a335b06b06bc629c00000e8a4c81260ae5b021bf9a27600000e9d7d754476d556c7395128f00000eb0c6c762494e3bb114efa3000000ec428951e715a1e6e00883d600000ed7a2fc3a20235832d66c39500000eeb361a98ee55d5f618dc70700000efee20e4101a614b9ea2a7aa00000f12a6f55b327e435c3abb58900000f2684ee3331d1ad61f89253600000f3a7c1737af16924f31ebfe400000f4e8c8efa7e668d3b56172ba00000f62b67430bec5b06e0d1e5bf00000f76f9e5b3009078ee800ac7f00000f8b57027d6c10be0c6097bce00000f9fcde9afe839c10788169e400000fb45eba8e418b8118a21bd7800000fc9099480511d783b084fa4600000fddce971223d0e535b97ee9f00000ff2ade1f421aac77f2ec9a8500001007a794fb3555b1b5be999ff0000101cbbd020f3cb97843dec67200001031eab383c427bbe8a57a4de00001047345f6707a0e4f0a965dfb0000105c98f43341abfa1e6f6edd500001072189276404732c5e12df9700001087b35ae3446df9d17da0f980000109d696e532ab5ac7c075e856000010b33aedc4941359aafb29249000010c927fa5c0ecaa7b45d4cc3b000010df30b5643f860679234dcbb000010f555404e0a9853dc4af46df0000110b95bcb0bd6818bd8fb375e00001121f24c4a380484bda3dd22d000011386b10ff16e44f30dc0df730000114f002cdadccea3c458b8a5100001165b1c2101cee4178ebd473f0000117c7ff2f8a50ef2b63f66fbb000011936ae215a80585581cfcb58000011aa72b20fe84269b7262ea2c000011c19785b7e28f1fcdd316519000011d8d98005f8f699ba251296b000011f038c41a9dd8bafc2a8a1cc00001207b5753e7f291bf133746d70000121f4fb6e2b1d9392b6e679ad0000123707aca0dd6e366592bc5e00000124edd7a3b67c25cf23e214e900001266d1439da0f27da6c2a2b550000127ee32cdbef775e614de1b8200001297135a33fc6b5b6a92e4f9a000012af61f00cdffc651375ace0f000012c7cf12f74e0a820fa28a46a000012e05ae7adc2f2ff2e7b23e98000012f9059314b08875345832c1c00001311cf3a3aab37cdb6c938ead0000132ab80258975a6fff3af918e00001343c010d1d6b5bf184226cc40000135ce78b347628124ab1c9a6b000013762e97395b835170a41ba700000138f955ac473955ea5b150a53000013a91bfbe4e05e76fcb9ba5e4000013c2c2a0d52775b404e82a6a3000013dc896ffb609bd808e652317000013f6708fe9647c8f14a7369d30000141078275cfb9e4eefaba7d6a0000142aa05d400d81005b3a0a52f00001444e958a8cfeb9c05adb47020000145f5340d9f668e5c5c2af55d00001479de3d42e1f370d298d5a73000014948a757fd0d117cf15258d8000014af58115a0e9e13a149a4473000014ca4738c82487dc30a376534000014e55813ee09b7fe47cbd6425000015008acb1d53ef11f96b67cd10000151bdf86d5684ffd09580792d00001537566fc3ac5bacfe23b83d900001552efaec3b71d74a187b19360000156eab6cdf828838d8c0e247e0000158a89d34f9d0498e0a3776bc000015a68b0b7b5b303e1bf1391b1000015c2af3ef909ce7fc55ac8e19000015def6978e1fea86f9861cd7b000015fb613f2f712b1fb07cee59600001617ef600160586361044b50a00001634a1245812136a2b931a3cb0000165176b6b79fc02f8de82209d0000166e7041d44aa1d7c3a1294200000168b8df092af29831babeee0c000016a8cfee07f877dcadf73e911000016c636657a141192006e1fa1e000016e3c1825fe5c6e14e01397d4000017017170617bce6c4652f62080000171f465b5843137d4081c07e40000173d406f4f3bb7ecff88f87a10000175b5fd8832dc9d74ac4e7fea00001779a4c362de2d4cc1502b2e8000017980f5c8f43ba307331ab901000017b69fd0dbbc8e6fefa980b63000017d5564d4e4394c49c58ce369000017f432ff1fa6402d4d8514629000018133613bbba7c4f3c526a326000018325fb8c194d2ed9c81b930c00001851b01c03bec6a738086d66a00001871276b886d63299bb6190b600001890c5d589b8030985125598c000018b08b8875cf4b7066a9c2472000018d078b2ef345dcefd245ed02000018f08d83ccf03fc514b9b9f9e00001910ca2a1acb796ec3e87e3fd000019312ed51985ea4785bee0caf00001951bbb43f0ed4d3c3805bd100000197270f736bd2141830af63dc000019934ecde187d731150b2d770000019b45568563eced6c3d16ee55000019d584f6e1c399a6a976ed011000019f6ddaa0742a2bbf9f18ea5600001a185fb2806c872d33bfc083400001a3a0b413dafa67ecff51e42c00001a5be0876671eb6630a8364f900001a7ddfb6594acd0eb3102f8fc00001aa008ffac3d8912f106cb73200001ac25c952cf3965c64203655b00001ae4daa8e0f7511bc31e4b08c00001b07836d05eee00c99307714b00001b2a571411d75336bd343e2c800001b4d55d0b33ffc6076049132100001b707fd5d18601643fd7b90db00001b93d5568d10289d4db491fc700001bb756863f8adf9e09283c8d400001bdb03987c247c63f99d45e6800001bfedcc10fc9b93ca404a867500001c22e23401626b8f1ae7e2ee300001c471425920e75be1e79d3e0900001c6b72ca3d62f456d3d20021400001c8ffe56b9a7a6c0422b86b4300001cb4b6fff814939fecc63ac8c00001cd99cfb250fe92807e53749000001cfeb07da86c1983ef5ad104300001d23f1bd25a63397ad1e08c3c00001d4960ef7c24784786899c43200001d6efe4ac7752c7caf20941be00001d94ca055f8da81c6807b2e7500001dbac455d909a226fbce8013400001de0ed73056aba342ea5da4b900001e074593f3583f82e3bd00bdd00001e2dccefeedf35d1e130f8cc200001e5483be81b29837c4c50629c00001e7b6a37736bda30647dbb3e500001ea28092c9cba715ff32e3f4e00001ec9c708c8fae03cca3f4c95000001ef13dd1f3cbd9e792a02bc1300001f18e5270bfbd74c5118bfaf000001f40bd411274c5dfba499443c00001f68c659478f381efd1dd6f6000001f9100a92b54a00f0b7c3b45800001fb96c6a7dc1c9a8f2cc22efc00001fe209d73f09956af39b298950000200ad929afd7f3463182c19f200002033da9c51951e20fe59642870000205d0e69e6a91825edbed7aa50000208674cd72bf6818082f6706e000020b00e023b0b17e49efe74916000020d9da43c68af4ab6ce5bfd5500002103d9cdde4e1075d93bf0b730000212e0cdc8db885d65e62967060000215873ac22c87da93e91c4017000021830e792e5b772fdcd5d8942000021addd808473d2c03adad5ae5000021d8e0ff3c7e9f4246ffeb07a000022041932b199aab4d125a129d0000222f865882d9d5f427b94cd770000225b28ae9391abfc89a93cba80000228700730b983ce2c52e62408000022b30de457903cbd86b21d7a1000022df5141292f66ba06894aea60000230bcac877862496efc8cce9d000023387ab97f477ac0861b7f3d4000023656153c31139493c3deb231000023927ed70bb471fa18991a9d1000023bfd383687e33b67163b257a000023ed5f992f808b6eb5b6f07f60000241b2358fddbcade252469d92000024491f03b808154f83915bdb50000247752da8a1f32a5036d2f86b000024a5bf1ee826a8dfccc25e11d000024d464128e5a1c63b423501ad0000250341f78175f733e11012c120000253259100f0257655025db49100002561a99ecd9e45044a3658d620000259133e69d4b2faa164abcc61000025c0f82aa7b8b40059953d715000025f0f6ae6090a96fc56ba4a69000026212fb585c37837e0963f81000002651a3841fd4b82de68848ffb00002682525e82281860e479aaab5000026b33c894b4e8fe169d5be663000026e462496553d7eb4f078ea1400002715c3e4060c2fb0435a0137e00002747619eaf626a02006951f2e000027793bbf2fa6451b2f835daec000027ab528ba1db0cc63b4d76d9e000027dda64a6e0687217618d7a3a00002810374249802c402b7a4bb6a0000284305ba3740a8e861fe5d8990000287611f98831acad403137123000028a95c47db7e03a636a8817c1000028dce4ed1ee1fc033f4de469b00002910ac318efc17beb0d2595de00002944b25db79e0aad53f5648eb00002978f7ba741e052d972761324000029ad7c90efa84bb6ec0380617000029e2412aa5911b8a892cd823300002a1745d161a6dcc6fa41f238100002a4c8acf4084a22016dbbab9b00002a82106eafe4f67d28e776c3300002ab7d6fa6ef4f8bf3a1f9877300002aeddebd8ea7c5f1aff4d9f9f00002b242803720a32278ce00236100002b5ab317ce96d047ddd5212a300002b918046ac8a490c0a6aece2000002bc88fdc67380172ee3c39aba00002bffe225ad5f10ebd21650a4d00002c37776f817f877c8bad31ceb00002c6f50073a3004263ace941dc00002ca76c3a82739bcc4b65c737b00002cdfcc575a1010e194156b30700002d1870ac15e45c1f99b8589fb00002d515987603f868c30c1009ec00002d8a87383937d511e62e1291000002dc3fa0df70245efcaa44e03500002dfdb258464a60456b301d3aa00002e37b0672a8a55fff43de426200002e71f48afe63786dac7de4c8000002eac7f1473f6ffbd26a82aad500002ee75054953f25adba6e33dc400002f22689cc46893b7065aebd5000002f5dc83ebc2c24ed6dee2a5dc00002f996f8c9028fbe9b8e726e7600002fd55ed8ad3eecfa2a714bba0000030119675d9e93ce398c08500e0000304e16b73699b4793f9d8c1de0000308adff03e1409523a6fd88b7000030c7f274c5c99be3c479bef8e000031054e98fe358b47903befbae00003142f4b173391ef5b94feddf900003180e5130c7886ba067d49d79000031bf20130db7f12c645b640c2000031fda6071738f8f4b379451450000323c77452618692237c6acb040000327b942394ac58df29d4e094e000032bafcf91ae29ec91d7affcee000032fab21cce9f9c372478ae0640000333ab3e6241d60b6c6dad45d50000337b02acee4b26091e28f932c000033bb9ec95f2d24e993be4dfad000033fc8894083cc2e7f628135b30000343dc065dac9199fccf352bfe0000347f46982857d79705fe2cf45000034c11b84a3067b0e4b25274bc000035033f855debe70d8302ecdc600003545b2f4cd7a52f73370eec2200003588762dc7e194edb089315fe000035cb898b8571c75537155d5cc0000360eed69a0fe49be459ce844500003652a22418411d83bba3cfe7f00003696a8174c3e9e687b24fd914000036daffa001a997807ce6f2a820000371fa91b6147b4b17cf6e0ff900003764a4e6f8565117995dc26dc000037a9f360b8efa29a72047267a000037ef94e6fa7042ff8db72c4c70000383589d879dd16c6fd4e2c1ca0000387bd2945a49921f6b3086ac0000038c26f7a253e5c3efaaf9af650000390960e9cb20516e901ccda1000003950a743a397e4154ff8859f40000399842e86df8dd125930a766f000039e0343951aa7bb2f41614a3a00003a287b97de8ff593a57bf3fce00003a7119660d7156bacb58cf1b600003aba0e064064c23b9e40d4d8100003b0359db433813b0a929d581500003b4cfd484bdae1dcff1cd735900003b96f8b0fac8e2c3acc66573700003be14c795b74b1851a3e10f5600003c2bf905e4b2f65247dedd52500003c76febb7925f0c607a5af79900003cc25dff67a964f48b4021d0900003d0e17376bbeeb81d5c57c2e400003d5a2ac9adfaa50fd6fce777500003da6991cc47051552d175394100003df36297b320ca2dc0e0e6f6b00003e4087a1ec67e2f6a7a5332cb00003e8e08a3516aac86ed52d120000003edbe60432861e1720d67045900003f2a202d4fbe2369b42ad00b900003f78b787d92d1086793a85a3700003fc7ac7d6f737b5bbc69e1a6c00004016ff7824287b97b572b3a1000004066b0e27a4a510d3f291af77000040b6c12766af70f6fec8008300000410730b25077fa6c5b853f24a00004157ffef117f925bdf68ee63a000041a92f49f6cfa75ed2b8a3fdc000041fabf2fc1121dba1bb6e55f90000424cb00da50463e0a5005cf510000429f02514beaefcbc573bdba3000042f1b668d405257e5d4e8bdb700004344ccc2d101a7079500469580000439845ce4c730e5a6326a7e63000043ec21fac645114f3830e0a900000444061b835321025674cd28c000004495057707390eda1d806061f000044ea0da8221419aaf129ebf500000453f7abce3af151a4d9605a5b000045954d27229ef9cc37e531230000045eb85592e997c92242361dba0000464223c5d0ed22fccb3381fa80000469928e04cf9c4cb2c0be744a000046f0951c60a97a8e1cb50ff380000474868ee44e9f9d8098a5a33f000047a0a4caae265f50bb649f45d000047f94926ccc167053798af6f80000485256784d90134c070f9dc48000048abcd355a54c2966c348df4e00004905add49a3ab4874a03561580000495ff8cd3251fea8b92cb649a000049baae96c60bf11983082535f00004a15cfa977b7eb8bf4e84210200004a715c7de900a2efb95dd1bc900004acd558d3b69d820a005cc1ed00004b29bb5110ce7ff477a965d5800004b868e438bdf5d0259bb244c000004be3cedf50a20b7e0199efcf300004c417d9f84f07f82057ab5d9800004c9f9affd0f8f624026a81f7c00004cfe277c5fbe59ae088600fd400004d5d2391df991958d04818c1200004dbc8fbd82b874e27dafa9b5e00004e1c6c7cffa43c5df1f49d9cb00004e7cba4e91bf0496e8961e95100004edd79b0f9c8d06758b727c2c00004f3eab237e622f5ad00396dc700004fa04f25ec8fd1fcb8b674dec000050026638983e942eb8d24d6b100005064f0dc5cc7fde4952e26f2f000050c7ef929d773aa33fa4e95d50000512b62dd460e8820f479d0b470000518f4b3ecb4d1c6487e2d4fdd000051f3a93a2b7583c241a1bf521000052587d52eed47714e1a5ee284000052bdc80d28482a91a5db869850000532389ed75c8159666910569700005389c37900ed33d11c39badd8000053f075357f7ac0205ecac1a59000054579fa933e7698cac80692a0000054bf435aede702ba8383cbe020000552760d20af4ac3597ab681080000558ff89676dd79f5ab6dfbefe000055f90b30ac4b947dd114a4764000056629929b551d5f717483c980000056cca30b2bf7e3a7e23e4069300005737295f3ac6c429710af7b8d000057a22cb09d55f2bd4cf960e100000580dad8aa0d8f0249f3d3c40b00005879ac7924ad515ba7e0a9558000058e62a089ae94c9bcf74fb5700000595326c608eac5070bcdc0700000059c0a33f07e6d55f8ee55f7c500005a2ea001c579da2ef5fc2e94e00005a9d1d9d0437fbc06e0d6c9d600005b0c1ca01c3e385181d911f5200005b7b9d9afbc3eedd84fdfa08f00005beba11e27aceae7cef56345f00005c5c27babc1bf1a9382f39fc300005ccd32026d05d1058b15f653700005d3ec08786c4f0adda6117c3900005db0d3dceead65d4edd65b28d00005e236c9623a189db366bb6a4c00005e968b473ea71457faa6dbabc00005f0a3084f37cb8e5ac1a7d73300005f7e5ce49130491796fdd2cab00005ff310fc02b55aff5d0fbaf33000060684d61cf7c74a8ed4488e20000060de12ad1c0abcf3ea23bdcbb000061546175aa923231b139ddabd000061cb3a53db8a66ef7699fdff2000062429de0ae49c554281aba4b1000062ba8cb5c19f597a0cc2c08dc00006333076d546d232c55ba34e49000063ac0ea24642ef71170fa998e00006425a2f017f9ba485fb151c570000649fc4f2ec4f9909692566ad50000651a754788842dc718cf5fa8b00006595b48b54f5a4254dea9830700006611835c5dbe3808b8d6474410000668de2595352468b39da2e3370000670ad2218b1ee99f072f21de400006788535500291ecb1bd27cf4a00006806669453ad796bb27f958f5000068850c80cdc060e1d2167bca70000690445bc5deedb1d32bb7f8300000698412e99bdfe3ec05173db6200006a0474abc7f6517c6753364e300006a856ba6cbf3467b95bb1b77500006b06f87f3b99323f274f2b4cc00006b891bda554f5f64e90fdec8c00006c0bd65e02c611562d5f0ad0700006c8f28b0d99b311ba77e2d52f00006d13137a1bff89ef2df4fb4d400006d979761b95c95f90186591cb00006e1cb5104efadba6794ca370400006ea26d2f28a8dc0837a08b99c00006f28c068416292a64e8fc0b7300006fafaf6643f98738fde218fcb000070373ad48bbd71b4f7fcedf09000070bf635f2525711a5e5ccf6ac0000714829b2ce79d575e9dd87d59000071d18e7cf87e7d83f69fa662c0000725b926bc71dc8656f09486a8000072e6362e12141bd6d525abbb1000073717a73659bff59ed841973d000073fd5fec031accc2d2aaeef4100007489e748e1cdf6997c3ee346400007517113baf78e4c1092112820000075a4de76d11367d65fffd0b95000076334fad6378c3b7fe26ba01c000076c265933c1751a910c1d84730000775220dce9a0ba823945ffe2d000077e2823fb4bac962a245a4163000078738a71a0b0d7544ea54c29d000079053a296c25d056d1e5788f300007997921e91c6d243e5111fc8600007a2a930948fe660190cfe197f00007abe3da286a85375ea219ddfe00007b5292a3fdc610b0a4663595d00007be792c82033ccbf0087c94a500007c7d3eca1f5e169ee667c929500007d139765ecf820c63b0f84f0700007daa9d583bb2a1b3cb9b9784300007e42515e7ff351ff6a6679dfd00007edab436f08d085f2199ab3ae00007f73c6a087787417a406288720000800d895b028d764e6af44d0e0000080a7fd26e43d1ab43580a15db0000814322c5744c2ffee41682155000081defaf8c08e80a9f0aad7a150000827b86839da2ac750a8046d3000008318c629a7aea318a27b38ddd000083b6baaf431cc0a87b5ed2caf0000845564d99d598c1c97b45d338000084f4c56ead921879259c9d5e800008594dd353573090e4f5e3dfcd00008635acf4c1e839491e2d73266000086d73575abdd088ee3679129100008779778118fd4a9ce3512ff080000881c73e0fc76dce6434ea9e56000088c02b6017bbe16a848d3afc5000089649ec9fb459f7f1b26aa0a200008a09ceeb07580b06f8f224d4b00008aafbc906cc5f2932a72cd2dd00008b5668882db5d4e7eba741c3700008bfdd3a11e675e61e1e5238c500008ca5feaae5f98eb76f6836c6800008d4eea75ff3187925cce1470200008df897d3b942047e5c5d81f9c00008ea3079638937ca932b33e68c00008f4e3a90778ceef1983d6d85700008ffa3196475d58c22ed29f8f3000090a6ed7c50c5d8362ea9c3d90000091546f1814e47a05b604f9e9600009202b73fedffb3b7ef0235324000092b1c6cb10528a998739d6aca000093619e918ad967f63d1cc09c7000094123f6c481f9b148f60ded8a000094c3aa350f0d8972e33c9437900009575dfc683b78dc5beb6ea41900009628e0fc282d8636fceba7dc5000096dcaeb25d4b12662acf882310000979149c6638881aa83c1947d300009846b3165bcc72174e0b16516000098fceb81483e20c3a05795788000099b3f3e70d186bd6e229d760700009a6bcd28717d86dba261b7c6f00009b247827204b61daa808f4c3e00009bddf5c5a8f0c3c06ad28522d00009c9846e78043188f6a00b989500009d536c710154f3e221c23208e00009e0f67476e4d483fa88475f9300009ecc3850f13f53c6473cb81aa00009f89e0749d0342afa93be17b70000a048609a6e0f883289ca57ff80000a107b9ab4b52ee460f81ffd180000a1c7ec91070f5ccb4f29994480000a288fa365fb558a1b9b3cbab10000a34ae38700c03b2b82f5c5be70000a40da96f839322c758ad55dc80000a4d14cdd70569cc50b849462d0000a595cebf3ed7095b15e9a76660000a65b30045763ba2336cba8ede0000a721719d13aecba4a09a3e8290000a7e8947abfadba728743e1bd10000a8b0998f9a7ab466225f2268b0000a97981ced736a67b832d2f02b0000aa434e2c9dec07d8e8b79d5230000ab0dff9e0c72628886f0ad8ed0000abd9971937529a6d0073f82600000aca615952aabf2f91d4d903350000ad737c09eb19d43394070c7c40000ae41cb70769a4f9005247b09b0000af1104c2c57565269436fc6aa0000afe128fbcb2509d3d4b774e730000b0b23917773deecb0bf966f4a0000b1843612b6590b2514b47aa660000b25720eb72fde7f67be2683220000b32afaa0968daf77b9fec88a80000b3ffc4320a2effcab716aa1d80000b4d57ea0b7ba81e91386918b40000b5ac2aee8aa84546fac6acc5a0000b683ca1e70fde0b691365ee570000b75c5d345c3d59185979ce0470000b835e5354254ce6539ada89210000b91063271e8eef9f1476d7d930000b9ebd810f284363535c52b30b0000bac844fac70ce96a1f011aa0d0000bba5aaedad33ea488a4d7688f0000bc840af3bf2a48b5c8861ab070000bd636618213ba22fe9b465ebf0000be43bd6702c34ac66bd13bc080000bf2511ed9f2240dc77da8e7700000c00764ba3eb5ec44017fc842e0000c0eab6dc37cfa94169f4c32d10000c1cf0963efad200792d644e960000c2b45d62db71693c9a74fce1f0000c39ab3eb811f0017c754c497b0000c4820e11789282a9753531d100000c56a6ce96c7e40de228e5647f0000c653d1891b669ace0a10ae7600000c73e3d07589f2eeb0069a8ac00000c829b07c0d48d89e9b4eb58930000c9162d0039507feaf39f65f990000ca03b3adf46ebaa0a14b958150000caf245a06f283fbcdc94e40c90000cbe1e3f3f3cf2d82fd3abe3d00000ccd28fc5e78522e4dd25ba53a0000cdc44a34cb3e2ccdf13a0e18e0000ceb714603cc487e538193a9a40000cfaaef68f7bd375a6bc897d250000d09fdc70d6ad7153306d15d600000d195dc9ad400e18d4794316e10000d28cf10b0b10c2cb1cd6a0c990000d3851ae6b92bcfa04e0283a060000d47e5b543e9f0b341e68cc6aa0000d578b37b1fbf62901264022030000d674248405f427113db54a06f0000d770af98c0c262931ce7be6990000d86e55e446d905eb1f894c0990000d96d1892b71df24c56b3939890000da6cf8d159bbde2b09166b4220000db6df7cea13116383b788b1c10000dc7016ba2b5f1b0d8a7179f950000dd7356c4c29b1c21fff9e9d7f0000de77b9205ebf50a0dd55298020000df7d3f00263d2ebb9fc71053c0000e083e9986f308210d485ab49d0000e18bba1ec07361c19e5cd5caf0000e294b1c9d2b306d01d8badfa10000e39ed1d19185836138805b0540000e4aa1b6f1c805b7c923dbd5cf0000e5b68fdcc84fffe5c96843b090000e6c430561fd02baa69331846a0000e7d2fe17e525250043ad10a450000e8e2fa6012d5e2103b3d100000000e9f4266ddce71249cf77d10f30000eb068381b1f70cdc0fdd136df0000ec1a12dd3c5aa4f0e577ee7d40000ed2ed5c3633ae447f2d54fd5b0000ee44cd784bb3acce98445f9660000ef5bfb4159f341d2f8de7ac1e0000f0746065325ab9702b678ba7d0000f18dfe2bba9f56d210b39fc180000f2a8d5de1aeccdef97e38673c0000f3c4e8c6bf08715a8777ed5ea0000f4e2383157754ac430f09ffc40000f600c56ada991ed6c36c391e60000f72091c185e25d034083797690000f8419e84deeefbe4656a89e2f0000f963ed05b4b442d729397a39a0000fa877e9620a78169c01c30b7f0000fbac548987e7b54262109b3580000fcd270349c681f1f62c81513a0000fdf9d2ed5e1bc792773686d6b0000ff227e0b1c21f419545691cfc0001004c72e675f38d3621ae0823a00010177b2d95c91762a8928d2e9c000102a43f3f13b3d6f87cf21632a000103d2197432fa594c1b0bbe0c50001050142d6a71d58f265837508600010631bcc5b3200880d5493b1ed0001076388a1f1838ad21cd735dd300010896a7cd557b01fcbf0bc5a48000109cb1bab2c2094686dce3ceed00010b00e5a01dab68a77353a4de800010c3807122ea698b9b81b9e27b00010d708168c1291d5f4705745c400010eaa560c960eb220802acd5c100010fe58667ce31b2b27a7fc0b510001112213e5eba5f25e638f7d6010001125ffff3d2f48e12fc08c13df0001139f4bffcc58b9c79f2e24ad9000114dff97984fd89d892a368d280001162209d2103cb904ab7a78b85000117657e7be8de6bb4a4d0641bc000118aa58eaf259f134d3bc2f33c000119f09a947a17838a33c6b314700011b3844ef38b3068c169bc661d00011c815973533fc6ec11216061900011dcbd99a5c8d39d60fa12a86700011f17c6df566cbdd2ca33d51750001206522beb2f85d97222360676000121b3eeb655da956b40822ba1c000123042c4595971bd49dbfdaeed00012455dced3cd4ae2e6992d943e000125a9022f8ba7e1dc1a1d32454000126fd9d9038defac238c59190900012853b094734ec7b1d2d1337b4000129ab3cc2e320857343614fe2300012b0443a3ab20c91d5c0ddad1800012c5ec6c06a0f726640f02c71500012dbac7a43bf0a69b9c8a0fc9600012f1847dbbb5ed4f01f90b2a360001307748f502ddc4cc903ec77e8000131d7cc7fae2eaed2fc6daec8300013339d40cdba56142f152827730001349d612f2d7e706deb593634300013602757acb3673eb80357b91d00013769128562e2513d14de83661000138d139e62a88949140c7f24a200013a3aed35e17bd8574f471e6f700013ba62e0ed1b63c539fafe7c7600013d12fe0cd135ece5f44fdb66e00013e815ecd435abb331008c3a3d00013ff151ef1a44c6e351e50d66600014162d912d8343a284d9850bbe000142d5f5da90ea18bbaf74aebd00001444aa9e9eb0a228a09f25a48e000145c0f6e6217dcabc7a79587e600014738de7604d843d462ae20bb0000148b26241fcbba18cc3101153b00014a2d83f4093f1135134474d8000014baa4537c4562939c3f1ef0c900014d28a7ba6339508ee5965a11c00014ea8ad2ab7cf3eb1bf4436f3f0001502a5739321794f66fb4a93de000151ada797e19691d7029746e09000153329ffa76c1def9b381aef9b000154b94216446e7aa4675599871000156418fa2413fbd53b464c0c1b000157cb8a5709177c2c2106659a40001595733eede8748fc8fba16ecc00015ae48e25ac42d0891f569564200015c739ab9069357d61521f7cc300015e045b682ccc592ab6096a26300015f96d1f40ac141844382be3770001612b001f3a3c4f319ff0642fb000162c0e7ae047692506da90635e000164588a6663910fe4cb06b31bd000165f1ea10040f08451d1e145160001678d087446516193a9f460a3400016929e75e40133700123a5dbbf00016ac8889abde78d8b09bb9fac000016c68edf844b82f06fcd3130ea00016e0b19471345ac10a05085d2f00016faf0c5923a885bab84e21a1b00017154c9022cd37fa8b18061f09000172fc5117a4171b53f78ed2493000174a5a670bea63d3841ff8a9ed00017650cae6731bfca36032c5182000177fdc0537b029ee55bd6c6107000179ac8894545bbe9e181e77c0400017b5d258743299fe5e2de47f5700017d0f990c52f9b20ebb82e0dae00017ec3e50558703fbc629bf14370001807a0b55f2d54e1193723c9e1000182320de38da2abb117d3525ec000183ebee9562133051b4e662649000185a7af5478b32da43e7c7030800018765520baaf2124b6ce2688a500018924d8a7a4b53fa55fc51fc3b00018ae64516e5ec13270735c8e0900018ca99949c4252409fa50c161900018e6ed7326c24b60d9170718be0001903600c4e37c620c68322b990000191ff17f70a23f527b9e344afa000193ca1ec09c13874a5930bc73b00019597171b32dec9c5522b92b9500019766030247518ec893df096d700019936e473330d8a7a4cd46006100019b09bd6d32294e6ff3f0c5c9800019cde8ff164d0804c451e2392e00019eb55e02d0e54c45c725aa4900001a08e29a663a31459be0b937000001a268f4e2f3425cefbb15f36dd0001a445c1c1409df7b24974a83090001a624924bf8d96d61843e0989e0001a805688fb708a764b022dc6530001a9e8469b05d8d9e040dbd8e130001abcd2e7e613aaf15ffe3a09270001adb4224c380db4d55791080fd0001af9d2418edcd0cc21316dc3240001b18835fadc3d6038314f89d3a0001b3755a0a551c1893b58c08dcc0001b5649261a3cfdca3aedde79f70001b755e11d0f1a540ffb84013ff0001b949485adacb31799b401b6f50001bb3eca3b4974841db0690faf00001bd3668e09e2051c39c89011d10001bf30266f1e0779bef2413d29f0001c12c050d1249e1ce43056ce180001c32a06e2c9a7eda01c05835b10001c52a2e1a9a3d41c7d251020890001c72c7ce0e33cd2ec0ade929cd0001c930f5640eae41f937b03fa810001cb3799d4932c86228fc68e9580001cd406c64f5a5e57c53fb1a3d30001cf4b6f49cb1d3cfa7f2dcd5a00001d158a4b9ba6c989f4c6e3cab80001d3680eed7e091ca549f4989c10001d579b01fe5c84070fbd30459e0001d78d8a8dd8a65c165d48808e80001d9a3a076568e893edb89cddc20001dbbbf41a7a23d83cb0aa64fc10001ddd687bd7a8bda18d10fa3ad10001dff35da4ad3a8068e9824ae120001e212781787bf53bb3786245f70001e433d95fa1940166511ccc9000001e65783c8b5ec418b3c7ef940d0001e87d79a0a587161883a6d180a0001eaa5bd377881639d3abdc87920001ecd050df6029e4bb3ba0a4a4d0001eefd36ecb8d6790823b4a66c80001f12c71b60bbad02cec38d062a0001f35e039410c072144015ee4c60001f591eee1b06024f7fceec379b0001f7c835fc057cb21e97d78da4c0001fa00db425f3f0a1968a8795df0001fc3be11642f3c95529516db2f0001fe7949db6dea1dce40ee8210a000200b917f7d7540ebabc9b22833000202fb4dd3b22826fc2226268a00002053fedd96f04832b92d29416500020786fa75be134412fe3f35d03000209d0761790f066666f623a67200020c1c63301c910090c73d877b500020e6ac432db2be767828be88a2000210bb9b958e23ba99712690d590002130eebd03ff259ac8f452bfbd00021564b75d4615c25f7a00b0477000217bd00b942fe594341aa0730500021a17ca6327fe9d62a59110b2000021c7516dc373c47cc0dc64f59300021ed4e8a805a2d7d3e0314a25b00022137424c7cd78ce517072ca380002239c2651dd2eceb6474006b90000226039742bfa304b98e1d0aa4a0002286d97ac17ccdd9e2526e2e7b00022ada2a1d35dd07baa440821bc00022d495127c8975b37418036eb500022fbb0f5fdf4f76cfa676260190002322f675bebe6d0043a5c2b7de000234a65bb4c4cc3793085f4f0f90002371fef05a6fcd310b0c610e1d0002399c23ec38068c7a1b2897e6500023c1afd08880bf897e73fe0d8000023e9c7cfd13c9b50ce0ff27bd800024120a66ec69d3ee903b69acdf000243a77c04fc8d429adee7996df0002463100698453661976390e17f000248bd3648a1678e20fc9d7f09800024b4c20510e0c9f5d113bf36af00024dddc133fd5ebc5b6b0866f14000250721ba51d630122262ff919800025309325a9918bd452c8fedf1a000255a3080d1a8c2d56785cab2fa0002583f9f77cceab48d35e6cb49900025adefb585e9897800f0fd0e3a00025d811e6f034838cf307da8a11000260260b7e7612d89addf3a85f3000262cdc54bfb92d7a3b068c85da000265784e9f63ff7ef1dd7d14de100026825aa430d4a4ce12cd37bcf300026ad5db03e53dc86f8490cebfd00026d88e3b16b9ddbac3ad4bd1430002703ec71db449b6269e6d5adf1000272f7881d695f383a6d492b9af000275b32987cd5fe81933463d8c900027871ae36bd57716fcfee6404900027b331906b303b087a578a637600027df76cd6c6fe49c337063de2c000280beac88b2e7ce563f85a1fb100028388db00d3946f198defc671c00028655fb262b3a3e5b36b29c9ba000289260fe263a1018bed0f9716b00028bf91c21d05393aa99fd3530900028ecf22d370d2d94f88b703b31000291a826e8f2ca4738c397beb22000294842b56b445fc397e1cf842c000297633313c5ea6f6eab0a83b6800029a454119ed2db39b1f8d8993b00029d2a5865a692508de5fb3b0bf0002a0127bf627e3b375a455484a30002a2fdaecd627437043c1e20e8b0002a5ebf3f0055cc4460a3852e570002a8dd4e657fbe0d106e8ea8b5a0002abd1c138030360eb8415aadc10002aec94f7485271d5b325a74e810002b1c3fc2ac2f8ba6c024619fe30002b4c1ca6d426474685fffb4cff0002b7c2bd5154bc939b33e9661e80002bac6d7ef19045304fc9587b960002bdce1d617e3c66e8d340ed0f50002c0d890c645b1241703dcc14140002c3e6353e054a48db20fe1b4760002c6f70dec29dc6873bb225a7e10002ca0b1df6f97bf9fa219d699660002cd22688795d20ba0d239c7f3c0002d03cf0c9fe729b2f7b11563350002d35ab9ed133494a3b070f3a890002d67bc722968b77ddb6afad2130002d9a01b9f2fe2a640fdc4275b60002dcc7ba9a6dfa59302a0fb98290002dff2a74ec946424cc34df598c0002e320e4f9a64dd662dfd8bec580002e65276db580e43e95f7c3868b0002e9876037225e15ff85ea557c50002ecbfa4533c5284d1017b57d870002effb4678d2a67449a74ea95230002f33a49f40a2322026a0dd739f0002f67cb214020a83514c89acc450002f9c2822ad68354664d271c37c0002fd0bbd8da306d95f82966cafd00030058679484d0523edd9aa1f84000303a8839a9d4e22ac3eb8e49b4000306fc14fe1494ae6ec97f72c6500030a531f201bd2eb8899b0f440300030dada564efc8aae03903842e20003110bab33db3e98636e4a099c90003146d33f7397ff38f38ca18ce0000317d2431c78d6014904304247200031b3adc141d0537f55b07efd7400031ea70251c1cc26b896d26b97100032216b94c1d6418ce45d1f43980003258a047d030375e4375976c7c00032900e7616561e06657ef4645a00032c7b6579593e12a8bed0860b900032ff9824817e57bdd866396a610003337b415401bd9dc440e945eec00033700a626a0cf2c01123e61d0300033a89b44cab52ee09aec133ef600033e166f5606406496b66ff40ad000341a6dad5c7de33881a1602b790003453afa623a54512b6edd510e0000348d2d194de3ffbd34ad7569bd00034c6e640a6d4976aefb0cfb9030003500db562dcbb8ed2195e726f7000353b0c941601ce95bbdf2c9d5900035757a34c6bcb1bad3d2a91c0b00035b02472db7978ea097f8df9b400035eb0b89241662daef931e3c6100036262fb2a4fcde2f7cec5b40af0003661912a974bae1194200806b0000369d302c69012bbcb05c6b257600036d90cf3bd25a502ca55b093eb000371527bc6bf5d7db8b18e3e83e000375180c2830d8b0ce5d42a6333000378e1842459243fc34cf2381e500037caee782c5e19b6f8f6200440000380803a0e62aa5425e7e2bca0b000384557f957bc0f40ac46afc3eb0003882ebbe9c0c3afbc6b7af6aef00038c0bf2e04760ee3f1f152889f00038fed28518e0da920232810e58000393d260197ebda5c2c68cd092a000397bb9e17719d88cabe3b733a200039ba8e62e2fcec4975287e7edf00039f9a3c43f62563c30e21b3f050003a38fa44277e7b09bce2bc980b0003a7892216e18fba87421134ed40003ab86b9b1db8eba4818be169320003af886f078d125618479a2f48b0003b38e460f9ecbc68d060ab16150003b79842c53db8dd39465ba0b350003bba669271deeee03a2bd5e00e0003bfb8bd377d679c24e2809b94b0003c3cf42fc26cf8bc468e9706a80003c7e9fe7e7456f9280bd123f170003cc08f3cb5284366cfcdd25c0d0003d02c26f3430810bf9c50084aa0003d4539c0a5f941e083866c8dab0003d87f57285cb2f402e7d0cb0f70003dcaf5c688ca249b8d91b32d5e0003e0e3afe9e22f04519be04f9d40003e51c55cef39330331331194120003e959523dfd55e766eb00e72280003ed9aa960e52d263c945a11eb30003f1e05f653ce18f1ef5cca8df30003f62a787c45341e9526de5a43b0003fa78f8daf0c5d065b643a54e50003fecbe4b9e70136d42355fcae3000403234055870604f05b9026e310004077f0fedea968cf034d98100800040bdf57c6e907338b051145ad7000410441c281a2fd94f9e9c4248a000414ad615cd95f3aed20b0e67050004191b2bb44850496730bef42a600041d8d7f8152217b2e5898c798900042204611aae4e17156af3c1a970004267fd4dae3a97a1cf56b5f1f600042affdf204b5c590dec6e796fa00042f84844d13e3fedce25fa0fd20004340dc8c7441388cf3fb7ee33d0004389bb0f8be17215c1626af55500043d2e414f42793ac24c7764c5b000441c57e3c7329ca4e047a30e4c000446616c35d68785473f40adf0c00044b020fb4da6b2083e6b99505500044fa76d36d734939786104935c00045451893d12da609b1c31b168300045900684cc3fae18795756560a00045db40eef14ef9c1d9aa8861090004626c81b126e29d5584963271c00046729c52414e5dd5263a7f264100046bebdddcf70cacd32b5623bc7000470b2d074e5872d1d30dcfaea40004757ea188fbbfd35b4c058a73100047a4f55ba5b7af86d07cafda6f00047f24f1ae2ff876216f3a4aa7e000483ff7a0db11752d9211d9ddfa000488def386267b7c8b72d4209b400048dc362c8eab5942a882206033000492accc8b6e6cca6262cb7e7f60004979b35873b8aceaf096ed165a00049c8ea279f869d1c6014dee4db0004a18718256b049c4f728dc91c60004a6849b4f7c28baeb69e143a140004ab8730c23aaac07fc59dd2a760004b08edd4bde9c9fcb76d8e4c480004b59ba5becc861d3bd965e0c0b0004baad8ef1989f5a00ff5cd86db0004bfc49dbf0a0d795de639468480004c4e0d7061e216131a49ddd2900004ca023faa0b9896b6b85e11da90004cf28dc9245e03875b49728bbf0004d454b2aa805a1668a76092d8f0004d985c6e2b1a3e94ca5ede95660004debc1e2f16e0aa1f04e345f280004e3f7bd8837040ac3d916904160004e938a9eae62010d373052392e0004ee7ee85848b4d38c9ce4643d30004f3ca7dd5d7025de97864f7eb80004f91b6f6d605cb5d4ee02d3a930004fe71c22d0e82097eb40fb5247000503cd7b2768f303cc07895eadd0005092e9f73584d48e344408685300050e95342c29a81bd09cd85f39a000514013e7191f32e4245b8618ba00051972c367b1579b5a782a1606500051ee9c837169b0e95c48a76f9e00052466520cc28517c43bb1a8b23000529e8661a2b46ad14087ba2ca500052f7009953fe3dc2c22b08528a000534fd41b86b9fab55d46b1e05e00053a9013c2996a2bb3da8728a9d0005402884f73750bd85f7966db5f000545c69a9e39f08777df5bb982300054b6a5a041feb21fa6ed3f999800055113c879f55d77a632684d25c000556c2eb555758dba648fed27bc00055c77c7f0775e572abf43025b20005623263aa1edc2ee18aa8efde3000567f2c3e5b2ada175576038b0000056db8ee0b369ce01167a35991200057384e78750e741e9cd8de0e4c00057956b5cb4dc3b3c752e71fa3b00057f2e5e4d22eb64966c16ec6650005850be6877324aff89cc64e13c00058aef53f991d047d7bd7dde59b000590d8ac2786789dfa99e6e7762000596c7f49a10638e9a672a20b4400059cbd32deaa264cf8993ee89f40005a2b86c878d3b92f4a4d771ca60005a8b9a72bb59c14a141f0f67cc0005aec0e866e55938d8c8ea2688e0005b4ce35d9a83a17d0495d16e120005bae19529575ac0a8fed4776a20005c0fb0c001ccdc6ffcbcd2dbc10005c71aa00cf740197a674d1d38c0005cd405703bd9f2251ecad569580005d36c369d22c132da80088c98f0005d99e4496b9103b07bc0e00f220005dfd686b2f636cded9fc48b0c20005e61502b936cf743db41058e060005ec59be75c2164dc02190103980005f2a4bfb9cd9d02c86fa26b3180005f8f60c5b810106a5a51bcc4b30005ff4daa35f9a42c0d8262f9df1000605ab9f294e678c828b54b439900060c0ff11a9368c3b4956e930b10006127aa5f3ddc17fdb8c59fe291000618ebc3a44749680c1bff9961300061f63501ff25a5985ebd18a042000625e151600d96fcfb12f70b0f200062c65cd62d7b3b4d068753cd63000632f0ca2ba341e5564d5773f7a000639824dc2da7d97f98933ed8610006401a5e36031d7a6bcb3829e4b000646b90197c2253ac35b29b820f00064d5e3dffdfba41917e7c5a2460006540a198b4afacaef0dc490e2600065abc9a5c1dd75f7eae653bf3900066175c699a0eeae641b5f7794900066835a4704f6bc92fdea4b309500066efc3a11dae6c2bed2338b056000675c98db52f47b20cb59fabde800067c9da59676ac19f9196b55ca80006837887f71d4eb6fdd5cd754e000068a5a3b1dd571b3d636210e28600069142c5569b4b4615f54962fd7000698322cf2b8f4b3af19d13877400069f287848ca5bc265b2723e2a20006a625adb4c136923065037744b0006ad29d397e8f9e384b289d892a0006b434f058ead1ca8dc34ca5acb0006bb470a63d19cd04c7d5ed23d60006c260282a0de9829f9707311940006c980502279f6743244d1fcfb20006d0a788c95db4ad5010deabe460006d7d5d8a072cc8e9c562c6d03c0006df0b462ee8a526abc73d9afcd0006e647d801686dfb7e5366377550006ed8b94aa192b48d7a97a955b40006f4d682c0a3c4b474815921cea0006fc28a8e23716791abff41cb9b000703820db18c050982730d7bfbf00070ae2b7d6e9932c158ac78a14a0007124aae0028fa90841f7f7b2fc000719b9f6e0b9c6e02afa1ba1182000721309931a5f34a49fc0c70348000728ae9bb1960a8d07eab5aaa2f000730340524d5497c4107cb102e2000737c0dc5555c4071dc5616e9b500073f552812b48cbd6ec908fa062000746f0ef323dded5cb55386656400074e94388ef14ab56f139fec1c20007563f0b0985e4fad41da86758800075df16d886e780c06026beb1bd000765ab66f7ddb829aa6ada2a85600076d6cfe49ca7a07bbdd7b39ae9000775363a75f3ebecf3035de239000077d072279e5d159daaf336a237000784dfbd58fcc1388ac668adfd400078cc0121c6a6696060a33299c1000794a827d339c3e6369c07697ef00079c9805925378d384f5c4bf67e0007a48fb274820a9b04ea0f652940007ac8f359a762ef6341cd5d26c40007b496962acb1993453ed7565240007bca5db520acc1cf331306ad8d0007c4bd0c42b268d2d70f7412c540007ccdc30353687b33bf7b049da10007d5034e68078e376b3fe5875370007dd326e1f9609a36b9ff5ed7130007e56996a6570bea2daddf59bd80007eda8cf4cc88b271fe033959500007f5f01f6975c3ae242032af3ea0007fe3f8e58fb9cb2e0c9ac80dc700080697237e0d0f8866cadef069a00080ef6e64177917a2669e5e99ae0008175ede1227803f2c07ffdaf7b00081fcf12652c91089e0ce4f30db000828478ab5be422c74f5b7ebda5000830c84e85404f6d6653ac29d4300083951655b4728e0fb565dcbcec000841e2d6c59c6c74cb4d044f36800084a7caa58436213d2581f06d870008531ee7ad7d7a6cdc52fb36a9300085bc99665ced05afbc97d8e6ec0008647cbe2802acf1049aeb5822300086d3866a1300e2901b60a60987000875fc9784be30389d25d0c7e7800087ec9588c69198b717006dbcdd0008879eb1784629643b10ac4e81c0008907caa0ec8a925e0a5a6d3888000899634a1cc66045482639dc4d50008a25299757c2ae4ef490526a990008ab4a9ff292931b3d01c9793430008b44b6574226ce481c5f799ef00008bd54f1e0b974c19c0c14aa0ac0008c6674d255ef104363e47f1bf80008cf827f359855c9931bf031a760008d8a6900b6deba4dd48e915c4a0008e1d387a76f78f9ee8b33d0bc20008eb096e10b8ee0982f8ff8c1490008f4484b54f713afcc1996966230008fd9027886c3cd657bb7b72ce4000906e10ac5f4fa9a3e010470fe80009103afd2f0cd32789e304af1800009199e06ebd2fb4acf268dade610009230a302b0f12b9e07f8c46cba00092c7f812235e3149855f647216000935fe020d6e219ea65e6a85f0c00093f85bb2f9533b353f18b5201d00094916b4d243f5f430c6f9fcd4d000952b0f745d386339971b15d1ad00095c548ae162101c08b38bc6493000966017802d79c952475068226500096fb7c70eeae3e776e4d0aa31b00097977807126229fc3f864ae01100098340ac9bebf132eb3bd2402a100098d1354087c1e634592f91ee82000996ef7f36f88c686e41c399b210009a0d536ae6a10da6643712d5680009aac482fcc5576100aab5628550009b4bd6cb6efc728867554b338c0009bebffc78c46b1c7fedffe28310009c8cc3ae518dce99166754eed40009d2e230a5c232c758c266ab4110009dd01e66b99f00b38f9478d3bc0009e72b64ee82f8850061fdcb3e20009f15eb4ed6e86a656476ef19970009fb9bdf2e612475dbf015a7429000a05e2ec7e77a74eeced25dfb9e000a1033e5b1ec2e6eea2f4eaa37e000a1a8ed3a41b2450fb07db910f8000a24f3bf378842d92ee4d533db2000a2f62b155e39a4fea3dc864f97000a39dbb2f00e9b2e88cd0bf62ef000a445eccfe2122be1ed6b6d6ac2000a4eec087f6e8a8942e2f9943d5000a59836e7a8abaa1c8f5370361a000a642507fd4f3ebb57ec0727792000a6ed0de1ce05e1bc15844c4557000a7986f9f5b2366203ba609f5b5000a844764ab8dd924deb574b9ad0000a8f122769966c69e066f515668000a99e74b624e4df5d2b0622bf0f000aa4c6d9cf9c39776ede0a87a8f000aafb0dbf2d0718d3db2b43672d000abaa55b14a9eba7897bf376904000ac5a460855b7ec7476e014ed4f000ad0adf59c91151add2012228b9000adbc223b974e079a69b790e33f000ae6e0f442b491bf21085049af6000af20a70a68693069d99e845ec0000afd3ea25aaf44c85ff3e61a5b8000b087d92dc863dd90ad6bd6a0d7000b13c74bb0fb8e4c3d771186763000b1f1bd6649d053b4377849bb07000b2a7b3c8b9b7970b90f916dfcd000b35e587c1d014fa047c3bfa477000b415ac1aac1a39f8568ae7c01a000b4cdaf3f1a9e4445a8d3a43166000b586628497add2e9d52adbbdda000b63fc686ce43338f2d68268792000b6f9dbe1e5883ee513a0da2a40000b7b4a332812c290d7b39d1de5f000b8701d15c1b980c97643bb182d000b92c4a2944ec5d72a7fc32d8dd000b9e92b0b2608bbcf6dedc55cc1000baa6c059fe3109cf89b9dc920b000bb650ab4e4bce13f0e19d0d7d5000bc240abb6f8ff17d4a1796c3e0000bce3c10db371184565e2e24cb1000bda42e4c4461a9965cfd0079c6000be65531835f4e6c7f9bc127cd0000bf2730131ba7a4da6e5db43766000bfe9c5df0938220e2009630892000c0ad151e92fe0ad1303c24b0af000c1711e74ce42ae104920eef28b000c235e285519960f829541c41fe000c2fb61f435381235637bc5f6c7000c3c19d6613500cbfbdfb1dde3a000c48895800866ea3e96d3cd410a000c5504ae7b3afb513a785ebbf19000c618be4337643a197c6d41d727000c6e1f039391e8a22eab936be86000c7abe170e232ab48c7abf51b34000c8769291e0087a131b4cf275e6000c94204446475ba8b002b1045c8000ca0e373126185942592af797d1000cadb2c0160b0dc5e7daf0eff29000cba8e35ed57d04b2f3a7737107000cc775df3cb929ef94649a440cb000cd469c6b103a8532ff510e93af000ce169f6ff74bd042bfbb4a351e000cee767ae5b8739c96bf49e2a15000cfb8f5d29ef2ae54565b3b6021000d08b4a89ab350fe949e17d9929000d15e6680f1f228fd4d69623a03000d2324a666d26cfe2ef35382788000d306f6e89f853abcde7b480690000d3dc6cb694d184018fcbce39cd000d4b2ac7fe23e5f9c9f8a0d6a57000d589b6f4a6ca00ba9c3a7620a9000d6618cc58b9b304bd8d8d323c0000d73a2ea3c45e944addca10935e000d8139d410fa427d3054d81cd54000d8edd94fb73ce413c691754481000d9c8e38290989a2d28be6370ff000daa4bc8cfd23fe01cd6b0af390000db816522eaa6e20af7fa4e5719000dc5eddf8d3a2a43aed619baf43000dd3d27c3bfb0cbf9fdc401a74f000de1c433943e1d94a7f2acd1b0a000defc310f831c451ff670939342000dfdcf1fd2e7bb2f5a12edeb86c000e0be86b985b053b0892938ec4d000e1a0effc575e79d93f4a180ded000e2842e7e017e5f3951cf07104a000e36842f771bc1be886b96dc732000e44d2e2225d7ced5d900662564000e532f0b82c05f7d82c5623eae7000e6198b7423500352a0988455fc000e700ff113bf5077863385cfbb9000e7e94c4b37cab33bd206074d5a000e8d273de6a9e6ef4b7e3684683000e9bc7687ba96aec960dc44dd47000eaa75504a09476e638150add52000eb9310132895118f96de46c640000ec7fa871f213f7196107bff844000ed6d1ee0306ce7cfff499a3aa8000ee5b741dab3e37de3d43db033a000ef4aa8eabecb4d3b852d3ff177000f03abe085c5f4fade7d167243a000f12bb4380ab00aeb53f3d74b62000f21d8c3be64102e55491711b36000f31046d6a1c6ba4aa1cc3417a2000f403e4cb868a2b49c48dfa2bd7000f4f866de74cc72a0011dd5aa22000f5edcdd3e42aacffb101096d80000f6e41a70e40206d9288c17d5eb000f7db4d7b1bd3fe91388219261d000f8d367b8cbaad930500860896e000f9cc69f0cc7e4995370a676b6a000fac654ea90984a364cedf47b0e000fbc1296e23fa297c2b297590f2000fcbce8442cc1c8c07eee7d788f000fdb99235eb8f0dfbe0a83ee944000feb7280d3be9882d6389a8fc10000ffb5aa9494a646868ad06d343600100b51a97084de26645b9a89bd300101b578e04582bc2d866a1de6c300102b6c63c97676af7fb3edb3dc400103b90378e6055f43651bc0e1bd00104bc3162b6b3b88ff85b9b15d700105c050c82c7e4e04290157390500106c56278088cea1e35b33f450b00107cb6741aa8ab97db7e00ca90800108d25ff5110deccf723201c98100109da4d62d9ff8de5892605067e0010ae3305c43038806443be6c8950010bed09b329e0e37b68c182a8000010cf7da3a0cea346c31b4405d3d0010e03a2c40b663d0bda9b8ff6a50010f106424e5f8c326a5934cae39001101e1f30ff0b991736fe6e8f71001112cd4bd5b37da2e13891358b2001123c859fa1af5a94ff3c9f9beb001134d32ae1ca64ab7ee717f56cb001145edcbfb9bd0e3d2b5fd6cc5f001157184ac0a6a469644f3368abd00116852b4b446511334d551593440011799d176420f7961e05e68318200118af780682e11de15bca16766f00119c61fd62bd20a35a4984fea110011addc9c007c5c3c1c695b88ac30011bf6769f87f68ab3ac6922b7cf0011d102750c460ceca1fe6f008330011e2adcb07c2ed7fe33b23d4f710011f46979c1624a3192869a23e74001206358f1a10bf23fd0bf7ff0810012181218fd420917c68ec91a3ed001229ff2560f7ccf4fc6e6a4651300123bfcc245c862952b9acfc0bb200124e0afdb6e5a2cf05ecff24f6000126029e5ca23b8c422619be071200127259889ffff67162beb02023400128499f463a7ac8288376ba2def001296eb374aff05697fa8e5029aa0012a94d5f96a7e3b9ed12004195f0012bbc07b9208c3c97cee76038c50012ce44999353a0958121913fe330012e0d9c7fb8cdbee5e2094b3f360012f38015369229e94c0ed54f11a001306378fbb217f98ee7e729307b00131900460ae0050d448830cf3ab00132bda46b2610a9b71eb5287b7100133ec5a0492d016de0e365ad772001351c26171c8775d3b5dcdcc06b001364d098d9bb1612b9336572a41001377f0553996a5744003de269cc00138b21a554fe115ad0488e8393b00139e6497faac7293ba2b212a8b30013b1b93c047c1b2d13a214223420013c51fa0576da60de8492ea61ef0013d897d3e3af09da9a5f027b9a40013ec21e5a4a2af25eb4235151870013ffbde4a0e689ef20b9ab6c5640014136bdfea5b366dbb41c8f35840014272be69e2b192b3086bd9afd400143afe07e4d1826b1c20601d6e600144ee252f221d4e2578f47cc2e1001462d8d7054eafbd6964c37fe3e001476e1a368f11bf6ba67e94593e00148afcc7730fbcfcfe714b66b9f00149f2a52852604aa3d9ce2cc9970014b36a540c2b6a8be95673deed80014c7bcdb809aa67c67a819409f80014dc21f86678ee8e7e14b6877d50014f099ba4d5d384b0428dba74bb0015052430d0777d4144cc179f506001519c16b969802ea743add6941600152e717a5236a5e09f6df09a6dd001543346cc17a2869788fcef002c0015580a52ae3f845562fab88baf500156cf33bee2140332012d14841b001581ef38627ec7d87d2759b84ce001596fe57f883c840615c2d64bba0015ac20aaa92f8ebe99718d2bfec0015c15640795c6b89be13bf8fee60015d69f2979c7179b902e3cb457e0015ebfb75c7161de8258ef02e02b0016016b3589e147ec3ef596eaecc001616ee78f6b90d931f7962d5a0700162c85504e2e08743bfbd7bd0460016422fcbdcd86a69182b44ef393001657edfbfb5f777ba561542b84700166dbff10e81032d7672e08a4ca001683a5bb8718f1181a4da61466f0016999f6be228b8e6ee065c648ee0016afad12a8deedaab5be733d1a90016c5cec0709ec8874a8beedbee30016dc0485db07b6bbaa4fca6f90f0016f24e7395fceb04b527d0c58b8001708ac9a5bacf25ae2e8058406100171f1f0af2994c0b39c58364d6b001735a5d62d9e052bce191d5e97a00174c410cebf9576c11db18d76a1001762f0c019534b413932fd4c49d001779b500adc55d6ef82eb9af5300017908ddfade227ecdc6b40892920017a77b6e2abd0e28842e390bfea0017be7dbd41f1eca4f3247c29e190017d594de1daccbf743abc8d16b50017ecc0e1f4b19720f23f69198a100180401da0a63d547ff4f6ac94c800181b57d7aece66cd22788fb6ed8001832c2ec3eab45c048c0355c81c00184a4329236b49b396232622fc1001861d89fd33deeed217091af2540018798361d11920f7a0134b60d380018914380acc108923612e69b45a0018a9190e02cfdcff9d3c56be8e90018c1041b7cbdb8b4d5065c6e71b0018d904bad0e871678b69423a99c0018f11afdc29b737c6d83376da3800190946f62217a0d58d82f81b1a700192188b5cc9b330109f164f0a8a001939e04eac69a0c8211033344dd0019524dd2b8d3871ed99ff5366ab00196ad153f63e957468fa64ba0ce0019836ae4762d7d647d0712def1900199c1a965747e5c98f286b66f8b0019b4e07bc562613063d5532caec0019cdbca6f98667acd92892c13160019e6af2a39fa54102542b5db7a20019ffb817da496480a3ed0dfa122001a18d7823b4bbe73517d19cf52e001a320d7bcb2e76070f86b325f0f001a4b5a17057b98c1ce79116dbc1001a64bd6673223bafb5cee766115001a7e377caa7e8ce46304a5f30ba001a97c86c4f61e85e56113c73b6e001ab17048131af04ca0a5876bad3001acb2f22b47da8b6ebfd0072f98001ae5050effeb9687e78f2d97655001afef21fcf5be1fa3174c22537b001b18f6680a637c67c7d55e9e501001b3311faa63d497c113360f528c001b4d44eaa5d24bc887ea4064cdf001b678f4b19c1d4bc13b180f1c23001b81f12f2069b7fd1a726136708001b9c6aa9e5ee8226503901147a7001bb6fbcea443b2e64c82e0b31bc001bd1a4b0a333fa81e9a43c51591001bec656338697ab97173f261cef001c073df9c7760b1098e24d9816e001c222e87c1db80794a923b853c7001c3d3720a713f8613efe299511c001c5857d8049a27225f21f52cab4001c7390c175f1a9d5ed120fccaae001c8ee1f0a4af5b8a6c552cf63c3001caa4b794881addc4241849770d001cc5cd6f273904f10508e9825a5001ce167e614d016d56e87a756e68001cfd1af1f3744e3de6514de0772001d18e6a6b38e30a994dc40a9d67001d34cb1853c9c7e7f0110ffbeeb001d50c85ae11f0f00afe54c1a6d5001d6cde8276da627e180aabdfc3e001d890da33ea4f419821b045957e001da555d1708d41ca1207af37afe001dc1b721530f90357cef994eb00001dde31a73b1e6882c8da4884160001dfac5778c2b198eea2fb8ea435001e1772a6b82e3c83221cfae50dc001e3439493fb03cccff6bff9e712001e511973b1d1e377e1a9fd43247001e6e133aac54e5e7dccb4904b74001e8b26b2dba477f5d9cd713bf62001ea853f0fadde16ccf28c5c1d23001ec59b09d3d916e7ea31573a7fb001ee2fc123f31561180d4c720935001f00771f244dc542a16e0968aa5001f1e0c45796a168314b2752423a001f3bbb9a439f2de9a404331f1b6001f59853296ebcb5c74bd3fa4bf4001f776923963d37b1474bcee3548001f9567827377f52d673cf162b14001fb380646f8073651794d73522e001fd1b3deda43c67a45150480ba5001ff0020712c061ba4650304de6000200e6af2870ed59a6fa95eb083800202ceeb6b46a91133f9810ff49400204b8d69273aa659e5c621657f800206a471f7b1a92f7e5d50a43f070020891bef5ae30b4094cff51d1b50020a80bee80b2c9242e85f7beb580020c71732b5f75e603e3c6091af40020e63dd1d3760a0d145bdc073a10021057fe1c154918800ec9488e18002124dd7877221cba08e533bd75600214456abfbe015baca7edeedef7002163eb92660b0bcf42ece8726020021839c41dba399c42601fcdfa340021a368d092374fa376760bd31a50021c35154cee99fc50ba811400e80021e355e4e67ccf39afdd34a061900220376973d5ae99080236f06b8d002223b382479eb7f635210f4b9b70022440cbc891cbbadfa3c041e5e1002264825c956c2be376a3ce2211d00228514790feff6d5a9e760293f20022a5c328abdfc65a3bdd0091c700022c68e822c5107b8ddbd7472b3b0022e7769c643ff6de586d5b3c8a60023087b8e3698ace6e207a7537d60023299d6e964031ff52d28d9356900234adc54861d929ccfdd1a3e24700236c38571922f80a7f96d531a7200238db18d7256c44cdac480fd81c0023af480ec4dcb15a2a45083f6510023d0fbf253fef3a7c0281a15d9d0023f2cd4f7337600b78a4c93c915002414bc3d863894f10d89b90ba26002436c8d400f726e2c4c9ffce427002458f32a67b2d06500d1e65a30b00247b3b584effa5243755111ad5c00249da1755bcf4874d14c668f4120024c02599437a272474dd323053c0024e2c7dbcbc8b49c37e490730a60025058854cafcab5337e220d2fa9002528671c27da509111fb4d2720d00254b6449d9b1bb7fb3cd299fe6800256e7ff5e8681f8bfbbe065b8eb002591ba386c811a149d79422bfc10025b513298f280366bd37c599f250025d88ae18a394307b26dc51c70c0025fc2178a84ba74b606b0184a1a00261fd70744b9c036916db57677b002643aba5cbab3dacbe99b61fc1c0026679f6cba1e50e8ad3503e46ef00268bb2749df1113f47791d174720026afe4d615eae42c1534d8c9e750026d436a9d1c5e8a6b66561eff330026f8a808923865c0bfd61b33ddd00271d390b28fe3c8b57bec1a84ee002741e9ca78e25d43ee3d0fa51a7002766ba5f75c83fc76b6b69500f100278baae324b55f4b2ab8c14d6ba0027b0bb6e9bdab95b1906e584c280027d5ec1b029e501c48f3c18cee80027fb3d0191a4afd34e8fdde35ee002820ae3b92da77adb1a07844e450028463fe2617de5cdc36602106a300286bf20f6a28669822b89d43ee4002891c4dc2ad827423723571e9080028b7b86232f9aba0e97c60806bd0028ddccbb23716736de4c5f73d520029040200aea5598174292ab065900292a584c9886ad83c5f8cf1117a002950cfb8b69b5c8eeee0a7a8868002977685ef007d446cb71931a1b100299e22593d989fe2716debe5e870029c4fdc1a9cc14a7954fdd24a1d0029ebfab250dc01a0127ef992180002a13194560c76288c8ea9f791ad002a3a5995195c15f90083b0df245002a61bbbbcc4096c180d37bf5eb4002a893fd3dcfdb88288af5c25582002ab0e5f7c1086777cfc89fb892c002ad8ae41ffcb6b79b9969922ff2002b0098cd32b12e32ded574b7301002b28a5b4052d8489108f7459f53002b50d51134c77b38f55f91f74e6002b7926ff912326a35f543f1b42f002ba19b99fc0b75cb768f03d47b7002bca32fb697c0884d27220c45a3002bf2ed3edfab08d098e00fbf5dc002c1bca7f77130768b8c1cb77d76002c44cad85a7cdb7852b8292b3be002c6dee64c7098580608a46f91be002c9735400c3c1567a98f1e48e90002cc09f858c0393b50ffaab39dcd002cea2d50bac4edf3409fd06008f002d13debd1f64e63ccc5f28db763002d3db3e6535205efb0205a00c02002d67ace8028e93874dd7291de14002d91c9ddebba8b9bd6b7a14c49c002dbc0ae3e01d9d06245cf081b13002de67015c3b12826fc4552118a3002e10f98f8d2a4150b6a25f69102002e3ba76d4603b6523f1875d3268002e6679cb0a88172263a1896ebd0002e9170c509dbc1aa635fb9fe6b8002ebc8c778606f0aeacc24dcc109002ee7ccfed3ffcdd4b7f4594e242002f1332775bb486c4e81f4f830c2002f3ebcfd981565675b9cfee4bf4002f6a6cae171eeb3a90c4195340f002f9641a579e3efc2c28852473c7002fc23c007497c210ddb35de45b9002fee5bdbce984d5fed06ad02e6600301aa154627840c7d81ea5f2f500030470c871e093a044e774f66bd20030739d910265f34eb577ea957e90030a0548f23fc7449edeed32888f0030cd319eaa9845fec2e926c5ace0030fa34dcd16ca9e7d1523304cb00031275e66e71ed40bb54577337da003154ae5a4dd02824477b276a79300318224d47b2879d1b2b2901ad950031afc1f2f8604fd826777c3c3e90031dd85d3624b2a66ea17d4ae1c300320b70936961cc679015150cc560032398250d1cc87d407d1e92ec0f003267bb29736d8d1248af4ea39e90032961b3b39eb3d544f3deede4cb0032c4a2a424ba7ffb229811216440032f3518247291afb95667ecb0ea00332227f3c8680e43737f012ebb20033512616e395f21dca75bdc86730033804c09e7c95894f8e3a4312a30033af99eb381b31d12d8b60d5d870033df0fd94bb13371fcebd8093ee00340eadf2adc842e1b1330e92d8000343e7455fdbee2a0f5e697620fd00346e6321ef1fa2897df7218283d00349e7a7549ab9306405395e38180034ceba6ee964bb3fe46d59e60a90034ff232dbe98923bf57ac212d9400352fb4d0cdea7aed709e87b75980035606f77305e43353f732c9a37800359153401362a5d12dcfa16cdd90035c2604ab8dbcf37e6ef3e2ae0b0035f396b6772de560837a27442e1003624f6a2b94792742f3c9738d94003656802efeac92686aab3254495003688337adb80438069a0896d6930036ba10a5f89039b40e0c4122c160036ec17d0135ed4fafa96f4e548e00371e4918fe2dda7a3686e077b4d003750a4a0a0091092d9789f4b15d0037832a86f4d0ddd032c4e7753110037b5daec0d44eab3ddb00def4020037e8b5f00f0ec65e30c25b718f800381bbbb334cc8e1173e8c4ac6bc00384eec55ce1b978e463c75ef86100388247f83fa31e47998cd194c540038b5cebb031ef36ca70301d713f0038e980bea76a30c73d70124291a00391d5e23d089ee6cc70eaaad7cd003951670b37b7fb4061b7fdd35fc0039859b95ab6d984461c04857a180039b9fbe40f6e36b994e25a39a970039ee88175cd2390a97d314d1896003a234050a211b6818e458a51c73003a5824b1030f41c68a5681bc865003a8d3559b922b224ed828b4d383003ac2726c1323ef960a748dbb912003af7dc097575c18f4c23c490d1c003b2d72535a10a09223df8b3a215003b63356b508d8a7bfd0d07b73be003b992572fe30d994727ed2e408f003bcf428c1df51e57fe711b988bf003c058cd88095fbfd5b55755b37c003c3c047a0c9b07b3c8b88b545f1003c72a992be62aa9864a94cc78fb003ca97c44a82d0660c724d9c2e59003ce07cb1f226dcb90a247d203d8003d17aafcda74795366035c9a07e003d4f0747b53c9ea7870838c5569003d8691b4ecb3755fbdf49d75e6d003dbe4a6701257e722a8e3f97f33003df63180890287e3fc28f82707d003e2e472430e8a434e147d4c8d14003e668b74bbaf2470bc7a15f8943003e9efe95027194e5b1a5a8d7c44003ed7a0a7f49abc7c9bfbb7d515e003f1071d097ef9eb1f9dd51bd193003f497232089a802d58fde29ab97003f82a1ef7935edf54a174d66932003fbc012c32d7c73de087e111630003ff5900b951c49cfbf35274f21b00402f4eb116312105b10fa7e20230040693d4042e0775ec893304f2530040a35bdcbe9c0aa2fe9cfe2585f0040ddaaaa4388429845ed51a08f400411829cca2874a4605a46fb42c2004152d967c3442bc4ea03f5ccc7300418db99fa43dee98f7b4970ee590041c8ca985ad2b893cac5eaec3f20042040c76134af13ce791dfd7a5800423f7f5d10e467be009faafe31600427b2371addd7b511192af93f770042b6f8d85b80462e2c20d5bbde10042f2ffb5a22dcaf6d0f922c0ebb00432f382e2169249cab6f1a80b5400436ba2668fe2b8c183a984f4a200043a83e83bb836c8e37fba3058850043e50caa8977dbfe8af6aba61210044220cfff63b939f90a695ee48000445f3fa915a44cbe8250bef6bc300449ca4cb12ed2c05bcece2e71a40044da3c8b30c20285ab712860251004518070ec94a91275ae8a494aa6004556047b4e35ce867328c55571e00459434f648c52f304bd5757dc3d0045d298a559d7f045d23d97efe690046112fae39f6647df1719e1304900464ffa36b95d43862acc88f017100468ef864c008fbbf09fc900f65b0046ce2a5e4dc106521c6bf7740c400470d90497a233d9f10bc4f0776000474d2a4c74af35fd9fd669cd44300478cf88d84d198d1dddfd2d185c0047ccfb3309ef81f08e33615595a00480d32637b71df511245cdc8f5100484d9e4568d0d30a8828ce0293f00488e3eff799f1799aa2749792a20048cf14b86d95666cfdbba64e61e0049101f971c9de0b4dce606684dc0049515fc276df7a74e1ab88fdbf0004992d56184c967d438494966fa90049d4809b671e8caa5965e02dcdb004a1661975700ee45aa4a9fc6cad004a58787ca5fd27697deaa37c921004a9ac572be15de80ee390d86e01004add48a121cf3e040209816a858004b20022f6c3a6f0c906e0237abf004b62f245510116184f3be17920c004ba6190a9c70d1f577165c41bc4004be976a73386bcd76410e03a554004c2d0b4313faef9096acbb73340004c70d706544c06ef75a62f963f2004cb4da1923caab3b2db3846f283004cf914a3caa519ce0905c732de5004d3d86cea9f2b0ca95066400e0f004d8230c23bbf7ce8e976b6675bc004dc712a71317c95960bf0cc69fc004e0c2ca5dc13b1ba0de169eca58004e517ee75be2b61c392990ab704004e97099470d75117295797305e1004edcccd612728fe57ba4640c06a004f22c8d5516fac8a49a00dc7615004f68fdbb57cfa9fb5889203c092004faf6bb168e4f24d8a594936e06004ff612e0e15ef6e0c55fe0e726d00503cf3733755d28883dd2ada3480050840d91fa55edae39aa0a680ee0050cb6166d36ba46aba8f3a2ae2c005112ef1b852eee93c884e1ff55400515ab6d9ebcf09baeda7aad23100051a2b8cbfd1e251ac2432bca39f0051eaf51bc89d0f6fbbe2c1d52fb0052336bf37786e6b99ee991fd58600527c1d7d4cdcc9e2a8c0a0d43390052c509e3a5718c4985368e6333300530e3150f7f56b2b1e37a72b34c00535793efd501c4e9518e98716830053a131eae724d22b94e6312d2330053eb0b6cf2ed60d68ccb32058d800543520a0d6f690d797f246b945100547f71b18bf392c14c89daaf2450054c9feca24bb6835e1e1921793c005514c815ce54a61c7d31c9a39e300555fcdbfd001389e54cc992f9fa0055ab0ff38b4a28e8997f7290b480055f68edc7c0b64b0126895c39770056424aa6387f877353fe37c4fc300568e437c714ba578777e6230e650056da798af18b18833476401f02f005726ecfd9edb4e403a85c16ab5b0057739e0079679862a5f9395f5140057c08cbf9bf4fe706645e182eb900580db9673bee113a69e7f5acfd000585b2423a96ebffd5f917491db50058a8cd214f502f27d9077045e3f0058f6b48cb33490c2987945bb2e2005944da927592fe77cd8909c067f0059933f5f51c3553603a6fe61de60059e1e3201e0a126b7fcaf5956bd005a30c601cba432d6c7fe26a8bf0005a7fe83166d312e90b8e2bdf901005acf49dc16e850b71f269dded49005b1eeb2f1e51af75bc7213d662a005b6ecc57daa4fc7db14532a9873005bbeed83c4abf5d4a6b6eb88e5c005c0f4ee07070323724e814652a7005c5ff09b8d470aa0749a23437a6005cb0d2e2e5dd854cfc1109ab8bb005d01f5e460444233b116f8136f3005d5359cdfdfb68f33652333d060005da4fecddbfe982f36751fd7a06005df6e51232d0d65a8c273c59444005e490cc9568883eac1daeed1761005e9b7621b6db4ef17117d562536005eee2149df2a28180513ad13ae4005f410e70768d38fa60c4e4b86f2005f943dc43fdfdbdce4e991ac1db005fe7af7419cc94ba4ecbbb2d63e00603b63aefed90ba5e4d8d00d94800608f5aa40572087e626d9a4ef990060e394825ff76fee108226173fd00613811795cc841b47529d61506900618cd1b8664e98360023481993a0061e1d56f030ba94e16f9ba3fa780062371cccd5a3c85fdf7e547c32e00628ca8019cea69a223a314fef360062e2773d33ee26a2a603204b3120063388aaf9204c3fd3aa4e1894b000638ee288cad73842f3c1bd3f3000063e57ef90e6db40dae9d197304c00643c6030a93bab3c48b12b498d30064938660042bdf53c1b35486c350064eaf1b7a4ac6b018b2be406a82006542a2682cbacebb4295c4664d400659a98a25aeffe780f320cbdaff0065f2d4970a8c707fd8f18190da600664b567733842d4c8a0ae122cb30066a41e73ea8ae07989085729a950066fd2cbe611feabd9548a9b444a0067568187e59a74eb2c219ceb6e20067b01d01e33583f39900ae74a81006809ff5de21c0de8cf15a4a672f00686428cd87750ffa273f82aeee10068be9982956fa5681920425d26b00691951aeeb4f1f6b02663fa0e19006974518485771e090b838a2d1fb0069cf99357d77a9d73533582be3c006a2b28f40a194ea196549ac44c7006a8700f27f6936f6cdc63b8d197006ae321634ec54892a815d218308006b3f8a7906e841a3f4f4abbb593006b9c3c6653f5d6e98488ced7d72006bf9375dff86d2a240d037550a2006c567b92f0b5344c536be50a45e006cb409382c28512f444677a4811006d11e080d420f5acf9a6ff75ae3006d7001a0288587557e5c60c091e006dce6cc986ee27b96ec828cb3ea006e2d22306ab0d7f6e9a9027e482006e8c22086ced9cfcdd9d14efcc7006eeb6c85449aa480886b822420a006f4b01dac6906aa0f939f8dcc28006faae23ce595e03462e7dacd88f00700b0ddfb26c91bb07dbda40e0a00706b84f75bdccef384a328738620070cc47b82ec1d30c3ad259ff4df00712d56569615ed6d99a809ef32700718eb1071afeab18fdffffc847e0071f057fe64d90097df333267c820072524b7139457476fa8d7248dfa0072b48b947c344a492b0cd3014a6007317189d2ff1ae2d972916e312b007379f2c07531e0d4da6a6a04d660073dd1a338b1d6400cc9ea4ed8d20074408f2bcf5d277a84831c1110d0074a451debe26b67a2fbeb1a14c40075086281f248657c560c745328b00756cc14b25358080197a90ff18a0075d16e702f1279aa01a3bfe52820076366a2706c11846dbcaa23be9c00769bb4a5c1eca82a35bebb02c7e0077014e2295162963f571d038ffe00776736d3d3a080488b2291175570077cd6eefefdca5c737fe5c223dc007833f6ad7b15d809df17ee59be300789ace43259dcb59d28ba4e6279007901f5e7bed8db450aa3cde18200079696dd2354a3bff30c84cb46f40079d1363996a02bf9e3fc947c231007a394f550fc025af98a5b078fd4007aa1b95becd3119c7147c13370c007b0a74859951786069defe48cb4007b738109a00fb5062b6bf236a00007bdcdf1fab4a2769d93d4888c6a007c468eff84b166bb257329057b2007cb090e115767415f628bd670a0007d1ae4fc6656ed2ce0a02467bbe007d858b899fa93f00bbbbbdee1ac007df084c10968d8a086fd6a9304d007e5bd0db0b425decdf310e1a849007ec770102c9fda5a35d36260d32007f33629914b4f3acfc30f0442aa007f9fa8ae8a8b1caaef22d7cefba00800c4289750dc7bcac37f1f6b0b0080793062db16997ab500c6391cb0080e67273e3799b21011bcee93b700815408f5d5116ce43b8599a659c0081c1f42216cb7823c39577f5cbe00823034322fb4217385f3afdb9cc00829ec95fc702fa78bdb96f5343a00830db3e4a426f394a9cd313f63200837cf3faaed28d583e6fc88f8ad0083ec89dbef0809bbd6cee89018000845c75c28d259d15e651c14fba80084ccb7e8d1f19ecba533267037c00853d508926a6b9b6afdab741fcf0085ae3fde15001c3a8c43a26f52e00861f86224745a805049be767a27008691239088582174422265f35100087031863c3bd5e9d8f24a28798000877564d705ac75efa2d6e5e116d0087e809257b19ec6b559a49d134e00885b058a71c3e36d981c5dc7adc0088ce5a41583e46058393553b4c40089420785bdfef5d155302a6c6280089b60d935369f75d22b5cad80ee008a2a6ca5e9dd9dfe11f941da662008a9f24f973beb724d8e2eb40caf008b1436ca0484b522475c04aea14008b89a253d0c5d95898667b8bc0e008bff67d32e435dd4436e9789d52008c75878493f59e4702b72179a3f008cec01a49a18405fbf90e4f7fac008d62d66ffa365b7a10ddeb4e358008dda06238f369f9ff42f908793c008e5190fc55677bd8659c9b17474008ec977376a8b43bd7639cc4fe3a008f41b9120de454547cebf6422b2008fba56c9a0413822f9168438290009033509ba408ca7aba748fd0b1e0090aca6c5bd4659f7dd3517a5e5f0091265985b1b5ca2b253cb7432470091a0691968cfb46b3f385cf7a1400921ad5beebd587c769f4ea9e73d0092959fb465dda816063774c5112009310c73823df8c198718f18da3c00938c4c8894bfdab638aea03eef60094082fe4495c87334e8e45923d90094847189f498ec81a782897569c00950111b86b69e782af885314cd500957e10aea4e1f049c4f1f194fa10095fb6eabba3d3252815034e55590096792beee6eda3a6428454832550096f748b788a71aeb4c1fa3e0bd9009775c5451f6b6457d4f79f6b2bb0097f4a1d74d9655835095d3e47f7009873deadd7e9e0103feb85f628c0098f37c08a59a2328d070d39009f0099737a27c0597bc88c964de00410099f3d94b546493cd5c2ec3775cb009a7499b3b08e6fca0f3520a1ea9009af5bba1464c7b94a90ff212a6e009b773f54a9c2958a9e3135ebe58009bf9250e91cf188531adc2e6d48009c7b6d0fd816e4781c23a706bab009cfe1799791165b4a10278f81bc009d8124ec94149acb3303b30c286009e04954a6b611905c45bced412e009e8868f4642e0f74dae6fecb40e009f0ca02c06b548897c4e1268483009f913b32fe3f2a3601d94a7a58700a0163a4b192eb48fdf5faa0079200a09b9db6490d7eec6479a4e897e00a12165b6a297b3727ad5f46c79b00a1a7928e5dc8091b6046d25398a00a22e247fd5e3bc1c56d4eb5a12000a2b51bcd898684b340dbff91da000a33c78ba1aae8c501aeb67f749b00a3c43b884ec8611540da94d615500a44c647b0ebae7a8673713344bb00a4d4f3d566f34b4e2de6c281b0500a55de9da8770ec4a2c8da1780b300a5e746cdc3d14c7d54fafba981700a6710af2935bfa3c8395caf0e0c00a6fb368c910e79591173d30740700a785c9df7ba82a55377a5c3be4f00a810c52f35b62fbe0d9a7ee9dc700a89c28bfc59f51a4ecedae0f33600a927f4d555afdf31f7299eaf92a00a9b429b434258e498194cda87a400aa40c7a0d33b593e1d56c0b026a00aacdcedfc9355a88f2b0b39cd5000ab5b3fb5d06ca682205cb32b88200abe91a67c75b2312cc02348ebae00ac775f3ab0a75d5a8c600776a9c00ad060e73b3305d41d17c1156ac700ad9528581a1976f2ead996c159e00ae24ad2d54d61a334766f52a30000aeb49d38f7359f968683968d7fa00af44f8c0b96f1384ed2e9bcb28a00afd5c00a782cff0ece1e3c4b5f800b066f35c34992e866f2f2c2f61900b0f892fc146875d9f24a803fac300b18a9f3061e672a6c38f8269ba200b21d183f8c014c000a3dbd5549a00b2affe7026556fe1958a33d2eae00b3435208e9394e48ba394413ab400b3d71350b1c911ec91852126b0400b46b428e81f2568f0587199d34700b4ffe009807fdce0130812e0ca100b594ec08f9253beca44ab82f59400b62a66d45c8a9012640fdcd819600b6c050b340582771e3c37da0d0e00b756a9ed5f422bd86b6ea7c559b00b7ed72ca99144a1ac5b8572c9cc00b884ab92f2bd56da55ed1bd41e900b91c548e965af0adc1b30a7df3600b9b46e05d3451fa673bd28f813d00ba4cf8411e19f22c387f2d5682e00bae5f38910c9172831900bc955a00bb7f60266a9f7578581772d042900bc193e621052c0a4c24ffc1407400bcb38e850c0d0acfdbd58393f8000bd4e50d88d7853dabc24c9ca49b00bde985a5e9ca15b6c25f426cae000be852d369bcecddd9913bb1ab0600bf2147d443f583e8c07a5e40d1c00bfbdd5c8a85b4d41b94081412fb00c05ad75db4d6cde3e5aeac3a41100c0f84cdd7b03b62932a1602319800c1963692324e3d9a957b5004b6d00c23494c637fe9abd67e60e8adf400c2d367c40f4477d6a5e49c8c6ff00c372afd66142649d0e69d240b5000c4126d47fd1944d322534e3002100c4b2a063d7f3bbc1f9586d4305600c55349750d11948de02bd14fb8800c5f468c6ddd3275daebd29c97be00c695fea4b1c4bb4dc1384f9038200c7380b5a16a9e5277a0e53dc77100c7da8f32c088e2d62f04e5bd55600c87d8a7a89b5f3925ef86c3116b00c920fd7d72deacbc09ad6758f1e00c9c4e887a3154b5cfebe1c4dc1000ca694be567dc024bf4623f8325900cb0e27e3353044e9327f441558300cbb37ccda5960e6d9a212dae56600cc594af17a2325c4cd2d419270700ccff929b9a8a5deb35d1bca9f2900cda654191526d2c8a8e7cac87fa00ce4d8fb71f0722805a2f61d2dde00cef545c313f8a32ed4ff5c7b14300cf9d768a7692950ea7b73ef21d400d046225af04150fc6bf376ec60300d0ef498251517352d138aa848d500d198ec4e90fb03174b7ec9b52d700d2430b0dcd6c957002b917260b300d2eda60e4bd66d5b9c2d41bfaee00d398bd9e787597a37220f3b36b500d444520ce69f0300ca1af04bda000d4f063a850ca946d95aafac140a00d59cf2bf989e37994562505a28a00d649ffa1c6f8eb7a315d8234bd000d6f78a9e0bfdcaf41677f21586b00d7a59403bf1f118c22f9246be5400d8541c225f291c230944834819a00d9032349924d65ad8acd153297500d9b2a9c9262d7fe3e948129c51e00da62aff10fe607e0a7d32fe1ac100db1336116c1996a7017de3982bd00dbc43c7a7efbad89765febf649100dc75c37cb45b9e68cc22dda269200dd27cb689faf6fc3daa09cf700400ddda548efc1ebc9078f54be04f600de8d5f40ac8d8fd5db2074c916a00df40ebcebba73c00ac0f11a5f6700dff4fa8a5be92de92ba6800176d00e0a98bc4e7adbb8394278308d6800e15e9fcfe136ee33060025ee84e00e21436fcf2b948b734e3a6a5c3700e2ca519dee6688ad0cc08de7cd400e380f004ce78639a80eec0cbd3100e4381283b53b3f7db3b1ace6acf00e4efb96ced18e6d79fedb51529700e5a7e512e8a3382a6ab3bdb39ce00e66095c8429ed0e37e0a26432b800e719cbdfbe0db3a98a1fa7582cc00e7d387ac4639ea0685da71457c300e88dc980eec02165c37c8d617ba00e94891b0f39a435e29ddec142b400ea03e08fb92a09409e84b837de700eabfb670cc438ae2a8ad7fcee4c00eb7c13a7e237c89d511e85cde2500ec38f888d8df30783e6c23db50d00ecf66567b6a41e79091f88855db00edb45a98aa8d580ebefd59c2d2500ee72d8700c4882918876d7b148700ef31df425c3494ce5f1e0b9fe7d00eff16f64436c4396bfc45eb58c800f0b1892a93d0694c3ebaa5155f100f1722cea4812685fe07a4177dec00f2335af883be88bd14d084f5e6c00f2f513aa934650182e77da6cb6a00f3b75755ec0ad5182cdda7a89b900f47a26502c670d53a9a81b9645400f53d80ef1bba1618b764635aef100f6016788aa7177f77a9bfb929e700f6c5da72f213650742670a55ae800f78ada043548f1dde169e54722500f8506692dfe849310405200a00e00f916807586feda193c59be5db0000f9dd2802e8db80ee789e6d04bea00faa45d91ed18aab5941ef8cae7700fb6c2179a4a67316af1c9ec5b0500fc34741149d4bcd3f5a4478ab5c00fcfd55b0405d44b8794f4be5d2100fdc6c6ae156daef6bdc407dc16000fe90c7627fb18eee93ad43d6b7c00ff5b58255f5c6951d9c25ef3ab4010026794ebe33b09fb75e2c0e5190100f22b36cf98bbede007a065da00101be6e35f092b7f76b35ca3756301028b42a4a7d89268c7800a81a3a010358a8dba5dadf604c5442da925010426a133c4cdb91ae936921964f0104f52c0608b299c46d795bff4400105c449ab9f622f62df48b459c31010693fa7de09629d454d1e0bb5e80107643ed64df302d6be3e803747e010835170e9311c0110b2b09fb4e601090683808589af151231bd8fd5f0109d8848624fa1b519d15d55e5ee010aab1a799b13fdebf80ed1515d8010b7e45b53ba3a7785ea9075765d010c520693849a63889ca755be3f4010d265d6f1e1816083549db31e11010dfb4aa2da74d25d5f56fd16974010ed0ce89b64a6c46203eca754fe010fa6e97ed87e0268ccacf33842701107d9bdd9249828f30db1c79ab2011154e6015f4527839ef456a78e601122cc845e570f0871ddae4b9d160113054306f53e1257eea360232150113de56a0899861bf9b1b970b4600114b8036ec7efb79fbbb84d3f44301159249ce00414e749f4b4f9938801166d2a1aad211944faeb1100e83011748a4b173c313f5c47e5305b1a011824b9ef24048cf956692e0d30f0119016a30b8756850f6e529a21fe0119deb5d356615bd7d99c00305c8011abc9d344dd924ceae2c25f2a84011b9b20b119bbb69eca4f3c937f1011c7a40a75fbf62cbfa6d47a5617011d59fd74f07afa0bff7bbd1d597011e3a5777c76ee67abd1d740ed99011f1b4f0e0b0e3ee2170ffe93638011ffce4960cc7d30c790c2dae8410120df186e490f3119005a5aaf9a10121c1eaf56765a3c83a779cb7aa30122a55c8a3a6329b868474e332460123896d8bbfbf6588316c38f2c6201246e1e59205a86d6af866bb62ec0125536f51b0462c17b536250eb6101263960d4eece3d3330e96935a7301271ff3428681bee687a0c6577e101280726fa4d3b9edec00080ace9a0128eefc5c442b7882522de11aaa10129d773c897de52616d24b1b2ec0012ac08d9fa04754437e5f16feb2d012baa4a41e0c875c8c4d9ef17190012c94aa10083b2596b4b1b40d3a7012d7fad6af0f8e905ecc79185bb4012e6b54b3a0e3f4487c13f197319012f57a04b496fbaff30833e7cecf013044909347a97934a572f96012a01313225ed2440b4b4c42095fc1ea01322060ba938fb6b76498cafcac101330f415d75a3fdd4b9f53b63deb0133fec837d646a83a30f789c04770134eef5abed04d61664540e4b1ae0135dfca1c1d380432c64390e6e270136d145eaf60e5eb19b3a932ac630137c3697b32930be6ddede8fabac0138b6352fb9b66f42a1179b59ac50139a9a96b9e5664437fbc5d0165d013a9dc6921f467167a9013697f6b013b928d06a757f31310f284e4c4f013c87fd2ccd623e614bf0f202514013d7e1768544abbd996cebef5d71013e74dc1d2b0cf9fb89ff8133a01013f6c4baf6cc2b79af2966b2b428014064668360abe601482b53db7f901415d2cfd7a36a2cb331cfb74ad10142569f825907297893078612609014350be76c8ffbca571a8d56711001444b8a3fc24886e24ad152b1dc70145470342695773220e66df592f601464329e40ef7fcb43de907ebf6201473ffe8a3052f6c183513eedc0101483d819a76f64b411b97d699a0001493bb37ab8dcb15d6b96ae8a7fe014a3a9490f8755b3e127517e3d81014b3a254364ab9b2dc93d53ffd0d014c3a65f858ee80125bb34ac9bb7014d3b57165d38692d02fdaa96dee014e3cf90426169119672e977c5fe014f3f4c2894b09001893767b1fa501504250eab6cfd4fcd353a9731d501514607b1c6e716908a7ad8eff9101524a70e52c19ba47d7edc62ac7d01534f8cec7a4333599e7cb7069aa0154555c2f71fe58524badd5414f101555bdf1600acafb7d17876853070156631608407db39df1d94a2760201576b016e78760c210215787821f015873a1b11c76c0bd481746b838b01597cf738cd44607910e5e4d1a17015a87026e588e20d79bd3aac6b51015b91c3bab8f4f38af29a3f73282015c9d3b87161292dac33aeca5ad8015da96a3cc48084b64d1ac9d0b39015eb6504545df14676f766a86307015fc3ee0a48dc42dce3ef64b5c980160d243f5a93aad81ac9f502a0a90161e152716fd86b97b9c7d9148980162f119e7d2b5e20bc7e62699ba70164019ac334fc8db873a13045063016512d56e2705c40e7dbeae1ed6d016624ca5366616a1836011ad908901673779dddddca1ce008aca2873501684ae478a5886db1e61e63054bd01695f0a8f02c04aa81c54222f87d016a73ec8c6830c0026f9d290d5ee016b898adc75dde5b475b2cbd7280016c9fe5eaf929e0a66bd7540d5fd016db6fe23ecdb551ca118058c98d016eced3f37923cf29498d693663c016fe767c5f3a6211e9466f43bac5017100ba07df7cb7f6db621aa6e8601721acb25ed3fe5a8bf22baeb4060173359b8cfb0c215d00bb9b1753d0174512baa14883d7be5916ae299a01756d7bea72eb9387efa16c4d17a01768a8cbb7d0425bbb1168b000180177a85e8ac73cb6607efc4d2ec8f0178c6f1c613a2d4d3c3c6ab818fd0179e646db51ece030af5084aa29b017b065e389f7fff93fee010d5698017c27384c47760fef94b17554790017d48d584c2a38763937b65af6db017e6b3650b79d4e12af58a11339a017f8e5b1efabe8c67627b15c0a9f0180b2445e8e2e6ebfb10a8c01a750181d6f27ea1e5de752490f354d430182fc65ee93b53036a459cb1d7c30184229f1def49c7a9cd30a860a4c0185499e7c6e33b04967f4901d08d0186716479f7eb2b769b82c5bdbf9018799f186a1d633b2738bcb3d4940188c34612af4df4f552f8a8ed11a0189ed628e91a43a19e59d29afde8018b18476ae828cf51220d91f6602018c43f518802ed994e98b782f827018d706c085512230ed11dd0bfffb018e9dacab903c5c689c0bfa418c0018fcbb773892a52fbed1aa4dedd70190fa8cd1c5711bd6b113d56094e01922a2d37f8c33389c2510619cb501935a991804f592b7422f898dafd01948bd0e3fa04b756228bd89d9ef0195bdd50e1619a2a056986486ae90196f0a608c58ecba11f9fe0271d20198244446a2f50658e781c02c958019958b03a77185f6c17f9f3277e7019a8dea573904ec525b0a8d42610019bc3f3100e0b8ffbae275bd0787019cfacad849c6b3e0af100f3e450019e3272236e1ef5738695ea6efc6019f6ae9652b4fc7e6d2ddb17bdf701a0a431115fec0a3ff005eb57d1401a1de499c18e291a9fb747653c3701a31933799182a7feeb6cf32855b01a454ef1e33807e7c11f3a93a61b01a5917cfe96f994975f66459cecd01a6cedd8f827912eab69d391190601a80d1145eafc1a2aa1d584491bc01a94c1896f3f6061db513792ebf701aa8bf3f7ef54a489e82360553d201abcca3de5d84600d2fd50f0856001ad0e28bfed745ed69b8b514a8d701ae5083127c9a953539b79f728c201af93b34c16f7cbf2035ded7d3b901b0d7b9e2f71b9a6a0c437ec880801b21c974d8628545e32f6901278601b3624c025bd6eb6d896b5f9850201b4a8d8783e7ac42fac7da45611a01b5f03d2623057ee43e3be60027f01b7387a832d0ab3acb47c63a6d8e01b8819106aec3a245aad9536529901b9cb81282912d534e4d4464523401bb164b5f4b87b8612a86650aa8301bc61f023f462230927ed1118ad001bdae6fee3095d50e74903c8932f01befbcb363bcde789e6f18a1508b01c04a02748070309e54e8fcf66e901c199162197a09a7edfcdb6c957b01c2e906b649446d9de906f9f47e001c439d4ab8c058df9c96366a4b8401c58b807a8555ab7c635a333d5eb01c6de0a9c89716562a623fb9e33d01c831738b1b6360a11566b12544401c985bbbfed07513a67023c2d64d01cadae3b4df0cf67d4661835ccdb01cc30ebe400fb0a1e4a8dd1b00be01cd87d4c7913222232a20fe2f79c01cedf9ed9fcef859436154bfe8ed01d0384a95e04ff3e92258bb4b80901d191d87606525f2620f477f975301d2ec48f568da989e52883dfb69f01d4479c8f30b3f0508cccf1a5a6901d5a3d3beb593c6d375c95010de901d700eeff7e1c11c5f05f8568d0301d85eeecd3fddd2b8d4daa8fe32001d9bdd3a3df5b8086ee279d9a14001db1d9dff700b6310326da432fb401dc7e4e5c3459e14d2bc81423bae01dddfe5369dabc1af83f42ac9e8301df42630b4c605cc4a3dbc14ae7001e0a5c8570fd3c20f55fff69c51301e20a1596e660cf0d58e58229fcd01e36f4b47fd63385dccc774e547a01e4d569e7b13984fd65fcafa96ab01e63c71f38d46fb8d4ba84af60bf01e7a463e94bf58199887d997deca01e90d4046d6b76cd3f1955949ef201ea77078a46094638658b1298e0f01ebe1ba31e1737f0f44579495da001ed4d58bc1f8c17c2fe9ffadcf4001eeb9e3a7a5f8387d9977aff6c9a01f0275b73496dbb8301df7cd226e01f195c09e0db4a93d099be83bf0d01f30513a725a8a5ede551f7c9d5601f475550df33a50fe0232d1fa98f01f5e68552077095da07dcd3e7bcc01f758a4f32269ee55d97b681aeed01f8cbb471335d968967965467ca301fa3fb44c589cb21c226d4e5f49401fbb4a504df9362f3db2d75842b101fd2a871b44c9d13be0c3dc32c9b01fea15b1033e524b9238a9097ff5020019216487a86f60298ca2884aa020191da9949f589219ba175e132402030b872fb3cddce232284fd1b1102048627a92d532692c6ba7c490ac020601bc874dc8225d4ebcac4fc1002077e464bdb912cdb814f4a932c60208fbc578cc34d44be9b97d5addb020a7a3a90445c5aba260b68da2b2020bf9a61497d4290f105a06c5279020d7a0888498c32fd8fa19498ed9020efb626e0b984bc0cc0b359729602107db448bf306ba08106f468af7021200fe9b74b0e6302664d71a9ec02138541e96b9a913da8563b1ec0402150a7eb61292dc64650432846b2021690b5850763d9392530242b531021817e6da16fc3403c42182a00e60219a013393d6f1cfb39f60d0de41021b293b26a5f421f8ba41bf9b790021cb35f26aae6f89697c861074e7021e3e7fbdd5c738af9cfc7ed332c021fca9d70df38073387d6ac282ed022157b8c4aeffb1455683fe3ce930222e5d23e5c073798115c0fd2ab8022474ea632c59c9febd8550b2c8502260501b89524332422aa1267f6102279618c43ab4345f0d21a50e722022928300bf077d197b4f6f279558022abb4815b8fc8d32f1415f6b818022c4f6167c5ee93f7de5556a5b23022de47c887817d8e49c67c47a65f022f7a99fe5f5f20e6cb5af7caf73023111ba503ac6fe6c678bdb38e170232a9de04f86cbcc1aa9c4b4885d02344305a3b5873b30926278992a70235dd31b3be65b7d6af55cc943a702377862bc8e6e8a25db07af64e980239149945d01dcd047671dc137a8023ab1d5d75d03f881cf24a7a396b023c5018f93dc46b1349a5c66d31c023def6333aa13e24eee9bb401f5c023f8fb50f08b6e317f7b2f2193a50241310f13ef801131f880deaae600242d371cb234e762f3f03ecdd7be024476ddbd980bb7af06c29c2201e02461b537470aa3ce018f1a12584b0247c0d378ff23433c7376597b9ff0249675e54c474e272900cd973a78024b0ef491709fff70e450afc3190024cb796b8e2a62e8832e4e0f2577024e61455528878499457aa11f27202500c00f07f405742a6fefa0e0150251b7ca1552c6ec02f4c5da039c5025364a14e3e0916445d1d01d392c02551287260ae9c445e14af253c5d0256c17c27b23e7ad6f09d574af4802587180de5bccbfd9f1cf8459c1c025a2295d55e4773824fbc6b982f8025bd4bb983f4c18429e000a1132e025d87f2b2b360095f69e2a0301b1025f3c3bb09deda01b4ba430004b30260f1971e11414770cc00ad1516d0262a805874e867e4eb18d0e6bfde02645f8778c5c4c84b495b0dec3570266181d7f15dc8cc33e24d7a32240267d1c8270c83e458911b40d572f02698c87fda64354c6475058bff34026b485d900e727afd5e9d46cb84d026d05496b9f34a37f9ccd7845aaa026ec34c1de17550eccbca1ec29cb02708266348ce4b0b6f577f46844a027242983d87f3fdf231f628d8d5e027403e2c6e7d1d2349af0448e26d0275c6465ef066647af6bdbd88496027789c394144fb606ae18eb7ae7c02794e5af4f4ddad299f4c077c4de027b140d10620e1df461cdefd90a8027cdada755a88c0bb8d698872f7d027ea2c3b30b9b16689831c72a30602806bc958d1343a8adeb1ce9cd7f028235ebf635e0a31d69fbec34b3d0284012c1af2c5cdf60773e5678e10285cd8a56ef9ddbd24670bf6267802879b073a42b318f6f018186da71028969a35530db73568e2147630ae028b395f382d73de339580c7d57fd028d0a3b73da5ba332ca55054a819028edc389907efa0d272cc615d9b20290af5738b505763aef215c1926402928397e40ee69c5d4d35176b080029458fb2c714b6c546ec20ab48dc02962f81a3665612fd5998a623b9d0298072bdaa68d71bb49d5e327f660299dffa6418d7ec5c1e8853fc733029bb9edd1d2762411b9c33450395029d9506b616fd9f74edb04c9497b029f7145a358535f8690c92cc4ef702a14eab2c36a661a353fe5ea6c2a02a32d37e3806a0e5ef637b6d650302a50cec5c3250953b7143e393e8102a6edc92977453530bcfec4668a402a8cfcedea86671f9c62dfa7d3d802aab2fe0f4d00361b375183606bd02ac97574f1a85e198b26b123a83202ae7cdb31f48c454d1b8a43e467102b0638a4becc38ada94bdbb2357f02b24b653142f10926cce1b14759e02b4346c7664e9055843a397ca1ab02b61ea0afee88604925f80dc50ab02b80a0272a9ae3064672cac47fc402b9f692538e3547e1bbb20ad73ff02bbe450e7c1eda7551bb3ddd2cf502bdd33ec49895dc8674953754b8b02bfc35c7f93d44d86316dc451d3a02c1b4aaae63306ff343b25f9aff802c3a729e6e40bec67564786d328f02c59adabf219badfdd65726aee6e02c78fbdcd54e0ddea7e64d7ec2f102c985d3a7e4a1cb141144097db8202cb7d1ce56562bda7f3c2ba7c51a02cd759a1c995eb69b551153a013102cf6f4be470801b0e972ce86179802d16a32d408594b87a9d4af825e502d3664f82ac1d26f80bdddda118d02d563a287d4977983280a3ec0f0302d7622c7b282556f9c3ddf95678e02d961edf47aad60ff384fd27d98202db62e78bcd97f8cd2d951b8ea8e02dd6519d94fc75c8a94b7294f59002df6885755d8fb02a9b13d88eda502e16d2af880aef1c85565370a65a02e3730afb7044d973e16dee159a202e57a261710caa465bef08aa0d2402e7827ce4740acb8d222737db10002e98c0ffcd918a56e0387fad559602eb96dff9ac47f343b23efa2a47a02eda2ed748724595cb06ce0c0e2802efb039073068c2a4a1e2fa3e89602f1bec34b9bf6af5117c94695eee02f3ce8cdbeacd6ea60554744f7b902f5df96526b0143c6ab727a9508b02f7f1e04997b27587cb1c70addc502fa056b5c19044937efcb4455bd402fc1a3824c413e852a56317262c502fe30473e9aef31136ec65906f790300479944cc8b71dd54262e336300302602ed2b4bc0f6be21156bd4e603047a0883dc2915c27435a77450803069526f3f845b3cea8c2349d97c0308b18abeeb46a1b2db5999ce74a030acf3480c41871ad888c536c751030cee24d5be55cb927ce2e99ac8a030f0e5c5a423d92cab496bda3a4103112fdbaae4a8f6cfd336a5f440f031352a36467016e181c9a2d7ecec031576b423b7369b67dab3457674203179c0e85efb41d7d1e0287d1df20319c2b3285757490ac8add184df6031beaa2a86164ccf7d67c00cb4eb031e13dda3ad7e40d7d64309fb38903203e64b807979d918ba75fda56203226a388367eca028b264df4080403249759a3f2f6169fdeba0c940a30326c5c8b7f95f16e778f6803475c0328f5865df7fa1fced49ce0edded032b26933497b623ec65ffc4d3bca032d58efdaad937e721bbf4517fe2032f8c9cef3a98d1e2e413045f93e0331c19b116bc7d09e6859dc5f68c0333f7eae09a11ef380bfd62f73a703362f8cfc4a4d008e3e53fc2c03f03386882042d27bb9731d0410e6dc033aa2ca981f1e2ad80d782768f61033cde6758286e057bb0518ea9c5b033f1b58e47d0af1fe212ca79587e0341599fdd7c92b261c7f7197a97a0343993ce3b24139e3908cd48d11d0345da3097d4e4ac2319cd315cea203481c7b9ac6d145b4169454a2d68034a601e8d95d52e0e0919d07bedc034ca51a117b2c32cf841e2c3eb78034eeb6ec7db736c4a20415de46730351331d52469ccb4c56d4573472303537c265277e2901e767798f27790355c68a6a55baaaa7e8e04ae2f440358124a3bf1ca03b2042ca40da0f035a5f666988d7af3da5477ec34c2035caddf9582c007e0d3f9cb254ce035efdb6627267b321b46f34b202803614eeb7315ae8ec40d21bf406420363a17f6a556286feab56614bd870365f572eb4532558df392b7f9cce03684ac69923a02998eeb9e0598d9036aa17b1759f4385e27cc4c70d46036cf991097c2f369db19c15304d5036f53091348fcbab5af24d7d753a0371ade3d8a9a58766bc9ba10ad1e03740a21fdb201bf359ab8c55ce21037667c426a06b005f8132d1a147c0378c6caf7ddae695680def88fd86037b273715fcfe85bb6170924ba3b037d890925bbe523ca6a5e68bfc32037fec41cc023512308a09acc8e0a038250e1ade1fbc63e51df8f28bb40384b6e9709772ea6e41d39898d2f03871e59b988f1d533e13e015eb3f038987332e46dee80926de75be69d038bf176748ba0d6afb580ecfa2d6038e5d24323b8fd69b76877f6524d0390ca3d0d64e6b67c1f6980cc52b039338c1ac3fb3dddb330d924d7d60395a8b2b52dca34c413c1e4eda8303981a10cebab1f36bbe7b8814d91039a8cdc9f9b9959cdcbf35fc7a1b039d0116ceaf454f34582d4138ed5039f76c002fe01e9a074f3bc546dd03a1edd8e3b992dd08cfd94968d6d03a46662183d23d264385dee3bc6e03a6e05c480d38a675b6eef8d0ac803a95bc81ad79d904fe9952b1e22203abd8a63873572f855f4ca503bde03ae56f748e09281fbaf31042742003b0d6bbf44894c1570cdf9715aa103b357f4e2fdab27f41fb12533f9103b5daa2bd7b1a9d65e6b4b2ced6703b85ec62c650f4a6d77a4d300df003bae45fd8888c14616b698b4750903bd6b706adb59fffacf19898773a03bff3f88c7bf77b7d74d677fa9fc03c27df8e6b18790318451960922203c5097222ebc0fb242f3f6c8436a03c79664eac2dd2d25728379f555203ca24d1e7f78731f8d16713d7f2903ccb4b9c472ca7eaefcc1767ece103cf461d2a4601a71e5c921a2039c03d1d8fcc3aac4fa707731e2f1a7d03d46d593b02d906ba35eba75477d03d703333ad81d03950b80d4c3e8403d99a8b6ddc7923af05dbb55a50103dc33627ee9cccd47d8f5ff4dfe703decdb91901dcb990f5c7f08d8f203e1698fe74e40fae6c4ea458b1e403e406e7952052e9d92173de232fe03e6a5c0cdf11af8f93582e13719503e9461c3d613e6f62ded0a9dc05003ebe7fa8f38ed09f7c6a7c2b789803ee8b5c6f67ce83425d93b0132fd03f130428a04f001f6f02b4a1d75403f3d6ad8b4eb16e090f67f18561e03f67e9e1faab2ac4b8c15fbcc90403f92814f3a5c0c0914a0d552611c03fbd312b3f3c2d645350c861bafe03fe7f980d6fa72f6fa6440e4df1604012da5ad1b4ffa1f8edc5e0ddea0403dd3c401f800c2dc105a90e0c204068e5c73cbc78550b66e578d43e04094106f596705777385303de804040bf53c731c6ab56052b9baa99cb040eaafd9a2139676701d19f496fe0411624b188ede06780de025e714f04141b259c75c51d288f9dccea6270416d58dd40cb22ee39c65a1ad775041991846db0aba5259f24eb8d457041c4f0a17e4e6a2bbe88b1714993041f0e1f8152b2bcff06956b8a52d0421cec558c9659afe79363a2d8b4042490fc4d3e467a945f84125c78e042754c50dcc799b57be931b3bd7f042a1a2049b4eb8f6408d904ada4c042ce10eb05e3c71ec92c310ef39a042fa990f154ab0392a6f5887bd1b043273a7bc49ffac74f2847d3a71e04353f53c1157763ef07571af67eb04380c95afb3ae7dffb8d0e400c5a043adb6e38468b5e4d1ccf24028c2043dabde0b152910bd01049ad1db904407de5d88bc1c798aac1e7d86fb04435186513b993f32bd46969bec2044626c025dae7070628ccd8896250448fd940744c0b0450aa0f98fd3e044bd602a67903e1ce6cbd76956f4044eb00cb49c405181d99550b113204518bb2e2f7a1a2e7beefc880ea4045468f5e2f8d92b25a0fb1c2d8a6045747d66632079a35250732e098f045a28551e59a6895501ad53cf493045d0a72bd4a71eeaae8871fab33d045fee2ff50351760d83fd036d76f0462d38d77a741beedaa23452fe3e0465ba8bf77d3d7f55ec14a1334b50468a32c26f0268bf7afba3069eff046b8d6eb88eaec53d087a04f2a48046e79545f0b40e95689d88defb41047166ddcd3be94b3c55b46d18af50474560bb61a3e6e99ae68f752cec047746deccc349889a5bd12085101047a3957c4776ee59138db13be310047d2d77509a56336f461c358b6330480233e24b2d2b102a49dc9152d204831aacf46acb41f4e2ebeb10d99048613c4738f2267800d4b11d18d104890e85560f9e1dd1f8dbc19bafa048c0af04ffecf9e154860a9b35b8048f09061591fb0517b050eb52cce049208c75b20fede8506dee19872404950a34d5263b94aeb3a362673ce04980d4f383e7ac4d719ae1deeab6049b12173928d677f89dd57ee5119049e188d8cc6a03ffff2433a3811704a120b2e81b48397157669bc675704a42a88004c43f17089aa906897604a7360d8aa0f530231a8b75c4f9e04aa43443c8290a764faefd7ed81304ad522ccb7c0485c703f77d2593e04b062c7ed39deedcf52cd732e2e704b37516578a345173536c40a423b04b68918c05c85b1c35daee9fad0004b99ecfddc1a6c2bfcf7e260f0f904bcb63c65eba3f34f9666ebb2a0804bfcf5f0f2da85950226e718e1ef04c2ea388ffbe381b6c387cdbeb9104c606c99eeb6f24bb7aa89c4217c04c92512f2b234be054f1c74045bc04cc45154226d308d040627bba57e04cf66d14440836004f49523173aa04d28a47b016ff023a4b19e3c8ae404d5af793ce2643999031df9671b404d8d666a1fb1b6799ad3539991ed04dbff1096d9bbf49527499f6628f04df2977d316f1231fe9ecb779ffd04e2559d0e6b5ec7287607e844f6804e5838100af85e0d139dd91bb75704e8b32461dba91afe4c4b365264504ebe487ea07b12d8f65444af243104ef17ac516b11233e828def4221704f24c92505caa831bafddac18e6d04f5833a9f52b15d9e71a06c47fac04f8bba5f6e2903d4559db358dab504fbf5d50fc0cbfabc56ccb56d13304ff31c8a2c0e77482533581261f405026f8168d5472a06c874f21fe880505af001b0f14ba37eaf9d1ffa9a0508f045729e22457a21e0945d65a050c335228d0cdb30182fca8b7ed2050f7826f713e3d98614f77eec86f0512bec496f2838b4ba1a62c20cef0516072bc216008575eb3636b8f640519515d3245c642a21f5aeea7c5d051c9d59a1673ab0be6c36dd0b430051feb21c97da0ca18a358439c6ca05233ab664a9fb119cdfc45ae8ac405268c182d2aedf23d2cbafe6dd360529df47dd5ca2017b3393c083dab052d34462fb8a6250cffd5f63f15f05308b13ded5d19b95f1772e11b270533e3b1a56825e86cfdfeb3ac6b505373e203e40b0a2696a29414b17b053a9a60644d6d25af2e8dcaf3105053df872d29926287442b36c00ec405415858444b5732b81300eb5e4000544ba1174a80df8e66ef007a052905481d9f1f0fcb995f45f9cac2dce054b8301feff65bcdc92c585e7100054eea3ad00fe799afdd41c90ef910552534a4df672d9d0c575b1dc23e0555be3134842063b61209477f1f405592af03fa5e105f2c6bd49d2aad055c99882b645e0590d04dde9e67e056009f9b3e3d98f22dc87e2bfec805637c4595640f0a86feae55f22ec0566f06c8c40135153c9ac5fa6c54056a666f54ee34c7e992f8ca43db1056dde4eabffdb59219a8188a1ce40571580b4e21685494dd70e82ea860574d3a5f81a162f7463227916ba10578511f66cbd827ecdd2b7595294057bd078573339cb0f7cf18a78ad3057f51b186673e5d39eaeb55430580582d4cbb1994024f7554fb86c3ab058659c79614cf985495ac4c778e00589e0a5f13f926ca17697b4fccfe058d696780992288992c7a7bb92a20590f40d01baecd8ec1e38496e8d7059480973258100725245be4e716405980f06d03d3b12e46f4a4c1bd66059b9f5c99508bcd6a4eec82502f6059f31994b916d376c2034501dc9e05a2c5bda51875c12daede2ff231205a65bca6417456cd963d9fa83fbf05a9f3c046d863d311a2d49b41bb105ad8da00bbf1e09b5c37724c274b05b1296a7147646cd51d1308c423905b4c7203605a849caa59ffe4547505b866c218a6b96c7baf2642ae6c105bc0850d7efa38eb458ef60c45cd05bfabcd32bd8ba99c54208118e1405c35137e8058d293ea5b37bc810605c6f891b6d497021f1a1f725ef6d05caa1db5e4f48a8d82966a29a54e05ce4d159db1ceebbc14ad6715b7705d1fa41344fc0ae7410f5f9c3c3d05d5a95ee193fb87985d1d84e09de05d95a6f650080403c2bc161bf87505dd0d737e2e4f35685447110684b05e0c26beccd449b7fc8de7d4f5c705e4795970a3f4a388d9fc7769d8205e8323cc98f8782565a7b122fe4005ebed16b78395598bc24692ad99c05efa9e7fa8a02027778400fd2b3f05f368b152c2d8babe76ca9a8b3e105f72973806427b2d4894cdb844f505faec2f43b9db7e3c6bcf7e7ef4505feb0e55d259a658b20c88368f88060277968d1e9f9a29dc14a2ef798060640439431964bd1ed1a5e54bdc060a0aed3300749fbe1d16105ca78060dd7942a4256898d019b66908d10611a6393ac35885cfce6f0e37280061576dd25647236413cfb1687a2806194980ab1b50dfa02ac99115cbd061d1e248cf231c9299ba3518db850620f4c98c07bc7dadd72c55bfb930624cd70698edcee3c651c56010010628a819e6ce9d7662b6804325902062c84c6c52200c1f955c90a0c73606306377c5f7db947b82ccd3fda170634442daad2ae71e52b4a26104d8063826e935487f29133befb794c37063c0bab2702b23fa251689716af2063ff27441bde43f47dc723e107530643db454749c2e4a1d79183cd7ed0647c61ef988e62f793893f74be56064bb3021a70a9547353ad050fdef064fa1ef6c0903902e71a96fd3adf065392e7b06c60dbc5e668089dd08065785eba9c77a82ba00843b03651065b7afc1a592f9a3836e5ec03723065f7219c4725d59c004ba53d32b106636b456a75b75520f032e3ee39a0667667fced79f97ce4449f1946d3066b63c9b41dfea18511b8c044e74066f6323dce01b4441173fa6851ca0673648f0bc672637d3d5f5ffb6690677680c038a8e94bc5daa3152e7c067b6d9b86f6dfa15719e44b141a2067f753e58e691e98b9344d74f8bb06837ef53c4565a8cbde4c512163006878ac0f40f861b481bd12b5e4d3068b98a243516084b12c19639b240068fa899ed277b1830fd1666c30620693baa8b4be4bc1958120a30ee7f0697cecf5d520ecfab67e146d8487069be50eaa2e9d7fc5bf72faeb020069ffd675eaf446a6fb025dffc00706a417da3e3e99d14591bfb83404606a834680c5653cdf2a586ed9890106ac53118c7f1e6250cce612e3d8206b073d782507169a7a0fd8c4f98806b496bab170666b085c0a3f4800d06b8bbbbdd938e4cc41222791045a06bce2dbca7cc6e8f9c36dab6737306c10c1b3bfd108339dea829487b006c5377af5f3631f3cd779b33153b06c964fbbc4c83b8aa80e45ff1a2506cd949e5302d95befe8d94321b0406d1c6637e1e4220217ed11ae47ea06d5fa4c01b3e801e75c2149bc1bc06da3058a1e6159f7191a86cda3f606de688a22e40ad5726b59f988b9d06e2a2e148e9d13d1ca72572f000e06e6df5ed840108b23a9b3fa997cd06eb1e03953be2cfbbc87e376cf6806ef5ed0443ea89798cdccce7f0f606f3a1c5a9b5dcede8e84eec9a11706f7e6e48a1ae93f4a4514a4db7e806fc2e2da9f2f91db99fe62dc9a13070077a1cdcecde578232548b114c0704c341ba4a9242e6fda35c9f2b90709110e340dad9957221d04a07fc070d6107ffca974acbb15afdb7e860711b32fe23ea9e0ad9d5081ea75907160786a031f6156f20f030603c6071a5e0cfe7715bf1db5daa48f659071eb6c3c1eafe9ae13e7ccd374fe072311abaf74d4f96728afed2db4207276ec58c05be4c385a71f118c8c072bce121c98b393f8c7da6bb32e507302f92263253af8f9f07137d68a073493466de0b58c37045a06443f20738f92fb8bb3a3672670c5e02f15073d614ecbe25ecbea83c8c4ba21d0741cba46c7f8e4e2e38bbaf2fe3c074638315fc4f356575c49b67e0ae074aa6f66aed49a992d5682b1cddf074f17f4533bafae8b42686ef6f3907538b2bddfb77c3b588e3e43ccfc0758009dd07ff9767eb75c4954e46075c784af024629b5aaf132c84b150760f234024b8846b31a92b8f369307656e59cc5fb7a6b6436277835720769ecbd13d286be05676bb5b722d076e6d5e9e1ca4ff423ca3188e70b0772f03f30bdabc97b5fa76ddde410777755f913beec57778291131330077bfcc085244c23deec192ea911007808662d209fcbc4408d4d36c32f078512473d86640d0997bd0d17c800789a06e8d38e01c27e1f354eb17a078e30d986c69938d0354025183de0792c388efda519def0a80db6e9dd0797587d8e2434f58cfc59f14bd30079befb82759a7bd0ecb53121521b07a089398135168a54baf3b42dba507a525026175c531b9a1f0891844207a9c3138ddf9dccf215fc5cd383c07ae636dcc3affa2cc2a59cf30f7907b30611e2548defd046deb074fee07b7ab0095fcfe8fc3abb5b18c9b907bc523aad08e8880d44cf841dc1107c0fbc0ed509272fd7ea1741f18207c5a7941cafc0cbf9dc84f002a5507ca55b50105841c8d1fc95a3270607cf06246034070a5cdd4fdb2085607d3b8e300205c46056e57bacef0e07d86df1a6b24c5add37f907d938b07dd255119d4235fa053aafd043d207e1df021f727e8805b21ba961a6907e69b057d7c19973ee08ed68b9e307eb595bf9e19c3363a7f300799a907f01a065a956719cacbdc673d25407f4dd05658b6134513e9fd0b4c2507f9a259e0b8c48f912ed8731510807fe6a049213eb320a61beb52d10b080334063f941bd43d5cd7f28f5340808005faf315679baf0b23c61ab5080ccf11a6e420eb29c5921f771de0811a01ceca55311439a33c9906dc08167382466de330cbf404760ec0b081b49427a36b207820f84d209e3b0820215e4df856ca0feed9046d2240824fbd687aaeb02f873e73457e260829d8abed45d6528682c9c26a81c082eb7df44bf9a0fbf38c6ec8c9d008339971540d9cca5953743b03cf108387d62e123f5adbbf328dcfd6ea083d63b4b1f537c506f366fdc9db908424c678c723d20272371168887c0847377c3689f1d9f8b8d54da9596084c24f376291eff7a655611f37d5085114ce113a355813893c45619da0856070ccda5180ef00acc78931fe085afbb0714ee73d746b4de560dd0085ff2b9c219ca56ccc1cf01cb8f10864ec2985e4ba74995398a7723500869e800828b4c84bb920de270b4f086ee63f7de57b5846558b8064a910873e6e73dc77193943cb768a766a0878e9f88801537f8727949d012b9087def74225f08bbf3d59d796ba1d0882f75ad2a805d33cbe1a5d3958a088801ad5e9f15af1f49e7535f649088d0e6c8c0222eeb6a5df8de55c208921d99208a011db7753194d56f208972f33e1ea35cce7baf2de8a6fc089c433d95d0c18bd66265211538b08a159b701e5e8c3d5dd8305b120d08a672a0ebcbfc743d6194faf5f6008ab8dfc191f22cff459c1aba659308b0abc94f751fbc4bb7c819a74d908b5cc09545d1d3128db5381c54bd08baeebced5f737a85d8a2f86b83708c013e4dffd715b4af7901c2b9ef08c53b81f1b1241185545943d763c08ca6594e7ed1f3bfe9bf42dc8e5d08cf921e881c44a139ee16679527908d4c11f97a18bd7d9ff90639429808d9f298dbd7c9d074a80f772108508df268b1a117840d816d9c3f10ac08e45cf717987cf0c5fa9d5303b4508e995dd99adf0e828f8f96332bd208eed13f6589e77ec8e2fe1ad0f4608f40f1d405b354d82247b65c4ef708f94f77ef47370104fc9bca9864908fe92503769980e211ef3639d4e10903d7a6ddd41947a26cdde813b6509091f7ca78e5755c387c0c685830090e69d25995910f3b0d87b7e37770913b6a8b8dc6db3e8617ae49c210091906008a4ac30924f45dac56c9e091e57da92bd5b57bf0f9c5881f970923ac379705bb4ba3382d73cad73092903185be9e7b5394eb127213e7092e5c7da6242b2c7aa345d25e9860933b8683a62db95c6447d152d894093916d8dd481f8878e1d79ea5c51093e77d05369b3974dab305945c010943db4f6150af7a8da788dfb97c909494156cb794b1c130eb98f3a259094ea9e75652a38526429f005c5a509541501c63e7fae3a157d28d1b1b095982a6df9115308d1c75e204d68095ef2d76690ccd9b5de1d036df62096465941f7607211fbe67a602e240969daddce6ae07f7e9a6e7a18144096f52b5378af5a83f17bc5443cfe0974cd1b1ee327a4f9bc2a322aa42097a4a1048715fd2eef498ef624ff097fc995782453c292422eae8283509854bab71db48f92ad71a94d611a098ad052f965d8948ffd44d98c4160990578cd283b2d107b2bb4d88fa10995e159c0e462714df91b6092ef1099b6dba88271008cb66b23d4594309a0fcafebda4528019989d87391109a68e3aaf7baf6b343e1ebc05a9309ac225b9677e36b556d05e26c12709b1b913642a1f913c345c1fe595209b75262dbdc0ecb2c3371539a5b809bcee4ac0c58b24b540c0e54362709c28ccbd60c6040f223eee6348e409c82de6dec40db72d7f2d7f7119d09cdd19c9ded8951f415212352d3409d377edd67701309baa13398732109d920db4b3b9dcb45d102a8ee30e09decc65bf0343d96606e7b58dc2909e47a8df482561ad2904d1a6b3eb09ea2b54ae597703679f3310f04af09efdebaaf154a4944590a12a0fff09f594c0b92e3655a96672876ebde09fb4d678f08259880c8543bf3fab0a0108aff2f247be96bfcc606bb630a06c69aa726d2ca8ba862ec386220a0c87286dcac41086b5f08b57c3b0a124a5a08eda114b1999cac0a6e80a1810303a89384c85235fd4443490a1dd8abc48161c2ef078110f03df0a23a3cd68a3bf9f5901960da679e0a297195e8a77e8f99a0a42ad9bfc0a2f4206062d1614d71a1db39c5f50a35151e82be08b36493991b956f60a3aeae01fcca405a26548ea64db60a40c34b9eb3c0b1e9e969a41bf390a469e61c0b682438d7f0f8f6542d0a4c7c23470016e6f578f8a9eed370a525c90f2a37708e2c3476367b580a583fab849b24d8e01d50cf51a100a5e2573bdc8ebaeead6f4dea93bc0a640dea5ef59f545c1348d470a530a69f91028d0db301ba4b383f076d0a6fe6e5dbf0c15625a8f7f57aa700a75d76c38d1b97a6c1e0dc7116450a7bcaa3ffd62fc71dbb0ef9d720b0a81c08df14653965b6af0d40bc5b0a87b92acd4fd60f65d93109ccdcd0a8db47b5405a8a74c931975303020a93b280455fbb852852bb40cde000a99b33a613abbc9ea1b467eb72500a9fb6aa6757d1bbc8e0ecb139a1a0aa5bcd1175c5ed557890bc2f71900aabc5af30d1bbb84d21f348c777e0ab1d1457324f60409442fa1bae9b0ab7df949da68e0fdea1e598687880abdf09d6f8a34892ddb6d848d1b30ac40460a7e687f55ac3068cd87870aca1adf05b4d217a64c2986950700ad0341947d0c53af775b7038f0d70ad650102cf8395f9d90f55e254640adc6ec473cae94d165a11f79fee80ae29036daca2f87e2699c5da51930ae8b4682058c32b72993aa0aca4b0aeedb5902ba74a83908a3c67df3b0af5050a4013ea65e882bfe8cd1280afb317c966a5d49ed15a5309b06c0b0160b0c3a3552228c30572e07940b0792a7858464f3ff4181b1c8f680b0dc76199b2e72fbbda3f2718c130b13fedfbdb3b9c85c8104b7c61350b1a3922aeeafa2fcd5817bdf31650b20762b2a9bc1379fe403ecd322d0b26b5f9ede7ded6494673a91e3d10b2cf88fb5cf95d0f2ea3c7ffd9560b333ded3f315749e91dc6654a9c80b39861346c97e33b32bfc07ef1020b3fd10289320aa8e096fecf998ca0b461ebbc2e25d28972ae9f11fc3b0b4c6f3fb02ef1b7edb2056e216de0b52c28f0d491ae81f26e3c01d7c70b5918aa963ebcc1a2540356600ce0b5f719306fa079431e3afe83f8d40b65cd491b4132abd0f606e13d8580b6c2bcd8eb636ead8662dd1e94f30b728d211cd6894918faf9ce07eb30b78f14480fad5381ed27aed930570b7f58387656b6eca26b17b9b528f0b85c1fdb7f8758d33c021200437a0b8c2e9500c8bd462c03088be99a00b929dff0b8a5942f28da6f756b0a0b99103c92d9ed8ca1bd4d1797f780b9f854e512db0ce1879a2382af320ba5fd3500d525fd853da8d2dfe5d0bac77f15bf8d5eb778c95790f2c80bb2f5841c9a08b784cf7e243449a0bb975edfc927f2a8dac457b7d3dd0bbff92fb5942bf6b0f986feb42fa0bc67f4a0128ecdcf986ae4bfeec20bcd083d98b243b8d402ccd4074860bd3940b35690f715a602e3ddc89c0bda22b3905d44d082261c6fefc740be0b4376275a7403b35b8a48a33d0be74897646f816d8c9a47149b7090beddfd44ede5dd1bd10c692582680bf479eeda2bbf2195062cdc4be850bfb16e7be96d8a2c7df2377cd37a0c01b6bfb4344667926fa7759c80a0c08597772edc5709c9c789b55e6d0c0eff0fb281ebb52c33d1fe9fbfe0c15a7892a83e011b71e77221b8990c1c52e4925b121ce31db50e508c40c230122a142f1e3015e8ea8799140c29b2440e4aa788143de6a491d180c3066499054cad06dad17d5703ea0c371d33de171a8ff4ba0e43778670c3dd703ae1a340020d1984e891db0c4493b9b6b949fcb9664f28b0fed0c4b5356ae21dc2768ba2122908230c5215db4a536df2309c3686f63ad0c58db48411f3d90d0009b167da720c5fa39e4827fad1286aca8c791510c666ede14e17ddab237f5e9e24bc0c6d3d085c907dd50ee99187912c50c740e1dd44a4775c8a4791c83cd00c7ae21f30f473754e2cb6ed7847f0c81b90d27449ceb3ab9be36817640c8892e86bc01791f912ae834bf6a0c8f6fb1b2bba5f1d175fe0d8554a0c964f69b05b2f7371e3b44ff8a210c9d32111891765a00752bbe4baef0ca417a89f1fcda4c78121f2a06ae0cab0030f795ced88b5eb0996f90f0cb1ebaad5510fb099ad9ee6757240cb8da16eb7cd7b7a21e53612379a0cbfcb75ed11d5c868c7885173e510cc6bfc88cd5d576622bc1fcc3d270ccdb70f7d5b745e4924652b1f21c0cd4b14b7101d75ebefc2e0dc2e7b0cdbae7d19f45fb90616ab8d07e180ce2aea52a2a6019e7964933f27450ce9b1c45366d18ad4865a57cdd7d0cf0b7db4738084b532283afe04540cf7c0eab6f76892c8e8cd49f3be10cfeccf353c91b3ab2379599796b00d05dbf5ce9bc251584c8f3dcd7630d0cedf2d8282d95168de5fe094250d1402eb20f10ed8401a9c530bfde0d1b1adf5942ae4db6b329a06316b0d2235d031329ebe441f59e79a0cd0d2953be589f71a6c74a6a449af250d3074aa7f306b3f466259d23e3840d3798955455366af75b64a939bd90d3ebf7f87459891504c9e765e5900d45e969c7012560312ea39cb3be00d4d1654c24ef27738995af17ffaf0d54464127bd4afc5531c6d0e37750d5b792fa5a16319a58cea863449d0d62af20ea170b64b860d0c0f13e20d69e815a300642f3ef0c902cf31a0d71240e7e0590c143b5fc9210b270d78630c28946a7cf7598779f3de90d7fa50f4fe033ec26294f76799d30d86ea18a0e14bb76844e145f0cb20d8e3228c854df871ed3acb671ec50d957d4072bc9ece50aa08d4994930d9ccb604c5e6d7f78d67bd82479f0da41c89014416ab59a4d5bf64fb20dab70bb3d3aff09e6b8c0f07e6df0db2c7f7abd3d76d58f581a3d95060dba223ef8624f1f7efcb342cb2d70dc17f91cdfcc6295d21ea3cc7fa90dc8dff0d77bff852fc5391151bb10dd0435cbf7ad33ae31ab061a0ba80dd7a9d63055e06713790bbf8d0db0ddf135dd42b3f2ca95dd793e815f0de67ff454da3291246977d1e6b4b0dedef9a5c02da43a8a99333e8e600df562509305e44ee19c836451fd50dfcd817a3043eb5ce6c87afbdf910e0450f034dec8fb8af595a11a4ce0e0bccdaf1360596293cc128693860e134bd88069cb4caf14549ea28210e1acde98a98f6804bbbd01095d4f0e22530eb7a11a60d95f26ac42b4d0e29db48af1e320cbe6cb0ec0abdb0e316698186a519c42cd6a1dd2b1e0e38f4fd9a9d57186d1f301db5fa10e408679dc8c9b5d7c24dc80c85e60e481b0d84caa2e910b42ef08110f0e4fb2b939a6ce941c7da10f307ef0e574d7da12d0c38aa1e5cdd5635a0e5eeb5b612587439300af33027e10e668c531f14593237a3706bba1440e6e3065803939fc4ef4fdd2a7f720e75d793298f3069e1827ea45f6200e7d81dcbfcc425585504f8f025ff0e852f42e76124daef448f6d6523e0e8cdfc64478ec71ef20e781a165b0e9493677af8bcf5eb1cc8a3899950e9c4a272e7f7999f04575a36dc5a0ea40406026574c96cdd517d981120eabc10499bc1ff5aa0805dab77f00eb38123974dbb501a2533b0e4b020ebb44639d9d0571914f7c9c092290ec30ac54ee4eaee7d89cfa6c92890ecad4494d1835d83438ffb2ad4dc0ed2a0f039e13d2b6a9bc46ac35570eda70bab6a1942bef0760a31cff50ee243a96471b9adb8c3422d25c8e0eea19bce420c74b6472077079d890ef1f2f5d634208a330a6e755b7c50ef9cf54dae721eba176c774cfbf20f01aeda922acfecaf059a665f34d0f0991879ba585f2e8ea43582050b0f11775c96b2a52751205c969c8140f19605a2262433f3718dfbadbcc20f214c80dd78d93318abf791043900f293bd1666ef1e3a1de8c64fcc740f312e4c5b70d8ace21ea28fdf2870f3923f25a5e47e7cdadb01453b750f411cc400ca175a220419a4740b20f4918c1ebf9ea94c40d11852a7140f5117ecb8e5df40af2e1b5c730b60f591a4504383b5a8c217f04e71970f611fcb6a4d1b5d06bef9f4da8530f69288087322059f9e202957b5680f713464f6a61e0288b0f302132f00f7943795418c89e3c9c710419baa0f8155be3aaa62f13f8267b17e6710f896b34452b6c11c973e3caa2bc10f9183dc0e1c4d2cd9b11ec83e69b0f999fb62fad073a5282fd69f34de0fa1bec343bce0a08fad3d77f7c7f0fa9e103e3da12c78f4883400da080fb20678a941779bc4e76a13238a80fba2f222cde3700aefdaba0b5f420fc25b0107497433469460723b4f50fca8a15d0c9fb1c616a47eee2cd30fd2bc612153ed931eb2f029a0eb20fdaf1e39088708f76bb7d3c0656f0fe32a9db5b5594d05cfb50aba6bc0feb669027d4da5e2acdd6f799d1a0ff3a5bb7d8d30af91eba72c85a480ffbe8204d30507c4442f2c3b452c10042dbf2cbb923254cfad11e66d9100c7698b1d75f48439d9eaf166a91014c2ad71d6df032ff7747e02f93101d11fe01b7a32df27ccfd5372271025648af62154c13818c8ffc93a3102dba54e365607cb6e62283d17b31036135c5d7ea371962235eb5d37f103e6fa1f811177e22636a254a2691046cf2646697fbae75bc7e8a909b104f31e9db7d14d9488401c9ea088105797ed49e93173b21f03d7d8ba71060013123f2fe4f7c19d9921801e10686db5fb871e90985f70ce08b001070dd7c62395bdf264b749c9a0fa10795084e944527f04fb2c6e013de1081c6d021891d597e4ef97a87734108a405e9b8f01f92482b6d40faa01092bd30e7831c77fc56e7654f023109b3d4795380b600dd8407c9667b10a3c0a334259b7e75e6bf430cab610ac4744536873a912b113a0d902a10b4d12b81c1c076e56cc37db4fc910bd5e594d96dfeb43a6fdfdf591910c5eece44f10d13f29da7412a0d210ce828af57d0b9a4723b2332078310d7198fec8ad34764a767253308c10dfb3ddb70d3b7bb604bb168cd6110e85174e199a699bae15cc11099310f0f255f867ad64446399a02c63010f996818750ca503c28b62998c2611023df819d004ca1072c9481bd9b110ae8ba3b019c6ee0999bc86dbf6111396c875a2b43984dd78c27f107111c48235410fda38cce44102bf531124fccb604a63ba4f8c8f87ffe05112db4c123ecb628293dc6e993f901136700528355432011fe52368eef113f2e97f600d7a933bc7bca58c0a1147f07a15cabfd1fcce2732f85d11150b5ac0fad1c3e7c7ed68fe4eeb11597e2e6b60379e73b897b72946b11624a01b03a4283d355d9aeeac57116b1926652efe1c3a1157d08edfb1173eb9d10cf66df7d291923d3c81117cc16639495f3357bb247aef6e111859a8264675a045cf5b9c80d12d118e76f21790055449480c0d61d4f119756b5d7c5f4bdced39d1de8ba011a039ce29a74bedf9717d1790fd811a9203b916d691346b1cb028cb9811b209fe92ec8f428e4eea4678e0f11baf717b19390d1d7a0f19f625d811c3e787706b79a938b0e3dc5878911ccdb4e52173989db9e48e93e45811d5d26cd8d34e4b471cbe68060b111decce386756e0f06e2125c6393a11e7cab2dc6c316ad0f0701a6b0f211f0cbdb5bbebd8944bb17b65e42b11f9d05d850c6e4161370294397c11202d839d88c8024cefbbc5a4133a120be370d60dba851bab9664eeb331214f202fcf6197003ed34de02217121e03f0cc4277a2e95347b62efe81227193ac286387591a20eeabce21123031e15deaf1bc4cf510a86b5e712394de51c3015a1a05a28f4e29a412426d467aaa9c779289d581d06aa124b9005f644ae80b877551a728a31254b6240b7d4db11f85e0af80fcf125ddfa13667ff673342ec5022bc012670c7df2ac761cbc9800528e39a12703cbabb863b101879567e21f1a127970580bc457e5c428fc24c7c831282a7565dc900425d38c8b45a351128be1b62b893b5d338800541327812951f77ee8c8d8b8b8bfb8fcd389129e609c1feca1c4af45a7d4a6c2b12a7a5233854f31eec58288a453bc12b0ed0db00276459dc74dd3401ab12ba385bfec342e85ff6fc67d976412c3870e9bf63d238d970181e7cbd12ccd925fe8abee2243926615727f12d62ea29d0041392f61a87fb05b012df8784ed6605bcd8f486085927912e8e3cd655abfcf3df4518c62edd12f2437c7a0c3de926997c1d8067712fba692a03712dcc0db39f5b387013050d104c263f127c95538236ca0130e76f5f1b2d9c028885b019f5001317e4440443ba1a6f83ddd8e3bf4132154faf6cd2080d51c404292103132ac91b3bd05fa4516001f878343133440a5455b85a8ab1232e430959133dbb9985090540b001dfafd5d59134739f86bff5ec56b28372f4ad4a1350bbc26af0c94878491afd8eeca135a40f7f21adba194e3b74222c831363c999714635778e529f521b40f136d55a757c62844ad0cc6b8bc42b1376e52214786056bd0a8015e7fd01380780a15c48dcad363751eda4da138a0e5fc99c0d84f14c4cd927e091393a8239d799223a4ac6ed249e4f139d4555fe60ccefc6960390b24cf13a6e5f758de16c877fbfbb7fd12013b08a081906190b7d138849d882013ba3188aa75767a17e007022c08513c3dc797850741a8279f5f87342e13cd8adaed42a21629b309638b28a13d73cad737e8494c8cafd89fa48d13e0f1f174bd3c9486fa35806b02513eaaaa75a3e30bf37a8a54c2638313f466cf8cc6b63cde38eb41588fd13fe266a74a1b9839660d8f64095a1407e978799f67250219ffd68caf91411affa0314d4995e462036a08fd141b79ef77dba9085f349baea44ea142547593e51c60ff6474472a4e85142f1837bc58f08922061341046ae1438ec8b5756794aea02744c992e31442c4547432e5eba7fbf92d6b684144c9f9377599980bfc95253945ac14567e48c4b87d5ce7997da4ac28514606074bfbfa9cd223219c6eb1d1146a4617cb610ed48ce0c617241d314742f324a101ce722e6665145786147e1bc49dc16da39834067fc41bf14880bcf27ea6c8c6d61f7c6680c01491ff524980ffc05eda9101f6b28149bf64e62fb30b25142c6f17887214a5f0c3d44ed4e0dd3b8ea0cb91a14afeeb2fcf1368d9ca7b2083ab1c14b9f01c3bd6bd745bb26a3b51fdb14c3f4ffef7297824fe3b4038710d14cdfd5e75b6618d779feb52e8e0f14d809382c11d00c4480c789541af14e2188d6f7257cdb3065604f4ab814ec2b5e9c42d6b1f22f09d69925e14f641ac0e6b3c63bd9666a4df38715005b76215033128cca31bfffc56150a78bd2fd2c82dba966f143a06d1514998194501520c718bffc2b280151ebdc3a8a0e810d77bffdfd75081528e583c6196c9b964d360275ea4153310c24588d497976b24d163b5b153d3f7f7f3900d662a1e56363d29154771bbcaee29e848141991f6c6d1551a7777fe688e221a3502063526155be0b2f4da002524993cae6c38215661d6e7ff9c428e6e360b11541b15705daa76f00447bb42b34b7e242157aa1672edf938d87e0bb964bbdb1584e8a4fc6391893acb6b9e91df3158f3364338f1320ffe8da172009f159981a527eccb695c03bd51e6c5b15a3d3682c7eb47f50a1438c2d0be15ae28ad93bdb865ac6092d8ea91b15b88175af9959e5abb3ddf240e8215c2ddc0d1775d730dd292e6f75e215cd3d8f4a337213c1d3b4e4b21c415d7a0e16a1eda4b4feef33c661fc15e207b78100150a22f2851e04e2915ec7211de1286a0d60b3b5ba5ecc15f6dff0d00621b7ab0b97bd2512916015154a4ff104a4d6e0bfc7e10d160bc63daa955ca8065dc95ab701716163eac2dd49a788620c4ce192601620baa07b3b8fc5674cc30675f06162b3a1adebbde08904062dc5f9eb1635bd1ba3b9ab3f976834264b0f3164043a3150b4b044ee6f453a8f60164acdb17cf8e7aa9c470983c2d5916555b47253c2b63c0ea4805d8b0a165fec6456ffe96737fbf53b27945166a81095adfc7214eb7d5a378c221675193678e7e5679be7e26322367167fb4ebf89489b37b8904bf6d52d168a542a20d1c762b395ebd57f75a1694f6f137fb28fe6705ba21b63df169f9d4183db59887c1ae53b4d6be16aa471b49abcdcf9b2d32639323e16b4f47ece146dc9eb283e2262b6b16bfa56c552b3df6b10674148054616ca59e4227408c6f79ec63d5938116d511e678e0080d6529d08dec2d116dfcd739acd8e7563f165d7e18cd16ea8c8bca07b101c3abc6ff77c8416f54f2f47c5f092f911fbe2764b91700155e54abe375214eef075c431170adf1930c8def5eef309afe404f1715ac601b97a102a6261d4e5957317207d3353fdf9ce4ddf698fa3c9d172b5193184c75803bf9831dc91381736297fa63e05eb2205c6e19d4b6174104f93af7ac4cc0d0dfcffcd2d174be400130823166897b2289d8f51756c6946a6787be6bf9be6c12fe21761acb67c77049aabc3c0256f6ed176c966684007ac461baf0e3a6fd8177783a4bb362c05509eee5914122178274715bb264ce7fa5cb7dcc211178d68cc9e772638a7c34fb577e31179860b6bbedd00e7919d44cb4ad717a35c2febe6cae0df0090165634f17ae5b386599322569187277b1b9d17b95dd05fa27e5efff5f2be3e71d17c463f810062f510bf36e19c9eea17cf6dafac2d763d34ccd5ff0bb3017da7af768e6e02be0b289f82390417e58bcf7a66003f998e42f536c9317f0a03814431a137f41f2f8acd8b17fbb831697acc24edb56a7215c861806d3bbac6dba487d9474b277ba31811f2d70ee0382a86abee8e11708181d1583c1f9f3db4ae11d6c8747d18283bc1f645a066f0cb41aa961c618336591dbb0a07975040539887f6183e92f3a18ab10eb94ffeca9a9811849c3e77685942ed8cd0a80fcdef1854f86d88b4bbb6e860b30e047a018603086058cf42e4aad513228c5a186b6c3119e40fa8bee0e3d47d9711876ab6ef1f090b551bcf02b3f5621881ee3fb949555a5842f7bc9d87b188d34a39ae5421e9b7d41411241118987e9ac11aed1fdce7d19a23a3a18a3cc2555a04936db0983134577e18af1d43818a5128fdd92af0a7ba018ba71f56d4cb2e7d296afdae8f2b18c5ca3b40b97ade7ecbd6f0e85bf18d126152300bf4d523461241e69e18dc85833ab04bb39f58d6f2272ab18e7e885adb34c4802b3158126fa418f34f1ca151f97f403f558ec143818feb9483a3143a1df67fa74353c2190a27089c527e70ad45fdb0041381915985deb130cd84d3b41e044ebe19210d48492c0cb3fff77ed2848f5192c85c7d8b2029fc903cf38d9ea7193801dcbb1485da1afc2fa1bf44919438187111dec3532a975735f7d6194f04c6faf2f61849396bd57883d195a8b9c98127a90c5dddb98d51c5196616080755137397264a3ade4811971a40966ecc98edc733310f3e41197d35a0d464c0ec07ec6464647f01988cace6ca0e522a16f00c70effb199463924bdd95bbd2f26b1c4e44b199fffec8daf52a6e6ee19abcf50319ab9fdd4d0268bee154f206e6d2d19b74364a41a9e615bc56486c196d19c2ea82ac92e016cd9802a5102b419ce95377f5ced4c6880bf5b945df19da438334c1051fb2816c03add5119e5f565e45d933c05f656cffeb5219f1aadfa526dcca209031e1d180519fd63f08d66ad71ea189b1c71ec51a092098b2bc046e9be8bd249164d1a14e0d82a1ac1b572039163729041a20a4af07cb532f0ecf495f7449e1a2c6c1d5f6a6203ba73533806bb41a38372343e87ffaa6ea4984af2e61a4405c0c789d4ec61e0ea2fdb7411a4fd7f5fbe5cc489d84ea198ae6a1a5badc2f1e6c2af7970244da3f181a678727b9c9b39e74e63b58d79901a736424631de73133a449b79710f1a7f44b8fcc49ff63e8bb36fc44fa1a8b28e594f0c8d7e97a8e91992a51a9710aa3926a31987ad6a91d01e01aa2fc06f63b7469180f7f20b6eda1aaeeafbd855350592e77a4263b5d1abadd88eaea3dfa025842ee57e981ac6d3ae38c0f76d8f361153341ab1ad2cd6bcbef8708abb937f87b05f1adecac1addb7e6f85a0e14f854851aeacbafe73989d1e960dbc863ef31af6d036800d1e90bffe53228269d1b02d8557fa829f951480865f34fd1b0ee40cecaac016741f3aac93f8a1b1af35ccd02ca97d68f0194468761b27064525ebb7cf877856d05f4c41b331cc5fbee29c5eba176cafcd441b3f36df52dfa56447ff98923ffe01b4b54912de241b60b1a435c3133a1b5775db8f645740ff6fbbb1923051b639abe79202f7490ca23befb7e31b6fc339ec1bb4304e7cf957599581b7bef4de8a81f61d48a98ce542451b881efa6e61aaba45b955ef798661b94523f7c2f3f7b80a793eb32b4c1ba0891d1042265d39f60a0fd0c231bacc3932815b78a25a7157e7b4211bb901a1c06f0ab559d997b4bad031bc54348d55ca748150d6eaed91e11bd18888623634a812270d88c9d4a1bddd160619c2a96946f23cdce07f1bea1dd0cd7781a855d2960e122371bf66dd99ef963d681ae4bc8328761c02c17ace9add28e679852e7ca111c0f18b4541c8c7988a886c0026e91c1b738626865451c1287107d42e81c27d1f03c270be111dc100c20c371c3433f28a94300dda884fff509931c40998d06a994a018a5d391895fd1c4d02bfa48915865c93e3c56609e1c596f8a579a48351eaf995a13d361c65dfed128a2d209ed8b4ab6b9351c7253e7c74ae15178f41a496c6da1c7ecb7a671350141902586f5a64b1c8b46a4e25ee4c33966f3e352aeb1c97c56728ed3cad96038195301a91ca447c129c1d916fecfc582a4c8d1cb0cdb2d323d154f49e2eea679481cbd573c129d8506fac215a4deb531cc9e45cd4fc4e6ac8531481a406a1cd67515065034cc83cec0c27a5901ce3096491eb9f1333dfcf299585e1cefa14b626306699017738658e7e1cfc3cc9618ca9035c6b702cecdb71d08dbde78803cff7a50df46069001d157e8a8f96a366da514059243e01d2224cd8e699b4878fcc0d02f2ae1d2ecea75bd374f292220e6c02f9a1d3b7c17ddeec549353946a9f3b981d482d1efa16193a65f4c5e6eded21d54e1bc94e3a94ff3efb4919a1f41d6199f092310d5f347737ee1408f1d6e55bad516f056c9701ebf6d1fe1d7b151b3fecc42aa05fc091b10bd1d87d811b44875de54a3904ea32a31d949e9e12fe21ae1fe79834523521da168c03c1fc75683f0b623241e21dae36780efcfe7ad8d3fb7d93f1a1dbb07c56a22ab2aeab90b72deb671dc7dca82b5ab287d249b57bb8e221dd4b5202fabaf8832f558015c13a1de1912d5358a7dc0a32d0903985d1dee70cf71e0c0f03aefe38cfb9611dfb540665fef51200611518c20fb1e083ad209a9c8b27368e79d48f431e1525323612ffca4dd15a4f910861e221326c3a7535e169652cc56d161e2f04af8a0e2722e28358b9d1fa21e3bf9cc60293f43d46ab10abaa0b1e48f27d1c147648883f780bf33491e55eec19325731c945fd5c589e631e62ee9999eb5f384c5fcf5da999f1e6ff205042e9ceaf0a88a0d92e2e1e7cf903a4f07dc6764310ca94aa31e8a03954e6af92d1228d4fc55b691e9711b9d2106300b377346b6b29d1ea42371008b227497e64af454cec1eb138baa9bd690125e63d7085bf01ebe51969cc0e97a37c8fca6406921ecb6e04a7e68f4803613addd84c81ed88e0498b635c2c981f4ec9b23d1ee5b1963bee5fb178cc80105a28e1ef2d8b95d83eeeb6f3d88cf9b47a1f00036dc8a1dc1d85ebd42f15e5e1f0d31b347a8eeb2926de3e2b05ef1f1a6389a42f74df895dd7a3ff7031f2798f0a700fbd36d75097fb85081f34d1e8181e080b36baf0ac2e7931f420e6fbebbcdc9dd44ce4a0093d1f4f4e876143e9b4b30589435cd111f5c922ec5541994382eea4b1e3fb1f69d965afbdf53995a71eb90f1ca1f77242be486a788e91708a18ef6f1f84728126e6a7a88e176c024376a1f91c4653949725590047c29258d61f9f19d7dd4d435d7000a98cdf3ee1fac72d8d3c2cf3d6ab0d71ac93141fb9cf67dcacfce7693d4e7ddf0e91fc72f84b7409facc923e508596951fd4932f21e4314f2668c6ad7c6761fe1fa66da2f8c3753b449d031c251fef652b9ceba5d2abed058b772f11ffcd37d26124916e8de247960d34200a455b30cdd12caa7a97d2921fa2017bac57778e440da4e6200bfa17202533bbb39e2e7d16afac6117dea2032b03d9df81d275141c1eda5f212040304aee7099e8cc5c57cd1ec40204db3e35c20c63ca2e9c55529ab2205b3b069d50b706064eeed2b2a912068c5b46777304e5defb16445ed9207653ec6f39612b73e292527fa442083e5ae686a9fcdda6651907b86220917afa060c25b7b5abc5609c5f0209f13cefa4ccc1c15861477492a320acb02cf688c8670a92fc54319f320ba5013ab4968eea26c52e1b2f3420c7f382c844d1ccf6735cafe794320d59a79fc5db9e378c5e44c5ef2720e344f8f5a32807aaec3b3f4b30220f0f2ff6150305969ce7211d3e5f20fea48cebcbb1c2fa7e226620a39210c59a140a813a303611c8f5a7f0211a123c0aa303a09d4829356a64f2127ce5cf3a533a9a7fbd75c7885421358e03a4c2181b8dc7ff9a3bd932143512fc637a616a18d3e5202644215117e0ff6e11fc42de28735406b215ee216f6f78e17f3ac6864eb4ad216cafd1529009738b08437633320217a810fb71ceed6b073435b4c223218855d1c8ace3f1cb44e2d2756ae21962e172a7788b4919e2894bc90b21a409df7edd36d0626710167476d21b1e92a6766c16695ce7c55b39ed21bfcbf784c534e2efc335fd5669521cdb24676d197025fda2371501d021db9c16dc8ca7063a137ee51995f21e98968541e9e1413ee4c5e3ee2a21f77a3a7ad6efc27136b773527a122056e8ced2c0ad26bf94eaa593e02213665f46bb1a16830248892573d222161b12247c586ba4d1cad966a3222f608219bbf38238c5c19376c65223d62d1c6278a3e8eb9ce015562a224b689fbfc03164d054936585ce2225971eb9de113dcaf7e04b019b0e22677eb4f70aa1c5c070e36675d6c22758efb60e2529f14593ac120cc12283a2be7032679d5548a694a89c32291b9fdb8e9ae2f8eca418b5255d229fd4b8ce1b42b2ce5c5bc6e8b1e22adf2ef41fe5354c7124858a834522bc14a0a5ede325a39ca5117fe6322ca39cc8a688d5931f27cf6cecea22d862727f1048b793d18a202b7dc22e68e9212aa2b3d9f47a7e1d80b222f4be2ad31e2ded1a7339e6144632302f13c4d76f0ccfda3e82df7984231127c60de17f19e70092d99c3e9231f61c79fad13a6ead2cb07e49ea232d9f408d4add6eeb937010b430c233be030604dc456a4cf49c9ee573234a2496a16a2e1f93f59968de93e23586c72d875c38bea1da2df92a4a2366b7c48c6735b3b1cb20495bbff2375068b4356038b53b4680bedd5e238358c6827a3f9ba587ccbc8f9072391ae75ce2c55ebada86393ce5c923a00798a9e4d21c46d4eb3efa3de23ae642e983c25b5cea60126e8dbc23bcc4371aea6ea809cb2ec84177523cb27b1b2c73dfc68e89b742081b23d98e9ddfc95ebad8f158b9cd6ae23e7f8fb21069d0149d450ccbcc9f23f666c8f4b38d4e164bd66eeb9ab2404d806d82353fd7799b53809e2f24134cb447c76cfa2ff36777c94032421c4d0bf2f73a1965bc46663a932430405bb908eadb2ea10dd3f8e78243ebf54af1f0563f82fc00742d16244d41bb1a5a6e4d9e63e8f8606bc245bc78e72c111b1b4fc1586bfa97246a50ce2f75e5992b4a13aba1fa02478dd79c6b8b31820b6dff7138ab24876d90ade5df9e452812d5b6548249601125976367befce072c6367324a497fe3cfeb29c16dabfbd979a924b33253cb304873529a43860976f24c1d01275d7b024165dc2c40cf7724d07139addd2fd849a356aa8de6724df15c8e34466506bdc94cf2c8dc24edbdbf852c15a86d2e7d2d8067c24fc691d01cdee52667d7e1a67e1d250b17e0c67e5a475b1064b3f25cc2519ca0a3fac486e2e0d1237a570a25287f98d8e0f838f609b72c10aba2537388bfcbfc578d8e5246eb146e2545f4e31505f4689a1077f6bb20e2554b49d8a8a7dee056c0773528a8256377bac53ddc1260d0edd2f7f0025723e3a2c29d6b20e580a35448af2581081b2571506389668ec2a1978258fd55d16501395e87f746268394259ea5ff631a9fe70dd04541e02fb25ad7a016f3df7b1b066b391259dc25bc51629d3f6dd367f35bc12ebcd25cb2c224ebc73aae4f4e1e3654be25da0a3fe46a674e7f1d508ac056b25e8ebbabe1661fb43ba3cb3882f725f7d0923aa506bcaddeb5bd3315a2606b8c5b812514d32047264eb8782615a4549371652fc6cffbea706a72624933e28ec5d029499cf1829fa526338581d3c41a0af55487c5f03ba26427b1eee5013faee5e2e97ef7e226517414d1fe28f04dc0aa2c2232d26607062d7526dad945b249cdaa77266f700855e6fe0cd663ec31b93aa267e7304a46bcdacbba7f24634e20268d795718a678d7c8e28dd189632269c82ff077215a61b7d8f93999e426ab8ffbc4bf0559c0ff04b13918a26baa04ca392c5f5d35f397ca408e26c9b3f0f607c4108376a940f1c7d26d8cae80d4d2ce03aa889256387f26e7e53139a6c083fce3839bee1de26f702cbca6ca48734070749d9849270623b70e0b36a10db03fee2f7b1271547f25202dfaf94666974a4ee027246f7ce2e7e6eead12ad214c5f627339a560c62456b21a41e8e57e092742c87d192d79b1e1b4ba0e862d22751f9f153185bbba1f877e8e7fe127612eb20304f11503339fcae947e277066be70e84143696985b877cee277fa215e3ca2a66abe8bdad0c23c278ee0b7a1c53617c6cd9d0834322279e22a2f0066e84b68790c2323be27ad67d712cd33c9a5e1653e99d9d27bcb0534d6b118797001860af9d927cbfc16e24394b8afbf30452e0e527db4b2112cc21c251c4d8b42a99627ea9d711f8bcac5269b36f9cfe5527f9f306481b262b480f775ad2c8e28094bdfcb242574ad0a10c7b0d5a2818a7fce661ec4203069ac55f2812828075cd6a0a79e1c4456b9071d6283769fed7bd65861abb38dc49a212846cfe224a5ecb07fd3ce16557a028563905f758949348d2d2c99a7502865a56988e41da93fdbab542b8442875150c116789f6a95f3187ebcdf288487ecc811f5cd75be72bd676272893fe0ae32270d11edb08573764d28a3776597e7d73a5940a891d02e828b2f3fc1ac0ab5ac0856753373a228c273cd9f1aef60a66fde55a4afd28d1f6d95773ff5b2c64197dc098128e17d1e75586b7ece89af6fbde8928f1069c2963d2aa880edf8461e1d29009351a340bd2db7dde516ba5622910233e11a877ceed0aecc39fcad291fb660a262ef13c2323a9bc6a66292f4cb882468ac9eeef1876e0622293ee644dd3809d1b68511892bd88294e8304de2a5e29dac5d41379bf6295e22f7af1e893d3a2ecb7f6f565296dc61c79237872402a24756f292297d6c726455e1fc4e4f717677c9f298d15f897e021ef457091416b483299cc2ae39fa1795552fc8c80ce6c29ac72926fe9030738cc38b3b1b5929bc25a45dff630707c1f273ca6a629cbdbe3279cd31dc0caf2884207729db954def2de9fbb5be2d2eeed2529eb51e3d62c181bfeb9a7cd86c8829fb11a3fd1d86ab1af44c6042fbf2a0ad48d8394f6b0e583bce07c4162a1a9a9f8831a07e0451eafdcd5282a2a63d9289f135cf76d9ca7735632a3a303981951586eed04fc2e231f2a49ffbfaed7845c8ca31f077dece2a59d26acb3634e2b9fb5f4e978da2a69a839f08cd483b3f6a7b9e7e282a79812c37c2ca14770cd7e25e9ab2a895d40b8cb171eae5d75cd2d7a42a993c768aa4396f4cac69ae0f4db2aa91eccc3580ce9f4b0af842e21f2ab9044277fbada156460e6346b022ac8ecd6bcaf5a34a60142bd2a0be2ad8d888a49e567254944c4158e222ae8c75741fece402b5eb8e9859722af8b941a611b8c8f373d58b679e12b08ae46e122bbefcc4ea0cafa5f52b18a666028810095759378d117c62b28a19e18a263dadd5b32120f25a2b389fee30dcc0df92d00eac501542b48a15557ac6fd42014529700b2d2b58a5d29890dd8892457ac9487932b68ad64fe137ff8d99e2dc088d6d2b78b80b91c7bbabfa055c24160742b88c5c55c4ac95a127420d6881d92b98d69165439bd95fc33986393c62ba8ea6eb362c6525f5ddf18f0c882bb9015c4c6262bb36449967f3c2d2bc91b593505f89a80b763ab1eadd2bd93864711a6411aecb16ad3a73b2be9587d0375bd2f121a9372fec212bf97ba1edf73f87c0b094632fae62c09a1d23187321971335c3abef672c19cb0cce16cf747447b12df91c32c29f750c2a02e2def0caf89686332c3a269d0d26299a7a7e01f48e8a42c4a58f0aab44ad14b75f627f0c9a2c5a8e4a975eb1f806f4b37980ce42c6ac6a9ce41ffd7663d8d1893b0e2c7b020d49833fb8ce47042fa37cc2c8b4074024fd18cfde58e68989d32c9b81dcf0dd545bf6049b82de5be2cabc6470c6990fe3f2ca0cb820ff2cbc0db14b3a651faf80235a24a842ccc581aa29dae8bd444d1fbc53312cdca58206e936c421f8bdb1dbf0f2cecf5e66b7a9ee00ddea3a34134b2cfd4946c2b74bb733d705503aa9f2d0d9fa1fe0c5255ab467bceab8e72d1df8f70dee64baadb448c9f32482d2e5544e1d9bee1b1b6a3feaf4bf2d3eb48a685214161caca5f0972f52d4f16c68ee27c91adaff8ab5a1182d5f7bf8421d6365c412a5822f6a22d6fe41e6d9c74afa3a76af81e5b12d804f37fc008c17d8fd00486f9b42d90bd43d6f1a39cdf9e8c6ed91d72da12e40e71ec2a92c555d157fbc22db1a22e143ded74bd519677927462dc2190a450c14b252092815e7c4b2dd292d45f4d05886c85cb138c5ad2de30f8b47cb59d63dc42e368dc952df38f2de25868c49eafb8e18b3872e0411bb11cc37a3372f79e8d59012e149731b8056b11f4a1e8ee604242e251f90b5e93876f10e18f68e7042e35aad6eb6357c0ec39d931b63922e4639033765f57677bd0586e3fd42e56ca1477e9a511f712f348fa3cd2e675e0989ed53aa949377abf10bf2e77f4e149763aea4c257d117ada42e888e9a918fd4512c657a1f545062e992b343c4bccc5eee261cac8eaa2ea9caad22c1f87407fbce215d00b2eba6d041d1046f74ed4389aea01d2ecb1238025ab7d55db20a32e55192edbba47a8cb4f44cb122b69eac972eec6531e5920b425b9680ab4c3b42efd12f58ce4d8f44ce26a694e5692f0dc39171ff8a5bd95ef19b645752f1e77046723cc5514c7c129427502f2f2d4d3d991ce541496b39a3e222f3fe66ac5acc1d7bce0be5979b7e2f50a25bceb1bfa9a6921a0582cd82f61611f2700d0c45af6c452b3dea2f7222b39bf85d06e7853b47004002f82e717f9fc719e93e05bf1cc9ce2f93ae4b0c76b92ea05fff7f8163b2fa4784b9dd6744758ec5b642c5682fb545187790722c9b2c0553ec3882fc614b0621f09ebeeeaf61b3989b2fd6e712250213c24f87478ad43a92fe7bc3c86bee2d1c516b199b59522ff8942e4ce03f26ebddf9a1156e930096ee63bf6600e88999c31933a7301a4c631796e6bb47fcf67b90c77302b2ca3a25cd93bc7b317a60c48c303c0fa69de89dc107122cbd9a957304cf56acadff6355d982b26f8123305dddeee8edfc24152cf5bcee115306ec931b6c31cf1c60bb7fe9ca03307fb731f2151665921a98f8abd383090a7ee579ef3835d5d34e84967430a19b65a32109b7211381012d35430b291968f60f65176fbd8476596130c38a7fd6299c557a13f31969c0930d48620304b22981a1974de259c930e58476559af230feef8c54dede330f68580fcf3b53d18f3db4903f8a3107893edc3555f2fb3179f20c84c31188faea844fe091c457116ba472312998cf150d166e1aac742b13b0c313aa49ed57d47532115fa190ab13314bb31c9b8a7888873d103c880a1315cc447182ed22ccbab675c9aedc316dd81cfb69bdae02af261c73162317eee9cf43fe71dd6afff87bfb76319007c5b0bb3ed835f3e7071f6b031a12395ddeafb7cc9c77d3a63da031b2420c27e39c3b52e1faf81226f31c3632739beeb7306bff10ba66bc31d486e5bd9c01a50993ac476b01231e5ad465c9f48ba204d6e233ca7131f6d647bef27f9bb620f278372cb320801e88bc4be2050d0eafa308e232193027694a794b8eec30e4298f8322a6102fcbd87e1cb0b6cecbd58f323b9479ea5d274f7f00dd0c54248324cca8ad56e00e481ceaef0e283a325e0334603a2f633b1b1d33a2970326f3e752c1144e3e6bc1c8d234c432807c4bd948510c02d6ed64a3be33291bcb70739e79a02f25539d478132a2ffb554462745623c9a955739932b445455dd2c0f32f289d6d9b79232c58d65c04aff3f2a678d4cc739d32d6d815171fce599326ce0a615d532e82551fcc7c439ba5b93a1ffb0d32f9751b0abf292576c79da13d20e330ac76ed988008d934442dbc2c32331c1c4c00aa123f50c2ae968abf7332d73b116b2f3eb1551c93551d98333ecd9cb1361300615bc7b02549a33502a0d64ccbedf242ec6bd7375a33618901c516335e88c528b8b131d3372ea7864b7a3a953a3a7e8d44fc33844e6fd55c456fea8431eec54353395b4e6a7b55c701e65acdc9f9df33a71ddb6b7a4652d079bacd9b44a33b8894caf6886df8a4a6dd62d40f33c9f7390143d4862152a3d6b381033db679eedd6253e7e24702b9407d33ecda7d00efbbbe9f19906e846dd33fe4fd1c5673506ee6a6988a9a54340fc79bc51996450368733eeefe9342141d988ea5b0ce6794a3460e913432be8998c383e8ef4fdb245569f34443daa7b95a54054c13ddad023b3455bf3ab757f6948572e33fcdf3b34674338d1086215607fafad43bc33478c9a34cab948c651179cab4f39348a5278ad4d0d9eefcc2e57cf2c7349bddb774ff30679cc78ab47de8c34ad6b5e24db5466e4b3fa9c6037834befb6b3d01d6cb0ba6a98051bd734d08ddd3c9a2c0f77e84536f21e334e222b2a1d2f1f3870146702aed234f3b9e9e9e201c8f71dd37b4ef123505538191048319fac27b8f922d33516ef78127efea70caa1beefdc5035288dcbe89d71bc99843cf8a23dd353a2e7b8cb361e0952a1b9bc6e55354bd185771bf0d810bf63a70a8e7355d76e81f39f104e71259305c6b8356f1ea1fb77fa1b946dd2d93c37e3580c8b181487e314eedf40a77bda359275152525df2274470d77d016a35a423cb5a92845161cc6b5b120a635b5d4d29418f0bdcb6323ebde56b35c78829434bd974a5eb2db20b95235d93dcdd8c63c58b987247911dff35eaf5bec42b7743f0092ceff0f6435fcaffa74275f8173a95a6f58a51360e6c7f566e59a0b207d8047543736202b4bd7bd71a1575addc68914f3631ec5e63da737855862db58691d3643afb5659403ee0ab76ff5430f73655754f46c1b9d59b004d38d2b3436673d2a7044379d904497a941137367907454a054539d3b02e8fe7efd368ad39e3af7ea6713c58f9bdc2c5369ca233a9188947a9f339c97560336ae7303f96cf95a127b21cfda72036c0460d9004a2c909547e90aa41236d21b4ecff89a155e8d2566d17b836e3f2c61b6bbc19948c8a694151436f5cc71d38aca675a773fd24cd883707a850588c87fef4ce81cae4a4f3719866009b1d660a643f8e7af4c7372b669f4545d2f82a9665c324834373d490c689df4e255285b597d6bd374f2da5d01a2b0ce4de8c2fac5b037611469d724fab09eaf77ebda6a03772fd56d8339e25c02a7bea9301d3784e86b2cc62412db1869960451b3796d5a52d678ef62b33d0e34fb9b37a8c50331adf50976d3246b058a437bab683903aa0808b3abf2487f9237ccaa249eba30226528a1ee9705f37de9fe4b1e4b83d160778d0af4d037f097c21d7de3f476121d4fe69b8380291bb345516ebb38c5c5d6928738148dce48458f49cf11435bd175638268bf9aa36881914d2a08a0578138388c3baa1b5c01a280b7dd9e55d384a8e9296f3a85f096c6e0ac979e385c92fcbecb70b11c515833c28bf386e99786ebb4267f810378d91b7b3880a203f2e8590b567d6d42146f33892ac9d9684c2bd3a41e407fd99838a4b943a3cf851802a7ca5fe1bde38b6c7f46414c267f60742314fc8a38c8d8ae1faddf405161e0b3df36038daeb6f1e01a86beb967c35f1ee738ed0035a58479397a71547d4ba5a38ff16fffbb8622387b71e3ca977e39112fcc652d4fd42423e27cee82339234a99258132846630f7f07f3ae393567647f6025b7c24f9e03efbea3947862cb48498534a1ff03084f6b3959a6f005b77510e00603ab66cfd396bc9acb2d04b4e6c590a17f67d6397dee60fab578392142497512a533990150b1b5c5054da3b9c247dec739a23da951c9495fa3f6fbb98dee139b46839da10249179525641951ab39c694baef54193841d4980563b4739d8c32acbc7ffb01e0a6b68e2c2e39eaf387a8ae7cb80df2b59ca525839fd25cfbe5a2d22fd84495e5bb053a0f5a01442dd1e5432fa9192c17e3a21901a709c7c7e9c18ff674cb543a33c8197929bbc0b19fb053674943a4601fc9269c8f233a20ed40796a3a583dc1f001b54e92c4d8e640fa53a6a7b67c4a797e265df2178868123a7cbaec4222bbc485844214524e13a8efc4d994bceabe87e4ef67751c3aa13f89fa0d0fe24be4571bdb9dc3ab3849f93627f93b15076c4e05943ac5cb8c935a0e7abd926e25fa62e3ad8144f2713cdea0214077a2cf513aea5ee57ac220323afd1f8557c6c3afcab4db9a9e9658bfd99db01b663b0ef9860e22c077c57bef03c10353b21498ca19720bbbbbf55f20ebcc3b339b5f9c849bbdb984cc30b8d363b45eefd267c0b7b174670e3c3dc53b5844636621c4f70054c62a1a7893b6a9b90812dcb2c6eb97abd7e16b3b7cf4829c6c025d66b35ae8a22ba3b8f4f37dbbc63bf7a72f423ed4c53ba1abae621331859e9751f20c99a3bb409e451792b4757c2050121f463bc669d7cb0bc2c549715f3615b293bd8cb86eefd510b2e27783043ab33beb2eefdc954bef40bc2616f777d3bfd9410b2307bef1e8f9e327cd3e3c0ffae78d41326a2a2ae803146cc3c2263728a4f803975b2b44b5710f3c34cdafc4f96ca53c687fec9c9ae3c47399d57f32cb7f24d3095d9de93c59a7395d075aeef0cf8f32f551c3c6c1681ed172f48c74829d70c37a3c7e8775201ab7b135db3c9ab85623c90fa110d2110cad93046ab3462a3ca36e53ca509f168d45e6a3a309b3cb5e43b6ce748788d7f7f52312273cc85bc6093aae1b57e0fc5271d203cdad4f1b2b866b05943d481074053ced4fbc7be6390e68271f4d96f633cffcc247662572e1393396b2f0123d124a27b2e39983cb600d67eccd63d24c9c44139bab7e7039d5ef5e863d374af8304d93bc8fe4e45736c603d49cdc18e21584194059009fb8e13d5c521e67d0d38625ab6ed1ff64c3d6ed80cc991a5888c88b97a380af3d815f8abeb38093ccb89d9f544523d93e89651a0672b47bb9b6bd5e973da6732d8bdcea545b7568b8ee1bb3db8ff4e7608683e03041c2233fea3dcb8cf717dd4b467d1e647417e823dde1c257831495efb7c8421141ae3df0acd79cf5a3cd5ea5ad2c564923e033f0b8b37674c0151304eba7713e15d2bf471fac879660ba187b4e43e2867f0d3f3d8fb1c4e928c23ef53e3afe9e3415e029e8c07f3a4c9143e4d96c569048537cec585567e24e3e603064735b9cdf621a58a8cf4423e72cb7952d44fc659a5c5ba8f8373e85680206455d301333d93b2d73f3e9805fc8ba35e0e3a4bec72be74d3eaaa566e001086f93d316bdf9b623ebd463eff8f734cf001ce9945ea93ecfe882e59e5ab44408c1c2c95e93ee28c308c9c6451ec961b8b6c1363ef53145ee1764581a4192a1b7ea63f07d7c102bca2c468baac8cd0cc93f1a7f9fc2592103a169acc6b27b43f2d28e023d9dff3aa08a000fb85f3f3fd3801d4c26439f8ee1b44390d3f527f7da3ddc7321d9e5abce16ec3f652cd6abdd69a9b2768b8eb7b2b3f77db8928bacfbb7f463b89cb8023f8a8b930d071e7804896148c4f2e3f9d3cf24a75262619f58576dc6ff3fafefa4d1d9aad8114b82e9e8f143fc2a3a8932bad5f033a1b7d3be6c3fd558fb7d84b49c455161909d2d23fe80f9b7f21173107db723220e973ffac7868560458c1a436befc5947400d80ba7cc51455d487f22cccf6840203b3550f6073a240ae4b532ea64032f6f4ecbd9c10b9e43f3d0a10c4045b3f73a0a966358b25498ecdbc4058723a21f04b523fb5cdddf08a1406b31bb8ca6edd6b0dbfe513d4bd407df279618bdb638f2e3a38143a44090b4718721e8e412f0f0470cd7140a377a1e311b01890914bb9680a640b63c085a29dd514f542015f191a40c901a2d05f7d876c8ccf6cf60ae40dbc86f28ce4cd3c7f6c080cf86840ee906b45b90543f59fd3e778c54410159950889ae0d31a615de2cb00411423ea51d1eb1d51deae574ab064126ef69014b4d09b14fc9d586e8b4139bc0ef5d7a15c113ae404b93b8414c89da0d81433d6b4880c7a623c415f58c8257b6c7eb039f9b9d8a41417228d71a2286ff6e5995044f3094184fa04c6fc7e725ab49ef2999b54197cc4f06b9127fb7feba0b3ec1141aa9fb3b332294595d109a14ddea41bd7430a56c2235e2cb40fd2287241d049c3b59629524beffd6f247cc41e3206abb0a8ac5e36923f8050ef41f5f8238c4f06dc88b443c6708224208d0ebff1526580c0a3db1a5e5b421baac1e83a8f2306a8a62adfc67422e85a31bc95961617682f42aca44241618d6cf864de8351285aaee0742543e7eae2baed9202112d3566e442671c74b0f4a82ca1a9a9c3fcd9a4279fb6d46128bd822d9df10040e2428cdb663d72b5e2f6369cc5c99c8429fbc5d6630fa9eafcae722b315842b29e508e97fe46aadc85257e62142c5813d84218cfd0376e52a5d3d942d865221376f324fbb0cdaa3a27542eb49fc0871561ac4643c466a3df42fe2fc92e1a0d48a0e29ee489fbb431116874eaafb995d0253db3894f4323fe34338ee9480cb5172893740
def lookup (n : Nat) : Nat :=
  Nat.mod (Nat.shiftRight packed (Nat.mul 116 (Nat.sub n 1100))) 83076749736557242056487941267521536

/-- The unrolled sum reduces to the same sumN by reflexivity. -/
def total460 (f : Nat → Nat) : Nat := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (f 0)) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)) (f 6)) (f 7)) (f 8)) (f 9)) (f 10)) (f 11)) (f 12)) (f 13)) (f 14)) (f 15)) (f 16)) (f 17)) (f 18)) (f 19)) (f 20)) (f 21)) (f 22)) (f 23)) (f 24)) (f 25)) (f 26)) (f 27)) (f 28)) (f 29)) (f 30)) (f 31)) (f 32)) (f 33)) (f 34)) (f 35)) (f 36)) (f 37)) (f 38)) (f 39)) (f 40)) (f 41)) (f 42)) (f 43)) (f 44)) (f 45)) (f 46)) (f 47)) (f 48)) (f 49)) (f 50)) (f 51)) (f 52)) (f 53)) (f 54)) (f 55)) (f 56)) (f 57)) (f 58)) (f 59)) (f 60)) (f 61)) (f 62)) (f 63)) (f 64)) (f 65)) (f 66)) (f 67)) (f 68)) (f 69)) (f 70)) (f 71)) (f 72)) (f 73)) (f 74)) (f 75)) (f 76)) (f 77)) (f 78)) (f 79)) (f 80)) (f 81)) (f 82)) (f 83)) (f 84)) (f 85)) (f 86)) (f 87)) (f 88)) (f 89)) (f 90)) (f 91)) (f 92)) (f 93)) (f 94)) (f 95)) (f 96)) (f 97)) (f 98)) (f 99)) (f 100)) (f 101)) (f 102)) (f 103)) (f 104)) (f 105)) (f 106)) (f 107)) (f 108)) (f 109)) (f 110)) (f 111)) (f 112)) (f 113)) (f 114)) (f 115)) (f 116)) (f 117)) (f 118)) (f 119)) (f 120)) (f 121)) (f 122)) (f 123)) (f 124)) (f 125)) (f 126)) (f 127)) (f 128)) (f 129)) (f 130)) (f 131)) (f 132)) (f 133)) (f 134)) (f 135)) (f 136)) (f 137)) (f 138)) (f 139)) (f 140)) (f 141)) (f 142)) (f 143)) (f 144)) (f 145)) (f 146)) (f 147)) (f 148)) (f 149)) (f 150)) (f 151)) (f 152)) (f 153)) (f 154)) (f 155)) (f 156)) (f 157)) (f 158)) (f 159)) (f 160)) (f 161)) (f 162)) (f 163)) (f 164)) (f 165)) (f 166)) (f 167)) (f 168)) (f 169)) (f 170)) (f 171)) (f 172)) (f 173)) (f 174)) (f 175)) (f 176)) (f 177)) (f 178)) (f 179)) (f 180)) (f 181)) (f 182)) (f 183)) (f 184)) (f 185)) (f 186)) (f 187)) (f 188)) (f 189)) (f 190)) (f 191)) (f 192)) (f 193)) (f 194)) (f 195)) (f 196)) (f 197)) (f 198)) (f 199)) (f 200)) (f 201)) (f 202)) (f 203)) (f 204)) (f 205)) (f 206)) (f 207)) (f 208)) (f 209)) (f 210)) (f 211)) (f 212)) (f 213)) (f 214)) (f 215)) (f 216)) (f 217)) (f 218)) (f 219)) (f 220)) (f 221)) (f 222)) (f 223)) (f 224)) (f 225)) (f 226)) (f 227)) (f 228)) (f 229)) (f 230)) (f 231)) (f 232)) (f 233)) (f 234)) (f 235)) (f 236)) (f 237)) (f 238)) (f 239)) (f 240)) (f 241)) (f 242)) (f 243)) (f 244)) (f 245)) (f 246)) (f 247)) (f 248)) (f 249)) (f 250)) (f 251)) (f 252)) (f 253)) (f 254)) (f 255)) (f 256)) (f 257)) (f 258)) (f 259)) (f 260)) (f 261)) (f 262)) (f 263)) (f 264)) (f 265)) (f 266)) (f 267)) (f 268)) (f 269)) (f 270)) (f 271)) (f 272)) (f 273)) (f 274)) (f 275)) (f 276)) (f 277)) (f 278)) (f 279)) (f 280)) (f 281)) (f 282)) (f 283)) (f 284)) (f 285)) (f 286)) (f 287)) (f 288)) (f 289)) (f 290)) (f 291)) (f 292)) (f 293)) (f 294)) (f 295)) (f 296)) (f 297)) (f 298)) (f 299)) (f 300)) (f 301)) (f 302)) (f 303)) (f 304)) (f 305)) (f 306)) (f 307)) (f 308)) (f 309)) (f 310)) (f 311)) (f 312)) (f 313)) (f 314)) (f 315)) (f 316)) (f 317)) (f 318)) (f 319)) (f 320)) (f 321)) (f 322)) (f 323)) (f 324)) (f 325)) (f 326)) (f 327)) (f 328)) (f 329)) (f 330)) (f 331)) (f 332)) (f 333)) (f 334)) (f 335)) (f 336)) (f 337)) (f 338)) (f 339)) (f 340)) (f 341)) (f 342)) (f 343)) (f 344)) (f 345)) (f 346)) (f 347)) (f 348)) (f 349)) (f 350)) (f 351)) (f 352)) (f 353)) (f 354)) (f 355)) (f 356)) (f 357)) (f 358)) (f 359)) (f 360)) (f 361)) (f 362)) (f 363)) (f 364)) (f 365)) (f 366)) (f 367)) (f 368)) (f 369)) (f 370)) (f 371)) (f 372)) (f 373)) (f 374)) (f 375)) (f 376)) (f 377)) (f 378)) (f 379)) (f 380)) (f 381)) (f 382)) (f 383)) (f 384)) (f 385)) (f 386)) (f 387)) (f 388)) (f 389)) (f 390)) (f 391)) (f 392)) (f 393)) (f 394)) (f 395)) (f 396)) (f 397)) (f 398)) (f 399)) (f 400)) (f 401)) (f 402)) (f 403)) (f 404)) (f 405)) (f 406)) (f 407)) (f 408)) (f 409)) (f 410)) (f 411)) (f 412)) (f 413)) (f 414)) (f 415)) (f 416)) (f 417)) (f 418)) (f 419)) (f 420)) (f 421)) (f 422)) (f 423)) (f 424)) (f 425)) (f 426)) (f 427)) (f 428)) (f 429)) (f 430)) (f 431)) (f 432)) (f 433)) (f 434)) (f 435)) (f 436)) (f 437)) (f 438)) (f 439)) (f 440)) (f 441)) (f 442)) (f 443)) (f 444)) (f 445)) (f 446)) (f 447)) (f 448)) (f 449)) (f 450)) (f 451)) (f 452)) (f 453)) (f 454)) (f 455)) (f 456)) (f 457)) (f 458)) (f 459)

theorem total460_eq (f : Nat → Nat) : total460 f = sumN f 460 := by rfl

def term (r s a b i : Nat) : Nat :=
  let y := Nat.add 3100 (Nat.mul 5 i)
  let P := Nat.add (Nat.mul r (lookup y)) (Nat.mul s (lookup (Nat.sub y a)))
  let Z := Nat.mul 1000000 (lookup (Nat.sub b (Nat.add y 5)))
  price y b P Z

def middle (r s a b : Nat) : F :=
  frac (total460 (term r s a b)) (200000000*denom)

def full (r s a b : Nat) := middle r s a b + endsCost r s a b

def settled (i j r s a b u : Nat) : Prop :=
  (stagePrice (i+40) j * (full r s a b).bot + tableBase * (full r s a b).top) *
    1000000 ≤ u * tableBase * (full r s a b).bot

instance (i j r s a b u : Nat) : Decidable (settled i j r s a b u) := by
  unfold settled
  infer_instance
end Wits.Gaussian.V14.Geo.Opening.FrontObs.Wide

end

-- V14DropDigits 40b8be5a1084c7ff9e1e22b499e5196bb7cac055f8da706d84bfa10ec7f2d151
section

namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.Drop
open OuterTrial.Calc
set_option maxHeartbeats 7000000
set_option maxRecDepth 26000
set_option Elab.async false

/-- The tail outside the compact lookup table uses the same db expression. -/
def readFast (x : Nat) : Nat :=
  if x < 2400 then db x else if x < 4700 then look x else db x

theorem readFast_eq (x : Nat) : readFast x = db x := by
  unfold readFast
  split
  · rfl
  next h =>
    split
    next h' => exact look_eq x (by omega) h'
    rfl

def term (r s a b i : Nat) : Nat :=
  let y := Nat.add 3500 (Nat.mul 5 i)
  let P := Nat.add (Nat.mul r (readFast y)) (Nat.mul s (readFast (Nat.sub y a)))
  let Z := Nat.mul 1000000 (readFast (Nat.sub b (Nat.add y 5)))
  price b P Z

def middle (r s a b : Nat) : F :=
  frac (total240 (term r s a b)) (200000000*denom)

def full (r s a b : Nat) := middle r s a b + endsCost r s a b

def settled (i j r s a b u : Nat) : Prop :=
  (stagePrice (i+40) j * (full r s a b).bot + tableBase * (full r s a b).top) *
    1000000 ≤ u * tableBase * (full r s a b).bot

instance (i j r s a b u : Nat) : Decidable (settled i j r s a b u) := by
  unfold settled
  infer_instance
end Wits.Gaussian.V14.Geo.Opening.FrontObs.Drop

end

-- V14DropWideCache 8e2db353abe12776b912f51e2066c3e4ad083d0a7a278c9bbfb2577cefb082fe
section

namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.Wide
open OuterTrial.Calc
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

private def matchLookup (i : Nat) := decide (lookup (1100+i) = Drop.readFast (1100+i))

private theorem extend {m : Nat}
    (h : ∀ i, i < m → matchLookup i = true)
    (p : Saving.Hard.inspectAll (fun i => matchLookup (m+i)) 100 = true) :
    ∀ i, i < m+100 → matchLookup i = true := by
  intro i hi
  by_cases hm : i < m
  · exact h i hm
  have hh := Saving.Hard.inspect_spec _ p (show i-m < 100 by omega)
  simpa only [Nat.add_sub_of_le (Nat.le_of_not_lt hm)] using hh

private theorem start0 : ∀ i, i < 0 → matchLookup i = true := by omega
private theorem start1 : ∀ i, i < 100 → matchLookup i = true := extend (m:=0) start0 (by decide +kernel)
private theorem start2 : ∀ i, i < 200 → matchLookup i = true := extend (m:=100) start1 (by decide +kernel)
private theorem start3 : ∀ i, i < 300 → matchLookup i = true := extend (m:=200) start2 (by decide +kernel)
private theorem start4 : ∀ i, i < 400 → matchLookup i = true := extend (m:=300) start3 (by decide +kernel)
private theorem start5 : ∀ i, i < 500 → matchLookup i = true := extend (m:=400) start4 (by decide +kernel)
private theorem start6 : ∀ i, i < 600 → matchLookup i = true := extend (m:=500) start5 (by decide +kernel)
private theorem start7 : ∀ i, i < 700 → matchLookup i = true := extend (m:=600) start6 (by decide +kernel)
private theorem start8 : ∀ i, i < 800 → matchLookup i = true := extend (m:=700) start7 (by decide +kernel)
private theorem start9 : ∀ i, i < 900 → matchLookup i = true := extend (m:=800) start8 (by decide +kernel)
private theorem start10 : ∀ i, i < 1000 → matchLookup i = true := extend (m:=900) start9 (by decide +kernel)
private theorem start11 : ∀ i, i < 1100 → matchLookup i = true := extend (m:=1000) start10 (by decide +kernel)
private theorem start12 : ∀ i, i < 1200 → matchLookup i = true := extend (m:=1100) start11 (by decide +kernel)
private theorem start13 : ∀ i, i < 1300 → matchLookup i = true := extend (m:=1200) start12 (by decide +kernel)
private theorem start14 : ∀ i, i < 1400 → matchLookup i = true := extend (m:=1300) start13 (by decide +kernel)
private theorem start15 : ∀ i, i < 1500 → matchLookup i = true := extend (m:=1400) start14 (by decide +kernel)
private theorem start16 : ∀ i, i < 1600 → matchLookup i = true := extend (m:=1500) start15 (by decide +kernel)
private theorem start17 : ∀ i, i < 1700 → matchLookup i = true := extend (m:=1600) start16 (by decide +kernel)
private theorem start18 : ∀ i, i < 1800 → matchLookup i = true := extend (m:=1700) start17 (by decide +kernel)
private theorem start19 : ∀ i, i < 1900 → matchLookup i = true := extend (m:=1800) start18 (by decide +kernel)
private theorem start20 : ∀ i, i < 2000 → matchLookup i = true := extend (m:=1900) start19 (by decide +kernel)
private theorem start21 : ∀ i, i < 2100 → matchLookup i = true := extend (m:=2000) start20 (by decide +kernel)
private theorem start22 : ∀ i, i < 2200 → matchLookup i = true := extend (m:=2100) start21 (by decide +kernel)
private theorem start23 : ∀ i, i < 2300 → matchLookup i = true := extend (m:=2200) start22 (by decide +kernel)
private theorem start24 : ∀ i, i < 2400 → matchLookup i = true := extend (m:=2300) start23 (by decide +kernel)
private theorem start25 : ∀ i, i < 2500 → matchLookup i = true := extend (m:=2400) start24 (by decide +kernel)
private theorem start26 : ∀ i, i < 2600 → matchLookup i = true := extend (m:=2500) start25 (by decide +kernel)
private theorem start27 : ∀ i, i < 2700 → matchLookup i = true := extend (m:=2600) start26 (by decide +kernel)
private theorem start28 : ∀ i, i < 2800 → matchLookup i = true := extend (m:=2700) start27 (by decide +kernel)
private theorem start29 : ∀ i, i < 2900 → matchLookup i = true := extend (m:=2800) start28 (by decide +kernel)
private theorem start30 : ∀ i, i < 3000 → matchLookup i = true := extend (m:=2900) start29 (by decide +kernel)
private theorem start31 : ∀ i, i < 3100 → matchLookup i = true := extend (m:=3000) start30 (by decide +kernel)
private theorem start32 : ∀ i, i < 3200 → matchLookup i = true := extend (m:=3100) start31 (by decide +kernel)
private theorem start33 : ∀ i, i < 3300 → matchLookup i = true := extend (m:=3200) start32 (by decide +kernel)
private theorem start34 : ∀ i, i < 3400 → matchLookup i = true := extend (m:=3300) start33 (by decide +kernel)
private theorem start35 : ∀ i, i < 3500 → matchLookup i = true := extend (m:=3400) start34 (by decide +kernel)
private theorem start36 : ∀ i, i < 3600 → matchLookup i = true := extend (m:=3500) start35 (by decide +kernel)
private theorem start37 : ∀ i, i < 3700 → matchLookup i = true := extend (m:=3600) start36 (by decide +kernel)
private theorem start38 : ∀ i, i < 3800 → matchLookup i = true := extend (m:=3700) start37 (by decide +kernel)
private theorem start39 : ∀ i, i < 3900 → matchLookup i = true := extend (m:=3800) start38 (by decide +kernel)
private theorem start40 : ∀ i, i < 4000 → matchLookup i = true := extend (m:=3900) start39 (by decide +kernel)
private theorem start41 : ∀ i, i < 4100 → matchLookup i = true := extend (m:=4000) start40 (by decide +kernel)
private theorem start42 : ∀ i, i < 4200 → matchLookup i = true := extend (m:=4100) start41 (by decide +kernel)
private theorem start43 : ∀ i, i < 4300 → matchLookup i = true := extend (m:=4200) start42 (by decide +kernel)

theorem lookup_eq (i : Nat) (hl : 1100 ≤ i) (hu : i < 5400) : lookup i = db i := by
  have h := of_decide_eq_true (start43 (i-1100) (by omega))
  rw [Nat.add_sub_of_le hl] at h
  exact h.trans (Drop.readFast_eq i)

end Wits.Gaussian.V14.Geo.Opening.FrontObs.Wide

end

-- V14SharpDisplacement 496f671d8f98f947f1b1e11ddc268c985f7ee13326b14231755dc2c5e120527e
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.Weighted
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc
open OuterTrial (tail_antitone positive_bell)
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {p : Parameters} {i j : ℕ} {A Q x y d R S : ℝ}

theorem chord (hy : 1.5 ≤ y) (hd : 0.042*Q ≤ d) (hu : d ≤ 0.5)
    (hx : x ∈ Icc (0:ℝ) 1) :
    bell (y-0.042*(x*Q)) ≤ bell y+x*(bell (y-d)-bell y) := by
  have hdelta := mul_le_mul_of_nonneg_left hd hx.1
  have hxd := mul_le_mul_of_nonneg_left hu hx.1
  have h : 1 ≤ y-x*d := by linarith only [hy,hxd,hx.2]
  refine le_trans (bell_order (by linarith only [h] : 0 ≤ y-x*d) (by linarith only [hdelta])) ?_
  have h1 := mul_le_mul_of_nonneg_left (bell_tangent h (by linarith : 1 ≤ y)) (sub_nonneg.mpr hx.2)
  have h2 := mul_le_mul_of_nonneg_left (bell_tangent h (by linarith : 1 ≤ y-d)) hx.1
  linarith only [h1,h2]

def share (j n : ℕ) := (q40 j n:ℝ)/(j+1)
def value (p : Parameters) (A : ℝ) (j n : ℕ) :=
  tail p (A+knot (((j:ℝ)+1)/40) n)
def shareTotal (p : Parameters) (A : ℝ) (j : ℕ) :=
  ∑ n ∈ Finset.range 42, value p A j n * ((span j n:ℝ)/(j+1))

theorem slab_price (p : Parameters) (A : ℝ) (hj : j ≤ 166) (hy : 1.5 ≤ y)
    (hd : 0.042*(((j:ℝ)+1)/40) ≤ d) (hu : d ≤ 0.5) :
    (∑ n ∈ Finset.range 42, (value p A j n-value p A j (n+1))*
      bell (y-0.042*knot (((j:ℝ)+1)/40) (n+1))) ≤
      tail p A*bell y-tail p (A+((j:ℝ)+1)/40)*bell (y-d) +
      shareTotal p A j*(bell (y-d)-bell y) := by
  let δ := bell (y-d)-bell y
  let f := fun n => value p A j n * (bell y+share j n*δ)
  have hp : (0:ℝ) < j+1 := by positivity
  have h0 : f 0 = tail p A*bell y := by
    have h : (0:ℝ) ≤ (j+1)/40 := by positivity
    simp [f,value,share,q40,knot,h,hp.le]
  have h42 : f 42 = tail p (A+((j:ℝ)+1)/40)*bell (y-d) := by
    have hs : share j 42 = 1 := by
      rw [share,show q40 j 42 = j+1 by unfold q40;omega,Nat.cast_succ,div_self hp.ne']
    have hj' : (j:ℝ) ≤ 166 := by exact_mod_cast hj
    have hk : knot (((j:ℝ)+1)/40) 42 = ((j:ℝ)+1)/40 := by
      unfold knot
      exact min_eq_right (by norm_num;linarith)
    unfold f value δ
    rw [hs,hk,one_mul,add_sub_cancel]
  rw [← h0,← h42,← Finset.sum_range_sub' f,shareTotal,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  have hl : share j (n+1) ∈ Icc (0:ℝ) 1 := by
    refine ⟨by unfold share;positivity,(div_le_one hp).mpr ?_⟩
    exact_mod_cast (show q40 j (n+1) ≤ j+1 by unfold q40;omega)
  have hq : knot (((j:ℝ)+1)/40) (n+1) = share j (n+1)*(((j:ℝ)+1)/40) := by
    rw [← q40_eq,share]
    field_simp
  have hn : share j (n+1)-share j n = (span j n:ℝ)/(j+1) := by
    rw [share,share,← sub_div,span,Nat.cast_sub (by unfold q40;omega : q40 j n ≤ q40 j (n+1))]
  have hpos : 0 ≤ value p A j n-value p A j (n+1) := by
    apply sub_nonneg.mpr
    apply tail_antitone
    rw [← q40_eq,← q40_eq]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (by unfold q40;omega : q40 j n ≤ q40 j (n+1))) (by norm_num))
  rw [hq,←hn]
  refine le_trans (mul_le_mul_of_nonneg_left (chord hy hd hu hl) hpos) ?_
  unfold f δ
  exact le_of_eq (by ring)

theorem shares_upper (hp : p.σ=5) (hi : i ≤ 73) (hu : j ≤ 166) :
    shareTotal p (((i:ℝ)+40+1)/10) j ≤
      splitS i j * tail p (((i:ℝ)+40+1)/10+((j:ℝ)+1)/40) := by
  have hn := cap40 (show i+40 ≤ 113 by omega) (show j ≤ 167 by omega)
  have hy := (source_box hp tails_verified hn).1
  rw [r40_eq,Nat.cast_add,Nat.cast_ofNat] at hy
  have hx : (prec:ℝ)*((j:ℝ)+1)*shareTotal p (((i:ℝ)+40+1)/10) j ≤ weightSum i j := by
    rw [shareTotal,weightSum,serial_sum,Nat.cast_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have hv := (source_box hp tails_verified
      (s40_cap (show i+40 ≤ 113 by omega) (show j ≤ 167 by omega) n)).2
    rw [s40_eq,Nat.cast_add,Nat.cast_ofNat] at hv
    rw [Nat.cast_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) (span j n)))
    unfold value
    field_simp
  have hd := Nat.mul_pos (tail_bitmap tails_verified hn).1 (Nat.succ_pos j)
  have hceil : (weightSum i j:ℝ)*1000000 ≤
      (qLower40 (r40 (i+40) j):ℝ)*((j:ℝ)+1)*(mixed i j:ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ (weightSum i j*1000000) hd).le
  have hround : (mixed i j:ℝ) ≤ 1000000 + (second i j:ℝ) := by
    exact_mod_cast (show mixed i j ≤ 1000000+second i j by unfold second;omega)
  have hA := mul_le_mul_of_nonneg_right hy (show 0 ≤ ((j:ℝ)+1)*(mixed i j:ℝ) by positivity)
  have ht := tpos p (((i:ℝ)+40+1)/10+((j:ℝ)+1)/40)
  have hB := mul_le_mul_of_nonneg_left hround
    (show 0 ≤ (prec:ℝ)*((j:ℝ)+1)*tail p (((i:ℝ)+40+1)/10+((j:ℝ)+1)/40) by positivity)
  apply le_of_mul_le_mul_left _ (mul_pos precision_pos (show 0 < (j:ℝ)+1 by positivity))
  unfold splitS
  linarith only [hx,hceil,hA,hB]

theorem he (hp : p.σ=5) (hi : i ≤ 73) (hu : j ≤ 166) :
    ∀ y, 1.5 ≤ y → envelope p (((i:ℝ)+40+1)/10) (((j:ℝ)+1)/40) y ≤
      U (splitR i j) (splitS i j) (pt (dCode j)) y := by
  intro y hy
  have hn := cap40 (show i+40 ≤ 113 by omega) (show j ≤ 167 by omega)
  have hr := rounded_ratio hp (show a40 i ≤ 624 by unfold a40; omega) hn 1000100
  rw [a40_eq,r40_eq,Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat,
    show ((i:ℝ)+1)/10 = ((i:ℝ)+40+1)/10-4 by ring,
    show (1000100:ℝ)/1000000 = 1.0001 by norm_num] at hr
  have ha : ((i:ℝ)+40+1)/10 ≤ 11.4 := by
    have h : (i:ℝ) ≤ 73 := by exact_mod_cast hi
    linarith
  have hR : (rawR i j:ℝ)/1000000 ≤ splitR i j := by
    have hx : (rawR i j:ℝ) ≤ 1000000 + (second i j:ℝ) + (first i j:ℝ) := by
      exact_mod_cast (show rawR i j ≤ 1000000 + second i j + first i j by unfold first second;omega)
    unfold splitR splitS
    linarith only [hx]
  have hT := tpos p (((i:ℝ)+40+1)/10+((j:ℝ)+1)/40)
  have hd := (d_bounds hu).1
  have hd' := Six.split_d hu
  have hbell : 0 ≤ bell (y-pt (dCode j))-bell y :=
    sub_nonneg.mpr (bell_order (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) j]))
  have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hT).mp (hr.trans hR)) (positive_bell y).le
  have h2 := mul_le_mul_of_nonneg_right (shares_upper hp hi hu) hbell
  have h3 := slab_price p (((i:ℝ)+40+1)/10) hu hy hd hd'
  unfold value at h3
  rw [envelope,div_le_iff₀ hT,U]
  linarith only [remote_price hp ha hy,h1,h2,h3]
end Wits.Gaussian.V14.Geo.Opening.FrontObs.Weighted

end
end

-- V14DropWideDebit 1a3eae63b0b6ff7b5da818d84c00ea68990938e687ad23746f95e6a6414e5b65
section

/-! Replace only the central window in the existing two-tail estimate. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.Wide
open Parameters Local Local.Low TableBound Real Trace Packet Central
open OuterTrial.Calc Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {A Q y R S d v : ℝ} {r s a b u i j : ℕ}

/-- Cancellation of unchanged exterior bins, with no subtraction of
    separately rounded tail estimates. -/
theorem replace_window (f g : ℕ → ℝ) (h : ∀ i, f i ≤ g i) :
    (∑ i ∈ Finset.range 2500, f i) + (∑ i ∈ Finset.range 460, g (320+i)) ≤
    (∑ i ∈ Finset.range 2500, g i) + (∑ i ∈ Finset.range 460, f (320+i)) := by
  have hl : (∑ i ∈ Finset.range 320, f i) ≤ ∑ i ∈ Finset.range 320, g i :=
    Finset.sum_le_sum fun i _ => h i
  have hr : (∑ i ∈ Finset.range 1720, f (780+i)) ≤ ∑ i ∈ Finset.range 1720, g (780+i) :=
    Finset.sum_le_sum fun i _ => h _
  rw [show 2500=780+1720 by decide,Finset.sum_range_add f 780 1720,
    Finset.sum_range_add g 780 1720]
  linarith only [hl,hr,Finset.sum_range_add f 320 460,Finset.sum_range_add g 320 460]

def midTick (i : Nat) := 3100 + 5*i

theorem mid_tick (i : ℕ) : pt (midTick i) = obs (320+i) := by
  simp only [pt,midTick,obs,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- Both masses use ceilings on the millionth grid. The shift of the second
    component may be rounded upward because the observation is to its right. -/
theorem mid_mix (hr : R-S ≤ (r:ℝ)/1000000) (hs : S-1 ≤ (s:ℝ)/1000000)
    (hd : d ≤ pt a) (ha : pt a ≤ 1) (i : ℕ) :
    U R S d (obs (320+i)) ≤ readD (midP r s a (midTick i)) := by
  have hy : pt a ≤ pt (midTick i) := by
    rw [mid_tick]
    linarith only [ha,obs_lo (320+i)]
  have h : a ≤ midTick i := by
    rw [pt,pt,div_le_div_iff_of_pos_right (by norm_num)] at hy
    exact_mod_cast hy
  simp only [U,midP,read_sum,read_db,←mid_tick]
  apply add_le_add
  · exact mul_le_mul hr (bell_val _) (OuterTrial.positive_bell _).le (by positivity)
  have hm : bell (pt (midTick i)-d) ≤ bell (pt (midTick i-a)) := by
    rw [delta_val h]
    exact bell_order (sub_nonneg.mpr hy) (sub_le_sub_left hd _)
  exact mul_le_mul hs (hm.trans (bell_val _)) (OuterTrial.positive_bell _).le (by positivity)

/-- Truncated subtraction gives a valid lower bound on the separation
    even if the observation interval and the location happen to overlap. -/
theorem mid_B (hb : pt b ≤ v) (i : ℕ) :
    B v (obs (320+i)) ≤ readD (midB b (midTick i)) := by
  rw [midB,read_db,Nat.cast_ofNat,div_self (by norm_num : (1000000:ℝ) ≠ 0),one_mul]
  apply le_trans _ (bell_val _)
  apply bell_order (by unfold pt; positivity)
  rcases le_total (midTick i+5) b with h | h
  · rw [delta_val h,sum_val,mid_tick,show pt 5=0.005 by norm_num [pt]]
    exact le_max_of_le_right (le_max_of_le_right (sub_le_sub_right hb _))
  rw [Nat.sub_eq_zero_of_le h,show pt 0=0 by norm_num [pt]]
  exact le_max_left _ _

theorem term_upper (hq : Q ∈ Icc (0:ℝ) 4.2)
    (he : ∀ y, 1.5 ≤ y → envelope p A Q y ≤ U R S d y)
    (hr : R-S ≤ (r:ℝ)/1000000) (hs : S-1 ≤ (s:ℝ)/1000000)
    (hd : d ≤ pt a) (ha : pt a ≤ 1)
    (hb : pt b ≤ v) (hv : v + 0.176 ≤ pt (b+177)) (h7 : 6500 ≤ b) (h8 : b ≤ 8000) (i : ℕ) (hi : i < 460) :
    0.005 * obsCap p A Q v (obs (320+i)) ≤
      (term r s a b i:ℝ)/(200000000*(denom:ℝ)) := by
  have ha' : a ≤ 1000 := by
    have h : (a:ℝ) ≤ 1000 := by unfold pt at ha; linarith only [ha]
    exact_mod_cast h
  have hy : 3100 ≤ midTick i ∧ midTick i ≤ 5395 := by unfold midTick; omega
  have ht : term r s a b i = price (midTick i) b (midP r s a (midTick i)) (midB b (midTick i)) := by
    change price (midTick i) b (r*lookup (midTick i)+s*lookup (midTick i-a))
      (1000000*lookup (b-(midTick i+5))) = _
    rw [lookup_eq (midTick i) (by omega) (by omega),lookup_eq (midTick i-a) (by omega) (by omega),
      lookup_eq (b-(midTick i+5)) (by omega) (by omega)]
    rfl
  rw [ht]
  exact price_upper hq (mid_tick i).symm hy.1 ((he _ (obs_lo _)).trans (mid_mix hr hs hd ha i))
    (mid_B hb i) hb hv h7

theorem middle_upper (hq : Q ∈ Icc (0:ℝ) 4.2)
    (he : ∀ y, 1.5 ≤ y → envelope p A Q y ≤ U R S d y)
    (hr : R-S ≤ (r:ℝ)/1000000) (hs : S-1 ≤ (s:ℝ)/1000000)
    (hd : d ≤ pt a) (ha : pt a ≤ 1)
    (hb : pt b ≤ v) (hv : v + 0.176 ≤ pt (b+177)) (h7 : 6500 ≤ b) (h8 : b ≤ 8000) :
    (∑ i ∈ Finset.range 460, 0.005 * obsCap p A Q v (obs (320+i))) ≤
      (middle r s a b).val := by
  have hn : 0 < denom := by exact_mod_cast dpos
  rw [middle,val_frac _ (Nat.mul_pos (by decide) hn),Nat.cast_mul,Nat.cast_ofNat,
    total460_eq,sumN_eq,Finset.sum_div]
  exact Finset.sum_le_sum fun i hi => term_upper hq he hr hs hd ha hb hv h7 h8 i (Finset.mem_range.mp hi)

theorem table_upper (hq : Q ∈ Icc (0:ℝ) 4.2)
    (he : ∀ y, 1.5 ≤ y → envelope p A Q y ≤ U R S d y)
    (hRS : S ≤ R) (hS : 1 ≤ S)
    (hr : R-S ≤ (r:ℝ)/1000000) (hs : S-1 ≤ (s:ℝ)/1000000)
    (hd : d ≤ pt a) (ha : pt a ≤ 1)
    (hb : pt b ≤ v) (hv : v + 0.176 ≤ pt (b+177))
    (h7 : 6500 ≤ b) (h8 : b ≤ 8000) :
    obsTable p A Q v ≤ (full r s a b).val := by
  have hv₀ : 4.5 ≤ v := by
    have h : (6500:ℝ) ≤ b := by exact_mod_cast h7
    unfold pt at hb
    linarith only [h,hb]
  have hw := replace_window
    (fun i => 0.005 * obsCap p A Q v (obs i))
    (fun i => 0.005 * charge R S d v (obs i))
    (fun i => mul_le_mul_of_nonneg_left
      (Drop.ordinary hq (by linarith only [hv₀]) (he _ (obs_lo i))) (by norm_num))
  have ht := clip_obs hRS hS (hd.trans ha) hv₀
  have hm := middle_upper hq he hr hs hd ha hb hv h7 h8
  have hf := endsCost_all hRS hS hr hs hd ha hb hv (by omega) h8
  unfold FrontObs.table clipped at ht
  rw [obsTable,full,val_plus]
  linarith only [hw,ht,hm,hf]

theorem settled_real (hx : settled i j r s a b u) :
    (stagePrice (i+40) j:ℝ)/tableBase + (full r s a b).val ≤ (u:ℝ)/1000000 := by
  have hm : ((stagePrice (i+40) j:ℝ)*(full r s a b).bot +
      (tableBase:ℝ)*(full r s a b).top)*1000000 ≤
      (u:ℝ)*tableBase*(full r s a b).bot := by
    unfold settled at hx
    exact_mod_cast hx
  rw [F.val,div_add_div _ _ tableBase_pos.ne' (bottom_pos _).ne',
    div_le_div_iff₀ (mul_pos tableBase_pos (bottom_pos _)) (by norm_num)]
  linarith only [hm]

theorem upper_debit (hp : p.σ=5) (hi : i ≤ 73) (hl : 100 ≤ j) (hu : j ≤ 166)
    (he : ∀ y, 1.5 ≤ y → envelope p (((i:ℝ)+40+1)/10) (((j:ℝ)+1)/40) y ≤
      U R S (pt (dCode j)) y)
    (hRS : S ≤ R) (hS : 1 ≤ S)
    (hr : R-S ≤ (r:ℝ)/1000000) (hs : S-1 ≤ (s:ℝ)/1000000)
    (hx : settled i j r s (dCode j) (RangePrice.mark i j) u) :
    testDebit p ((i:ℝ)+40) j ≤ (u:ℝ)/1000000 := by
  obtain ⟨_,ha⟩ := d_bounds hu
  obtain ⟨_,h8,hb,hv⟩ := RangePrice.mark_bounds hi hu
  have h7 : 6500 ≤ RangePrice.mark i j := by unfold RangePrice.mark; omega
  have hQ : ((j:ℝ)+1)/40 ∈ Icc (0:ℝ) 4.2 := by
    have h : (j:ℝ) ≤ 166 := by exact_mod_cast hu
    constructor <;> linarith only [h,Nat.cast_nonneg (α:=ℝ) j]
  have ho := table_upper hQ he hRS hS hr hs le_rfl ha hb hv h7 h8
  have hm := effort_fast (i:=i+40) (j:=j) hp tails_verified (by omega) (by omega)
  rw [Nat.cast_add,Nat.cast_ofNat] at hm
  rw [testDebit]
  refine le_trans (add_le_add ?_ ho) (settled_real hx)
  rw [le_div_iff₀ tableBase_pos,mul_comm]
  exact hm

/-- Full displacement weighting and an adaptive coefficient for each
    observation cell. Only the integer settlement remains per grid cell. -/
theorem upper_debit_weighted (hp : p.σ=5) (hi : i ≤ 73) (hl : 100 ≤ j) (hu : j ≤ 166)
    (hx : settled i j (Weighted.first i j) (Weighted.second i j) (dCode j)
      (RangePrice.mark i j) u) :
    testDebit p ((i:ℝ)+40) j ≤ (u:ℝ)/1000000 := by
  obtain ⟨hRS,hS,hr,hs⟩ := Weighted.split_bounds i j
  exact upper_debit hp hi hl hu (Weighted.he hp hi hu) hRS hS hr hs hx

end Wits.Gaussian.V14.Geo.Opening.FrontObs.Wide

end
end

-- V14EightLower 682dcc0bb7d339341efd1793750abfab86b8ca242afd74e1eb4c40bae346c625
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.Wide
open Parameters Local Local.Low TableBound Real Trace Packet Central
open OuterTrial.Calc Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {A Q y R S d v : ℝ} {r s a b u i j : ℕ}

theorem lower_columns (hp : p.σ=5) (hi : i ≤ 73) (hl : 6500 ≤ RangePrice.mark i j) (hu : j ≤ 166)
    (he : ∀ y, 1.5 ≤ y → envelope p (((i:ℝ)+40+1)/10) (((j:ℝ)+1)/40) y ≤
      U R S (pt (dCode j)) y)
    (hRS : S ≤ R) (hS : 1 ≤ S)
    (hr : R-S ≤ (r:ℝ)/1000000) (hs : S-1 ≤ (s:ℝ)/1000000)
    (hx : settled i j r s (dCode j) (RangePrice.mark i j) u) :
    testDebit p ((i:ℝ)+40) j ≤ (u:ℝ)/1000000 := by
  obtain ⟨_,ha⟩ := d_bounds hu
  obtain ⟨_,h8,hb,hv⟩ := RangePrice.mark_bounds hi hu
  have h7 := hl
  have hQ : ((j:ℝ)+1)/40 ∈ Icc (0:ℝ) 4.2 := by
    have h : (j:ℝ) ≤ 166 := by exact_mod_cast hu
    constructor <;> linarith only [h,Nat.cast_nonneg (α:=ℝ) j]
  have ho := table_upper hQ he hRS hS hr hs le_rfl ha hb hv h7 h8
  have hm := effort_fast (i:=i+40) (j:=j) hp tails_verified (by omega) (by omega)
  rw [Nat.cast_add,Nat.cast_ofNat] at hm
  rw [testDebit]
  refine le_trans (add_le_add ?_ ho) (settled_real hx)
  rw [le_div_iff₀ tableBase_pos,mul_comm]
  exact hm

/-- Full displacement weighting and an adaptive coefficient for each
    observation cell. Only the integer settlement remains per grid cell. -/
theorem lower_columns_weighted (hp : p.σ=5) (hi : i ≤ 73) (hl : 6500 ≤ RangePrice.mark i j) (hu : j ≤ 166)
    (hx : settled i j (Weighted.first i j) (Weighted.second i j) (dCode j)
      (RangePrice.mark i j) u) :
    testDebit p ((i:ℝ)+40) j ≤ (u:ℝ)/1000000 := by
  obtain ⟨hRS,hS,hr,hs⟩ := Weighted.split_bounds i j
  exact lower_columns hp hi hl hu (Weighted.he hp hi hu) hRS hS hr hs hx

end Wits.Gaussian.V14.Geo.Opening.FrontObs.Wide

end
end
