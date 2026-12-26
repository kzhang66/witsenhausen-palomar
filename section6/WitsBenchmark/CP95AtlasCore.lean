/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Intervals
public import WitsBenchmark.V14AdjacentTailData
public import WitsBenchmark.V14GeoTrig14
public import WitsBenchmark.V14GeoTrigData
public import WitsBenchmark.V14SavingEntryScreen
public import WitsBenchmark.V14SavingFrontObservations
public import WitsBenchmark.V14SavingFrontResidual
public import WitsBenchmark.V14SavingOuterEnvelopeTwo
public import WitsBenchmark.V14SavingOuterBell_M

@[expose] public section

-- V14SavingFrontSlopeTable f8bd44ebed635b170810e1125c929f8bf6426246e138a59bb0adb224e89e3ae0
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real Trace Packet Central
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

namespace IntegerFront

/-- The two possible residue classes of a positive width measured in thousandths. -/
def widthValue (v : ℕ) := 25*(v/2)+9*(v%2)

-- All four bounds have the common denominator 10! * 382500^5.
def den : ℕ := 3628800*382500^5
def sineP (u : ℕ) : ℕ := den + 30240*382500^3*u^4
def sineM (u : ℕ) : ℕ := 604800*382500^4*u^2 + 720*382500^2*u^6
def sineHi (u : ℕ) : ℕ := sineP u + 10*382500*u^8
def cosP (u : ℕ) : ℕ := den + 151200*382500^3*u^4 + 90*382500*u^8
def cosM (u : ℕ) : ℕ := 1814400*382500^4*u^2 + 5040*382500^2*u^6
def cosLo (u : ℕ) : ℕ := cosM u + u^10

/-- Candidate first admissible value of t+1. Its derivation is not trusted. -/
def start (u k : ℕ) : ℕ :=
  if u=0 then 0 else
    1 + (2*u*(34-k)*(sineP u - sineM u)-1)/(153*(cosP u - cosM u))

def passed (u k : ℕ) : Bool :=
  let a := 2*u*(34-k)
  let s := start u k
  decide (cosLo u ≤ cosP u ∧
    (202 ≤ s ∨ a*sineHi u + 153*s*cosLo u ≤ a*sineM u + 153*s*cosP u) ∧
    (s = 0 ∨ a*sineM u + 153*(s-1)*cosP u < a*sineP u + 153*(s-1)*cosM u))

set_option maxHeartbeats 32000000 in
theorem all_widths : inspectAll (fun v => inspectAll (passed (widthValue v)) 32) 78 = true :=
  by decide +kernel

theorem tests {v k : ℕ} (hv : v < 78) (hk : k ≤ 31) :
    passed (widthValue v) k = true :=
  inspect_spec (passed (widthValue v)) (inspect_spec (fun w => inspectAll (passed (widthValue w)) 32) all_widths hv) (show k < 32 by omega)

end IntegerFront
end Wits.Gaussian.V14.Geo.Opening

end
end

-- V14SavingFrontRiskNat a0c596dee3ef157d2a3f5e9d95083944f22cd2a5d2db49410f5b9dfb3c268bd4
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real Trace Packet Central
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

namespace IntegerFront
variable {i j k t d : ℕ}

def risk (k t : ℕ) := 10000*(35-k)^2+153*(t+1)^2

theorem lowRisk_iff (hk : k ≤ 31) (hd : d ≤ 35) :
    Saving.lowRisk k t < (d:ℝ)/100 ↔ 10000*(35-d)^2 < risk k t := by
  have hp : (d:ℝ) ≤ 35 := by exact_mod_cast hd
  rw [Saving.lowRisk,sub_lt_comm,Real.lt_sqrt (by linarith : 0 ≤ (0.35:ℝ)-(d:ℝ)/100)]
  rw [div_pow,freq_sq]
  unfold risk
  rw [←Nat.cast_lt (α:=ℝ)]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_sub hd, Nat.cast_sub (show k ≤ 35 by omega)]
  constructor <;> intro h <;> linarith only [h]

def cap (i j t : ℕ) := 4972+100*(i+1)+25*(j+t+2)

theorem cap_iff (n : ℕ) : Saving.limit i j t ≤ (n:ℝ)/1000 ↔ cap i j t ≤ n := by
  unfold cap Saving.limit
  rw [←Nat.cast_le (α:=ℝ)]
  push_cast
  constructor <;> intro h <;> linarith only [h]

def spacing (i : ℕ) := if i < 12 then 6134 else if i < 25 then 5800 else if i < 40 then 5600 else 4600
def width (i j t : ℕ) := spacing i - 25*(j+t+2)

theorem width_eq (i j t : ℕ) : Saving.minWidth i j t = (width i j t:ℝ)/1000 := by
  have he : Saving.space i = (spacing i:ℝ)/1000 := by
    unfold Saving.space spacing
    norm_cast
    split_ifs <;> norm_num
  unfold Saving.minWidth width
  rw [he]
  rcases le_total (25*(j+t+2)) (spacing i) with h|h
  · rw [Nat.cast_sub h]
    have hh : ((25*(j+t+2):ℕ):ℝ) ≤ (spacing i:ℝ) := Nat.cast_le.mpr h
    push_cast at hh ⊢
    rw [max_eq_right (by linarith only [hh])]
    ring
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div]
  have hh : (spacing i:ℝ) ≤ ((25*(j+t+2):ℕ):ℝ) := Nat.cast_le.mpr h
  push_cast at hh
  exact max_eq_left (by linarith only [hh])

theorem width_iff : Saving.minWidth i j t < 0.972 ↔ width i j t < 972 := by
  rw [width_eq,←Nat.cast_lt (α:=ℝ),Nat.cast_ofNat]
  constructor <;> intro h <;> linarith only [h]

theorem width_code (hw : width i j t < 972) :
    ∃ v < 78, widthValue v = width i j t := by
  have hu : width i j t % 25 = 0 ∨ width i j t % 25 = 9 := by
    unfold width spacing
    split_ifs <;> omega
  exact ⟨2*(width i j t / 25) + (width i j t % 25)/9,by omega,by unfold widthValue; omega⟩

end IntegerFront
end Wits.Gaussian.V14.Geo.Opening

end
end

-- V14SavingFrontLengths e414ec2a9a798710702ca4359c0e0d172b4c69a27a2b0d36ccd050b67a1bb734
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real Trace Packet Central
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace IntegerFront

/-- Physical k interval before testing slope and the three strict cutoffs. -/
def kLo (j t : ℕ) :=
  let l := (958*j^2 - 1000*(t+1)^2-1)/400000
  if j+t ≤ 210 then l else if j ≤ 98 then l else l+(22-l)

def kHi (j t : ℕ) :=
  if j+t < 182 then 0 else if 326 < j+t then 0 else
    32-(32-(6800+(j+1)^2-t^2)/400)

def riskFirst (j t k : ℕ) :=
  let x := risk k t
  if 3610000 < x then 0 else
    ((if 3240000 < x then 6428 else if 1690000 < x then 6828 else 7948)-25*(j+t+2))/100

def testFirst (j t k : ℕ) :=
  if 24 ≤ k then 0 else if j+t ≤ 210 then 0 else if j ≤ 98 then 0 else
    (17839999-50000*(j+t+2)-5150*(t+1))/200000

def firstI (j t k : ℕ) :=
  let a := riskFirst j t k
  a+(testFirst j t k-a)

def piece (j t k a b h : ℕ) :=
  let w := h-25*(j+t+2)
  if w < 972 then if start w k ≤ t+1 then b-(a+(firstI j t k-a)) else 0 else 0

def height (j t k : ℕ) :=
  piece j t k 0 12 6134 + piece j t k 12 25 5800 +
  piece j t k 25 40 5600 + piece j t k 40 74 4600

def fold (f : Nat → Nat) (n : Nat) : Nat := Nat.rec 0 (fun i v => Nat.add v (f i)) n
def stripe (j t : ℕ) := fold (fun m => height j t (m+kLo j t)) (kHi j t-kLo j t)
def countJ (m : ℕ) := fold (stripe (m+86)) 201

theorem fold_add (f : Nat → Nat) (n m : Nat) :
    fold f (n+m) = fold f n + fold (fun i => f (n+i)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change fold f (n+m) + f (n+m) =
      fold f n + (fold (fun k => f (n+k)) m + f (n+m))
    rw [ih,Nat.add_assoc]

end IntegerFront
end Wits.Gaussian.V14.Geo.Opening

end
end

-- V14SavingFrontCone 1049405a594d4fcbf3308818a8590325a9b9818c91a824ef5f6f64de91dba7c7
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real Trace Packet Central
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

/-- A common, explicit lower price at each knot, in the units of the integer grid. -/
def coneKnot (b : ℝ) (n : ℕ) : ℝ :=
  (max 0 (5*b-20*(n:ℝ)-7))^2 / 10^6

/-- Moving an endpoint outwards costs at most the difference of the unshifted squares. -/
private theorem cone_shift {b z x : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) (hb : z ≤ b) :
    (max 0 (b-x))^2 ≤ b^2-z^2+(max 0 (z-x))^2 := by
  rcases le_total x z with h|h
  · rw [max_eq_right (sub_nonneg.mpr (h.trans hb)), max_eq_right (sub_nonneg.mpr h)]
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hb)]
  rw [max_eq_left (sub_nonpos.mpr h)]
  have hle : max 0 (b-x) ≤ b-z :=
    max_le (sub_nonneg.mpr hb) (by linarith)
  nlinarith only [pow_le_pow_left₀ (le_max_left _ _) hle 2, mul_nonneg hz (sub_nonneg.mpr hb)]

/-- One proof for every displacement cell, knot, and positive or negative binary price. -/
theorem cone_row {t k b j n v : ℝ} (ht : 0 ≤ t) (hj : 0 ≤ j) (hn : 0 ≤ n)
    (hb : b^2 ≤ 400*k+(t+1)^2) :
    (max 0 (5*b-20*n-7))^2 / 10^6 ≤ rowFloor t k j n v := by
  let z := 5*t+2*j+7
  let x := 20*n+7
  let r := riskMin (t/40) ((t+1)/40) (k/100) ((k+1)/100) (j/100) ((j+1)/100) v
  let m := max 0 (max (5*t+2*j-20*n) (20*n-(5*t+2*j+7)))
  have hr : 0 ≤ r := (le_max_left _ _).trans (le_max_left _ _)
  have hr' : reverseMin ((t+1)/40) (k/100) (j/100) ((j+1)/100) ≤ r :=
    (le_max_right _ _).trans (le_max_left _ _)
  unfold reverseMin at hr'
  rw [max_eq_right (by nlinarith only [ht,hj] :
    j/100 * (2*((t+1)/40) + j/100) ≤ (j+1)/100 * (2*((t+1)/40)+(j+1)/100))] at hr'
  have hs : (5*b)^2-z^2 ≤ 10^6*r := by
    dsimp only [z]
    nlinarith only [hb,hr']
  have he : max 0 (z-x) ≤ m := by
    refine max_le (le_max_left _ _) (le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _)))
    dsimp only [z,x]
    linarith
  have hm := pow_le_pow_left₀ (le_max_left _ _) he 2
  rw [show 5*b-20*n-7=5*b-x by dsimp [x]; ring]
  change _ ≤ r + m^2 / 10^6
  rcases le_total (5*b) z with h|h
  · have hu := pow_le_pow_left₀ (le_max_left 0 (5*b-x)) (max_le_max le_rfl (sub_le_sub_right h x)) 2
    linarith only [hu,hm,hr]
  have hu := cone_shift (by dsimp [z]; positivity : 0 ≤ z) (by dsimp [x]; positivity : 0 ≤ x) h
  linarith only [hu,hs,hm]

/-- Sharp reverse-price floor. No sampling or trigonometric estimates are required. -/
theorem cone_certLine {t k b : ℝ} (ht : 0 ≤ t) (hk : k ≤ 31)
    (hb : b^2 ≤ 400*k+(t+1)^2) (n : ℕ) : coneKnot b n ≤ certLine t k n := by
  apply cert_bound
  · have h : b ≤ t+200 := by
      by_contra! h
      nlinarith only [hb,ht,hk, mul_pos (sub_pos.mpr h) (show 0 < b+t+200 by linarith)]
    have hw : max 0 (5*b-20*(n:ℝ)-7) ≤ 200*max (t/40+5-(n:ℝ)/10) 0 := by
      apply max_le (mul_nonneg (by norm_num) (le_max_right _ _))
      linarith only [h, le_max_left (t/40+5-(n:ℝ)/10) 0]
    unfold coneKnot ceilingCost
    nlinarith only [pow_le_pow_left₀ (le_max_left _ _) hw 2]
  intro j _
  exact ⟨0,by decide,cone_row ht (Nat.cast_nonneg j) (Nat.cast_nonneg n) hb⟩

theorem lowerTable_mono {p : Parameters} {a b : ℝ} {f g : ℕ → ℝ}
    (h : ∀ n : ℕ, n ≤ 80 → f n ≤ g n) : lowerTable p a b f ≤ lowerTable p a b g := by
  have hd (r : ℝ) : 0 < dens p r := gaussianPDFReal_pos _ _ _ p.Vpos
  have hu (n : ℕ) : 0 ≤ minRatio p a b n :=
    le_min (div_nonneg (hd _).le (tpos p a).le) (div_nonneg (hd _).le (tpos p b).le)
  have hw : 0 ≤ fullWeight := by unfold fullWeight; norm_num
  unfold lowerTable
  refine sub_le_sub (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
  · exact mul_le_mul_of_nonneg_right (h 0 (by decide))
      (mul_nonneg (mul_nonneg hw (by norm_num)) (hu _))
  · apply Finset.sum_le_sum
    intro n hn
    have := Finset.mem_range.mp hn
    exact mul_le_mul_of_nonneg_right (h (n+1) (by omega)) (mul_nonneg hw (hu _))
  · exact mul_le_mul_of_nonneg_right (h 80 le_rfl) (mul_nonneg (div_nonneg hw (by norm_num)) (hu _))

/-- A single comparison per source cell covers all pairs with sufficiently high energy.
The gain can be discarded. In particular this does not spend the first-price credit twice. -/
def conePass (p : Parameters) (i j e : ℕ) : Prop :=
  0.0005002 < tableDelta p ((i:ℝ)+40) j (coneKnot (Real.sqrt e)) 0

theorem costCheck_of_cone {p : Parameters} {i j t k e : ℕ} (hk : k ≤ 31)
    (h : conePass p i j e) (he : e ≤ 400*k+(t+1)^2) : costCheck p i j t k := by
  have hc (n : ℕ) : coneKnot (Real.sqrt e) n ≤ certLine t k n := by
    apply cone_certLine (Nat.cast_nonneg t) (by exact_mod_cast hk)
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast he
  refine ⟨1,by norm_num,lt_of_lt_of_le h ?_⟩
  unfold tableDelta
  exact sub_le_sub (add_le_add (lowerTable_mono (fun n _ => hc n)) (le_max_left _ _)) le_rfl

/-- `52802` can be used for a pair with no validated scalar comparison. -/
theorem entire_of_cones {p : Parameters} (E : ℕ → ℕ → ℕ)
    (hpass : ∀ i j, i ≤ 73 → 86 ≤ j → j ≤ 166 → E i j ≤ 52801 → conePass p i j (E i j))
    (hrest : ∀ i j t k : ℕ, i ≤ 73 → 86 ≤ j → j ≤ 166 → t ≤ 200 → k ≤ 31 →
      Saving.Screen i j t k → Saving.scrutinize i j t k → 400*k+(t+1)^2 < E i j →
      costCheck p i j t k ∨ CaseId i j t k) : Entire p := by
  intro i j t k hi hj hu ht hk hs hr
  rcases lt_or_ge (400*k+(t+1)^2) (E i j) with he|he
  · exact hrest i j t k hi hj hu ht hk hs hr he
  have hmax : 400*k+(t+1)^2 ≤ 52801 := by
    have := Nat.pow_le_pow_left (show t+1 ≤ 201 by omega) 2
    omega
  exact Or.inl (costCheck_of_cone hk (hpass i j hi hj hu (he.trans hmax)) he)

end Wits.Gaussian.V14.Geo.Opening

end
end

-- V14SavingFrontPriceLaw 99ee71746eb286dea3c416e61f48fde751fb06f0453d9f4bb3e27298a2b54d0f
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real Trace Packet Central
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace IntegerFront.ConeLaw
open OuterTrial.Calc Saving.Hard.Price Saving.Hard.Price.Acc
variable {p : Parameters} {a b i n : ℕ} {x y : ℝ}

def floorLaw (a n : ℕ) :=
  let f := loH a
  f.top * loE (OuterTrial.Calc.jump a (a+100*n)+1) * 100000000 /
    (f.bot * Saving.Hard.Price.Acc.Q * 25)

theorem law_le (hp : p.σ=5) (ha : 0 < a) (n : ℕ) :
    (floorLaw a n:ℝ)/100000000 ≤ dens p (sourceKnot (pt a) n)/tail p (pt a) := by
  let j := a+100*n
  have hj : a ≤ j := by dsimp [j]; omega
  have ht : sourceKnot (pt a) n = pt j := by
    unfold sourceKnot pt
    dsimp only [j]
    push_cast
    ring
  let e := loE (OuterTrial.Calc.jump a j+1)
  have he : readQ e ≤ exp (-difference a j) := by
    apply (exp_bounds _).1.trans
    apply exp_le_exp.mpr
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [(jump_grid hj).2]
  have h1 := mul_le_mul (low_rate hp ha) he
    (show 0 ≤ readQ e from div_nonneg (Nat.cast_nonneg _) qpos.le)
    (positive_rate p _).le
  rw [ht,source_change hp a j]
  refine le_trans ?_ ((div_le_div_of_nonneg_right h1 (show (0:ℝ) ≤ 25 by norm_num)).trans ?_)
  · have hh : floorLaw a n * ((loH a).bot * Saving.Hard.Price.Acc.Q * 25) ≤
        (loH a).top * e * 100000000 := Nat.div_mul_le_self _ _
    have hu := Nat.cast_le (α:=ℝ) |>.mpr hh
    push_cast at hu
    unfold F.val readQ
    have hb := bottom_pos (loH a)
    have hq := qpos
    rw [div_mul_div_comm,div_div]
    exact (div_le_div_iff₀ (by norm_num) (mul_pos (mul_pos hb hq) (by norm_num))).mpr hu
  unfold OuterTrial.Calc.rate
  have h := tpos p (pt a)
  field_simp
  exact le_of_eq (by ring)

def law (a b n : ℕ) := min (floorLaw a n) (floorLaw b n)

theorem uniform_law (hp : p.σ=5) (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Icc (pt a) (pt b)) (hy : y ∈ Icc (pt a) (pt b)) (n : ℕ) :
    (law a b n:ℝ)/100000000 ≤ minRatio p x y n := by
  have hm : (law a b n:ℝ)/100000000 ≤ minRatio p (pt a) (pt b) n :=
    le_min ((div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (by norm_num)).trans
      (law_le hp ha n)) ((div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _))
        (by norm_num)).trans (law_le hp hb n))
  exact le_min (hm.trans (density_endpoint hp ((n:ℝ)*0.1) hx))
    (hm.trans (density_endpoint hp ((n:ℝ)*0.1) hy))

end IntegerFront.ConeLaw
end Wits.Gaussian.V14.Geo.Opening

end
end

-- V14SavingFrontSlopeBounds 84eecfed25fc4eb3bc1d0a58c079da5c7a855fe02b6b11388e5a671ae756b7bf
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real Trace Packet Central
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

namespace IntegerFront

private theorem freqP (n : ℕ) : freq^(2*n) = (400/153:ℝ)^n := by
  rw [pow_mul,show freq^2 = 400/153 by rw [freq_sq]; norm_num]

def num (u : ℕ) := 765*(den:ℝ)*freq*sin (freq*((u:ℝ)/1000))
def denom (u : ℕ) := 153*(den:ℝ)*cos (freq*((u:ℝ)/1000))

theorem den_pos : 0 < (den:ℝ) := by unfold den; positivity

theorem poly7 (u : ℕ) : 2*u*((sineP u:ℝ) - sineM u) ≤ num u := by
  let z := freq*((u:ℝ)/1000)
  have hz : 0 ≤ z := mul_nonneg freq_pos.le (by positivity)
  have h := sub_nonneg.mp (deg07 z hz)
  have hp : 0 < 765*(den:ℝ)*freq := by have := den_pos; have := freq_pos; positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hp.le)
  simp only [z,sineHi,sineP,sineM,cosLo,cosP,cosM,den]
  push_cast
  ring_nf
  rw [show freq^2 = _ from freqP 1,show freq^4 = _ from freqP 2,show freq^6 = _ from freqP 3,show freq^8 = _ from freqP 4]
  ring

theorem poly9 (u : ℕ) : num u ≤ 2*u*((sineHi u:ℝ) - sineM u) := by
  let z := freq*((u:ℝ)/1000)
  have hz : 0 ≤ z := mul_nonneg freq_pos.le (by positivity)
  have h := sub_nonneg.mp (deg09 z hz)
  have hp : 0 < 765*(den:ℝ)*freq := by have := den_pos; have := freq_pos; positivity
  refine le_trans (mul_le_mul_of_nonneg_left h hp.le) (le_of_eq ?_)
  simp only [z,sineHi,sineP,sineM,cosLo,cosP,cosM,den]
  push_cast
  ring_nf
  rw [show freq^2 = _ from freqP 1,show freq^4 = _ from freqP 2,show freq^6 = _ from freqP 3,show freq^8 = _ from freqP 4,show freq^10 = _ from freqP 5]
  ring

theorem poly8 (u : ℕ) : denom u ≤ 153*((cosP u:ℝ) - cosM u) := by
  let z := freq*((u:ℝ)/1000)
  have hz : 0 ≤ z := mul_nonneg freq_pos.le (by positivity)
  have h := sub_nonneg.mp (deg08 z hz)
  have hp : 0 < 153*(den:ℝ) := by have := den_pos; have := freq_pos; positivity
  refine le_trans (mul_le_mul_of_nonneg_left h hp.le) (le_of_eq ?_)
  simp only [z,sineHi,sineP,sineM,cosLo,cosP,cosM,den]
  push_cast
  ring_nf
  rw [show freq^2 = _ from freqP 1,show freq^4 = _ from freqP 2,show freq^6 = _ from freqP 3,show freq^8 = _ from freqP 4]
  ring

theorem poly10 (u : ℕ) : 153*((cosP u:ℝ) - cosLo u) ≤ denom u := by
  let z := freq*((u:ℝ)/1000)
  have hz : 0 ≤ z := mul_nonneg freq_pos.le (by positivity)
  have h := sub_nonneg.mp (deg10 z hz)
  have hp : 0 < 153*(den:ℝ) := by have := den_pos; have := freq_pos; positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hp.le)
  simp only [z,sineHi,sineP,sineM,cosLo,cosP,cosM,den]
  push_cast
  ring_nf
  rw [show freq^2 = _ from freqP 1,show freq^4 = _ from freqP 2,show freq^6 = _ from freqP 3,show freq^8 = _ from freqP 4,show freq^10 = _ from freqP 5]
  ring

end IntegerFront
end Wits.Gaussian.V14.Geo.Opening

end
end

-- V14SavingFrontSlope de1bf3f075f1ab5dd8d83116ce277d99fe208cfca25a019de40e4f40c0791e45
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real Trace Packet Central
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

namespace IntegerFront
variable {k t u : ℕ}

theorem start_iff (ok : passed u k = true) (ht : t ≤ 200) (hk : k ≤ 31) :
    (34-(k:ℝ))*num u ≤ ((t:ℝ)+1)*denom u ↔ start u k ≤ t+1 := by
  simp only [passed,decide_eq_true_eq] at ok
  obtain ⟨h0,h1,h2⟩ := ok
  have hp : 0 ≤ denom u := le_trans
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (Nat.cast_le.mpr h0))) (poly10 u)
  have hk' : 0 ≤ 34-(k:ℝ) := sub_nonneg.mpr (by exact_mod_cast (show k ≤ 34 by omega))
  constructor
  · intro h
    by_contra! hs
    let v := start u k - 1
    have ht' : t+1 ≤ v := by dsimp [v]; omega
    have hh : ((t:ℝ)+1) ≤ (v:ℝ) := by exact_mod_cast ht'
    have h3 := h2.resolve_left (by omega)
    have ha : ((2*u*(34-k)*sineM u + 153*v*cosP u : ℕ) : ℝ) <
        ((2*u*(34-k)*sineP u + 153*v*cosM u : ℕ) : ℝ) := Nat.cast_lt.mpr h3
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show k ≤ 34 by omega),Nat.cast_ofNat] at ha
    have hl := (mul_le_mul_of_nonneg_left (poly7 u) hk').trans
      ((h.trans (mul_le_mul_of_nonneg_right hh hp)).trans
      (mul_le_mul_of_nonneg_left (poly8 u) (Nat.cast_nonneg v)))
    linarith only [hl,ha]
  intro h
  have h3 := h1.resolve_left (by omega)
  have ha : ((2*u*(34-k)*sineHi u + 153*start u k*cosLo u : ℕ) : ℝ) ≤
      ((2*u*(34-k)*sineM u + 153*start u k*cosP u : ℕ) : ℝ) := Nat.cast_le.mpr h3
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show k ≤ 34 by omega),Nat.cast_ofNat] at ha
  have hh : (start u k : ℝ) ≤ (t:ℝ)+1 := by exact_mod_cast h
  refine le_trans (mul_le_mul_of_nonneg_left (poly9 u) hk') (le_trans ?_
    ((mul_le_mul_of_nonneg_left (poly10 u) (Nat.cast_nonneg (start u k))).trans
    (mul_le_mul_of_nonneg_right hh hp)))
  linarith only [ha]

theorem slope_iff (ok : passed u k = true) (ht : t ≤ 200) (hk : k ≤ 31) :
    (0.35-(k:ℝ)/100-0.01)*freq*sin (freq*((u:ℝ)/1000)) ≤
      0.08*(((t:ℝ)+1)/40)*cos (freq*((u:ℝ)/1000)) ↔ start u k ≤ t+1 := by
  rw [←start_iff ok ht hk,←mul_le_mul_iff_of_pos_left (show 0 < 76500*(den:ℝ) from
    mul_pos (by norm_num) den_pos)]
  unfold num denom
  constructor <;> intro h <;> linarith only [h]

end IntegerFront
end Wits.Gaussian.V14.Geo.Opening

end
end

-- V14SavingFrontInteger 7fbd79228467cb3e6d222cd499ae920bbbdde50f8fca60d8d95e7dc35abad106
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real Trace Packet Central
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

namespace IntegerFront
variable {i j k t : ℕ}

def retains (j t k : ℕ) : Bool := decide
  (184 ≤ j+t+2 ∧ j+t ≤ 326 ∧ 958*j^2 ≤ 1000*(400*(k+1)+(t+1)^2) ∧
    400*k+t^2 ≤ 6400+(j+1)^2)

def checks (i j t k : ℕ) : Bool := decide
  (j+t ≤ 210 ∨ j ≤ 98 ∨ 24 ≤ k ∨
    (22 ≤ k ∧ 25840000 ≤ (8200+200*i+50*(j+t+2))*1000+103*50*(t+1)))

def screens (i j t k : ℕ) : Bool := decide
  (retains j t k = true ∧ width i j t < 972 ∧ start (width i j t) k ≤ t+1 ∧
    (cap i j t ≤ 11400 → 10000*(35-16)^2 < risk k t) ∧
    (cap i j t ≤ 11800 → 10000*(35-17)^2 < risk k t) ∧
    (cap i j t ≤ 12920 → 10000*(35-22)^2 < risk k t))

theorem retains_iff : retains j t k = true ↔ Saving.retained j t k := by
  rw [retains,decide_eq_true_eq,Saving.retained]
  norm_cast

theorem checks_iff : checks i j t k = true ↔ Saving.scrutinize i j t k := by
  rw [checks,decide_eq_true_eq,Saving.scrutinize]
  norm_cast

theorem screens_iff (ht : t ≤ 200) (hk : k ≤ 31) :
    screens i j t k = true ↔ Saving.Screen i j t k := by
  have h16 := lowRisk_iff (t:=t) hk (d:=16) (by decide)
  have h17 := lowRisk_iff (t:=t) hk (d:=17) (by decide)
  have h22 := lowRisk_iff (t:=t) hk (d:=22) (by decide)
  have h40 := cap_iff (i:=i) (j:=j) (t:=t) 11400
  have h80 := cap_iff (i:=i) (j:=j) (t:=t) 11800
  have h92 := cap_iff (i:=i) (j:=j) (t:=t) 12920
  rw [show ((16:ℕ):ℝ)/100 = 0.16 by norm_num] at h16
  rw [show ((17:ℕ):ℝ)/100 = 0.17 by norm_num] at h17
  rw [show ((22:ℕ):ℝ)/100 = 0.22 by norm_num] at h22
  rw [show ((11400:ℕ):ℝ)/1000 = 11.40 by norm_num] at h40
  rw [show ((11800:ℕ):ℝ)/1000 = 11.80 by norm_num] at h80
  rw [show ((12920:ℕ):ℝ)/1000 = 12.92 by norm_num] at h92
  have sl (hw : width i j t < 972) :
      (0.35-(k:ℝ)/100-0.01)*freq*sin (freq*Saving.minWidth i j t) ≤
        0.08*(((t:ℝ)+1)/40)*cos (freq*Saving.minWidth i j t) ↔
      start (width i j t) k ≤ t+1 := by
    obtain ⟨v,hv,he⟩ := width_code hw
    rw [width_eq,←he]
    exact slope_iff (tests hv hk) ht hk
  rw [screens,decide_eq_true_eq,retains_iff]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    exact ⟨h₁,width_iff.mpr h₂,(sl h₂).mpr h₃,
      fun h => h16.mpr (h₄ (h40.mp h)),fun h => h17.mpr (h₅ (h80.mp h)),
      fun h => h22.mpr (h₆ (h92.mp h))⟩
  intro h
  exact ⟨h.prices,width_iff.mp h.width,(sl (width_iff.mp h.width)).mp h.slope,
    fun z => h16.mp (h.near (h40.mpr z)),fun z => h17.mp (h.mid (h80.mpr z)),
    fun z => h22.mp (h.far (h92.mpr z))⟩

def chosen (i j t k : ℕ) := screens i j t k && checks i j t k

theorem chosen_iff (ht : t ≤ 200) (hk : k ≤ 31) :
    chosen i j t k = true ↔ Saving.Screen i j t k ∧ Saving.scrutinize i j t k := by
  rw [chosen,Bool.and_eq_true,screens_iff ht hk,checks_iff]

theorem entire_iff (p : Parameters) :
    Entire p ↔ ∀ i j t k : ℕ, i ≤ 73 → 86 ≤ j → j ≤ 166 → t ≤ 200 → k ≤ 31 →
      chosen i j t k = true → costCheck p i j t k ∨ CaseId i j t k := by
  constructor
  · intro h i j t k hi hj hu ht hk hc
    obtain ⟨hs,hr⟩ := (chosen_iff ht hk).mp hc
    exact h i j t k hi hj hu ht hk hs hr
  intro h i j t k hi hj hu ht hk hs hr
  exact h i j t k hi hj hu ht hk ((chosen_iff ht hk).mpr ⟨hs,hr⟩)

end IntegerFront
end Wits.Gaussian.V14.Geo.Opening

end
end

-- V14SavingFrontCounting 33e8904a188a040b62d5f3739fec1bd3e8805ea4ce1fbffd3aa296e75796bcd0
section
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
set_option maxHeartbeats 550000
set_option Elab.async false
set_option maxRecDepth 16000
namespace IntegerFront
open Finset
variable {i j t k a b h : ℕ}

theorem legalK (hk : k < 32) :
    k ∈ Ico (kLo j t) (kHi j t) ∧ testFirst j t k ≤ i ↔
    retains j t k = true ∧ checks i j t k = true := by
  rw [mem_Ico,retains,checks,decide_eq_true_eq,decide_eq_true_eq]
  have hu : k < kHi j t ↔ 184 ≤ j+t+2 ∧ j+t ≤ 326 ∧ 400*k+t^2 ≤ 6400+(j+1)^2 := by
    unfold kHi
    split_ifs <;> omega
  have hl : kLo j t ≤ k ∧ testFirst j t k ≤ i ↔ 958*j^2 ≤ 1000*(400*(k+1)+(t+1)^2) ∧
      (j+t ≤ 210 ∨ j ≤ 98 ∨ 24 ≤ k ∨ (22 ≤ k ∧ 25840000 ≤ (8200+200*i+50*(j+t+2))*1000+103*50*(t+1))) := by
    unfold kLo testFirst
    dsimp only
    split_ifs <;> omega
  constructor
  · rintro ⟨⟨l,u⟩,c⟩
    obtain ⟨a,b,d⟩ := hu.mp u
    obtain ⟨r,s⟩ := hl.mp ⟨l,c⟩
    exact ⟨⟨a,b,r,d⟩,s⟩
  rintro ⟨⟨a,b,r,d⟩,s⟩
  obtain ⟨l,c⟩ := hl.mpr ⟨r,s⟩
  exact ⟨⟨l,hu.mpr ⟨a,b,d⟩⟩,c⟩

theorem eligible (j t k i : ℕ) :
    riskFirst j t k ≤ i ↔
      (cap i j t ≤ 11400 → 3610000 < risk k t) ∧
      (cap i j t ≤ 11800 → 3240000 < risk k t) ∧
      (cap i j t ≤ 12920 → 1690000 < risk k t) := by
  unfold riskFirst cap
  dsimp only
  split_ifs <;> omega

theorem chosen_interval (hk : k < 32) :
    chosen i j t k = true ↔ k ∈ Ico (kLo j t) (kHi j t) ∧ firstI j t k ≤ i ∧
      width i j t < 972 ∧ start (width i j t) k ≤ t+1 := by
  have hf : firstI j t k ≤ i ↔ testFirst j t k ≤ i ∧ riskFirst j t k ≤ i := by
    unfold firstI
    dsimp only
    omega
  rw [chosen,Bool.and_eq_true,screens,decide_eq_true_eq,hf,eligible]
  have hl := legalK (j:=j) (t:=t) (i:=i) hk
  simp only [show 10000*(35-16:ℕ)^2 = 3610000 by decide,
    show 10000*(35-17:ℕ)^2 = 3240000 by decide,
    show 10000*(35-22:ℕ)^2 = 1690000 by decide]
  constructor
  · rintro ⟨⟨a,b,c,d⟩,e⟩
    obtain ⟨x,y⟩ := hl.mpr ⟨a,e⟩
    exact ⟨x,⟨y,d⟩,b,c⟩
  rintro ⟨x,⟨y,d⟩,b,c⟩
  obtain ⟨a,e⟩ := hl.mp ⟨x,y⟩
  exact ⟨⟨a,b,c,d⟩,e⟩

theorem kHi_le (j t : ℕ) : kHi j t ≤ 32 := by
  unfold kHi
  split_ifs <;> omega

theorem slice_card (hk : k ∈ Ico (kLo j t) (kHi j t))
    (hh : ∀ i ∈ Ico a b, spacing i = h) :
    ∑ i ∈ Ico a b, (if chosen i j t k = true then 1 else 0) = piece j t k a b h := by
  have hk' := (mem_Ico.mp hk).2.trans_le (kHi_le j t)
  let w := h-25*(j+t+2)
  have he (i : ℕ) (hi : i ∈ Ico a b) : chosen i j t k = true ↔
      firstI j t k ≤ i ∧ w < 972 ∧ start w k ≤ t+1 := by
    rw [chosen_interval hk',and_iff_right hk,width,hh i hi]
  unfold piece
  dsimp only
  by_cases hp : w < 972
  · rw [if_pos hp]
    by_cases hs : start w k ≤ t+1
    · rw [if_pos hs,←sum_filter]
      have hz : (Ico a b).filter (fun i => chosen i j t k = true) =
          Ico (a+(firstI j t k-a)) b := by
        ext i
        rw [mem_filter]
        by_cases hi : i ∈ Ico a b
        · rw [he i hi,mem_Ico,mem_Ico]
          omega
        rw [mem_Ico] at hi
        rw [mem_Ico,mem_Ico]
        omega
      rw [hz,sum_const,smul_eq_mul,mul_one,Nat.card_Ico]
    rw [if_neg hs]
    exact sum_eq_zero fun i hi => if_neg fun h' => hs ((he i hi).mp h').2.2
  rw [if_neg hp]
  exact sum_eq_zero fun i hi => if_neg fun h' => hp ((he i hi).mp h').2.1

theorem height_eq (hk : k ∈ Ico (kLo j t) (kHi j t)) :
    ∑ i ∈ range 74, (if chosen i j t k = true then 1 else 0) = height j t k := by
  have he : range 74 = Ico 0 74 := by ext n; simp
  rw [he,←sum_Ico_consecutive _ (by decide : 0 ≤ 40) (by decide : 40 ≤ 74),
    ←sum_Ico_consecutive _ (by decide : 0 ≤ 25) (by decide : 25 ≤ 40),
    ←sum_Ico_consecutive _ (by decide : 0 ≤ 12) (by decide : 12 ≤ 25)]
  unfold height
  refine congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add ?_ ?_) ?_) ?_
  all_goals
    apply slice_card hk
    intro i hi
    rw [mem_Ico] at hi
    unfold spacing
    split_ifs <;> omega

theorem fold_eq (f : ℕ → ℕ) (n : ℕ) : fold f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [fold]
  | succ n ih =>
    rw [sum_range_succ,←ih]
    rfl

theorem stripe_eq (j t : ℕ) :
    (∑ k ∈ range 32, ∑ i ∈ range 74, (if chosen i j t k = true then 1 else 0)) =
      stripe j t := by
  have hs : Ico (kLo j t) (kHi j t) ⊆ range 32 := by
    intro k hk
    exact mem_range.mpr ((mem_Ico.mp hk).2.trans_le (kHi_le j t))
  rw [←sum_subset (f:=fun k => ∑ i ∈ range 74, (if chosen i j t k = true then (1:ℕ) else 0)) hs (by
    intro k hk hn
    apply sum_eq_zero
    intro i _
    exact if_neg fun h => hn ((chosen_interval (mem_range.mp hk)).mp h).1)]
  have he : (∑ k ∈ Ico (kLo j t) (kHi j t), ∑ i ∈ range 74, (if chosen i j t k = true then (1:ℕ) else 0)) =
      ∑ k ∈ Ico (kLo j t) (kHi j t), height j t k := sum_congr rfl fun k hk => height_eq hk
  refine he.trans ?_
  rw [stripe,fold_eq,sum_Ico_eq_sum_range]
  exact sum_congr rfl fun x _ => congrArg (height j t) (Nat.add_comm _ _)

def grid := Ico 86 167 ×ˢ (range 201 ×ˢ (range 32 ×ˢ range 74))
def select (x : ℕ × ℕ × ℕ × ℕ) := chosen x.2.2.2 x.1 x.2.1 x.2.2.1

private theorem count_product (s : Finset ℕ) :
    #((s ×ˢ (range 201 ×ˢ (range 32 ×ˢ range 74))).filter (fun x => select x = true)) =
      ∑ j ∈ s, fold (stripe j) 201 := by
  let g := s ×ˢ (range 201 ×ˢ (range 32 ×ˢ range 74))
  have h : #(g.filter (fun c => select c = true)) =
      ∑ c ∈ g, (if select c = true then 1 else 0) := by
    rw [←sum_filter]
    simp
  refine h.trans ?_
  unfold g
  rw [sum_product]
  refine sum_congr rfl ?_
  intro j _
  rw [sum_product,fold_eq]
  refine sum_congr rfl ?_
  intro t _
  rw [sum_product]
  exact stripe_eq j t

private theorem count_interval (f : ℕ → ℕ) (a b : ℕ) :
    ∑ j ∈ Ico a b, f j = fold (fun j => f (j+a)) (b-a) := by
  rw [sum_Ico_eq_sum_range,fold_eq]
  exact sum_congr rfl fun j _ => congrArg f (Nat.add_comm a j)

theorem grid_count : #(grid.filter (fun c => select c = true)) = fold countJ 81 :=
  (count_product (Ico 86 167)).trans (count_interval (fun j => fold (stripe j) 201) 86 167)

end IntegerFront
end Wits.Gaussian.V14.Geo.Opening

end
end

-- V14SavingFrontPriceFloor b5782736a20f8686b62161320e4220577688f382e26309201a6f02c4c33f70cf
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real Trace Packet Central
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace IntegerFront.ConeLaw
open OuterTrial.Calc
variable {p : Parameters} {a b n : ℕ} {x y : ℝ}

def numerator (a b n : ℕ) := (778-20*n)^2 * law a b n

def anchor (a b : ℕ) :=
  977*numerator a b 0 + 2000*fold (fun k => numerator a b (k+1)) 79

private theorem knot_num (n : ℕ) : coneKnot 157 n = ((778-20*n:ℕ):ℝ)^2/10^6 := by
  unfold coneKnot
  rcases le_total (20*n) 778 with h|h
  · have hv : 20*(n:ℝ) ≤ 778 := by exact_mod_cast h
    rw [Nat.cast_sub h,max_eq_right (by linarith)]
    push_cast
    ring
  have hv : 778 ≤ 20*(n:ℝ) := by exact_mod_cast h
  rw [Nat.sub_eq_zero_of_le h,max_eq_left (by linarith)]
  norm_num

theorem anchor_floor (hp : p.σ=5) (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Icc (pt a) (pt b)) (hy : y ∈ Icc (pt a) (pt b)) :
    (anchor a b:ℝ)*29999/60000000000000000000000-0.0001 ≤
      lowerTable p x y (coneKnot 157) := by
  have he (n : ℕ) : (numerator a b n:ℝ)*29999/30000000000000000000 ≤
      coneKnot 157 n * (fullWeight*minRatio p x y n) := by
    have h := mul_le_mul_of_nonneg_left (uniform_law hp ha hb hx hy n)
      (sq_nonneg ((↑(778-20*n:ℕ)):ℝ))
    rw [knot_num,numerator,Nat.cast_mul,Nat.cast_pow,fullWeight]
    linarith only [h]
  have h0 := he 0
  have hs : ((fold (fun k => numerator a b (k+1)) 79:ℕ):ℝ)*29999/30000000000000000000 ≤
      ∑ k ∈ Finset.range 79, coneKnot 157 (k+1)*(fullWeight*minRatio p x y (k+1)) := by
    rw [fold_eq,Nat.cast_sum,Finset.sum_mul,Finset.sum_div]
    exact Finset.sum_le_sum fun k _ => he (k+1)
  have h80 := uniform_law hp ha hb hx hy 80
  have hz : 0 ≤ minRatio p x y 80 := le_trans (by positivity) h80
  have hlast : 0 ≤ coneKnot 157 80 * (fullWeight/2*minRatio p x y 80) := by
    have hw : 0 ≤ fullWeight := by unfold fullWeight; norm_num
    unfold coneKnot
    positivity
  rw [lowerTable,anchor,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  linarith only [h0,hs,hlast]

end IntegerFront.ConeLaw
end Wits.Gaussian.V14.Geo.Opening

end
end

-- V14SavingFrontPriceBands 4d04539ef09c8c51ff4c2e43a61293036e940a1014e67024d93373d8c407b85b
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real Trace Packet Central
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace IntegerFront.ConeLaw

open OuterTrial.Calc
def bandLo (m : ℕ) := 8050 + 1000*m
def bandHi (m : ℕ) := min 15575 (9175 + 1000*m)
def chargeLimit (m : ℕ) : ℕ :=
  if m=0 then 226 else if m=1 then 231 else if m=2 then 238 else if m=3 then 247 else
  if m=4 then 258 else if m=5 then 270 else if m=6 then 284 else 290

def pass (m : ℕ) : Bool := decide
    ((10000*chargeLimit m+6002)*60000000000000000000000 <
      anchor (bandLo m) (bandHi m)*29999*10000000)
set_option maxHeartbeats 20000000 in
theorem eight_bands : inspectAll pass 8 = true := by decide +kernel

theorem band_floor {p : Parameters} (hp : p.σ=5) {m : ℕ} (hm : m < 8)
    {x y : ℝ} (hx : x ∈ Icc (pt (bandLo m)) (pt (bandHi m)))
    (hy : y ∈ Icc (pt (bandLo m)) (pt (bandHi m))) :
    (chargeLimit m:ℝ)/1000 + 0.0005002 < lowerTable p x y (coneKnot 157) := by
  have h := inspect_spec pass eight_bands hm
  rw [pass,decide_eq_true_eq] at h
  have h' := Nat.cast_lt (α:=ℝ) |>.mpr h
  push_cast at h'
  refine lt_of_lt_of_le ?_ (anchor_floor hp (by unfold bandLo; omega)
    (by unfold bandHi; omega) hx hy)
  linarith only [h']

theorem high_right {p : Parameters} (hp : p.σ=5) {i j t k : ℕ} (hi : i ≤ 73)
    (hj : 162 ≤ j) (hu : j ≤ 166) (hk : k ≤ 31) (hs : Saving.Screen i j t k)
    (htest : testDebit p ((i:ℝ)+40) j ≤ (chargeLimit (i/10):ℝ)/1000) :
    costCheck p i j t k := by
  have hL : pt (bandLo (i/10)) ≤ rLeft ((i:ℝ)+40) j := by
    have h : (bandLo (i/10):ℝ) ≤ 4000+100*i+25*j := by
      exact_mod_cast (show bandLo (i/10) ≤ 4000+100*i+25*j by unfold bandLo; omega)
    unfold pt rLeft
    linarith
  have hU : rRight ((i:ℝ)+40) j ≤ pt (bandHi (i/10)) := by
    have h : 4100+100*(i:ℝ)+25*((j:ℝ)+1) ≤ (bandHi (i/10):ℝ) := by
      exact_mod_cast (show 4100+100*i+25*(j+1) ≤ bandHi (i/10) by unfold bandHi; omega)
    unfold pt rRight
    linarith
  have hr : rLeft ((i:ℝ)+40) j ≤ rRight ((i:ℝ)+40) j := by unfold rLeft rRight; linarith
  have h1 := band_floor hp (by omega : i/10 < 8) ⟨hL,hr.trans hU⟩ ⟨hL.trans hr,hU⟩
  have hh : (162:ℝ) ≤ j := by exact_mod_cast hj
  have hb : (157:ℝ)^2 ≤ 400*k+((t:ℝ)+1)^2 := by
    nlinarith only [hs.prices.2.2.1,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 162) hh 2]
  have h2 : lowerTable p (rLeft ((i:ℝ)+40) j) (rRight ((i:ℝ)+40) j) (coneKnot 157) ≤
      lowerTable p (rLeft ((i:ℝ)+40) j) (rRight ((i:ℝ)+40) j) (certLine t k) :=
    lowerTable_mono fun n _ => cone_certLine (Nat.cast_nonneg t) (by exact_mod_cast hk) hb n
  have h3 : 0 ≤ press p ((i:ℝ)+40) j t k 1 := le_max_left _ _
  refine ⟨1,by norm_num,?_⟩
  unfold tableDelta
  linarith only [h1,h2,h3,htest]

end IntegerFront.ConeLaw
end Wits.Gaussian.V14.Geo.Opening

end
end

-- V14SavingFrontObsSimple 187edc2a712a362664e123b99489d05ee0cc833fe4276a22170e8e091e1b8633
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real Trace Packet Central
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

namespace FrontObs

def U (R S d y : ℝ) := (R-S)*bell y + (S-1)*bell (y-d)

def B (v y : ℝ) := bell (max 0 (max (y-v) (v-(y+0.005))))

def charge (R S d v y : ℝ) := (v+0.176)^2*harm (U R S d y) (B v y)

def table (R S d v : ℝ) :=
  (∑ i ∈ Finset.range 2500, 0.005*charge R S d v (obs i)) +
    debit (v-1.5) + debit (14-v)

end FrontObs
end Wits.Gaussian.V14.Geo.Opening

end
end

-- V14SavingFrontObsRemote f9d5674249e485df89d3ec1f7f558be8b03812d2e5014d60a95a4011bce632f4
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
variable {p : Parameters} {A Q y d : ℝ}

/-- Uniform relative bound for the far observation tail on the whole observation grid. -/
theorem remote_price (hp : p.σ=5) (ha : A ≤ 11.4) (hy : 1.5 ≤ y) :
    150*bell (y+5.59) ≤ 0.0001*tail p (A-4)*bell y := by
  have hm : 0.034 ≤ tail p (A-4) := by
    have h := tail_antitone p (show A-4 ≤ 8.9 by linarith)
    linarith only [h,Adjacent.mass_data hp,tpos p 13.55]
  have he : 150*exp (-20) ≤ 0.0001*tail p (A-4) := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.5)
      (show 2.5 ≤ exp 1 by linarith only [Real.exp_one_gt_d9]) 20
    rw [←Real.exp_nat_mul] at hh
    norm_num at hh
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 0.0001))
    rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [hh]
  have hb : bell (y+5.59) ≤ exp (-20) * bell y := by
    unfold bell
    rw [normalize,normalize,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ norm_pos.le
    unfold W
    rw [←exp_add,exp_le_exp]
    linarith only [hy]
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 150)).trans
    (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right he (positive_bell _).le)

/-- All 42 outgoing cells telescope, retaining the last negative endpoint. -/
theorem slab_price (p : Parameters) (A : ℝ) (hq : Q ∈ Icc (0:ℝ) 4.2)
    (hy : 1.5 ≤ y) (hd : 0.042*Q ≤ d) (hu : d ≤ 1) :
    (∑ i ∈ Finset.range 42, (tail p (A+knot Q i)-tail p (A+knot Q (i+1)))*
      bell (y-0.042*(knot Q (i+1)))) ≤ (tail p A-tail p (A+Q))*bell (y-d) := by
  have h0 : knot Q 0 = 0 := by simp [knot,hq.1]
  have h42 : knot Q 42 = Q := by unfold knot; exact min_eq_right (by norm_num; linarith [hq.2])
  have h := Finset.sum_range_sub' (fun i => tail p (A+knot Q i)) 42
  rw [h0,h42,add_zero] at h
  rw [←h,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hm := tail_antitone p (add_le_add le_rfl (knot_le hq i).2 : A+knot Q i ≤ A+knot Q (i+1))
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hm)
  exact bell_order (by linarith) (by linarith only [hd,(knot_le hq (i+1)).1.2])

theorem envelope_pos (p : Parameters) (A y : ℝ) (hq : Q ∈ Icc (0:ℝ) 4.2) :
    0 < envelope p A Q y := by
  have hh := tail_antitone p (show A-4 ≤ A by linarith)
  unfold envelope
  refine div_pos (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (mul_pos (by norm_num) (positive_bell _))
    (mul_nonneg (sub_nonneg.mpr hh) (positive_bell _).le)) ?_) (tpos p _)
  refine Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr ?_) (positive_bell _).le
  exact tail_antitone p (add_le_add le_rfl (knot_le hq i).2)

end FrontObs
end Wits.Gaussian.V14.Geo.Opening

end
end

-- V14SavingFrontObsBound 77bc4ee74f4fa62ee9f2e11b81947ca91889d7eab34b87844be12c78e37c746e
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
theorem envelope_upper (hp : p.σ=5) (ha : A ≤ 11.4)
    (hq : Q ∈ Icc (0:ℝ) 4.2) (hy : 1.5 ≤ y)
    (hR : 1.0001*tail p (A-4)/tail p (A+Q) ≤ R)
    (hS : tail p A/tail p (A+Q) ≤ S)
    (hd : 0.042*Q ≤ d) (hu : d ≤ 1) :
    envelope p A Q y ≤ U R S d y := by
  have hT := tpos p (A+Q)
  have hbell : 0 ≤ bell (y-d)-bell y :=
    sub_nonneg.mpr (bell_order (by linarith) (by linarith only [hd,hq.1]))
  have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hT).mp hR) (positive_bell y).le
  have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hT).mp hS) hbell
  rw [envelope,div_le_iff₀ hT,U]
  linarith only [remote_price hp ha hy, slab_price p A hq hy hd hu,h1,h2]

theorem charge_upper (hp : p.σ=5) (ha : A ≤ 11.4)
    (hq : Q ∈ Icc (0:ℝ) 4.2) (hv : 0 ≤ v) (hy : 1.5 ≤ y)
    (hR : 1.0001*tail p (A-4)/tail p (A+Q) ≤ R)
    (hS : tail p A/tail p (A+Q) ≤ S)
    (hd : 0.042*Q ≤ d) (hu : d ≤ 1) :
    obsCap p A Q v y ≤ charge R S d v y := by
  have hp' := envelope_pos p A y hq
  have hb : 0 < B v y := positive_bell _
  have he := envelope_upper hp ha hq hy hR hS hd hu
  have hh := lower_harm hp' hb.le he
  unfold charge obsCap
  dsimp only
  split
  · exact mul_le_mul (pow_le_pow_left₀ hv (by linarith) 2) hh
      (sum_harm hp' hb.le).1 (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem table_upper (hp : p.σ=5) (ha : A ∈ Icc (4:ℝ) 11.4)
    (hq : Q ∈ Icc (0:ℝ) 4.2) (hv : 0 ≤ v)
    (hR : 1.0001*tail p (A-4)/tail p (A+Q) ≤ R)
    (hS : tail p A/tail p (A+Q) ≤ S)
    (hd : 0.042*Q ≤ d) (hu : d ≤ 1) :
    obsTable p A Q v ≤ table R S d v := by
  unfold obsTable table
  refine add_le_add (add_le_add (Finset.sum_le_sum fun i _ => ?_) le_rfl) le_rfl
  exact mul_le_mul_of_nonneg_left (charge_upper hp ha.2 hq hv (obs_lo i) hR hS hd hu)
    (by norm_num)

end FrontObs
end Wits.Gaussian.V14.Geo.Opening

end
end
