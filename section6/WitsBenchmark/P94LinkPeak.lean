/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94LinkBase

@[expose] public section

-- V14DropPeakShare 6900f4e21e1e164ca95923afac1c33020ff0bd978621107635b6131c466b92a3
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.Peak
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc
open OuterTrial (tail_antitone positive_bell)
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {p : Parameters} {i j : ℕ} {A Q x y d R S : ℝ}

open Weighted (value)

/-- The two coordinates of the piecewise linear interpolation over two halves. -/
def part (u : Bool) (j n : ℕ) :=
  if u then 2*q40 j n - (j+1) else min (2*q40 j n) (j+1)
def span (u : Bool) (j n : ℕ) := part u j (n+1)-part u j n
def share (u : Bool) (j n : ℕ) := (part u j n:ℝ)/(j+1)
def weightSum (u : Bool) (i j : ℕ) :=
  serial (fun n => span u j n * qUpper40 (s40 (i+40) j n)) 42
def mixed (u : Bool) (i j : ℕ) :=
  weightSum u i j * 1000000 / (qLower40 (r40 (i+40) j)*(j+1)) + 1
def left (i j : ℕ) := rawR i j - mixed false i j
def center (i j : ℕ) := mixed false i j - mixed true i j
def right (i j : ℕ) := mixed true i j - 1000000

def shareTotal (u : Bool) (p : Parameters) (A : ℝ) (j : ℕ) :=
  ∑ n ∈ Finset.range 42, value p A j n * ((span u j n:ℝ)/(j+1))

theorem part_mono (u : Bool) (j n : ℕ) : part u j n ≤ part u j (n+1) := by
  cases u <;> simp [part,q40]; omega

theorem share_range (u : Bool) (j n : ℕ) : share u j n ∈ Icc (0:ℝ) 1 := by
  have hp : (0:ℝ) < j+1 := by positivity
  refine ⟨by unfold share;positivity,(div_le_one hp).mpr ?_⟩
  exact_mod_cast (show part u j n ≤ j+1 by cases u <;> simp [part,q40]; omega)

theorem share_at (u : Bool) (j : ℕ) (hj : j ≤ 166) : share u j 42 = 1 := by
  have hp : (0:ℝ) < j+1 := by positivity
  have hz : part u j 42 = j+1 := by
    cases u <;> simp [part,q40] <;> omega
  rw [share,hz,Nat.cast_succ,div_self hp.ne']

theorem share_step (u : Bool) (j n : ℕ) :
    share u j (n+1)-share u j n = (span u j n:ℝ)/(j+1) := by
  rw [share,share,←sub_div,span,Nat.cast_sub (part_mono u j n)]

theorem interpolation {x y d : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : 1 ≤ y-d) (hd : 0 ≤ d) :
    bell (y-x*d) ≤ bell y + x*(bell (y-d)-bell y) := by
  have h : 1 ≤ y-x*d := by linarith only [hy,mul_le_mul_of_nonneg_right hx.2 hd]
  have h1 := mul_le_mul_of_nonneg_left (bell_tangent h (by linarith : 1 ≤ y)) (sub_nonneg.mpr hx.2)
  have h2 := mul_le_mul_of_nonneg_left (bell_tangent h hy) hx.1
  linarith only [h1,h2]

theorem bend (n : ℕ) (hy : 1.5 ≤ y) (hd : 0.042*(((j:ℝ)+1)/40) ≤ d) (hu : d ≤ 0.5) :
    bell (y-0.042*knot (((j:ℝ)+1)/40) n) ≤ bell y+
      share false j n*(bell (y-d/2)-bell y)+share true j n*(bell (y-d)-bell (y-d/2)) := by
  have hz : 0 ≤ d/2 := by linarith only [hd,Nat.cast_nonneg (α:=ℝ) j]
  have x := share_range false j n
  have z := share_range true j n
  have hs : knot (((j:ℝ)+1)/40) n =
      (share false j n+share true j n)*(((j:ℝ)+1)/40)/2 := by
    have hm : (part false j n:ℝ)+part true j n = 2*(q40 j n:ℝ) := by
      exact_mod_cast (show part false j n+part true j n=2*q40 j n by simp [part]; omega)
    rw [←q40_eq,share,share,←add_div,hm]
    field_simp
  rw [hs]
  have h := mul_le_mul_of_nonneg_left hd (add_nonneg x.1 z.1)
  have hx0 : 0 ≤ y-(share false j n+share true j n)*d/2 := by
    linarith only [hy,hu,mul_le_mul_of_nonneg_right (add_le_add x.2 z.2) (by linarith only [hz] : 0 ≤ d)]
  refine le_trans (bell_order hx0 (by linarith only [h])) ?_
  by_cases hl : 2*q40 j n ≤ j+1
  · have h0 : share true j n = 0 := by simp [share,part,Nat.sub_eq_zero_of_le hl]
    rw [h0,add_zero,zero_mul,add_zero,mul_div_assoc]
    exact interpolation x (by linarith only [hu,hy]) hz
  have hp : (0:ℝ) < j+1 := by positivity
  have h1 : share false j n = 1 := by simp [share,part,min_eq_right ((by omega : j+1 ≤ 2*q40 j n)),hp.ne']
  rw [h1,one_mul,add_sub_cancel,show y-(1+share true j n)*d/2=y-d/2-share true j n*(d/2) by ring]
  have hg := interpolation (y:=y-d/2) z (by linarith only [hy,hu]) hz
  rwa [show y-d/2-d/2=y-d by ring] at hg

end Wits.Gaussian.V14.Geo.Opening.FrontObs.Peak

end
end

-- V14DropPeakCharge 0bd7b95916f3fb6188494dd55993012042886a44be2e9021a0b3b26871a73833
section

/-! A safe reduction for the central 640 observation cells.
    A failed test in obsCap puts a useful upper bound on the
    harmonic term. No lower enclosure for the rounded B is needed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.Peak
open Parameters Local Local.Low TableBound Real Trace Packet Central
open OuterTrial.Calc Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {A Q y R S d v u z M N : ℝ} {P Z k t b : ℕ}

/-- Integer cutoff in thousandths for a cell of the observation grid. -/
def cutN (k : ℕ) := if 3100 ≤ k then Wide.cutN k else 815

theorem factor_bound (hk : 2600 ≤ k) (hv : 6.5 ≤ v) :
    (v+0.176)^2 * max (2/pt k) 0.5 ≤ v^2*((cutN k:ℝ)/1000) := by
  unfold cutN
  split
  next h => exact Wide.factor_bound h hv
  next _ =>
    have hx : (2600:ℝ) ≤ k := by exact_mod_cast hk
    have hy : 2.6 ≤ pt k := by unfold pt; linarith only [hx]
    have ht : max (2/pt k) 0.5 ≤ 10/13 := by
      refine max_le ((div_le_iff₀ (by linarith only [hy] : 0 < pt k)).mpr ?_) (by norm_num)
      linarith only [hy]
    apply (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans
    rw [Nat.cast_ofNat]
    nlinarith only [hv,sq_nonneg (v-6.5)]

def price (k b P Z : Nat) : Nat :=
  let w := if Nat.mul (cutN k) (Nat.add P Z) ≤ Nat.mul b Z then Nat.add b 1 else Nat.add b 177
  Nat.add (Nat.div (Nat.mul (Nat.mul (Nat.mul w w) P) Z) (Nat.add P Z)) 1

theorem price_upper (hq : Q ∈ Icc (0:ℝ) 4.2) (hy : y = pt k) (hk₀ : 2600 ≤ k)
    (he : envelope p A Q y ≤ readD P) (hz : B v y ≤ readD Z)
    (hb : pt b ≤ v) (hv : v + 0.176 ≤ pt (b+177)) (h7 : 6500 ≤ b) :
    0.005 * obsCap p A Q v y ≤ (price k b P Z:ℝ)/(200000000*(denom:ℝ)) := by
  have hv₀ : 6.5 ≤ v := by
    have h : (6500:ℝ) ≤ b := by exact_mod_cast h7
    unfold pt at hb
    linarith only [h,hb]
  have hu := envelope_pos p A y hq
  have hB : 0 < B v y := OuterTrial.positive_bell _
  by_cases hk : Nat.mul (cutN k) (Nat.add P Z) ≤ Nat.mul b Z
  · have hw : v ≤ pt ((b-176)+177) := by
      rw [show b-176+177 = b+1 by omega]
      simp only [pt,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at hv ⊢
      linarith only [hv]
    have hp : price k b P Z = midPrice (b-176) P Z := by
      unfold price
      rw [if_pos hk]
      unfold midPrice
      rw [show b-176+177=b+1 by omega]
      rfl
    rw [hp]
    exact (mul_le_mul_of_nonneg_left (Wide.reduced hq he hz hv₀ (Wide.threshold (P:=P) (Z:=Z) (t:=cutN k) hb hk)
      (by rw [hy]; exact factor_bound hk₀ hv₀))
      (by norm_num : (0:ℝ) ≤ 0.005)).trans
      (mid_price (hu.le.trans he) (hB.trans_le hz) le_rfl le_rfl (by linarith only [hv₀]) hw)
  have hp : price k b P Z = midPrice b P Z := by
    unfold price
    rw [if_neg hk]
    rfl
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

end Wits.Gaussian.V14.Geo.Opening.FrontObs.Peak

end
end

-- V14DropPeakEnds 2fd23bcb4dd912fee9f2e560a598f69a2adc5ebda74474dfaca8b614b1ae241d
section

noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.Peak
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc FrontTail
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option Elab.async false

def endsCost (r s a b : ℕ) :=
  g (b+177)*g (b+177)*(capCost (b-2600) + frac r 1000000*capCost 5800 +
    frac s 1000000*capCost (5800-a)) + debitCost (b-1500) + debitCost (14000-(b+1))

/-- Cap the two tails and both omitted observation intervals at outward-rounded
    grid points, including the entire width of the v cell in the upper debit. -/
theorem endsCost_all {R S d v : ℝ} {r s a b : ℕ}
    (hRS : S ≤ R) (hS : 1 ≤ S)
    (hr : R-S ≤ (r:ℝ)/1000000) (hs : S-1 ≤ (s:ℝ)/1000000)
    (hd : d ≤ pt a) (ha : pt a ≤ 1) (hb : pt b ≤ v)
    (hv : v + 0.176 ≤ pt (b+177)) (h7 : 5000 ≤ b) (h8 : b ≤ 8000) :
    (v+0.176)^2*(FrontTail.cap (v-2.6) + (R-S)*FrontTail.cap 5.8 + (S-1)*FrontTail.cap (5.8-d)) +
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
  have p1 : 2600 < b := lt_of_lt_of_le (by decide) h7
  have p2 : a < 5800 := lt_of_le_of_lt ha' (by decide)
  have p3 : 1500 < b := lt_of_lt_of_le (by decide) h7
  have p4 : (b+1) < 14000 := lt_of_le_of_lt (Nat.add_le_add_right h8 1) (by decide)
  have hc₀ := capCost_val (Nat.sub_pos_of_lt p1)
    (show pt (b-2600) ≤ v-2.6 by
      rw [delta_val p1.le, show pt 2600=2.6 by norm_num [pt]]
      exact sub_le_sub_right hb _)
  have hc₁ := capCost_val (show 0 < (5800:ℕ) by decide)
    (show pt 5800 ≤ 5.8 by norm_num [pt])
  have hc₂ := capCost_val (Nat.sub_pos_of_lt p2)
    (show pt (5800-a) ≤ 5.8-d by
      rw [delta_val p2.le,show pt 5800=5.8 by norm_num [pt]]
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
  have hp₀ := cp (v-2.6) (by linarith only [hv'])
  have hp₁ := cp 5.8 (by norm_num)
  have hp₂ := cp (5.8-d) (by linarith only [hd,ha])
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
  (∑ i ∈ Finset.range 640, 0.005*charge R S d v (obs (220+i))) +
    (v+0.176)^2*(FrontTail.cap (v-2.6) + (R-S)*FrontTail.cap 5.8 + (S-1)*FrontTail.cap (5.8-d)) +
    debit (v-1.5) + debit (14-v)

theorem clip_obs (hr : S ≤ R) (hs : 1 ≤ S) (hd : d ≤ 1) (hv : 4.5 ≤ v) :
    table R S d v ≤ clipped R S d v := by
  have hl : obs 220 = 2.6 := by norm_num [obs]
  have hu : obs 860 = 5.8 := by norm_num [obs]
  have he := FrontTail.window hr hs (show 220 ≤ 860 by decide) (by decide)
    (show 1 ≤ v-obs 220 by linarith only [hl,hv])
    (show 1 ≤ obs 860-d by linarith only [hu,hd])
  rw [hl,hu] at he
  exact he

end Wits.Gaussian.V14.Geo.Opening.FrontObs.Peak

end
end

-- V14DropPeakDigits 56c65bd085df79040068312187d47e2c0a1f932e26dc6be46331bfb4e1ccd795
section

namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.Peak
open OuterTrial.Calc
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

def fast (i : Nat) := if i < 1100 then db i else if i < 5400 then Wide.lookup i else db i

theorem fast_eq (i : Nat) : fast i = db i := by
  unfold fast
  split
  · rfl
  next h =>
    split
    next h' => exact Wide.lookup_eq i (by omega) h'
    rfl

def total640 (f : Nat → Nat) : Nat := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (0) (f 0)) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)) (f 6)) (f 7)) (f 8)) (f 9)) (f 10)) (f 11)) (f 12)) (f 13)) (f 14)) (f 15)) (f 16)) (f 17)) (f 18)) (f 19)) (f 20)) (f 21)) (f 22)) (f 23)) (f 24)) (f 25)) (f 26)) (f 27)) (f 28)) (f 29)) (f 30)) (f 31)) (f 32)) (f 33)) (f 34)) (f 35)) (f 36)) (f 37)) (f 38)) (f 39)) (f 40)) (f 41)) (f 42)) (f 43)) (f 44)) (f 45)) (f 46)) (f 47)) (f 48)) (f 49)) (f 50)) (f 51)) (f 52)) (f 53)) (f 54)) (f 55)) (f 56)) (f 57)) (f 58)) (f 59)) (f 60)) (f 61)) (f 62)) (f 63)) (f 64)) (f 65)) (f 66)) (f 67)) (f 68)) (f 69)) (f 70)) (f 71)) (f 72)) (f 73)) (f 74)) (f 75)) (f 76)) (f 77)) (f 78)) (f 79)) (f 80)) (f 81)) (f 82)) (f 83)) (f 84)) (f 85)) (f 86)) (f 87)) (f 88)) (f 89)) (f 90)) (f 91)) (f 92)) (f 93)) (f 94)) (f 95)) (f 96)) (f 97)) (f 98)) (f 99)) (f 100)) (f 101)) (f 102)) (f 103)) (f 104)) (f 105)) (f 106)) (f 107)) (f 108)) (f 109)) (f 110)) (f 111)) (f 112)) (f 113)) (f 114)) (f 115)) (f 116)) (f 117)) (f 118)) (f 119)) (f 120)) (f 121)) (f 122)) (f 123)) (f 124)) (f 125)) (f 126)) (f 127)) (f 128)) (f 129)) (f 130)) (f 131)) (f 132)) (f 133)) (f 134)) (f 135)) (f 136)) (f 137)) (f 138)) (f 139)) (f 140)) (f 141)) (f 142)) (f 143)) (f 144)) (f 145)) (f 146)) (f 147)) (f 148)) (f 149)) (f 150)) (f 151)) (f 152)) (f 153)) (f 154)) (f 155)) (f 156)) (f 157)) (f 158)) (f 159)) (f 160)) (f 161)) (f 162)) (f 163)) (f 164)) (f 165)) (f 166)) (f 167)) (f 168)) (f 169)) (f 170)) (f 171)) (f 172)) (f 173)) (f 174)) (f 175)) (f 176)) (f 177)) (f 178)) (f 179)) (f 180)) (f 181)) (f 182)) (f 183)) (f 184)) (f 185)) (f 186)) (f 187)) (f 188)) (f 189)) (f 190)) (f 191)) (f 192)) (f 193)) (f 194)) (f 195)) (f 196)) (f 197)) (f 198)) (f 199)) (f 200)) (f 201)) (f 202)) (f 203)) (f 204)) (f 205)) (f 206)) (f 207)) (f 208)) (f 209)) (f 210)) (f 211)) (f 212)) (f 213)) (f 214)) (f 215)) (f 216)) (f 217)) (f 218)) (f 219)) (f 220)) (f 221)) (f 222)) (f 223)) (f 224)) (f 225)) (f 226)) (f 227)) (f 228)) (f 229)) (f 230)) (f 231)) (f 232)) (f 233)) (f 234)) (f 235)) (f 236)) (f 237)) (f 238)) (f 239)) (f 240)) (f 241)) (f 242)) (f 243)) (f 244)) (f 245)) (f 246)) (f 247)) (f 248)) (f 249)) (f 250)) (f 251)) (f 252)) (f 253)) (f 254)) (f 255)) (f 256)) (f 257)) (f 258)) (f 259)) (f 260)) (f 261)) (f 262)) (f 263)) (f 264)) (f 265)) (f 266)) (f 267)) (f 268)) (f 269)) (f 270)) (f 271)) (f 272)) (f 273)) (f 274)) (f 275)) (f 276)) (f 277)) (f 278)) (f 279)) (f 280)) (f 281)) (f 282)) (f 283)) (f 284)) (f 285)) (f 286)) (f 287)) (f 288)) (f 289)) (f 290)) (f 291)) (f 292)) (f 293)) (f 294)) (f 295)) (f 296)) (f 297)) (f 298)) (f 299)) (f 300)) (f 301)) (f 302)) (f 303)) (f 304)) (f 305)) (f 306)) (f 307)) (f 308)) (f 309)) (f 310)) (f 311)) (f 312)) (f 313)) (f 314)) (f 315)) (f 316)) (f 317)) (f 318)) (f 319)) (f 320)) (f 321)) (f 322)) (f 323)) (f 324)) (f 325)) (f 326)) (f 327)) (f 328)) (f 329)) (f 330)) (f 331)) (f 332)) (f 333)) (f 334)) (f 335)) (f 336)) (f 337)) (f 338)) (f 339)) (f 340)) (f 341)) (f 342)) (f 343)) (f 344)) (f 345)) (f 346)) (f 347)) (f 348)) (f 349)) (f 350)) (f 351)) (f 352)) (f 353)) (f 354)) (f 355)) (f 356)) (f 357)) (f 358)) (f 359)) (f 360)) (f 361)) (f 362)) (f 363)) (f 364)) (f 365)) (f 366)) (f 367)) (f 368)) (f 369)) (f 370)) (f 371)) (f 372)) (f 373)) (f 374)) (f 375)) (f 376)) (f 377)) (f 378)) (f 379)) (f 380)) (f 381)) (f 382)) (f 383)) (f 384)) (f 385)) (f 386)) (f 387)) (f 388)) (f 389)) (f 390)) (f 391)) (f 392)) (f 393)) (f 394)) (f 395)) (f 396)) (f 397)) (f 398)) (f 399)) (f 400)) (f 401)) (f 402)) (f 403)) (f 404)) (f 405)) (f 406)) (f 407)) (f 408)) (f 409)) (f 410)) (f 411)) (f 412)) (f 413)) (f 414)) (f 415)) (f 416)) (f 417)) (f 418)) (f 419)) (f 420)) (f 421)) (f 422)) (f 423)) (f 424)) (f 425)) (f 426)) (f 427)) (f 428)) (f 429)) (f 430)) (f 431)) (f 432)) (f 433)) (f 434)) (f 435)) (f 436)) (f 437)) (f 438)) (f 439)) (f 440)) (f 441)) (f 442)) (f 443)) (f 444)) (f 445)) (f 446)) (f 447)) (f 448)) (f 449)) (f 450)) (f 451)) (f 452)) (f 453)) (f 454)) (f 455)) (f 456)) (f 457)) (f 458)) (f 459)) (f 460)) (f 461)) (f 462)) (f 463)) (f 464)) (f 465)) (f 466)) (f 467)) (f 468)) (f 469)) (f 470)) (f 471)) (f 472)) (f 473)) (f 474)) (f 475)) (f 476)) (f 477)) (f 478)) (f 479)) (f 480)) (f 481)) (f 482)) (f 483)) (f 484)) (f 485)) (f 486)) (f 487)) (f 488)) (f 489)) (f 490)) (f 491)) (f 492)) (f 493)) (f 494)) (f 495)) (f 496)) (f 497)) (f 498)) (f 499)) (f 500)) (f 501)) (f 502)) (f 503)) (f 504)) (f 505)) (f 506)) (f 507)) (f 508)) (f 509)) (f 510)) (f 511)) (f 512)) (f 513)) (f 514)) (f 515)) (f 516)) (f 517)) (f 518)) (f 519)) (f 520)) (f 521)) (f 522)) (f 523)) (f 524)) (f 525)) (f 526)) (f 527)) (f 528)) (f 529)) (f 530)) (f 531)) (f 532)) (f 533)) (f 534)) (f 535)) (f 536)) (f 537)) (f 538)) (f 539)) (f 540)) (f 541)) (f 542)) (f 543)) (f 544)) (f 545)) (f 546)) (f 547)) (f 548)) (f 549)) (f 550)) (f 551)) (f 552)) (f 553)) (f 554)) (f 555)) (f 556)) (f 557)) (f 558)) (f 559)) (f 560)) (f 561)) (f 562)) (f 563)) (f 564)) (f 565)) (f 566)) (f 567)) (f 568)) (f 569)) (f 570)) (f 571)) (f 572)) (f 573)) (f 574)) (f 575)) (f 576)) (f 577)) (f 578)) (f 579)) (f 580)) (f 581)) (f 582)) (f 583)) (f 584)) (f 585)) (f 586)) (f 587)) (f 588)) (f 589)) (f 590)) (f 591)) (f 592)) (f 593)) (f 594)) (f 595)) (f 596)) (f 597)) (f 598)) (f 599)) (f 600)) (f 601)) (f 602)) (f 603)) (f 604)) (f 605)) (f 606)) (f 607)) (f 608)) (f 609)) (f 610)) (f 611)) (f 612)) (f 613)) (f 614)) (f 615)) (f 616)) (f 617)) (f 618)) (f 619)) (f 620)) (f 621)) (f 622)) (f 623)) (f 624)) (f 625)) (f 626)) (f 627)) (f 628)) (f 629)) (f 630)) (f 631)) (f 632)) (f 633)) (f 634)) (f 635)) (f 636)) (f 637)) (f 638)) (f 639)
theorem total640_eq (f : Nat → Nat) : total640 f = sumN f 640 := by rfl

def shift (i : Nat) := (i+1)%2
def half (a : Nat) := (a+1)/2

def term (r s t a b e i : Nat) : Nat :=
  let y := Nat.add 2600 (Nat.mul 5 i)
  let P := Nat.add (Nat.add (Nat.mul r (fast y)) (Nat.mul s (fast (Nat.sub y (half a)))))
    (Nat.mul t (fast (Nat.sub y a)))
  let x := Nat.sub b (Nat.add y 5)
  let Z := Nat.mul 500000 (Nat.add (fast x) (fast (Nat.add x e)))
  price y b P Z

def middle (r s t a b e : Nat) : F :=
  frac (total640 (term r s t a b e)) (200000000*denom)

def full (r s t a b e m n : Nat) := middle r s t a b e + endsCost m n a b

def settled (i j u : Nat) : Prop :=
  let top := full (left i j) (center i j) (right i j) (dCode j) (RangePrice.mark i j)
    (shift i) (Weighted.first i j) (Weighted.second i j)
  (stagePrice (i+40) j * top.bot + tableBase * top.top) * 1000000 ≤ u * tableBase * top.bot

instance (i j u : Nat) : Decidable (settled i j u) := by
  unfold settled
  infer_instance

end Wits.Gaussian.V14.Geo.Opening.FrontObs.Peak

end

-- V14DropPeakEnvelope 29cfb1117394d4cc61cdc46dd85846dc339bced292ebe2c4e8740dc7596c1a6b
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.Peak
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc
open OuterTrial (tail_antitone positive_bell)
set_option maxHeartbeats 16000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {p : Parameters} {i j : ℕ} {A Q x y d R S : ℝ}

open Weighted (value)

theorem slab_price (p : Parameters) (A : ℝ) (hj : j ≤ 166) (hy : 1.5 ≤ y)
    (hd : 0.042*(((j:ℝ)+1)/40) ≤ d) (hu : d ≤ 0.5) :
    (∑ n ∈ Finset.range 42, (value p A j n-value p A j (n+1))*
      bell (y-0.042*knot (((j:ℝ)+1)/40) (n+1))) ≤
      tail p A*bell y-tail p (A+((j:ℝ)+1)/40)*bell (y-d) +
      shareTotal false p A j*(bell (y-d/2)-bell y) +
      shareTotal true p A j*(bell (y-d)-bell (y-d/2)) := by
  let δ := bell (y-d/2)-bell y
  let ε := bell (y-d)-bell (y-d/2)
  let f := fun n => value p A j n * (bell y+share false j n*δ+share true j n*ε)
  have hp : (0:ℝ) < j+1 := by positivity
  have h0 : f 0 = tail p A*bell y := by
    have h : (0:ℝ) ≤ (j+1)/40 := by positivity
    simp [f,value,share,part,q40,knot,h,hp.le]
  have h42 : f 42 = tail p (A+((j:ℝ)+1)/40)*bell (y-d) := by
    have hj' : (j:ℝ) ≤ 166 := by exact_mod_cast hj
    have hk : knot (((j:ℝ)+1)/40) 42 = ((j:ℝ)+1)/40 := by
      unfold knot
      exact min_eq_right (by norm_num;linarith)
    unfold f value δ ε
    rw [share_at false j hj,share_at true j hj,hk,one_mul,one_mul,add_sub_cancel,add_sub_cancel]
  rw [←h0,←h42,←Finset.sum_range_sub' f,shareTotal,shareTotal,Finset.sum_mul,Finset.sum_mul,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  have hpos : 0 ≤ value p A j n-value p A j (n+1) := by
    apply sub_nonneg.mpr
    apply tail_antitone
    rw [← q40_eq,← q40_eq]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (by unfold q40;omega : q40 j n ≤ q40 j (n+1))) (by norm_num))
  rw [←share_step false j n,←share_step true j n]
  refine le_trans (mul_le_mul_of_nonneg_left (bend (n+1) hy hd hu) hpos) ?_
  unfold f δ ε
  exact le_of_eq (by ring)

theorem shares_upper (u : Bool) (hp : p.σ=5) (hi : i ≤ 73) (hu : j ≤ 166) :
    shareTotal u p (((i:ℝ)+40+1)/10) j ≤
      ((mixed u i j:ℝ)/1000000) * tail p (((i:ℝ)+40+1)/10+((j:ℝ)+1)/40) := by
  have hn := cap40 (show i+40 ≤ 113 by omega) (show j ≤ 167 by omega)
  have hy := (source_box hp tails_verified hn).1
  rw [r40_eq,Nat.cast_add,Nat.cast_ofNat] at hy
  have hx : (prec:ℝ)*((j:ℝ)+1)*shareTotal u p (((i:ℝ)+40+1)/10) j ≤ weightSum u i j := by
    rw [shareTotal,weightSum,serial_sum,Nat.cast_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have hv := (source_box hp tails_verified
      (s40_cap (show i+40 ≤ 113 by omega) (show j ≤ 167 by omega) n)).2
    rw [s40_eq,Nat.cast_add,Nat.cast_ofNat] at hv
    rw [Nat.cast_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) (span u j n)))
    unfold value
    field_simp
  have hd := Nat.mul_pos (tail_bitmap tails_verified hn).1 (Nat.succ_pos j)
  have hceil : (weightSum u i j:ℝ)*1000000 ≤
      (qLower40 (r40 (i+40) j):ℝ)*((j:ℝ)+1)*(mixed u i j:ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ (weightSum u i j*1000000) hd).le
  have hA := mul_le_mul_of_nonneg_right hy (show 0 ≤ ((j:ℝ)+1)*(mixed u i j:ℝ) by positivity)
  apply le_of_mul_le_mul_left _ (mul_pos precision_pos (show 0 < (j:ℝ)+1 by positivity))
  linarith only [hx,hceil,hA]

def blend (r s t a : ℕ) (y : ℝ) :=
  (r:ℝ)/1000000 * bell y + (s:ℝ)/1000000 * bell (y-pt a/2) +
  (t:ℝ)/1000000 * bell (y-pt a)

theorem he (hp : p.σ=5) (hi : i ≤ 73) (hu : j ≤ 166) :
    ∀ y, 1.5 ≤ y → envelope p (((i:ℝ)+40+1)/10) (((j:ℝ)+1)/40) y ≤
      blend (left i j) (center i j) (right i j) (dCode j) y := by

  intro y hy
  have hn := cap40 (show i+40 ≤ 113 by omega) (show j ≤ 167 by omega)
  have hr := rounded_ratio hp (show a40 i ≤ 624 by unfold a40; omega) hn 1000100
  rw [a40_eq,r40_eq,Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat,
    show ((i:ℝ)+1)/10 = ((i:ℝ)+40+1)/10-4 by ring,
    show (1000100:ℝ)/1000000 = 1.0001 by norm_num] at hr
  have ha : ((i:ℝ)+40+1)/10 ≤ 11.4 := by
    have h : (i:ℝ) ≤ 73 := by exact_mod_cast hi
    linarith
  have hT := tpos p (((i:ℝ)+40+1)/10+((j:ℝ)+1)/40)
  have hd := (d_bounds hu).1
  have hd' := Six.split_d hu
  have hx := Nat.cast_nonneg (α:=ℝ) j
  have hbell₁ : 0 ≤ bell (y-pt (dCode j)/2)-bell y :=
    sub_nonneg.mpr (bell_order (by linarith) (by linarith))
  have hbell₂ : 0 ≤ bell (y-pt (dCode j))-bell (y-pt (dCode j)/2) :=
    sub_nonneg.mpr (bell_order (by linarith) (by linarith))
  have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hT).mp hr) (positive_bell y).le
  have h2 := mul_le_mul_of_nonneg_right (shares_upper false hp hi hu) hbell₁
  have h3 := mul_le_mul_of_nonneg_right (shares_upper true hp hi hu) hbell₂
  have h4 := slab_price p (((i:ℝ)+40+1)/10) hu hy hd hd'
  have hl : (rawR i j:ℝ) ≤ (mixed false i j:ℝ)+(left i j:ℝ) := by
    exact_mod_cast (show rawR i j ≤ mixed false i j+left i j by unfold left;omega)
  have hc : (mixed false i j:ℝ) ≤ (mixed true i j:ℝ)+(center i j:ℝ) := by
    exact_mod_cast (show mixed false i j ≤ mixed true i j+center i j by unfold center;omega)
  have hu' : (mixed true i j:ℝ) ≤ 1000000+(right i j:ℝ) := by
    exact_mod_cast (show mixed true i j ≤ 1000000+right i j by unfold right;omega)
  unfold value at h4
  unfold rawR at hl
  rw [envelope,div_le_iff₀ hT,blend]
  linarith only [remote_price hp ha hy,h1,h2,h3,h4,
    mul_le_mul_of_nonneg_right hl (mul_pos hT (positive_bell y)).le,
    mul_le_mul_of_nonneg_right hc (mul_pos hT (positive_bell (y-pt (dCode j)/2))).le,
    mul_le_mul_of_nonneg_right hu' (mul_pos hT (positive_bell (y-pt (dCode j)))).le]

end Wits.Gaussian.V14.Geo.Opening.FrontObs.Peak

end
end

-- V14DropPeakMiddle 12a74d98ec04e4f043d85f4ded264dbf37e0d65d3eab18bcd7e7a1b16994caec
section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.Peak
open Parameters Local Local.Low TableBound Real Trace Packet Central
open OuterTrial.Calc Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 10000000
set_option maxRecDepth 56000
set_option Elab.async false

variable {p : Parameters} {A Q v : ℝ} {r s t a b e i j k : ℕ}

def midTick (i : Nat) := 2600 + 5*i

theorem mid_tick (i : ℕ) : pt (midTick i) = obs (220+i) := by
  simp only [pt,midTick,obs,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem midpoint_shift (i j : ℕ) :
    sendTo ((i:ℝ)+40) j = pt (RangePrice.mark i j) + pt (shift i) / 2 := by
  have h : 2*(RangePrice.mark i j:ℝ)+(shift i:ℝ)+2160 =
      13480+18*((j:ℝ)+1)+5*((i:ℝ)+1) := by
    exact_mod_cast (show 2*RangePrice.mark i j+shift i+2160 =
      13480+18*(j+1)+5*(i+1) by unfold RangePrice.mark shift;omega)
  simp only [pt,sendTo,offset,Nat.cast_add,Nat.cast_ofNat]
  linarith only [h]

theorem mid_mix (r s t : ℕ) (hk : 2600 ≤ k) (ha : pt a ≤ 1) :
    blend r s t a (pt k) ≤ readD (r*db k + s*db (k-half a) + t*db (k-a)) := by
  have ha' : a ≤ 1000 := by
    have h : (a:ℝ) ≤ 1000 := by unfold pt at ha; linarith only [ha]
    exact_mod_cast h
  have hm : half a ≤ k := by unfold half; omega
  have hm' : pt a/2 ≤ pt (half a) := by
    have h : (a:ℝ) ≤ 2*(half a:ℝ) := by exact_mod_cast (show a ≤ 2*half a by unfold half; omega)
    unfold pt
    linarith only [h]
  have hb : bell (pt k - pt a/2) ≤ bell (pt (k-half a)) := by
    refine bell_order (by unfold pt; positivity) ?_
    rw [delta_val hm]
    exact sub_le_sub_left hm' _
  have hc : bell (pt k - pt a) ≤ bell (pt (k-a)) := by
    rw [delta_val (by omega : a ≤ k)]
  simp only [blend,read_sum,read_db]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (bell_val _) (by positivity))
    (mul_le_mul_of_nonneg_left (hb.trans (bell_val _)) (by positivity)))
    (mul_le_mul_of_nonneg_left (hc.trans (bell_val _)) (by positivity))

/-- Half-grid B values are enclosed by the chord of the density at the
    two surrounding integers, with both positions at least one. -/
theorem mid_B (hv : v = pt b + pt e/2) (hk : k + 5 + 1000 ≤ b) :
    B v (pt k) ≤ readD (500000 * (db (b-(k+5)) + db (b-(k+5)+e))) := by
  let x := b-(k+5)
  have h₀ : 1 ≤ pt x := by
    have h : (1000:ℝ) ≤ x := by exact_mod_cast (show 1000 ≤ x by unfold x;omega)
    unfold pt
    linarith only [h]
  have he : 0 ≤ pt e := by unfold pt; positivity
  have hm : 1 ≤ pt x+pt e/2 := by linarith only [h₀,he]
  have h₁ : 1 ≤ pt (x+e) := by rw [sum_val]; linarith only [h₀,he]
  have hx : pt x = pt b - (pt k+0.005) := by
    unfold x
    rw [delta_val (by omega : k+5 ≤ b),sum_val,show pt 5=0.005 by norm_num [pt]]
  have h : B v (pt k) ≤ bell (pt x+pt e/2) := by
    apply bell_order (by linarith only [hm])
    apply le_max_of_le_right
    apply le_max_of_le_right
    linarith only [hx,hv]
  apply h.trans
  change _ ≤ readD (500000 * (db x + db (x+e)))
  rw [Nat.mul_add,read_sum,read_db,read_db,Nat.cast_ofNat]
  have h₂ := bell_tangent hm h₀
  have h₃ := bell_tangent hm h₁
  rw [sum_val] at h₃
  have h₄ := bell_val (x+e)
  rw [sum_val] at h₄
  linarith only [h₂,h₃,bell_val x,h₄]

theorem term_upper (hq : Q ∈ Icc (0:ℝ) 4.2)
    (he : ∀ y, 1.5 ≤ y → envelope p A Q y ≤ blend r s t a y)
    (ha : pt a ≤ 1) (hb : pt b ≤ v) (hv : v+0.176 ≤ pt (b+177))
    (hz : v = pt b + pt e/2) (h7 : 6800 ≤ b) (hi : i < 640) :
    0.005 * obsCap p A Q v (obs (220+i)) ≤
      (term r s t a b e i:ℝ)/(200000000*(denom:ℝ)) := by
  let y := midTick i
  have hy : 2600 ≤ y ∧ y ≤ 5795 := by unfold y midTick;omega
  have ht : term r s t a b e i = price y b (r*db y+s*db (y-half a)+t*db (y-a))
      (500000*(db (b-(y+5))+db (b-(y+5)+e))) := by
    change price y b (r*fast y+s*fast (y-half a)+t*fast (y-a))
      (500000*(fast (b-(y+5))+fast (b-(y+5)+e))) = _
    simp only [fast_eq]
  rw [ht,←mid_tick i]
  have hl : 1.5 ≤ pt y := by unfold y;rw [mid_tick];exact obs_lo _
  exact price_upper hq rfl hy.1 ((he _ hl).trans (mid_mix r s t hy.1 ha))
    (mid_B hz (by omega : y+5+1000 ≤ b)) hb hv (by omega)

theorem middle_upper (hq : Q ∈ Icc (0:ℝ) 4.2)
    (he : ∀ y, 1.5 ≤ y → envelope p A Q y ≤ blend r s t a y)
    (ha : pt a ≤ 1) (hb : pt b ≤ v) (hv : v+0.176 ≤ pt (b+177))
    (hz : v = pt b + pt e/2) (h7 : 6800 ≤ b) :
    (∑ i ∈ Finset.range 640, 0.005 * obsCap p A Q v (obs (220+i))) ≤
      (middle r s t a b e).val := by
  have hn : 0 < denom := by exact_mod_cast dpos
  rw [middle,val_frac _ (Nat.mul_pos (by decide) hn),Nat.cast_mul,Nat.cast_ofNat,
    total640_eq,sumN_eq,Finset.sum_div]
  exact Finset.sum_le_sum fun _ hi => term_upper hq he ha hb hv hz h7 (Finset.mem_range.mp hi)

end Wits.Gaussian.V14.Geo.Opening.FrontObs.Peak

end
end

-- V14DropPeakDebit 2e69d8c253593795d0a00be8c1e7b5af894ba123a1f41b6984ba3d00a91c1634
section

/-! Replace only the central window in the existing two-tail estimate. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.Peak
open Parameters Local Local.Low TableBound Real Trace Packet Central
open OuterTrial.Calc Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {A Q y R S d v : ℝ} {r s t e m n a b u i j : ℕ}

/-- Cancellation of unchanged exterior bins, with no subtraction of
    separately rounded tail estimates. -/
theorem replace_window (f g : ℕ → ℝ) (h : ∀ i, f i ≤ g i) :
    (∑ i ∈ Finset.range 2500, f i) + (∑ i ∈ Finset.range 640, g (220+i)) ≤
    (∑ i ∈ Finset.range 2500, g i) + (∑ i ∈ Finset.range 640, f (220+i)) := by
  have hl : (∑ i ∈ Finset.range 220, f i) ≤ ∑ i ∈ Finset.range 220, g i :=
    Finset.sum_le_sum fun i _ => h i
  have hr : (∑ i ∈ Finset.range 1640, f (860+i)) ≤ ∑ i ∈ Finset.range 1640, g (860+i) :=
    Finset.sum_le_sum fun i _ => h _
  rw [show 2500=860+1640 by decide,Finset.sum_range_add f 860 1640,
    Finset.sum_range_add g 860 1640]
  linarith only [hl,hr,Finset.sum_range_add f 220 640,Finset.sum_range_add g 220 640]

theorem table_upper (hq : Q ∈ Icc (0:ℝ) 4.2)
    (he : ∀ y, 1.5 ≤ y → envelope p A Q y ≤ U R S d y)
    (hc : ∀ y, 1.5 ≤ y → envelope p A Q y ≤ blend r s t a y)
    (hRS : S ≤ R) (hS : 1 ≤ S)
    (hr : R-S ≤ (m:ℝ)/1000000) (hs : S-1 ≤ (n:ℝ)/1000000)
    (hd : d ≤ pt a) (ha : pt a ≤ 1)
    (hb : pt b ≤ v) (hv : v + 0.176 ≤ pt (b+177))
    (hz : v = pt b + pt e/2) (h7 : 6800 ≤ b) (h8 : b ≤ 8000) :
    obsTable p A Q v ≤ (full r s t a b e m n).val := by
  have hv₀ : 4.5 ≤ v := by
    have h : (6800:ℝ) ≤ b := by exact_mod_cast h7
    unfold pt at hb
    linarith only [h,hb]
  have hw := replace_window
    (fun i => 0.005 * obsCap p A Q v (obs i))
    (fun i => 0.005 * charge R S d v (obs i))
    (fun i => mul_le_mul_of_nonneg_left
      (Drop.ordinary hq (by linarith only [hv₀]) (he _ (obs_lo i))) (by norm_num))
  have ht := clip_obs hRS hS (hd.trans ha) hv₀
  have hm := middle_upper hq hc ha hb hv hz h7
  have hf := endsCost_all hRS hS hr hs hd ha hb hv (by omega) h8
  unfold FrontObs.table clipped at ht
  rw [obsTable,full,val_plus]
  linarith only [hw,ht,hm,hf]

def estimate (i j : ℕ) :=
  full (left i j) (center i j) (right i j) (dCode j) (RangePrice.mark i j) (shift i)
    (Weighted.first i j) (Weighted.second i j)

theorem settled_real (hx : settled i j u) :
    (stagePrice (i+40) j:ℝ)/tableBase + (estimate i j).val ≤ (u:ℝ)/1000000 := by
  have hm : ((stagePrice (i+40) j:ℝ)*(estimate i j).bot +
      (tableBase:ℝ)*(estimate i j).top)*1000000 ≤
      (u:ℝ)*tableBase*(estimate i j).bot := by
    change (stagePrice (i+40) j * (estimate i j).bot + tableBase * (estimate i j).top) *
      1000000 ≤ u * tableBase * (estimate i j).bot at hx
    exact_mod_cast hx
  rw [F.val,div_add_div _ _ tableBase_pos.ne' (bottom_pos _).ne',
    div_le_div_iff₀ (mul_pos tableBase_pos (bottom_pos _)) (by norm_num)]
  linarith only [hm]

/-- The strengthened estimate uses the original two-mass upper bound
    on both tails and the finer three-mass interpolation on the interior. -/
theorem upper_debit_weighted (hp : p.σ=5) (hi : i ≤ 73) (hu : j ≤ 166)
    (h7 : 6800 ≤ RangePrice.mark i j) (hx : settled i j u) :
    testDebit p ((i:ℝ)+40) j ≤ (u:ℝ)/1000000 := by
  obtain ⟨_,ha⟩ := d_bounds hu
  obtain ⟨_,h8,hb,hv⟩ := RangePrice.mark_bounds hi hu
  obtain ⟨hRS,hS,hr,hs⟩ := Weighted.split_bounds i j
  have hQ : ((j:ℝ)+1)/40 ∈ Icc (0:ℝ) 4.2 := by
    have h : (j:ℝ) ≤ 166 := by exact_mod_cast hu
    constructor <;> linarith only [h,Nat.cast_nonneg (α:=ℝ) j]
  have ho := table_upper hQ (Weighted.he hp hi hu) (he hp hi hu) hRS hS hr hs le_rfl ha hb hv
    (midpoint_shift i j) h7 h8
  have hm := effort_fast (i:=i+40) (j:=j) hp tails_verified (by omega) (by omega)
  rw [Nat.cast_add,Nat.cast_ofNat] at hm
  rw [testDebit]
  refine le_trans (add_le_add ?_ ho) (settled_real hx)
  rw [le_div_iff₀ tableBase_pos,mul_comm]
  exact hm

end Wits.Gaussian.V14.Geo.Opening.FrontObs.Peak

end
end

-- V14DropDebit 4b73308e44322d71a88ba9f49395f5dfbabab2cbcd43e0c369acba11be5c58e3
section

/-! Replace only the central window in the existing two-tail estimate. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.Drop
open Parameters Local Local.Low TableBound Real Trace Packet Central
open OuterTrial.Calc Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {A Q y R S d v : ℝ} {r s a b u i j : ℕ}

/-- Cancellation of unchanged exterior bins, with no subtraction of
    separately rounded tail estimates. -/
theorem replace_window (f g : ℕ → ℝ) (h : ∀ i, f i ≤ g i) :
    (∑ i ∈ Finset.range 2500, f i) + (∑ i ∈ Finset.range 240, g (400+i)) ≤
    (∑ i ∈ Finset.range 2500, g i) + (∑ i ∈ Finset.range 240, f (400+i)) := by
  have hl : (∑ i ∈ Finset.range 400, f i) ≤ ∑ i ∈ Finset.range 400, g i :=
    Finset.sum_le_sum fun i _ => h i
  have hr : (∑ i ∈ Finset.range 1860, f (640+i)) ≤ ∑ i ∈ Finset.range 1860, g (640+i) :=
    Finset.sum_le_sum fun i _ => h _
  rw [show 2500=640+1860 by decide,Finset.sum_range_add f 640 1860,
    Finset.sum_range_add g 640 1860]
  linarith only [hl,hr,Finset.sum_range_add f 400 240,Finset.sum_range_add g 400 240]

theorem term_upper (hq : Q ∈ Icc (0:ℝ) 4.2)
    (he : ∀ y, 1.5 ≤ y → envelope p A Q y ≤ U R S d y)
    (hr : R-S ≤ (r:ℝ)/1000000) (hs : S-1 ≤ (s:ℝ)/1000000)
    (hd : d ≤ pt a) (ha : pt a ≤ 1)
    (hb : pt b ≤ v) (hv : v + 0.176 ≤ pt (b+177)) (h7 : 5000 ≤ b) (i : ℕ) :
    0.005 * obsCap p A Q v (obs (400+i)) ≤
      (term r s a b i:ℝ)/(200000000*(denom:ℝ)) := by
  have ht : term r s a b i = price b (midP r s a (midTick i)) (midB b (midTick i)) := by
    simp only [term,readFast_eq]
    rfl
  have hy : 3.5 ≤ obs (400+i) := by
    simp only [obs,Nat.cast_add,Nat.cast_ofNat]
    linarith only [Nat.cast_nonneg (α:=ℝ) i]
  rw [ht]
  exact price_upper hq hy ((he _ (obs_lo _)).trans (mid_mix hr hs hd ha i))
    (mid_B hb i) hb hv h7

theorem middle_upper (hq : Q ∈ Icc (0:ℝ) 4.2)
    (he : ∀ y, 1.5 ≤ y → envelope p A Q y ≤ U R S d y)
    (hr : R-S ≤ (r:ℝ)/1000000) (hs : S-1 ≤ (s:ℝ)/1000000)
    (hd : d ≤ pt a) (ha : pt a ≤ 1)
    (hb : pt b ≤ v) (hv : v + 0.176 ≤ pt (b+177)) (h7 : 5000 ≤ b) :
    (∑ i ∈ Finset.range 240, 0.005 * obsCap p A Q v (obs (400+i))) ≤
      (middle r s a b).val := by
  have hn : 0 < denom := by exact_mod_cast dpos
  rw [middle,val_frac _ (Nat.mul_pos (by decide) hn),Nat.cast_mul,Nat.cast_ofNat,
    total240_eq,sumN_eq,Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => term_upper hq he hr hs hd ha hb hv h7 i

theorem table_upper (hq : Q ∈ Icc (0:ℝ) 4.2)
    (he : ∀ y, 1.5 ≤ y → envelope p A Q y ≤ U R S d y)
    (hRS : S ≤ R) (hS : 1 ≤ S)
    (hr : R-S ≤ (r:ℝ)/1000000) (hs : S-1 ≤ (s:ℝ)/1000000)
    (hd : d ≤ pt a) (ha : pt a ≤ 1)
    (hb : pt b ≤ v) (hv : v + 0.176 ≤ pt (b+177))
    (h7 : 5000 ≤ b) (h8 : b ≤ 8000) :
    obsTable p A Q v ≤ (full r s a b).val := by
  have hv₀ : 4.5 ≤ v := by
    have h : (5000:ℝ) ≤ b := by exact_mod_cast h7
    unfold pt at hb
    linarith only [h,hb]
  have hw := replace_window
    (fun i => 0.005 * obsCap p A Q v (obs i))
    (fun i => 0.005 * charge R S d v (obs i))
    (fun i => mul_le_mul_of_nonneg_left
      (ordinary hq (by linarith only [hv₀]) (he _ (obs_lo i))) (by norm_num))
  have ht := FrontTail.clip_obs hRS hS (hd.trans ha) hv₀
  have hm := middle_upper hq he hr hs hd ha hb hv h7
  have hf := endsCost_all hRS hS hr hs hd ha hb hv h7 h8
  unfold FrontObs.table FrontTail.clipped at ht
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

theorem upper_debit (hp : p.σ=5) (hi : i ≤ 73) (hu : j ≤ 166)
    (he : ∀ y, 1.5 ≤ y → envelope p (((i:ℝ)+40+1)/10) (((j:ℝ)+1)/40) y ≤
      U R S (pt (dCode j)) y)
    (hRS : S ≤ R) (hS : 1 ≤ S)
    (hr : R-S ≤ (r:ℝ)/1000000) (hs : S-1 ≤ (s:ℝ)/1000000)
    (hx : settled i j r s (dCode j) (RangePrice.mark i j) u) :
    testDebit p ((i:ℝ)+40) j ≤ (u:ℝ)/1000000 := by
  obtain ⟨_,ha⟩ := d_bounds hu
  obtain ⟨h7,h8,hb,hv⟩ := RangePrice.mark_bounds hi hu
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

end Wits.Gaussian.V14.Geo.Opening.FrontObs.Drop

end
end

-- V14DropWeighted e4f6b04a98b495feb92a45b8ba3fd149a82ec8028bffd25ad3d9f5f16c06e97d
section

noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening.FrontObs.Drop
open Parameters Local Local.Low TableBound Real Trace Packet Central OuterTrial.Calc
set_option maxHeartbeats 5000000
set_option maxRecDepth 25000
set_option Elab.async false
variable {p : Parameters} {i j u : ℕ}

/-- Full displacement weighting and an adaptive coefficient for each
    observation cell. Only the integer settlement remains per grid cell. -/
theorem upper_debit_weighted (hp : p.σ=5) (hi : i ≤ 73) (hu : j ≤ 166)
    (hx : settled i j (Weighted.first i j) (Weighted.second i j) (dCode j)
      (RangePrice.mark i j) u) :
    testDebit p ((i:ℝ)+40) j ≤ (u:ℝ)/1000000 := by
  obtain ⟨hRS,hS,hr,hs⟩ := Weighted.split_bounds i j
  exact upper_debit hp hi hu (Weighted.he hp hi hu) hRS hS hr hs hx

end Wits.Gaussian.V14.Geo.Opening.FrontObs.Drop

end
end
