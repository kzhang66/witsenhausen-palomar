/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeQuadExpo_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
open Real
variable {s : Bool} {p : Line} {t x w : ℝ}
def coord (z : ℤ) := (z:ℝ)/10^12
def offset (s : Bool) : ℝ := if s then 32 else 20
def weight (s : Bool) (x : ℝ) := exp (offset s - x^2/50)
def level (s : Bool) (f : Bool) := coord (zone s f)
def eval (s : Bool) (w : ℝ) : Col → ℝ
  | .lo => -w
  | .hi => w
  | .sq => w^2
  | .n => N (level s false) w
  | .g => N₁ (level s false) w ^ 2
  | .n' => N (level s true) w
  | .g' => N₁ (level s true) w ^ 2
def target (s : Bool) (j : Col) (x : ℝ) := eval s (signal s x) j
def excess (s : Bool) (j : Col) (x : ℝ) :=
  weight s x * (target s j x - coord (cap s j))

theorem short_ok (s : Bool) (hp : Enc p t x) (ht : |t| ≤ 1) :
    x ∈ domain s → Enc (P s p) t (signal s x) := by
  intro hx
  have hh := ((hp.plus (const_ok (if s then -40000000000000 else -32000000000000) t)).times
    (const_ok 100000000000 t) ht)
  rw [show x+((if s then -40000000000000 else -32000000000000:ℤ):ℝ)/10^12 = x-base s by
    cases s <;> norm_num [base] <;> ring] at hh
  rw [show (x-(base s:ℝ))*((100000000000:ℤ)/10^12:ℝ) = (x-base s)/10 by push_cast;ring] at hh
  unfold P
  apply Enc.wider (x:= short s ((x-base s)/10)) _ ((approximate hx).trans (by norm_num [S]))
  cases s
  · have h₄ := (const_ok 107778802 t).plus (hh.times (const_ok (-536069855) t) ht)
    have h₃ := (const_ok 21273278342 t).plus (hh.times h₄ ht)
    have h₂ := (const_ok 291668975363 t).plus (hh.times h₃ ht)
    have h₁ := (const_ok (-21463651047) t).plus (hh.times h₂ ht)
    norm_num [short] at h₁ ⊢
    exact h₁
  have h₄ := (const_ok 507846651 t).plus (hh.times (const_ok (-601352273) t) ht)
  have h₃ := (const_ok 22889991007 t).plus (hh.times h₄ ht)
  have h₂ := (const_ok 278618445061 t).plus (hh.times h₃ ht)
  have h₁ := (const_ok (-27759947997) t).plus (hh.times h₂ ht)
  norm_num [short] at h₁ ⊢
  exact h₁

theorem weight_ok (hp : Enc p t x) (ht : |t| ≤ 1) (h : safe (rhoArg s p) = true) :
    Enc (expo (rhoArg s p)) t (weight s x) := by
  have he := ((const_ok (if s then 32000000000000 else 20000000000000) t).plus
    ((const_ok (-20000000000) t).times (hp.times hp ht) ht)).expo ht h
  unfold weight
  convert he using 2
  · cases s <;> rfl
  cases s <;> norm_num [offset] <;> ring

theorem tilt_ok (hp : Enc p t w) (ht : |t| ≤ 1) (z : ℤ)
    (h : safe (tilt p z) = true) : Enc (expo (tilt p z)) t (InlineTransfer.A (coord z) w) := by
  have he := (hp.times ((const_ok z t).plus ((const_ok (-500000000000) t).times hp ht)) ht).expo ht h
  unfold InlineTransfer.A
  convert he using 2
  · rfl
  unfold coord
  push_cast
  ring

theorem deriv_ok (hp : Enc p t w) (ht : |t| ≤ 1) (z : ℤ)
    (h : safe (tilt p z) = true) : Enc (slopeSq p z) t (N₁ (coord z) w ^ 2) := by
  have he := ((const_ok 1000000000000 t).plus
    (hp.times ((const_ok z t).plus hp.neg) ht)).times (tilt_ok hp ht z h) ht
  rw [show ((1000000000000:ℤ):ℝ)/10^12=1 by norm_num,←sub_eq_add_neg] at he
  rw [sq]
  exact he.times he ht

theorem at_point {j : Col} (hp : Enc p t x) (ht : |t| ≤ 1)
    (hx : x ∈ domain s) (hg : guard s p = true) :
    Enc (integrand s j p) t (excess s j x) := by
  simp only [guard,Bool.and_eq_true] at hg
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hg
  have hw := short_ok s hp ht hx
  have hz : Enc (entry s (P s p) j) t (target s j x) := by
    cases j
    · exact hw.neg
    · exact hw
    · rw [target,eval,sq];exact hw.times hw ht
    · exact hw.times (tilt_ok hw ht _ h₂) ht
    · exact deriv_ok hw ht _ h₂
    · exact hw.times (tilt_ok hw ht _ h₃) ht
    exact deriv_ok hw ht _ h₃
  have hq := (weight_ok hp ht h₁).times (hz.plus (const_ok (-(cap s j)) t)) ht
  rw [Int.cast_neg,neg_div,←sub_eq_add_neg] at hq
  exact hq

end Wits.Gaussian.V14.CheckedQuad
