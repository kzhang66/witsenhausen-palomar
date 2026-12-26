/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInChord_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {b₁ : Region} {i₁ : ℤ}
def spacing (b : Region) := 0 < b.jump ∧ 0 < b.q

theorem rear_rational (hb : spacing b₁) {i : ℤ} (hi : -68 ≤ i) :
    let x := logisticArg b₁.jump i
    size b₁.jump/(1+size b₁.q*exp (Rise.point x)) ≤
      Rise.read (1+10000*b₁.jump*Rise.Q x^4 / (1000*Rise.Q x^4 + b₁.q*Rise.P x^4)) := by
  let x := logisticArg b₁.jump i
  have hg : (0:ℝ) < b₁.jump := by exact_mod_cast hb.1
  have hq : (0:ℝ) < b₁.q := by exact_mod_cast hb.2
  have hd := Rise.ratio_pos x
  have hl : (Rise.P x:ℝ)^4 ≤ exp (Rise.point x)*(Rise.Q x:ℝ)^4 := by
    have hp := Rise.exp_lower x
    by_cases hx : 0 ≤ Rise.P x
    · rwa [max_eq_right hx] at hp
    exfalso
    have h := hb.1
    have hn : 0 ≤ Rise.point x := by
      have hz : 0 ≤ 25*min i 0+1720 := by omega
      unfold x Rise.point logisticArg
      positivity
    have hs := Rise.num_pos (q:=x) (by linarith only [hn])
    exact hx (by exact_mod_cast hs.le)
  change size b₁.jump/(1+size b₁.q*exp (Rise.point x)) ≤
      Rise.read (1+10000*b₁.jump*Rise.Q x^4 / (1000*Rise.Q x^4 + b₁.q*Rise.P x^4))
  rw [Rise.read,le_div_iff₀ (by norm_num)]
  apply le_trans _ (quotient_above (by push_cast;positivity))
  rw [le_div_iff₀ (by push_cast;positivity)]
  unfold size
  push_cast
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hl (mul_pos hg hq).le]

theorem rear_cast (i g : ℤ) :
    Rise.point (logisticArg g i) = size g * (min (coord i) 0 + 1.72) := by
  unfold Rise.point logisticArg size coord
  rw [Int.cast_mul,Int.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_min,Int.cast_zero,
    show min ((i:ℝ)/40) 0 = min (i:ℝ) 0 / 40 by rw [← min_div_div_right (by norm_num),zero_div]]
  push_cast;ring

end Wits.Gaussian.Local.Low.Incoming
