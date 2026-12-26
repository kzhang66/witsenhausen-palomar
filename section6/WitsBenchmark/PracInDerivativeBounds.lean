/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInShift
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

theorem extra_bounds (hk : 0 ≤ k) (hu : 0 ≤ u) (hz : |z| ≤ b) (hs : |s| ≤ a)
    (ha : allowed k u z) :
    |extra2 s k u z| ≤ pay2 k u a b ∧ |extra3 s k u z| ≤ pay3 k u a b := by
  obtain ⟨hw,hp,hq⟩ := box_weight hk hu hz ha
  have h3 : |w3 u| ≤ w3 u := box_pos (by unfold w3;positivity)
  constructor
  · exact triangle_sum (triangle_sub hq (box_mul (box_mul (by norm_num) hs) hp))
      (box_mul (box_h2 hs) hw)
  exact triangle_sub (triangle_sum
    (triangle_sub h3 (box_mul (box_mul (by norm_num) hs) hq))
    (box_mul (box_mul (by norm_num) (box_h2 hs)) hp)) (box_mul (box_h3 hs) hw)

theorem box_half (ha : |x| ≤ a) : |x/2| ≤ a/2 := by
  rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  exact div_le_div_of_nonneg_right ha (by norm_num)

theorem box_bell (hx : |x| ≤ 8) (hy : |y-x| ≤ 0.05) : |bell y| ≤ 2*bell x := by
  rw [abs_of_nonneg (show 0 ≤ bell y from gaussianPDFReal_nonneg ..)]
  exact density_ratio hx hy

theorem close_abs (hy : |y-x| ≤ a) : |y| ≤ |x|+a := by
  have hh := triangle_sum (le_refl |x|) hy
  rwa [add_sub_cancel] at hh

def debitT (t z v : ℝ) :=
  let m := highS (z-t)
  2*bell (z-t)*(u4 m/2*v^2+(4*u3 m+0.6*u4 m)*|v|)

def debitZ (t z k u η g v : ℝ) :=
  let m := highS (z-t)
  let n := highZ z
  2*bell (z-t)*((u4 m/2+pay2 k u m n)*v^2+(2*u3 m+0.6*u4 m+pay3 k u m n+g*pay2 k u m n)*|v|)
    + 2*|η| * bell z*(u3 n*v^2+2*u2 n*|v|)

theorem pay_time (v : ℝ) (ht : |t| ≤ 0.6) (hb : |b-a| ≤ 8)
    (hs : |(z-t)-(b-a)| ≤ 0.05) :
    |basicTT t z v| ≤ debitT a b v := by
  have hh : |z-t| ≤ highS (b-a) := close_abs hs
  have h1 := box_h4 hh
  have h2 := box_h3 hh
  exact box_mul (box_bell hb hs)
    (triangle_sub (box_mul (box_half h1) (box_pos (sq_nonneg v)))
      (box_mul (triangle_sum (box_mul (by norm_num) h2) (box_mul ht h1)) le_rfl))

theorem pay_observation (v η : ℝ) (ht : |t| ≤ 0.6) (hb : |b-t| ≤ 8)
    (hb' : |b| ≤ 8) (hz : |z-b| ≤ 0.025) (hk : 0 ≤ k) (hu : 0 ≤ u) (hg : 0 ≤ g)
    (ha : allowed k u z) : |atNodeZZ t k u η g v z| ≤ debitZ t b k u η g v := by
  have hs : |(z-t)-(b-t)| ≤ 0.05 := by rw [sub_sub_sub_cancel_right];linarith only [hz]
  have hh : |z-t| ≤ highS (b-t) := close_abs hs
  have h0 : |z| ≤ highZ b := close_abs hz
  have h1 := box_h4 hh
  have h2 := box_h3 hh
  obtain ⟨h3,h4⟩ := extra_bounds hk hu h0 hh ha
  have hη : |η*bell z| ≤ 2*|η| * bell b := by
    have he := box_mul (le_refl |η|) (box_bell hb' (y:=z) (by linarith only [hz]))
    linarith only [he]
  apply triangle_sum
  · exact box_mul (box_bell hb hs) (triangle_sum
      (box_mul (triangle_sub (box_half h1) h3) (box_pos (sq_nonneg v)))
      (box_mul (triangle_sub (triangle_sum
        (triangle_sub (box_mul (by norm_num) h2) (box_mul ht h1)) h4) (box_mul (box_pos hg) h3)) le_rfl))
  exact box_mul hη (triangle_sub (box_mul (box_h3 h0) (box_pos (sq_nonneg v)))
    (box_mul (box_mul (by norm_num) (box_h2 h0)) le_rfl))

end Wits.Gaussian.Local.Low.Incoming
