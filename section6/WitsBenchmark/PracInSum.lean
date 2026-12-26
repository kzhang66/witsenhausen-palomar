/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInArea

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

variable {j : ℕ} {b : Region} {c d : Tune} {A : List ℤ}

def readSum (A : List ℤ) (b : Region) (c : Tune) (j n : ℕ) :=
  money (regionSum A b c j n)/80

def net (A : List ℤ) (b : Region) (c d : Tune) (j : ℕ) (t : ℝ) (n : ℕ) :=
  blend (portion (coord j) t) (readSum A b c j n) (readSum A b d (j+1) n)

theorem increase (A : List ℤ) (b : Region) (c d : Tune) (j : ℕ) (t : ℝ) (n : ℕ) :
    net A b c d j t (n+1) = net A b c d j t n + tab A b c d j t n := by
  have he (e : Tune) (l : ℕ) :
      regionSum A b e l (n+1) = regionSum A b e l n + area A b e l n := by
    simp [regionSum,List.range_succ]
  unfold net readSum tab
  rw [he,he,money_plus,money_plus]
  unfold blend;ring

theorem subtotal (hv : covered A b H) (hc : regular c) (hd : regular d)
    (hj : j < 24) (ht : t ∈ shortInterval (coord j))
    (he : Integrable (whole t (coord j) c d (size b.jump) H)) (hn : n ≤ 560) :
    net A b c d j t n ≤
      ∫ z in coord (-280)..coord ((n:ℤ)-280), whole t (coord j) c d (size b.jump) H z := by
  induction n with
  | zero => simp [net,readSum,money,regionSum,blend]
  | succ n ih =>
    rw [increase,← intervalIntegral.integral_add_adjacent_intervals (b:=coord ((n:ℤ)-280))
      he.intervalIntegrable he.intervalIntegrable]
    exact add_le_add (ih (by omega)) (cell_lower hv hc hd hn hj ht he)

theorem central_integral (hv : covered A b H) (hc : regular c) (hd : regular d)
    (hj : j < 24) (ht : t ∈ shortInterval (coord j))
    (he : Integrable (whole t (coord j) c d (size b.jump) H)) :
    net A b c d j t 560 ≤ ∫ z in Ioc (-7:ℝ) 7, whole t (coord j) c d (size b.jump) H z := by
  have h := subtotal hv hc hd hj ht he (n:=560) le_rfl
  rw [show coord (-280) = -7 by norm_num [coord],
    show coord (((560:ℕ):ℤ)-280) = 7 by norm_num [coord],
    intervalIntegral.integral_of_le (by norm_num)] at h
  exact h

end Wits.Gaussian.Local.Low.Incoming
