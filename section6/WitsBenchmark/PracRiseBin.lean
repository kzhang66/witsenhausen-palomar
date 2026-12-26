/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRiseCap

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Rise
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters Trace
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {U : Band} {W : Attempt}
structure Trial (U : Band) (W : Attempt) : Prop where
  base : 64000 ≤ U.base
  rate : 0 < U.k
  cost : 600 ≤ W.c
  right : 0 < W.allL
  left : 0 < W.farL
  low : -40000 ≤ W.z
  high : W.z ≤ 40000
  allExp : peak W.z W.c W.allL 0 ≤ 12*den
  farExp : peak W.z W.c W.farL 34000 ≤ 12*den
  sum : sumTop U W 180 + 40*ray W.z W.c W.allL 0 (offset U 90000) ≤ 0

theorem can_use (hb : 64000 ≤ U.base) (hk : 0 < U.k) (h : accept U W = true) : Trial U W := by
  simp only [accept,decide_eq_true_eq] at h
  exact ⟨hb,hk,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2⟩

def mark (n : ℕ) := read (spot n)
theorem mark_eq (n : ℕ) : mark n = (n:ℝ)/20 := by
  rw [mark,read,spot,Int.ofNat_eq_natCast]
  push_cast;ring

theorem read_base (h : Trial U W) : 6.4 ≤ read U.base :=
  le_trans (by norm_num [read] : (6.4:ℝ) ≤ read 64000) (read_le.mpr h.base)
theorem read_cost (h : Trial U W) : 0.06 ≤ read W.c :=
  le_trans (by norm_num [read] : (0.06:ℝ) ≤ read 600) (read_le.mpr h.cost)

theorem bin (h : Trial U W) (hs : s ∈ Icc (mark n) (mark (n+1)))
    (hv : allowed (read U.k) (read U.l) (read U.j) (mark (n+1)) v) :
    kernel (read U.base) s * heightScore (read W.c) (read W.z) v ≤ val (sumCell U W n) := by
  have hb : 0 < U.base := lt_of_lt_of_le (by decide : (0:ℤ)<64000) h.base
  have hi (n : ℕ) : 0 ≤ spot n := by rw [spot,Int.ofNat_eq_natCast];positivity
  rw [sumCell]
  dsimp only
  split
  next =>
    exact ray_cover h.right h.allExp (le_trans (by norm_num [read]) hv.1) hb (hi n) hs.1
  next hh =>
    have hh' := not_or.mp hh
    have h0 : ¬read U.l ≤ mark (n+1) := fun he => hh'.1 (read_le.mp he)
    have hm (hh : v ≤ max 0.06 (mark (n+1)/read U.k)) :=
      front ⟨h.low,h.high⟩ (read_pos.mp (roof_pos U (spot (n+1))))
        (le_trans (by decide) h.cost) hh'.2 ⟨hv.1,hh.trans (roof_ge h.rate _)⟩ hb (hi n) (hi (n+1)) hs
    rcases hv.2 with hv'|hv'|hv'
    · split
      · rw [val_max];exact le_max_of_le_left (hm hv')
      exact hm hv'
    · rw [if_pos (read_le.mp hv'.1),val_max]
      apply le_max_of_le_right
      exact ray_cover h.left h.farExp (le_trans (by norm_num [read]) hv'.2) hb (hi n) hs.1
    exact (h0 hv').elim

end Wits.Gaussian.Local.Low.Rise
