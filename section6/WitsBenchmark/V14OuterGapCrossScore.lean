/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapCrossC8_M
public import WitsBenchmark.V14OuterGapCrossRaw_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Cross

variable {p : Parameters} {r s z : ℝ} {R L A B j : ℕ}
theorem tick_mono {n m : ℕ} (h : n ≤ m) : tick n ≤ tick m :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem per (hr : tick R ≤ r) (hs : tick L ≤ s) :
    (((2*R+L)*L/25:ℕ):ℝ)/20000 ≤ exponent r s := by
  have hi := lower_div ((2*R+L)*L) 25
  push_cast at hi
  have hh := mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hr
    (by norm_num : (0:ℝ) ≤ 2)) hs) hs (tick_nonneg L)
    (by linarith only [(tick_nonneg R).trans hr,(tick_nonneg L).trans hs])
  unfold exponent
  unfold tick at hh
  linarith only [hi,hh]

theorem reduced (hr : tick R ≤ r) (hs : tick L ≤ s) (B j : ℕ) :
    -((deficit R L B j:ℝ)/20000) ≤ exponent r s-8+
      (tick B*tick j-(tick B)^2/2) := by
  have hh : 160000+B^2 ≤ deficit R L B j + ((2*R+L)*L/25+2*B*j) := by
    unfold deficit;omega
  have he := Nat.cast_le (α:=ℝ) |>.mpr hh
  push_cast at he
  unfold tick
  linarith only [he,per hr hs]

theorem score_bound (hp : p.σ = 5) (hs : 3.25 ≤ s) (hr : 39.76 ≤ r)
    (hx : tick R ≤ r) (ht : tick L ≤ s) (B j : ℕ) :
    val (score R L B j) / 100 ≤ (Q p r / Q p (r+s)-1) * gain (tick B) (tick j) := by
  have hm := mass_ratio hp hs hr
  have hg : 0 ≤ gain (tick B) (tick j) := mul_nonneg (tick_nonneg _) (Real.exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_right hm hg)
  have he := (ar_bound _).trans (Real.exp_le_exp.mpr (reduced hx ht B j))
  rw [Real.exp_add] at he
  have hh := mul_le_mul_of_nonneg_left he
    (show (0:ℝ) ≤ 2950*tick B by exact mul_nonneg (by norm_num) (tick_nonneg _))
  unfold gain likelihood
  unfold val tick at hh ⊢
  unfold score
  push_cast
  exact le_trans (le_of_eq (by ring)) (hh.trans (le_of_eq (by ring)))

theorem force_bound (hg : 0 < tick (A-50))
    (hp : p.σ = 5) (hs : 3.25 ≤ s) (hr : 39.76 ≤ r)
    (hx : tick R ≤ r) (ht : tick L ≤ s) (B j : ℕ) :
    val (force R L A B j) ≤ tick (A-50) ∧ tick (A-50) * val (force R L A B j) ≤
    (tick (A-50) - val (force R L A B j)) *
      ((Q p r / Q p (r+s)-1) * gain (tick B) (tick j)) := by
  have hh := lower_div ((A-50)*score R L B j*unit) (100*((A-50)*unit+score R L B j))
  push_cast at hh
  have hi := core unit_pos (show (0:ℝ) < ((A-50:ℕ):ℝ) by unfold tick at hg;linarith)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hh
  exact ⟨hi.1,hi.2.trans (mul_le_mul_of_nonneg_left (score_bound hp hs hr hx ht B j)
    (sub_nonneg.mpr hi.1))⟩

end Cross
end Gap

end Wits.Gaussian.V14.Outer
