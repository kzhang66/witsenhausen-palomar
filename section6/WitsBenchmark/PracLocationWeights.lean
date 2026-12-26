/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMarkedSwitch

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Location
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 5000
variable {s N i : ℕ}
def ticks (s N i : ℕ) :=
  if 280*N ≤ 4*(s-1)*i then 100 else
  if 260*N ≤ 4*(s-1)*i then 94 else
  if 240*N ≤ 4*(s-1)*i then 75 else
  if 225*N ≤ 4*(s-1)*i then 50 else
  if 200*N ≤ 4*(s-1)*i then 25 else 10

def chargedAt (s N i : ℕ) := up (valueAt s N i*50) (ticks s N i)
def facedAt (whole : Bool) (s N i : ℕ) :=
  if whole then unweighted s N (N-1-i) else chargedAt s N (N-1-i)
def payAt (whole : Bool) (s d j N i b : ℕ) :=
  cell (chargedAt s N i) (facedAt whole s N i) d j b

theorem tick_bounds (s N i : ℕ) : 0 < ticks s N i ∧ ticks s N i ≤ hundred s N i := by
  unfold ticks hundred;split_ifs <;> decide

theorem up_anti {x y : ℕ} (n : ℕ) (hx : 0 < x) (hy : x ≤ y) : up n y ≤ up n x := by
  have h1 := round n hx
  have h2 := h1.trans (Nat.mul_le_mul_left _ hy)
  rw [show up n y = (n+y-1)/y from rfl]
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (hx.trans_le hy),Nat.succ_mul]
  omega

theorem charged_le_at (s N i : ℕ) : charged s N i ≤ chargedAt s N i :=
  up_anti _ (tick_bounds _ _ _).1 (tick_bounds _ _ _).2

theorem faced_le_at (u : Bool) (s N i : ℕ) : denB u s N i ≤ facedAt u s N i := by
  cases u
  · exact charged_le_at _ _ _
  exact le_rfl

theorem charge_positive (hs : s ≤ 200) (hi : i < N) : 0 < charged s N i := by
  have hp := (av_pos (massW_pos s N i) _ _ _).trans_le (charged_le hs hi)
  by_contra! hh
  rw [amount,Nat.eq_zero_of_le_zero hh,Nat.cast_zero,zero_div] at hp
  exact (lt_irrefl _ hp)

theorem pointwise_pay (hs : s ≤ 200) (hi : i < N) (u : Bool) (d j b : ℕ) :
    payAt u s d j N i b ≤ cellPay u s d j N i b := by
  rw [payAt,cellPay,cell,cell]
  rcases Nat.eq_zero_or_pos j with hj|hj
  · simp [hj]
  have hp := charge_positive hs hi
  have h1 := Nat.mul_le_mul_right (j*j) (charged_le_at s N i)
  have h2 := Nat.mul_le_mul_left (d*d) (faced_le_at u s N i)
  have hn : 0 < charged s N i*(j*j)+d*d*denB u s N i := by positivity
  rw [Nat.le_div_iff_mul_le hn]
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add h1 h2)).trans (Nat.div_mul_le_self _ _)

end Wits.Gaussian.Local.Location
