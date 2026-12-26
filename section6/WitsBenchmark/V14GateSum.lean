/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GateAtom

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
variable {p : Parameters} {s i j k z l t r : ℕ} {m L β ξ c a b : ℝ}

def score (z l : ℕ) :=
  block (fun u => 5*smallFee z l (80+5*u)) (blocks l)

theorem add_five (n : ℕ) (f : ℕ → ℕ) (g : ℕ → ℝ)
    (h : ∀ u < n, ∀ t < 5, val (f u) ≤ g (5*u+t)) :
    val (block (fun u => 5*f u) n) ≤ ∑ k ∈ Finset.range (5*n), g k := by
  induction n with
  | zero => simp [block,val]
  | succ n ih =>
    have hn := ih (fun u hu => h u (by omega))
    have hx : (5:ℝ)*val (f n) ≤ ∑ t ∈ Finset.range 5, g (5*n+t) := by
      simpa using (Finset.sum_le_sum (s:=Finset.range 5)
        (fun t ht => h n (Nat.lt_succ_self _) t (Finset.mem_range.mp ht)))
    rw [Nat.mul_succ,Finset.sum_range_add]
    refine le_trans ?_ (add_le_add hn hx)
    change val (block (fun u => 5*f u) n + 5*f n) ≤ _
    rw [val,val,val,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_div,mul_div_assoc]

theorem cost_bound (hl : 100 ≤ l) (hi : l ≤ i) (hu : i < l+5)
    (hb : 0.125 ≤ β) (ha : β ≤ 0.25) (hz : 0 < z) :
    val (score z l) ≤ debitRows (trialM z) β i (5*blocks l) := by
  apply add_five (blocks l) (fun u => smallFee z l (80+5*u))
    (fun t => rateRect (trialM z) (baseP i β+0.05) (pressGap i β) (80+t)/100)
  intro u h t ht
  exact single hl hi hu hb ha hz (by omega) (by omega) (by omega)

def spanGap (i j : ℕ) := 5*i-(j+1)
def threshold (z l i j : ℕ) := (spanGap i j)^2 * score z l / (400 * unit)

theorem span_lower (hi : 101 ≤ i) (hj : j ≤ 229) :
    (spanGap i j:ℝ)/200 ≤ gapFloor i j := by
  unfold spanGap gapFloor slopeEdge Saving.Near.rate node
  rw [Nat.cast_sub (by omega)]
  push_cast
  split <;> linarith only [Nat.cast_nonneg (α:=ℝ) j]

theorem threshold_ok (hi : 101 ≤ i) (hj : j ≤ 229) :
    floorV (threshold z l i j) ≤ (gapFloor i j)^2 * val (score z l) := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr
    (Nat.div_mul_le_self ((spanGap i j)^2*score z l) (400*unit))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] at hh
  have hn := pow_le_pow_left₀ (by positivity) (span_lower hi hj) 2
  have hu := unit_pos
  unfold floorV threshold val
  rw [←mul_div_assoc,le_div_iff₀ hu]
  linarith only [hh,mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) (score z l))]

theorem failed (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hl : 100 ≤ l) (hi : l ≤ i)
    (hu : i < l+5) (hi' : 101 ≤ i) (hj : j ≤ 229) (hz : 0 < z) (hz' : z ≤ level s j)
    (hk : k ≤ threshold z l i j) (f : ℕ) :
    Failed p s i j f k m L β ξ c := by
  obtain ⟨_,hb,ha⟩ := row_bounds hc
  refine Or.inr (Or.inr (Or.inr ⟨trialM z,1,blocks l*5,
    mass hp hc hz',trialM_pos hz,?_,by norm_num,Or.inl ?_⟩))
  · rw [Nat.mul_comm (blocks l)]
    exact admissible hl hi hb
  rw [Nat.mul_comm (blocks l)]
  have he : floorV k ≤ floorV (threshold z l i j) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by norm_num)
  exact he.trans ((threshold_ok hi' hj).trans (mul_le_mul_of_nonneg_left
    (cost_bound hl hi hu hb ha hz) (sq_nonneg _)))
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force
