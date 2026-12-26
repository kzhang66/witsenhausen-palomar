/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayPeaks

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
open Parameters Reference Central Outer Signal Packet Source Estimate
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t : ℝ} {j : Bin} {n r : ℕ} {i : Bool} {p q : Row}
open Allocation

def lowBill (i : Bool) (n : ℕ) :=
  bill 38 0.002 7500 (lowTerm i shareAll (node 44.49 n))
def highBill (i : Bool) (m n : ℕ) :=
  0.99987 * bill 47 0.01 600 (highTerm i (amount (10*m)) (node 49.5 n))

def Bills (i : Bool) :=
  (∀ n, 81 ≤ n → n < 5011 →
    request (L i) (44490+n) (peak (L i) (44490+n) 40) + 0.000031 ≤ lowBill i n) ∧
  (∀ m ≤ 9, ∀ n < 5844,
    request (H i m) (49500+n) (peak (H i m) (49500+n) 200) + 0.000062 ≤ highBill i m n)

variable {m k : ℕ}

theorem positive_low (i : Bool) (n : ℕ) : 0 ≤ lowBill i n := by
  unfold lowBill bill
  apply Finset.sum_nonneg
  intro k _
  unfold lowTerm
  exact mul_nonneg (mul_nonneg (by norm_num)
    (harm_pos (fun _ => floor_positive i _) (by norm_num [shareAll]) _ _).le)
    (sq_nonneg _)

theorem positive_high (i : Bool) (m n : ℕ) : 0 ≤ highBill i m n := by
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg ?_)
  intro k _
  unfold highTerm
  exact mul_nonneg (mul_nonneg (by norm_num)
    (harm_pos (D:=(highWindow i).density) (fun _ => mul_pos (rates_ok i).1 (phi_pos ..))
      (by unfold amount; positivity) _ _).le) (sq_nonneg _)

theorem node_low (n : ℕ) : (((44490+n:ℕ):ℝ)/1000) = node 44.49 n := by
  unfold node
  push_cast
  ring

theorem node_high (n : ℕ) : (((49500+n:ℕ):ℝ)/1000) = node 49.5 n := by
  unfold node
  push_cast
  ring

theorem low_owed (h : Bills i) (hk : k ≤ 40) (hn : n < 5011) :
    reading (L i) k + 0.000031 ≤ lowQuote i shareAll (knot k) (node 44.49 n) := by
  change reading (L i) k + 0.000031 ≤ classical.k^2*(node 44.49 n-knot k)^2 + lowBill i n
  by_cases hx : 81 ≤ n
  · have hp := (at_peak (low_shape i) hk (44490+n))
    have hs := h.1 n hx hn
    unfold request at hp hs
    rw [node_low] at hp hs
    linarith only [hp,hs]
  have hv : node 44.49 n ≤ 44.57 := by
    unfold node
    linarith only [show (n:ℝ) ≤ 80 by exact_mod_cast (show n ≤ 80 by omega)]
  exact (low_effort i hk hv).trans (le_add_of_nonneg_right (positive_low ..))

theorem high_owed (h : Bills i) (hm : m ≤ 9) (hk : k ≤ 200) (n : ℕ) :
    reading (H i m) k + 0.000062 ≤ high i (10*m) (knot k) (node 49.5 n) := by
  change reading (H i m) k + 0.000062 ≤ classical.k^2*(node 49.5 n-knot k)^2 + highBill i m n
  by_cases hx : n < 5844
  · have hp := at_peak (high_shape i hm) hk (49500+n)
    have hs := h.2 m hm n hx
    unfold request at hp hs
    rw [node_high] at hp hs
    linarith only [hp,hs]
  have hv : 55.344 ≤ node 49.5 n := by
    unfold node
    linarith only [show (5844:ℝ) ≤ n by exact_mod_cast (show 5844 ≤ n by omega)]
  exact (high_effort i hm hk hv).trans (le_add_of_nonneg_right (positive_high ..))

theorem knots_of_bills (h : Bills i) : Knots i := by
  constructor
  · intro k hk
    rw [scoreLow]
    refine le_min (le_trans (by linarith only : reading (L i) k ≤ reading (L i) k+0.000031)
      (low_effort i hk (by norm_num))) ?_
    rw [le_sub_iff_add_le]
    exact Finset.le_inf' _ _ fun n hn => low_owed h hk (Finset.mem_range.mp hn)
  intro m hm k hk
  rw [anchor,le_sub_iff_add_le]
  exact le_min (high_effort i hm hk (by norm_num))
    (Finset.le_inf' _ _ fun n _ => high_owed h hm hk n)

theorem bills_of_knots (h : Knots i) : Bills i := by
  constructor
  · intro n _ hn
    let k := peak (L i) (44490+n) 40
    have hk := h.1 k (peak_le ..)
    rw [scoreLow] at hk
    have hp := (le_sub_iff_add_le.mp (hk.trans (min_le_right ..))).trans
      (minimize (by decide : 0<5011) (fun b => lowQuote i shareAll (knot k) (node 44.49 b)) hn)
    change reading (L i) k + 0.000031 ≤ classical.k^2*(node 44.49 n-knot k)^2 + lowBill i n at hp
    change request (L i) (44490+n) k + 0.000031 ≤ lowBill i n
    rw [request,node_low]
    linarith only [hp]
  intro m hm n hn
  let k := peak (H i m) (49500+n) 200
  have hk := h.2 m hm k (peak_le ..)
  have hp := hk
  have ha := anchor_le i (10*m) k n (by omega)
  change anchor i (10*m) k + 0.000062 ≤ classical.k^2*(node 49.5 n-knot k)^2 + highBill i m n at ha
  change request (H i m) (49500+n) k + 0.000062 ≤ highBill i m n
  rw [request,node_high]
  linarith only [ha,hp]

theorem bills_iff_knots (i : Bool) : Bills i ↔ Knots i := ⟨knots_of_bills,bills_of_knots⟩

end Wits.Gaussian.V14.RayProof.Midpoint.Compact
