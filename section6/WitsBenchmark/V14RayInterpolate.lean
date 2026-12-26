/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeAreaSum

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
open Parameters Reference Central Outer Signal Packet Source
set_option maxRecDepth 28000
set_option maxHeartbeats 6000000
variable {x a b c d t : ℝ} {j : Bin} {n : ℕ} {i : Bool}

theorem blend_mono (ht : t ∈ Icc (0:ℝ) 1) (ha : a ≤ c) (hb : b ≤ d) :
    blend t a b ≤ blend t c d :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hb ht.1)

theorem blend_fix (t x : ℝ) : blend t x x = x := by unfold blend; ring

def high (i : Bool) (s : ℕ) (x v : ℝ) :=
  classical.k^2*(v-x)^2 + 0.99987 * bill 47 0.01 600 (highTerm i (amount s) v)

def anchor (i : Bool) (s n : ℕ) :=
  min (classical.k^2*(59-knot n)^2)
    (minimum 9500 (by decide) (fun k => high i s (knot n) (node 49.5 k))) - 0.000062

theorem anchor_le (i : Bool) (s n k : ℕ) (hk : k < 9500) :
    anchor i s n + 0.000062 ≤ high i s (knot n) (node 49.5 k) := by
  rw [anchor,sub_add_cancel]
  exact (min_le_right ..).trans (minimize (by decide : 0 < 9500)
    (fun m => high i s (knot n) (node 49.5 m)) hk)

theorem end_le (i : Bool) (s n : ℕ) :
    anchor i s n + 0.000062 ≤ classical.k^2*(59-knot n)^2 := by
  rw [anchor,sub_add_cancel]
  exact min_le_left ..

theorem high_down {s k : ℕ} (h : amount s ≤ amount k) (i : Bool) (x v : ℝ) :
    high i k x v ≤ high i s x v := by
  unfold high
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply Finset.sum_le_sum
  intro a _
  unfold highTerm
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (sq_nonneg _)
  exact rate_down (mul_pos (rates_ok i).1 (phi_pos ..)) (phi_pos ..)
    (by unfold amount; positivity) h

theorem level_order {a b : ℕ} (hb : b ≤ 99) (h : a ≤ b) : amount (10*b) ≤ amount (10*a) := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    let k : Bin := ⟨10*b, by omega⟩
    have he : groupStart k = 10*b := by unfold groupStart; simp [k, Nat.min_eq_left (show b ≤ 99 by omega)]
    have hv := (mix_ok k).2.1
    rw [shareStart,shareEnd,he,←Nat.mul_succ] at hv
    exact hv.le.trans (ih (by omega))

theorem anchor_down {a b n : ℕ} (h : amount b ≤ amount a) (i : Bool) :
    anchor i a n ≤ anchor i b n := by
  conv_rhs => unfold anchor
  rw [le_sub_iff_add_le]
  refine le_min (end_le i a n) (Finset.le_inf' _ _ ?_)
  intro k hk
  exact (anchor_le i a n k (Finset.mem_range.mp hk)).trans (high_down h _ _ _)

private theorem lower_edge (i : Bool) (j : Bin) (n : ℕ) (ht : mix j ∈ Icc (0:ℝ) 1) :
    blend (mix j) (anchor i (groupStart j) n+0.000062) (anchor i (groupStart j+10) n+0.000062) ≤ classical.k^2*(59-knot n)^2 :=
  (blend_mono ht (end_le ..) (end_le ..)).trans_eq (blend_fix ..)

private theorem lower_quote (i : Bool) (j : Bin) (x v : ℝ) :
    blend (mix j) (high i (groupStart j) x v) (high i (groupStart j+10) x v) = budgetQuote j i x v := by
  unfold high budgetQuote shareStart shareEnd blend
  ring

private theorem lower_minimum (N : ℕ) (h : 0 < N) (f : ℕ → ℝ) (a : ℝ) (hf : ∀ k < N, a ≤ f k) : a ≤ minimum N h f :=
  Finset.le_inf' _ _ fun k hk => hf k (Finset.mem_range.mp hk)

private theorem lower_node (i : Bool) (j : Bin) (n k : ℕ) (ht : mix j ∈ Icc (0:ℝ) 1) (hk : k < 9500) :
    blend (mix j) (anchor i (groupStart j) n+0.000062) (anchor i (groupStart j+10) n+0.000062) ≤ budgetQuote j i (knot n) (node 49.5 k) :=
  (blend_mono ht (anchor_le _ _ _ k hk) (anchor_le _ _ _ k hk)).trans_eq (lower_quote i j _ _)

private theorem blend_add (t a b c : ℝ) : blend t a b + c = blend t (a+c) (b+c) := by unfold blend; ring

theorem high_lower (i : Bool) (j : Bin) (n : ℕ) :
    blend (mix j) (anchor i (groupStart j) n) (anchor i (groupStart j+10) n)
      ≤ scoreHigh i j n := by
  have ht := (mix_ok j).2.2.2.1
  rw [scoreHigh,le_sub_iff_add_le,blend_add]
  exact le_min (lower_edge i j n ht) (lower_minimum _ _ _ _ fun k hk => lower_node i j n k ht hk)

theorem after90 (hj : 90 ≤ j.val) (i : Bool) (n : ℕ) : anchor i 90 n ≤ scoreHigh i j n := by
  have ha : amount (groupStart j) ≤ amount 90 := by
    apply level_order (b:=min (j.val/10) 99) (a:=9) <;> omega
  have hb : amount (groupStart j+10) ≤ amount 90 := (mix_ok j).2.1.le.trans ha
  rw [←blend_fix (mix j) (anchor i 90 n)]
  exact (blend_mono (mix_ok j).2.2.2.1 (anchor_down ha _) (anchor_down hb _)).trans
    (high_lower i j n)
end Wits.Gaussian.V14.RayProof.Midpoint.Compact
