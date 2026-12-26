/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayConvex

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
variable {s a b : ℕ}

def price (i : Bool) (m k n : ℕ) := path i m k (node 49.5 n)
theorem node_window (ha : 4200 ≤ n) (hb : n ≤ 5640) :
    node 49.5 n ∈ Icc (53.7:ℝ) 55.19 := by
  have h₁ : (4200:ℝ) ≤ n := by exact_mod_cast ha
  have h₂ : (n:ℝ) ≤ 5640 := by exact_mod_cast hb
  unfold node
  constructor <;> linarith only [h₁,h₂]

theorem diff (i : Bool) (m k n : ℕ) :
    price i m k (n+1) - price i m k n = delta i m k (node 49.5 n) := by
  have he : node 49.5 (n+1) = node 49.5 n + 0.001 := by
    unfold node
    push_cast
    ring
  rw [price,price,delta,he]

theorem diff_le (i : Bool) (hm : m ≤ 9) (k : ℕ)
    (ha : 4200 ≤ a) (hx : a ≤ b) (hb : b ≤ 5640) :
    price i m k (a+1) - price i m k a ≤ price i m k (b+1) - price i m k b := by
  rw [diff,diff]
  apply delta_mono i hm k (node_window ha (by omega)) (node_window (by omega) hb)
  unfold node
  linarith only [show (a:ℝ) ≤ b by exact_mod_cast hx]

theorem from_steps {f : ℕ → ℝ} (ha : a ≤ b) (h : ∀ j, a ≤ j → j < b → f j ≤ f (j+1)) :
    f a ≤ f b := by
  induction b,ha using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih => exact (ih (fun j hj he => h j hj (by omega))).trans (h b hb (by omega))

theorem min_at (i : Bool) (hm : m ≤ 9) (k : ℕ) (hs : 4200 < s) (ht : s < 5640)
    (hl : price i m k s ≤ price i m k (s-1)) (hr : price i m k s ≤ price i m k (s+1))
    (ha : 4200 < n) (hb : n < 5640) :
    price i m k s ≤ price i m k n := by
  rcases le_total s n with h|h
  · apply from_steps h
    intro j hj hu
    have ht := diff_le i hm k hs.le hj (by omega : j ≤ 5640)
    linarith only [ht,hr]
  rw [←neg_le_neg_iff]
  refine from_steps (f:=fun j => -price i m k j) h ?_
  intro j hj hu
  have he := diff_le i hm k (by omega : 4200 ≤ j)
    (by omega : j ≤ s-1) (by omega : s-1 ≤ 5640)
  rw [show s-1+1=s by omega] at he
  change -(price i m k j) ≤ -(price i m k (j+1))
  linarith only [he,hl]

theorem price_eq (i : Bool) (m k : ℕ) (ha : 4200 ≤ n) (hb : n ≤ 5640) :
    price i m k n = classical.k^2*(node 49.5 n-knot k)^2 + highBill i m n := by
  have he := window_size i (node_window ha hb).1
  have hg : 0 ≤ node 49.5 n - (rates i).G := by linarith only [he]
  unfold price path highBill mass jetSum bill
  rw [mul_assoc]
  refine congrArg (fun z => classical.k^2*(node 49.5 n-knot k)^2 + 0.99987*z) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [highTerm,max_eq_right hg]
  simp only [f,h,q,density,obs,highWindow,harmonic,rate]
  ring
end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
