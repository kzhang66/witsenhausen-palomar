/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayFastStrip

@[expose] public section

set_option maxHeartbeats 7000000
set_option maxRecDepth 32000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
variable {n b j : Nat}
theorem strip_eq (h : Covers) (hn : 311 ≤ n) (hn' : n < 480)
    (hb : b < 30) (hj : j < 250) :
    normalAt (parity ((480-n)%2) b) (Nat.add ((480-n)/2) j) =
      cachedNormal (dist (38001+2*(b*250+j)) (44490+n)) := by
  let y := (480-n)/2+j
  let x := 334*b+y
  have hy : y < 334 := by unfold y;omega
  have he := h ((480-n)%2) (by omega) x (by omega) (by unfold x;omega)
  simp only [stripTest,beq_iff_eq] at he
  rw [show x/334=b by unfold x;omega,show x%334=y by unfold x;omega] at he
  change normalAt _ y = _
  rw [he]
  congr 1
  unfold dist y
  omega

theorem fold_congr (n : Nat) {f g : Nat → Nat} (h : ∀ k, k < n → f k = g k) :
    fold f n = fold g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change fold f n + f n = fold g n + g n
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem total_eq (h : Covers) (i : Bool) (hn : 311 ≤ n) (hn' : n < 480) :
    total i n = lowSum i n := by
  unfold total lowSum
  apply fold_congr
  intro b hb
  unfold tally
  apply fold_congr
  intro j hj
  rw [strip_eq h hn hn' hb hj]
  rfl

theorem cost_eq (h : Covers) (i : Bool) (hn : 311 ≤ n) (hn' : n < 480) :
    cost i n = lowCheck i n := by
  unfold cost lowCheck
  rw [total_eq h i hn hn']

theorem due_of_cost (h : Covers) (i : Bool) {a c : Nat} (ha : 311 ≤ a) (hc : c ≤ 480)
    (q : Span (cost i) a c) : Span (lowCheck i) a c := by
  intro k hk hk'
  rw [← cost_eq h i (by omega : 311 ≤ k) (by omega)]
  exact q k hk hk'
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
