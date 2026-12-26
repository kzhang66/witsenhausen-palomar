/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterWindows
public import WitsBenchmark.V14OuterExpRatio

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows
variable {n : ℕ}

theorem across {l r : Fin (n+1) → ℝ} {a : Fin (n+1) → ℕ} {d : Fin n → ℕ}
    (ha : ∀ k : Fin n, a k.castSucc + d k = a k.succ)
    (hs : ∀ i, l i ≤ r i)
    (hd : ∀ k : Fin n, pick (d k) ≤ l k.succ - r k.castSucc)
    {i j : Fin (n+1)} (hj : i < j) :
    pick (a j) - pick (a i) ≤ l j - r i := by
  have he (k : Fin n) : pick (a k.succ) = pick (a k.castSucc) + pick (d k) := by
    unfold pick
    rw [←ha k,Nat.cast_add,add_div]
  have hm : Monotone (fun k => l k - pick (a k)) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro k
    rw [he]
    linarith only [hd k,hs k.castSucc]
  let k : Fin n := ⟨i.val,by omega⟩
  have hi : k.castSucc = i := by ext;rfl
  have hk : k.succ ≤ j := show i.val+1 ≤ j.val from hj
  have hh : l k.succ - pick (a k.succ) ≤ l j - pick (a j) := hm hk
  rw [he,hi] at hh
  have hx := hd k
  rw [hi] at hx
  linarith only [hh,hx]

def Ordered (w : Window) := w.l₀ ≤ w.h₀ ∧ w.l₁ ≤ w.h₁

theorem chain {B : Fin (n+1) → Window} {a : Fin (n+1) → ℕ} {d : Fin n → ℕ}
    (ha : ∀ k : Fin n, a k.castSucc + d k = a k.succ)
    (hs : ∀ i, Ordered (B i))
    (hd : ∀ k : Fin n, (B k.castSucc).right (B k.succ) (pick (d k)))
    {i j : Fin (n+1)} (hj : i < j) {q : ℕ} (hq : a i + q ≤ a j) :
    (B i).right (B j) (pick q) := by
  have he : pick q ≤ pick (a j) - pick (a i) := by
    have hu : (a i:ℝ)+q ≤ a j := by exact_mod_cast hq
    unfold pick
    linarith
  exact ⟨he.trans (across (l:=fun k => (B k).l₀) (r:=fun k => (B k).h₀)
      ha (fun k => (hs k).1) (fun k => (hd k).1) hj),
    he.trans (across (l:=fun k => (B k).l₁) (r:=fun k => (B k).h₁)
      ha (fun k => (hs k).2) (fun k => (hd k).2) hj)⟩

end Rows

end Wits.Gaussian.V14.Outer
