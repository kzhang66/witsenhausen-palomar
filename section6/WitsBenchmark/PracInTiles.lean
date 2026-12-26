/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInRaw

@[expose] public section

namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800

def tile (f : Nat → Int) (k n : Nat) := ((List.range n).map (fun i => f (k+i))).sum

theorem split_tile (f : Nat → Int) (k n : Nat) :
    tile f 0 k + tile f k n = tile f 0 (k+n) := by
  induction n with
  | zero => simp [tile]
  | succ n ih =>
    rw [← Nat.add_assoc]
    simp only [tile,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,
      List.sum_cons,List.sum_nil,add_zero,zero_add,← add_assoc] at ih ⊢
    rw [ih]

theorem tile_add {f : Nat → Int} {k n : Nat} {x y : Int}
    (hx : tile f 0 k = x) (hy : tile f k n = y) : tile f 0 (k+n) = x+y := by
  rw [← split_tile,hx,hy]

theorem end_tile {A : List Int} {b : Region} {c : Tune} {j : Nat} {y v : Int}
    (ht : tile (area A b c j) 0 560 = y)
    (hh : decide (-700 ≤ c.eta ∧ c.eta ≤ 700 ∧ 0 ≤ c.k ∧ 0 ≤ c.u ∧
      (v + 1 - 10000)*800*total ≤ 100000*y + 64*min (b.lo*c.eta) (b.hi*c.eta)*total) = true) :
    valid A b c j v = true := by
  simp only [tile,zero_add] at ht
  unfold valid regionSum
  rw [ht]
  exact hh

end Wits.Gaussian.Local.Low.Incoming
