/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17TabP0000_M
public import WitsBenchmark.E17TabP0920_M
public import WitsBenchmark.E17TabP1840_M

@[expose] public section

/-! E.17, replacement table: the same statements as `V14OuterRankTable`, for `table'`. -/

noncomputable section
namespace Wits.Gaussian.V14.Outer.Ranking.Light
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

def table' : List Entry := block0000 ++ (block0460 ++ (block0920 ++ (block1380 ++ (block1840 ++ (block2300)))))

theorem prooftable' : checked 0 2760 table' = true :=
  join proof0000 (join proof0460 (join proof0920 (join proof1380 (join proof1840 (proof2300)))))

theorem table_length' : table'.length = 2760 := by
  simpa only [zero_add] using size prooftable'

theorem has_row' (i : ℕ) (hi : i < 2760) : ∃ r ∈ table', r.index = i :=
  contiguous prooftable' (Nat.zero_le _) hi

def Retained' (x : State) : Prop := ∃ r ∈ table', r.covers x

theorem Retained'.bounds {x : State} (h : Retained' x) : Placed x :=
  (projection prooftable' h).1

theorem Retained'.next {x y : State} (hx : Retained' x) (hy : Retained' y)
    (hn : y.c = x.c+x.R) :
    (x.c ∈ Set.Icc (2:ℝ) 24 → x.g+0.02 < y.g) ∧
    (x.c ∈ Set.Icc (10:ℝ) 24 → x.g+0.23 < y.g ∧ x.L < x.R) :=
  improved_next (projection prooftable' hx).2 (projection prooftable' hy).2 hn

end Wits.Gaussian.V14.Outer.Ranking.Light
end
