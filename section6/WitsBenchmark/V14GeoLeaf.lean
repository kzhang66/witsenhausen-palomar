/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoNodesProduct
public import WitsBenchmark.V14GeoBoxSource
public import WitsBenchmark.V14GeoSlicePanel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
variable {I J X Y : ℕ}

def leafCost (r : ℕ → ℕ) (m n : ℕ) :=
  natDown (prec*r (m+4*n)) (5*qUpper40 m)

def costUnit (z n : ℕ) :=
  min 100000000000000000000 (natDown (29999*sourceAdjust n*z) 6000000000000)

def leafValue (r : ℕ → ℕ) (u v n : ℕ) :=
  costUnit (min (leafCost r u n) (leafCost r v n)) n

structure Bill where
  lo : ℕ
  hi : ℕ
  price : ℕ

def billTest (r : ℕ → ℕ) (t : Bill) :=
  decide (t.lo ≤ 624 ∧ t.hi ≤ 624 ∧
    t.price = stripe (fun n => leafValue r t.lo t.hi (80-n)) 81)

theorem panel_density (hp : p.σ=5) (hQ : TailOK)
    (h : Panel i j I J X Y) (n : ℕ) :
    (boxDensity i j I J n:ℝ) ≤ (prec:ℝ)*minRatio p (rLeft X Y) (rRight X Y) n := by
  obtain ⟨hi,hI,hj,hJ,hx,hy⟩ := h
  have ⟨hx',hx''⟩ := hx
  have ⟨hy',hy''⟩ := hy
  have h1 := lower_dens hp hQ (by omega : 4*i+j ≤ 624) n
  have h2 := lower_dens hp hQ (cap40 hI hJ) n
  rw [show ((4*i+j:ℕ):ℝ)/40 = rLeft i j by unfold rLeft;push_cast;ring] at h1
  rw [r40_eq] at h2
  have ht : (boxDensity i j I J n:ℝ) ≤ (prec:ℝ)*minRatio p (rLeft i j) (rRight I J) n := by
    rw [boxDensity,Nat.cast_min,minRatio,mul_min_of_nonneg _ _ precision_pos.le]
    exact min_le_min h1 h2
  obtain ⟨h3,h4⟩ := box_corners hx hy
  exact ht.trans (mul_le_mul_of_nonneg_left (le_min
    (density_endpoint hp ((n:ℝ)*0.1) h3) (density_endpoint hp ((n:ℝ)*0.1) h4)) precision_pos.le)

def Matches (r : ℕ → ℕ) := ∀ i < 945, r i = smallDens i

theorem leaf_density {r : ℕ → ℕ} (hr : Matches r)
    (hl : 4*i+j ≤ 624) (hu : r40 I J ≤ 624) (hn : n < 81) :
    leafValue r (4*i+j) (r40 I J) n = costUnit (boxDensity i j I J n) n := by
  unfold leafValue leafCost
  rw [hr _ (by omega),hr _ (by omega)]
  rfl

theorem cost_floor (hp : p.σ=5) (hQ : TailOK)
    (h : Panel i j I J X Y) :
    (costUnit (boxDensity i j I J n) n:ℝ) ≤
      100000000000*(fullWeight*((sourceAdjust n:ℝ)/2000)*minRatio p (rLeft X Y) (rRight X Y) n) := by
  have ht := mul_le_mul_of_nonneg_left (panel_density hp hQ h n)
    (Nat.cast_nonneg (α:=ℝ) (sourceAdjust n))
  rw [costUnit,Nat.cast_min]
  refine le_trans (min_le_right ..) (le_trans (down_ratio _ _ (by decide)) ?_)
  unfold fullWeight prec at *
  push_cast at *
  linarith only [ht]

end Wits.Gaussian.V14.Geo
