/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoBoxEffort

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

def boxDensity (i j I J n : ℕ) :=
  min (natDown (prec*smallDens (4*i+j+4*n)) (5*qUpper40 (4*i+j)))
    (natDown (prec*smallDens (r40 I J+4*n)) (5*qUpper40 (r40 I J)))

def boxKnot (i j I J : ℕ) (F : ℕ → ℕ) (n : ℕ) :=
  sourceAdjust n * boxDensity i j I J n * F n

def boxTop (i j I J : ℕ) (F : ℕ → ℕ) :=
  let pay := boxKnot i j I J F
  pay 0 + serial (fun n => pay (n+1)) 79 + pay 80

def boxMoney (i j I J : ℕ) (F : ℕ → ℕ) :=
  natDown (29999*100*boxTop i j I J F) (2000*300000*10^18)

theorem box_density (hp : p.σ=5) (hQ : TailOK)
    (h : Sector i j I J) (hx : X ∈ Icc i I) (hy : Y ∈ Icc j J) (n : ℕ) :
    (boxDensity i j I J n:ℝ) ≤ (prec:ℝ)*minRatio p (rLeft X Y) (rRight X Y) n := by
  obtain ⟨hi,hI,hj,hJ,hx',hy'⟩ := h
  have h1 := lower_dens hp hQ (by omega : 4*i+j ≤ 624) n
  have h2 := lower_dens hp hQ (cap40 hI (by omega : J ≤ 167)) n
  rw [show ((4*i+j:ℕ):ℝ)/40 = rLeft i j by unfold rLeft;push_cast;ring] at h1
  rw [r40_eq] at h2
  have ht : (boxDensity i j I J n:ℝ) ≤ (prec:ℝ)*minRatio p (rLeft i j) (rRight I J) n := by
    rw [boxDensity,Nat.cast_min,minRatio,mul_min_of_nonneg _ _ precision_pos.le]
    exact min_le_min h1 h2
  obtain ⟨h3,h4⟩ := box_corners hx hy
  exact ht.trans (mul_le_mul_of_nonneg_left (le_min
    (density_endpoint hp ((n:ℝ)*0.1) h3) (density_endpoint hp ((n:ℝ)*0.1) h4)) precision_pos.le)

theorem box_far (hj : Y ≤ J) (n : ℕ) : (fSquare J n:ℝ) ≤ 10^18*farValues Y n := by
  apply le_trans (f_lower J n)
  have h : (Y:ℝ) ≤ J := by exact_mod_cast hj
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) _) (by norm_num))
    (by norm_num)

theorem box_knot (hp : p.σ=5) (hQ : TailOK) (h0 : Sector i j I J)
    (hx : X ∈ Icc i I) (hy : Y ∈ Icc j J)
    {f : ℕ → ℝ} {F : ℕ → ℕ} (h : (F n:ℝ) ≤ 10^18*f n) :
    29999*100*(boxKnot i j I J F n:ℝ) ≤
      2000*300000*10^18*(tableBase:ℝ)*realPrice p X Y f n := by
  have ht := box_density hp hQ h0 hx hy n
  have hs := mul_le_mul_of_nonneg_left
    (mul_le_mul ht h (Nat.cast_nonneg (F n)) ((Nat.cast_nonneg _).trans ht))
    (Nat.cast_nonneg (α:=ℝ) (sourceAdjust n))
  unfold boxKnot realPrice tableBase fullWeight
  push_cast
  linarith only [hs]

theorem box_total (hp : p.σ=5) (hQ : TailOK) (h0 : Sector i j I J)
    (hx : X ∈ Icc i I) (hy : Y ∈ Icc j J)
    {f : ℕ → ℝ} {F : ℕ → ℕ} (h : ∀ n ≤ 80, (F n:ℝ) ≤ 10^18*f n) :
    (boxMoney i j I J F:ℝ) ≤ (tableBase:ℝ)*(lowerTable p (rLeft X Y) (rRight X Y) f+0.0001) := by
  have ht := add_le_add (add_le_add
    (box_knot hp hQ h0 hx hy (h 0 (by decide))) (Finset.sum_le_sum
      (s:=Finset.range 79) (fun n hn => box_knot hp hQ h0 hx hy (h (n+1)
        (le_trans (Finset.mem_range.mp hn) (by decide)))))) (box_knot hp hQ h0 hx hy (h 80 le_rfl))
  rw [← Finset.mul_sum,← Finset.mul_sum,← mul_add,← mul_add,← mul_add,← mul_add,
    show realPrice p X Y f 0 + (∑ n ∈ Finset.range 79, realPrice p X Y f (n+1)) +
      realPrice p X Y f 80 = _ from real_total p X Y f] at ht
  rw [boxMoney]
  apply le_trans (down_ratio _ _ (by decide))
  rw [boxTop,serial_sum,div_le_iff₀ (by positivity)]
  push_cast
  linarith only [ht]

end Wits.Gaussian.V14.Geo
