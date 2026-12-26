/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoGridBounds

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

def TailOK := ∀ n : ℕ, n < 625 → tailTest n = true

theorem tail_bitmap (hQ : TailOK) (hn : n ≤ 624) :
    0 < qLower40 n ∧ qUpper40 n ≤ prec ∧
      (qLower40 n:ℤ) ≤ leftQ (500*n) ∧ rightQ (500*n) ≤ (qUpper40 n:ℤ) :=
  of_decide_eq_true (hQ n (by omega))

theorem source_box (hp : p.σ=5) (hQ : TailOK) (hn : n ≤ 624) :
    (qLower40 n:ℝ) ≤ (prec:ℝ)*tail p ((n:ℝ)/40) ∧
      (prec:ℝ)*tail p ((n:ℝ)/40) ≤ qUpper40 n := by
  obtain ⟨_,_,h1,h2⟩ := tail_bitmap hQ hn
  have he : tail p ((n:ℝ)/40) = TableBound.Q (point (500*n)) := by
    rw [show (n:ℝ)/40 = ((50*n:ℕ):ℝ)/2000 by push_cast;ring,
      source_tail hp,show 10*(50*n)=500*n by ring]
  rw [he]
  have hl : (qLower40 n:ℝ) ≤ leftQ (500*n) := by exact_mod_cast h1
  have hu : (rightQ (500*n):ℝ) ≤ qUpper40 n := by exact_mod_cast h2
  obtain ⟨ht,hv⟩ := Q_right (500*n)
  rw [TableBound.P,Int.cast_natCast] at ht hv
  exact ⟨hl.trans ht,hv.trans hu⟩

def width40 (i j : ℕ) := qUpper40 i-qLower40 j

theorem width_bounded (hQ : TailOK) (hi : i ≤ 624) (j : ℕ) :
    width40 i j ≤ prec := (Nat.sub_le _ _).trans (tail_bitmap hQ hi).2.1

theorem width_real (hp : p.σ=5) (hQ : TailOK) (hi : i ≤ j) (hj : j ≤ 624) :
    (prec:ℝ)*(tail p ((i:ℝ)/40)-tail p ((j:ℝ)/40)) ∈ Icc (0:ℝ) (width40 i j:ℝ) := by
  have he : (i:ℝ)/40 ≤ (j:ℝ)/40 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) (by norm_num)
  have hm : tail p ((j:ℝ)/40) ≤ tail p ((i:ℝ)/40) := measureReal_mono (Ioi_subset_Ioi he)
  have ht := (source_box hp hQ (hi.trans hj)).2
  have hu := (source_box hp hQ hj).1
  have hx := hu.trans ((mul_le_mul_of_nonneg_left hm precision_pos.le).trans ht)
  rw [width40,Nat.cast_sub (Nat.cast_le.mp hx),mul_sub]
  exact ⟨sub_nonneg.mpr (mul_le_mul_of_nonneg_left hm precision_pos.le),sub_le_sub ht hu⟩

def a40 (i : ℕ) := 4*(i+1)
def q40 (j k : ℕ) := min (4*k) (j+1)
def s40 (i j k : ℕ) := a40 i + q40 j k
def r40 (i j : ℕ) := a40 i + (j+1)

theorem cap40 (hi : i ≤ 113) (hj : j ≤ 167) : r40 i j ≤ 624 := by
  unfold r40 a40
  omega

theorem a40_eq (i : ℕ) : ((a40 i):ℝ)/40 = ((i:ℝ)+1)/10 := by
  unfold a40
  push_cast
  ring

theorem prev40_eq (hi : 40 ≤ i) :
    ((a40 i-164:ℕ):ℝ)/40 = ((i:ℝ)+1)/10-4.1 := by
  rw [Nat.cast_sub (by unfold a40;omega),sub_div,a40_eq]
  norm_num

theorem q40_eq (j k : ℕ) : ((q40 j k):ℝ)/40 = knot (((j:ℝ)+1)/40) k := by
  unfold q40 knot
  rcases le_total (4*k) (j+1) with h|h
  · rw [min_eq_left h]
    have hh : (4:ℝ)*k ≤ j+1 := by exact_mod_cast h
    rw [min_eq_left (by linarith only [hh] : (k:ℝ)/10 ≤ (j+1)/40)]
    push_cast
    ring
  rw [min_eq_right h]
  have hh : (j:ℝ)+1 ≤ 4*k := by exact_mod_cast h
  rw [min_eq_right (by linarith only [hh] : ((j:ℝ)+1)/40 ≤ k/10)]
  push_cast
  rfl

theorem s40_eq (i j k : ℕ) :
    (s40 i j k:ℝ)/40 = ((i:ℝ)+1)/10 + knot (((j:ℝ)+1)/40) k := by
  rw [s40,Nat.cast_add,add_div,a40_eq,q40_eq]

theorem r40_eq (i j : ℕ) : (r40 i j:ℝ)/40 = ((i:ℝ)+1)/10 + ((j:ℝ)+1)/40 := by
  rw [r40,Nat.cast_add,add_div,a40_eq,Nat.cast_succ]

theorem s40_cap (hi : i ≤ 113) (hj : j ≤ 167) (k : ℕ) : s40 i j k ≤ 624 :=
  le_trans (Nat.add_le_add_left (min_le_right _ _) _) (cap40 hi hj)

end Wits.Gaussian.V14.Geo
