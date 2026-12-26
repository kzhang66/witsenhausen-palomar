/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoTrigBox
public import WitsBenchmark.V14GeoFlight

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
variable {A L U K J H c : ℕ}

def pairPrice (k z : ℕ) :=
  k*z + 20000000000 - (k*100000000 + 35*z)

def cosineCost (k K j J : ℕ) :=
  let p := ctg (J+1)
  let q := ctg j+5
  min (min (pairPrice k p) (pairPrice (K+1) p))
    (min (pairPrice k q) (pairPrice (K+1) q))

def sineCost (j J : ℕ) :=
  if J < 97 then stg (J+1) else if 98 ≤ j then stg j else 61847000

def testAngle (A k K j J c : ℕ) :=
  65000000000 + 50000*c + (A-119)*sineCost j J ≤ 5*cosineCost k K j J

theorem c_upper (hj : j ≤ 194) : ctg j ≤ 200000000 := by
  have hh : (ctg j:ℝ) ≤ 200000000 := by
    linarith only [(trig_box hj).1,Real.cos_le_one (freq*((j:ℝ)/100))]
  exact_mod_cast hh

theorem pair_floor (hk : k ≤ 96) (hc : c ≤ 200000005) :
    ((pairPrice k c:ℝ)-16500000000) / 10000000000 =
      ((k:ℝ)/100-0.35) * ((c:ℝ)/100000000-1) := by
  rw [pairPrice,Nat.cast_sub (by omega : k*100000000+35*c ≤ k*c+20000000000)]
  push_cast
  ring

theorem cos_floor (hk : K ≤ 95) (hv : k ≤ K) (hj : j ≤ J) (hJ : J < 194)
    (hx : x ∈ Icc ((k:ℝ)/100) (((K:ℝ)+1)/100))
    (hy : y ∈ Icc ((j:ℝ)/100) (((J:ℝ)+1)/100)) :
    ((cosineCost k K j J:ℝ)-16500000000) / 10000000000 ≤ (x-0.35)*cos (freq*y) := by
  have ht := (trig_box (by omega : J+1 ≤ 194)).1
  rw [Nat.cast_add,Nat.cast_one] at ht
  have hu := (trig_box (by omega : j ≤ 194)).2.1
  have h1 : (J:ℝ)+1 ≤ 194 := by exact_mod_cast (by omega : J+1 ≤ 194)
  have he := (distance_angles (by positivity) (by linarith only [h1]) hy).1
  have h2 : cos (freq*y) ∈ Icc ((ctg (J+1):ℝ)/100000000-1)
      (((ctg j+5:ℕ):ℝ)/100000000-1) := by
    rw [Nat.cast_add,Nat.cast_ofNat]
    exact ⟨by linarith only [he.1,ht],by linarith only [he.2,hu]⟩
  have h3 : x-0.35 ∈ Icc ((k:ℝ)/100-0.35) (((K+1:ℕ):ℝ)/100-0.35) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact ⟨sub_le_sub_right hx.1 _,sub_le_sub_right hx.2 _⟩
  refine le_trans ?_ (prod_min h3 h2)
  have hc := c_upper (by omega : J+1 ≤ 194)
  have hd := c_upper (by omega : j ≤ 194)
  have hh {r s : ℕ} (hh1 : r ≤ 96) (hh2 : s ≤ 200000005) (hh3 : cosineCost k K j J ≤ pairPrice r s) :
      ((cosineCost k K j J:ℝ)-16500000000) / 10000000000 ≤
        ((r:ℝ)/100-0.35) * ((s:ℝ)/100000000-1) := by
    rw [← pair_floor hh1 hh2]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr hh3) _) (by norm_num)
  unfold rectangleMin
  exact le_min (le_min
      (hh (by omega) (by omega) ((min_le_left ..).trans (min_le_left ..)))
      (hh (by omega) (by omega) ((min_le_left ..).trans (min_le_right ..))))
    (le_min
      (hh (by omega) (by omega) ((min_le_right ..).trans (min_le_left ..)))
      (hh (by omega) (by omega) ((min_le_right ..).trans (min_le_right ..))))

end Wits.Gaussian.V14.Geo
