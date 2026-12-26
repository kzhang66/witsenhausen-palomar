/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSineBand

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
variable {A K J c : ℕ}

theorem angle_price (hk : K ≤ 95) (hv : k ≤ K) (hj : j ≤ n)
    (hn : n ≤ J) (hJ : J < 194) (ha : a+120 ≤ A) (hb : b ∈ Icc (k:ℝ) K)
    (h : testAngle A k K j J c) :
    (c:ℝ)/1000000 ≤ trigMin (a/40) ((a+1)/40) (b/100) ((b+1)/100)
      ((n:ℝ)/100) (((n:ℝ)+1)/100) := by
  let B := (n:ℝ)/100
  let C := ((n:ℝ)+1)/100
  have h1 : (j:ℝ) ≤ n := by exact_mod_cast hj
  have h2 : (n:ℝ) ≤ J := by exact_mod_cast hn
  have h3 : (k:ℝ) ≤ b := hb.1
  have h4 := hb.2
  let den : ℝ := ((cosineCost k K j J:ℝ)-16500000000) / 10000000000
  have hc : den ≤ rectangleMin (b/100-0.35) ((b+1)/100-0.35)
      (cos (freq*C)) (cos (freq*B)) := by
    unfold rectangleMin
    exact le_min (le_min
      (cos_floor hk hv (hj.trans hn) hJ ⟨by linarith,by linarith⟩ ⟨by unfold C;linarith,by unfold C;linarith⟩)
      (cos_floor hk hv (hj.trans hn) hJ ⟨by linarith,by linarith⟩ ⟨by unfold C;linarith,by unfold C;linarith⟩))
      (le_min
      (cos_floor hk hv (hj.trans hn) hJ ⟨by linarith,by linarith⟩ ⟨by unfold B;linarith,by unfold B;linarith⟩)
      (cos_floor hk hv (hj.trans hn) hJ ⟨by linarith,by linarith⟩ ⟨by unfold B;linarith,by unfold B;linarith⟩))
  let S := (sineCost j J:ℝ)
  let R := ((A-119:ℕ):ℝ)
  have hs := sine_control hj hn hJ
  have hr : a+1 ≤ R := by
    have hh : (A:ℝ) ≤ R+119 := by unfold R;exact_mod_cast (by omega : A ≤ A-119+119)
    linarith only [ha,hh]
  have he {u v : ℝ} (hu : -R/40 ≤ u) (hv : 0 ≤ v ∧ v*100000000 ≤ S*freq) :
      -(R*S)*freq/4000000000 ≤ u*v := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hu hv.1)
    linarith only [mul_le_mul_of_nonneg_left hv.2 (show 0 ≤ R from Nat.cast_nonneg _)]
  have ht : -(R*S)*freq/4000000000 ≤ rectangleMin (-((a+1)/40)) (-(a/40))
      (min (sin (freq*B)) (sin (freq*C))) (sineMax B C) :=
    le_min (le_min (he (by linarith only [hr]) hs.1) (he (by linarith only [hr]) hs.1))
      (le_min (he (by linarith only [hr]) hs.2) (he (by linarith only [hr]) hs.2))
  have hz : -(R*S)/50000000000 ≤ 0.08*rectangleMin (-((a+1)/40)) (-(a/40))
      (min (sin (freq*B)) (sin (freq*C))) (sineMax B C)/freq := by
    rw [le_div_iff₀ freq_pos]
    linarith only [ht]
  have ht' : 65000000000 + 50000*(c:ℝ) + R*S ≤ 5*(cosineCost k K j J:ℝ) := by
    unfold testAngle at h
    unfold R S
    exact_mod_cast h
  refine le_trans ?_ (add_le_add (add_le_add le_rfl hc) hz)
  unfold den
  linarith only [ht']

end Wits.Gaussian.V14.Geo
