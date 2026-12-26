/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.WarmReplayGeoSeed
public import WitsBenchmark.V14GeoBoxSavings
public import WitsBenchmark.BWGeoRegion78
public import WitsBenchmark.V14GeoPay77

@[expose] public section

-- V14GeoFarDone 986ab8db89af1ea8a0519396c8b96f81e421e13bfa1a25a598f26675577e58ad
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
variable {X Y : ℕ} {T : ℝ → ℝ}

theorem far_interior (hp : p.σ=5) (hx : X ∈ Icc (40:ℕ) 113) (hy : Y ∈ Icc (60:ℕ) 166) :
    0.0150 ≤ tableDelta p X Y (farValues Y) 0 := by
  obtain ⟨h1,h2⟩ := hx
  obtain ⟨h3,h4⟩ := hy
  have ht := inspect_spec (sectorHit (X-40)) (checkedCover74 _ (by omega)) (by omega : Y-60 < 107)
  dsimp only [sectorHit] at ht
  rw [decide_eq_true_eq,Nat.add_sub_of_le h1,Nat.add_sub_of_le h3] at ht
  obtain ⟨hk,hi,hI,hj,hJ⟩ := ht
  exact sector_far hp tails_verified sheet_verified ⟨hi,hI⟩ ⟨hj,hJ⟩
    (regThrough79 _ hk) (checkedPay79 _ hk)

theorem far_all (hp : p.σ=5) {i j : ℤ} (hi : columnsA i) (hj : columnsQ j) :
    0.0150 ≤ tableDelta p i j (farValues j) 0 := by
  have hl : 40 ≤ i := by exact_mod_cast hi.1
  have hu : i ≤ 113 := by exact_mod_cast hi.2
  have hv : 60 ≤ j := by exact_mod_cast hj.1
  have hw : j ≤ 167 := by exact_mod_cast hj.2
  rcases hw.eq_or_lt with he|he
  · subst j
    simpa only [Int.cast_ofNat] using (final_column hp hi).2
  have ht := far_interior hp (X:=i.toNat) (Y:=j.toNat)
    ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
  rwa [← Int.cast_natCast,← Int.cast_natCast (j.toNat),Int.toNat_of_nonneg (by omega : 0 ≤ i),
    Int.toNat_of_nonneg (by omega : 0 ≤ j)] at ht

variable {F : ℤ → ℤ → ℕ → ℝ}

theorem tables_of_flight (hp : p.σ=5)
    (hr : ∀ α k, columnsDV α k → Flight α k (F α k))
    (hb : ∀ i j α k, columnsA i → columnsQ j → columnsDV α k → retained j α k →
      excluded j α k → ∃ N : ℝ, 0 < N ∧
        0.0035 ≤ tableDelta p i j (F α k) (press p i j α k N)) :
    RealTables p F :=
  ⟨hr, fun _ hi => (final_column hp hi).1, fun _ _ hi hj => far_all hp hi hj, hb⟩

end Wits.Gaussian.V14.Geo

end
end

-- V14GeoExitAll a7edd2170cdd2de29406b1f3380230bd70f0dc646b546197b245aa8861887ef1
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

def topTile : Tile := ⟨40,60,126,0,113,167,360,86⟩

def pageLine (a k : ℤ) := certLine a k

theorem strict_ranges {j a k : ℤ} (hj : columnsQ j) (hv : columnsDV a k)
    (hr : retained j a k) : 126 ≤ j+a ∧ j+a ≤ 360 ∧ a ≤ 186 ∧ k ≤ 86 := by
  have ⟨h1,h2,_,h4⟩ := hr
  let t : ℝ := max (max 0 (a:ℝ)) (-a-1)
  have hj' := pow_le_pow_left₀ (by linarith [hj.1] : 0 ≤ (j:ℝ)+1)
    (by linarith [hj.2] : (j:ℝ)+1 ≤ 168) 2
  have ha : (a:ℝ) ≤ t := (le_max_right ..).trans (le_max_left ..)
  have hk := hv.2.1
  have hh : k < 87 := by
    have : (k:ℝ) < 87 := by linarith only [h4,hj',sq_nonneg t]
    exact_mod_cast this
  have ht : a < 187 := by
    by_contra! hx
    have h : (187:ℝ) ≤ a := by exact_mod_cast hx
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 187) (h.trans ha) 2
    linarith only [h4,hk,hj',h']
  exact ⟨by exact_mod_cast (by linarith only [h1] : 126 ≤ (j:ℝ)+a),
    by exact_mod_cast h2,by omega,by omega⟩

theorem exit_all (ht : Settled p topTile) {i j a k : ℤ}
    (hi : columnsA i) (hj : columnsQ j) (hv : columnsDV a k)
    (hr : retained j a k) (he : excluded j a k) :
    ∃ N : ℝ, 0 < N ∧ 0.0035 ≤ tableDelta p i j (pageLine a k) (press p i j a k N) := by
  obtain ⟨h1,h2,h3,h4⟩ := strict_ranges hj hv hr
  have hx : 40 ≤ i ∧ i ≤ 113 := ⟨by exact_mod_cast hi.1,by exact_mod_cast hi.2⟩
  have hy : 60 ≤ j ∧ j ≤ 167 := ⟨by exact_mod_cast hj.1,by exact_mod_cast hj.2⟩
  have hk : 0 ≤ k := by exact_mod_cast hv.2.1
  have hx' : i.toNat ∈ Icc (40:ℕ) 113 := ⟨by omega,by omega⟩
  have hy' : j.toNat ∈ Icc (60:ℕ) 167 := ⟨by omega,by omega⟩
  have hz : ((j+a).toNat:ℝ) - j.toNat = a := by
    rw [← Int.cast_natCast,← Int.cast_natCast j.toNat,Int.toNat_of_nonneg (by omega : 0 ≤ j+a),
      Int.toNat_of_nonneg (by omega : 0 ≤ j),Int.cast_add,add_sub_cancel_left]
  have hyz : (j.toNat:ℝ) = j := by rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  have hkz : (k.toNat:ℝ) = k := by rw [← Int.cast_natCast,Int.toNat_of_nonneg hk]
  have hix : (i.toNat:ℝ) = i := by rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  have hs : Subject i.toNat j.toNat (j+a).toNat k.toNat :=
    ⟨hx',hy',by omega,by rwa [hz,hyz,hkz],by rwa [hz,hyz,hkz]⟩
  have hm : Visit topTile i.toNat j.toNat (j+a).toNat k.toNat :=
    ⟨hx',hy',by change _ ∈ Icc 126 360;exact ⟨by omega,by omega⟩,
      by change _ ∈ Icc 0 86;exact ⟨by omega,by omega⟩⟩
  have H := ht _ _ _ _ hs hm
  unfold Outcome at H
  rwa [hz,hix,hyz,hkz] at H

theorem tables_of_settled (hp : p.σ=5) (ht : Settled p topTile) : RealTables p pageLine :=
  tables_of_flight hp (fun _ _ _ => cert_flight _ _) (fun _ _ _ _ hi hj hv => exit_all ht hi hj hv)

end Wits.Gaussian.V14.Geo

end
end
