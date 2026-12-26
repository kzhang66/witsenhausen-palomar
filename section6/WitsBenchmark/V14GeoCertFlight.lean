/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoFlight
public import WitsBenchmark.V14GeoMeetBound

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

def rateN (k : ℕ) := (0xf50b595ceb2b8235f79af774e5570044b43c6d5c37caa544bae1e01db60c5495409d0ee6b28002a00afda07665296014dba05503acb15900a5b947701d3225b00524bc5200e7f8d3c028ddf1f007331a1c0144b3f80039341e400a13e24001c680dc0050121e000e1b3200027c3110007014440013bec600037a8280009ce20 >>> (34*k))%17179869184
def rate (k : ℕ) := (rateN k:ℝ)/1000000000

theorem prices_positive : ∀ k : Fin 30, 0 < rateN k.val := by decide +kernel

theorem rate_pos (hk : k < 30) : 0 < rate k :=
  div_pos (Nat.cast_pos.mpr (prices_positive ⟨k,hk⟩)) (by norm_num)

theorem sample_exists : (Finset.range 30).Nonempty := ⟨0,by simp⟩
theorem steps_exist : (Finset.range 500).Nonempty := ⟨0,by simp⟩

def certMax (a b : ℝ) (n j : ℕ) :=
  (Finset.range 30).sup' sample_exists (fun k => rowFloor a b j n (rate k))

def ceilingCost (a : ℝ) (n : ℕ) := 0.04*max (a/40+5-(n:ℝ)/10) 0 ^2

def certLine (a b : ℝ) (n : ℕ) :=
  min (ceilingCost a n) ((Finset.range 500).inf' steps_exist (certMax a b n))

theorem cert_flight (a b : ℝ) : Flight a b (certLine a b) := by
  intro n _
  refine ⟨?_,min_le_left ..,?_⟩
  · apply le_min (by unfold ceilingCost;positivity)
    apply Finset.le_inf'
    intro j _
    have h : 0 ≤ rowFloor a b j n (rate 0) :=
      add_nonneg ((le_max_left ..).trans (le_max_left ..)) (by positivity)
    exact h.trans (Finset.le_sup' (fun k => rowFloor a b j n (rate k)) (by simp))
  intro j hj
  have ht : j.toNat ∈ Finset.range 500 := Finset.mem_range.mpr (by
    obtain ⟨h1,h2⟩ := hj
    omega)
  obtain ⟨k,hk,he⟩ := Finset.exists_mem_eq_sup' sample_exists
    (fun k => rowFloor a b j.toNat n (rate k))
  refine ⟨rate k,rate_pos (Finset.mem_range.mp hk),?_⟩
  have hh := (min_le_right (ceilingCost a n) _).trans (Finset.inf'_le (certMax a b n) ht)
  unfold certMax at hh
  rw [he,← Int.cast_natCast j.toNat,Int.toNat_of_nonneg hj.1] at hh
  exact hh

theorem cert_bound (h : x ≤ ceilingCost a n)
    (hv : ∀ j : ℕ, j < 500 → ∃ k < 30, x ≤ rowFloor a b j n (rate k)) : x ≤ certLine a b n := by
  refine le_min h (Finset.le_inf' _ _ (fun j hj => ?_))
  obtain ⟨k,hk,h1⟩ := hv j (Finset.mem_range.mp hj)
  exact h1.trans (Finset.le_sup' (fun k => rowFloor a b j n (rate k)) (Finset.mem_range.mpr hk))

end Wits.Gaussian.V14.Geo
