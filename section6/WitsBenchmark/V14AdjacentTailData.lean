/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoFeeDigits

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Geo TableBound

def ratioTest (u v k n : ℕ) := n * up2000 v < k * low2000 u

theorem ratio_test (hp : p.σ=5) {i j k n : ℕ} (hn : 0 < n) (h : ratioTest i j k n) :
    tail p ((j:ℝ)/2000)/tail p ((i:ℝ)/2000) < (k:ℝ)/n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh : (n:ℝ)*up2000 j < (k:ℝ)*low2000 i := by
    unfold ratioTest at h
    exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_left (perturbed_tail hp j).2 hn'.le
  have h2 := mul_le_mul_of_nonneg_left (perturbed_tail hp i).1 (Nat.cast_nonneg k)
  rw [div_lt_div_iff₀ (tpos p _) hn']
  apply lt_of_mul_lt_mul_left _ precision_pos.le
  linarith only [hh,h1,h2]

theorem mass_test (hp : p.σ=5) {i j k n : ℕ} (hn : 0 < n)
    (h : k*prec+n*up2000 j < n*low2000 i) :
    (k:ℝ)/n < tail p ((i:ℝ)/2000)-tail p ((j:ℝ)/2000) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh : (k:ℝ)*prec+n*up2000 j < (n:ℝ)*low2000 i := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_left (perturbed_tail hp j).2 hn'.le
  have h2 := mul_le_mul_of_nonneg_left (perturbed_tail hp i).1 hn'.le
  rw [div_lt_iff₀ hn']
  apply lt_of_mul_lt_mul_left _ precision_pos.le
  linarith only [hh,h1,h2]

theorem ratio_data0 (hp : p.σ=5) : tail p 12.3/tail p 8.1 < 0.135 := by
  have h := ratio_test hp (i:=16200) (j:=24600) (k:=135) (n:=1000)
    (by decide) (by unfold ratioTest; decide +kernel)
  norm_num at h ⊢
  exact h

theorem ratio_data1 (hp : p.σ=5) : tail p 15.3/tail p 11.1 < 0.086 := by
  have h := ratio_test hp (i:=22200) (j:=30600) (k:=86) (n:=1000)
    (by decide) (by unfold ratioTest; decide +kernel)
  norm_num at h ⊢
  exact h

theorem ratio_data2 (hp : p.σ=5) : tail p 22.3/tail p 18.1 < 0.029 := by
  have h := ratio_test hp (i:=36200) (j:=44600) (k:=29) (n:=1000)
    (by decide) (by unfold ratioTest; decide +kernel)
  norm_num at h ⊢
  exact h

theorem ratio_data3 (hp : p.σ=5) : tail p 6.15/tail p 1.5 < 405/1405 := by
  have h := ratio_test hp (i:=3000) (j:=12300) (k:=405) (n:=1405)
    (by decide) (by unfold ratioTest; decide +kernel)
  norm_num at h ⊢
  exact h

theorem ratio_data4 (hp : p.σ=5) : tail p 12.3/tail p 7.2 < 0.098 := by
  have h := ratio_test hp (i:=14400) (j:=24600) (k:=98) (n:=1000)
    (by decide) (by unfold ratioTest; decide +kernel)
  norm_num at h ⊢
  exact h

theorem ratio_data5 (hp : p.σ=5) : tail p 12.3/tail p 6.5 < 0.075 := by
  have h := ratio_test hp (i:=13000) (j:=24600) (k:=75) (n:=1000)
    (by decide) (by unfold ratioTest; decide +kernel)
  norm_num at h ⊢
  exact h

theorem ratio_data6 (hp : p.σ=5) : tail p 12.3/tail p 6 < 0.065 := by
  have h := ratio_test hp (i:=12000) (j:=24600) (k:=65) (n:=1000)
    (by decide) (by unfold ratioTest; decide +kernel)
  norm_num at h ⊢
  exact h

theorem ratio_data7 (hp : p.σ=5) : tail p 22.3/tail p 15.2 < 0.004 := by
  have h := ratio_test hp (i:=30400) (j:=44600) (k:=4) (n:=1000)
    (by decide) (by unfold ratioTest; decide +kernel)
  norm_num at h ⊢
  exact h

theorem mass_data (hp : p.σ=5) : 0.034 < tail p 8.9-tail p 13.55 := by
  have h := mass_test hp (i:=17800) (j:=27100) (k:=34) (n:=1000)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h
end Wits.Gaussian.V14.Adjacent
