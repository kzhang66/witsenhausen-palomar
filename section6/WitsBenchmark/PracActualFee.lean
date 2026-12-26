/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracNatCharge

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Route
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

def charge (l : List ℕ) (x y : ℕ) := payment l (max x y) (min x y)
def mixed (a c x : ℕ) := x*c/10^8+min a (x*(1450000-c)/10^8)
def ending (a x : ℕ) := min (x*1450000/10^8) a

variable {l : List ℕ} {x y u v : ℕ}

theorem payment_mono (hc : checked l = true) (h1 : y ≤ x) (h2 : v ≤ u)
    (hx : x ≤ u) (hy : y ≤ v) : payment l x y ≤ payment l u v := by
  rw [← Int.ofNat_le,charge_price hc h1,charge_price hc h2]
  apply price_mono (valid_grid hc) _ _ (by exact_mod_cast hx) (by exact_mod_cast hy)
  · have hh : (y:ℝ) ≤ x := by exact_mod_cast h1
    rw [max_eq_left hh,min_eq_right hh];exact band_fits h1
  have hh : (v:ℝ) ≤ u := by exact_mod_cast h2
  rw [max_eq_left hh,min_eq_right hh];exact band_fits h2

theorem charge_mono (hc : checked l = true) (hx : x ≤ u) (hy : y ≤ v) :
    charge l x y ≤ charge l u v :=
  payment_mono hc (min_le_max) (min_le_max) (max_le_max hx hy) (min_le_min hx hy)

theorem mixed_mono (a c : ℕ) : Monotone (mixed a c) := by
  intro x y h
  exact Nat.add_le_add (Nat.div_le_div_right (Nat.mul_le_mul_right _ h))
    (min_le_min_left _ (Nat.div_le_div_right (Nat.mul_le_mul_right _ h)))

theorem ending_mono (a : ℕ) : Monotone (ending a) := by
  intro x y h
  exact min_le_min_right _ (Nat.div_le_div_right (Nat.mul_le_mul_right _ h))

theorem entry_mono (hc : checked l = true) (q : ℕ) : Monotone (charge l q) :=
  fun _ _ => charge_mono hc le_rfl

theorem exit_mono (hc : checked l = true) (q : ℕ) : Monotone (fun p => charge l p q) :=
  fun _ _ h => charge_mono hc h le_rfl

end Wits.Gaussian.Local.Route
