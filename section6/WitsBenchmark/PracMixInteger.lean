/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPointCap

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites
variable {c x d e : ℕ}

def feeMass (k : ℕ) : ℝ := (k:ℝ)/10^11
def feeCost (k : ℕ) : ℝ := (k:ℝ)/10^8

theorem add_mass (d e : ℕ) : feeMass (d+e) = feeMass d + feeMass e := by
  rw [feeMass,feeMass,feeMass,Nat.cast_add,add_div]

theorem min_mass (d e : ℕ) : feeMass (min d e) = min (feeMass d) (feeMass e) := by
  rw [feeMass,feeMass,feeMass,Nat.cast_min,min_div_div_right (by norm_num : (0:ℝ)≤10^11)]

theorem residual (c : ℕ) : feeCost (1450000-c) = max (0.0145-feeCost c) 0 := by
  rcases le_total c 1450000 with h|h
  · have hh : (c:ℝ) ≤ 1450000 := by exact_mod_cast h
    rw [feeCost,feeCost,Nat.cast_sub h,max_eq_left (by linarith)]
    push_cast;ring
  have hh : (1450000:ℝ) ≤ c := by exact_mod_cast h
  rw [Nat.sub_eq_zero_of_le h,feeCost,feeCost,max_eq_right (by linarith)]
  norm_num

theorem integer_extra (hd : d ≤ e) (hx : feeMass x ≤ y) (hw : feeCost c ≤ w)
    (h1 : feeMass d ≤ z) (h2 : w < 0.0145 → feeMass e ≤ z) :
    feeMass (d+Route.mixed (e-d) c x) ≤ z+y*w := by
  have hh := common_extra (by unfold feeMass;positivity) hx (by unfold feeCost;positivity)
    hw h1 (e:=feeMass (e-d)) (fun ht => by rw [← add_mass,Nat.add_sub_of_le hd]; exact h2 ht)
  rw [Route.mixed,add_mass,add_mass,min_mass,← add_assoc]
  apply le_trans _ hh
  apply add_le_add (add_le_add le_rfl (Route.pay_bound _ _))
  rw [← residual]
  exact min_le_min le_rfl (Route.pay_bound _ _)

end Wits.Gaussian.Local.Table
