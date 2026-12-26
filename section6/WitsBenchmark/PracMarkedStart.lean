/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracShortProgram
public import WitsBenchmark.PracSidesFull

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Marked
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

variable {i j : ℤ}

def goal : ℝ := 16694897767
def steps (a z t : ℝ) : ℤ := index z t - index a t
def spacing (a z t : ℝ) := site (steps a z t)

theorem ceiling_value :
    ⌈(10:ℝ)^11*(0.166922311+1/37500)⌉=16694897767 ∧
      (10:ℝ)^11*(0.166922311+1/37500)<goal := by
  rw [Int.ceil_eq_iff];norm_num [goal]

theorem rounded_range (a z t : ℝ) :
    z-a-0.04 < spacing a z t ∧ spacing a z t < z-a+0.04 := by
  have h := abs_lt.mp (gap_error a z t)
  rw [spacing,steps]
  constructor <;> linarith only [h.1,h.2]

theorem rounded_low (hm : site i ≤ z-a) (t : ℝ) : i ≤ steps a z t :=
  adjacent_floor hm t

theorem rounded_high (hm : z-a ≤ site i) (t : ℝ) : steps a z t ≤ i := by
  have h := adjacent_floor (a:=z) (z:=a) (m:=-i) (by
    rw [site,Int.cast_neg];rw [site] at hm;linarith only [hm]) t
  unfold steps;omega

theorem mean_spacing (a z : ℝ) : Integrable (spacing a z) uniform ∧
    (∫ t, spacing a z t ∂uniform) = z-a := by
  have he : spacing a z = fun t => move z t-move a t := by
    funext t;exact Table.delta_site _ _ _
  rw [he];exact ⟨(move_mean z).1.sub (move_mean a).1,(gap_round a z).1⟩

structure Budget (C : ℝ → ℝ) : Prop where
  summable : Integrable C uniform
  below : (∫ t, C t ∂uniform) < goal

variable {C : ℝ → ℝ}

theorem Budget.no_flat (h : Budget C) (hh : ∀ t ∈ Ico (0:ℝ) 1, goal ≤ C t) : False := by
  apply not_le.mpr h.below
  simpa only [integral_const,probReal_univ,one_smul] using
    (integral_mono_ae (integrable_const goal) h.summable (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ico (a:=(0:ℝ)) (b:=1))] with t ht
      exact hh t ht))

end Wits.Gaussian.Local.Marked
