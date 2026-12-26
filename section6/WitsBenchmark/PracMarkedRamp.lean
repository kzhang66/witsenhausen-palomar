/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMarkedStart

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

variable {i : ℤ} {C : ℝ → ℝ} {A B : ℝ}

def ramp (i : ℤ) (A B d : ℝ) := A+(B-A)*25*(d-site i)

theorem site_step (i : ℤ) : site (i+1)=site i+0.04 := by
  rw [site,site,Int.cast_add,Int.cast_one];ring

theorem ramp_lo (i : ℤ) (A B : ℝ) : ramp i A B (site i)=A := by simp [ramp]
theorem ramp_hi (i : ℤ) (A B : ℝ) : ramp i A B (site (i+1))=B := by
  rw [ramp,site_step];ring

theorem ramp_mean (a z : ℝ) (i : ℤ) (A B : ℝ) :
    Integrable (fun t => ramp i A B (spacing a z t)) uniform ∧
      (∫ t, ramp i A B (spacing a z t) ∂uniform) = ramp i A B (z-a) := by
  have hi : Integrable (fun t => spacing a z t-site i) uniform := (mean_spacing a z).1.sub (integrable_const (site i))
  have hj := hi.const_mul ((B-A)*25)
  refine ⟨(integrable_const A).add hj,?_⟩
  unfold ramp
  rw [integral_add (integrable_const A) hj,integral_const_mul,integral_sub
    (mean_spacing a z).1 (integrable_const (site i)),(mean_spacing a z).2]
  simp only [integral_const,probReal_univ,one_smul]

def PairPrices (C : ℝ → ℝ) (a z : ℝ) (i : ℤ) (A B : ℝ) :=
    ∀ t ∈ Ico (0:ℝ) 1, (steps a z t=i → A ≤ C t) ∧ (steps a z t=i+1 → B ≤ C t)

theorem Budget.ramp (hc : Budget C) (h1 : site i ≤ z-a) (h2 : z-a ≤ site (i+1))
    (hp : PairPrices C a z i A B) : Marked.ramp i A B (z-a) < goal := by
  obtain ⟨h3,h4⟩ := ramp_mean a z i A B
  rw [← h4]
  refine lt_of_le_of_lt (integral_mono_ae h3 hc.summable ?_) hc.below
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ico (a:=(0:ℝ)) (b:=1))] with t ht
  have hl := rounded_low h1 t
  have hu := rounded_high h2 t
  change Marked.ramp i A B (site (steps a z t)) ≤ _
  rcases (show steps a z t=i ∨ steps a z t=i+1 by omega) with h|h
  · rw [h,ramp_lo];exact (hp t ht).1 h
  rw [h,ramp_hi];exact (hp t ht).2 h

end Wits.Gaussian.Local.Marked
