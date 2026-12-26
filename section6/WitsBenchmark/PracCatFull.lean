/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCatRisk

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

open Parameters Packet TableBound

def binaryBox (g : ℝ) := ∫ t in (-0.5:ℝ)..2, Charge.core g t 1 1

theorem extended_cost (hc : Continuous h) (hb : 0 ≤ b) (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (hg : 3.55 ≤ g) (a : ℝ) :
    binaryBox g ≤ R h a+R h (a+g) := by
  have h0 : 0 < g := by linarith
  have hl : Integrable (fullLeft h a g) ∧ (∫ t, fullLeft h a g t) = R h a :=
    push h0 (R_integrable hc hb hh a) 0
  have hr := (parts hc hb hh h0 a).2.2
  have hi := hl.1.add hr.1
  have h2 (t : ℝ) : Charge.core g t 1 1 ≤ fullLeft h a g t+fromFull h a g t :=
    full_cost h0 a t h
  rw [binaryBox,← hl.2,← hr.2,← integral_add hl.1 hr.1,intervalIntegral.integral_of_le (by norm_num)]
  have he : 0 ≤ᶠ[ae volume] (fun t => fullLeft h a g t+fromFull h a g t) := by
    exact .of_forall fun t => (core_nonneg h0.le zero_le_one zero_le_one t).trans (h2 t)
  exact le_trans (integral_mono ((continuous_core one_pos one_pos g).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self) hi.integrableOn h2) (setIntegral_le_integral hi he)


theorem segment_strict (hg : 3.55 ≤ g) (hs : g ≤ s) :
    (∫ t in (-0.5:ℝ)..1.5, Charge.core s t 1 1) < binaryBox g := by
  let F (t : ℝ) := Charge.core g t 1 1
  have hf : Continuous F := continuous_core one_pos one_pos g
  have hi := hf.intervalIntegrable (μ:=volume) (-0.5) 1.5
  have hj := hf.intervalIntegrable (μ:=volume) 1.5 2
  have h0 (t : ℝ) : 0 < F t := core_pos one_pos one_pos (by linarith) t
  have he : 0 < ∫ t in (1.5:ℝ)..2, F t := intervalIntegral.integral_pos
    (by norm_num) hf.continuousOn (fun t _ => (h0 t).le) ⟨2,by norm_num,h0 2⟩
  change _ < ∫ t in (-0.5:ℝ)..2, F t
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj]
  apply lt_of_le_of_lt _ (lt_add_of_pos_right _ he)
  exact intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_core one_pos one_pos s).intervalIntegrable _ _) hi (fun t _ => less_far hg hs t)

end Wits.Gaussian.Local.Cutoff
